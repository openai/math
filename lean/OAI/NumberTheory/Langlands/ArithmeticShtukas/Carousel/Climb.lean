module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Carousel.Turn
public import OAI.NumberTheory.Langlands.Show
public import OAI.NumberTheory.Langlands.Price.Regular
public import OAI.NumberTheory.Langlands.Price.Display.DisplayReflect

/-!
# Building the diagonal return
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Carousel

open _root_.CategoryTheory DG DG.Brand

open LatticeModifications

variable {S T C D : DGCat.{0}} {K : Shape}

set_option backward.isDefEq.lazyProjDelta false

/-- Effect of a DMap on a diagram up to iso. -/
def Shade (f : S ⟶ T) (x : Diag K S) (y : Diag K T) : Prop :=
  Nonempty (f.rep.comp x ≅ y)

variable {f : S ⟶ T} {g : T ⟶ C} {x : Diag K S} {y : Diag K T} {z : Diag K C}

lemma Shade.comp (hf : Shade f x y) : Shade (f ≫ g) x z ↔ Shade g y z := by
  have e : (f ≫ g).rep.comp x ≅ g.rep.comp y :=
    preIso x (f.repComp g) ≪≫ eqToIso (DGCat.Obj.comp_assoc ..) ≪≫
      postIso g.rep hf.some
  exact ⟨fun ⟨w⟩ => ⟨e.symm ≪≫ w⟩, fun ⟨w⟩ => ⟨e ≪≫ w⟩⟩

lemma shade {h : Enh S T} (e : Nonempty (h.comp x ≅ y)) :
    Shade (DMap.mk h) x y :=
  ⟨preIso x (DMap.mkRepIso h) ≪≫ e.some⟩

variable {B : SealBase} [Stable C] [Stable D]

lemma shade_eq {s : Seal B} {m} (spec : s.Spec m)
    {Q : B.I → Price C.triCat} (c : ∀ i, m.Complete (Q i))
    {f g : s.S ⟶ C}
    (hf : ∀ i, f.Shows (s.price i) (Q i) 1)
    (hg : ∀ i, g.Shows (s.price i) (Q i) 1)
    {y : Diag B.K C} (a : Shade f s.gen y) (b : Shade g s.gen y) :
    f = g := by
  obtain ⟨e,-⟩ := spec.iso c hf hg (a.some ≪≫ b.some.symm)
  simpa only [DMap.mk_rep] using DMap.mk_eq.mpr ⟨e⟩

lemma shade_lift {s : Seal B} {m} (spec : s.Spec m)
    (inh : Nonempty B.I)
    {Q : B.I → Price C.triCat} {R : B.I → Price D.triCat}
    (c : ∀ i, m.Complete (Q i)) (d : ∀ i, m.Complete (R i))
    {k : C ⟶ D} {f : s.S ⟶ D}
    (hk : ∀ i, k.Shows (Q i) (R i) 1) (hf : ∀ i, f.Shows (s.price i) (R i) 1)
    {x : Diag B.K C} {y : Diag B.K D} (a : Shade k x y) (b : Shade f s.gen y) :
    ∃ g : s.S ⟶ C, Shade g s.gen x ∧ g ≫ k = f ∧ ∀ i, g.Shows (s.price i) (Q i) 1 := by
  obtain ⟨g,h,v⟩ := spec.lift (Seal.ready_of_shows inh c d hk hf)
    (k := x) ⟨a.some ≪≫ b.some.symm⟩
  have e := DMap.mk_eq.mpr h
  rw [DMap.mk_comp, DMap.mk_rep, DMap.mk_rep] at e
  refine ⟨DMap.mk g,shade v,e, fun i => DMap.shows_of_trans (hk i) ?_⟩
  rw [e,one_mul]
  exact hf i

/-- DMap return in a commuting square with matching prices, when
the lower two price families are complete. -/
lemma return_sq {o p : Seal B}
    (so : o.Spec .direct) (sp : p.Spec .full)
    (inh : Nonempty B.I)
    {Q : B.I → Price C.triCat} {R : B.I → Price D.triCat}
    (c : ∀ i, (Q i).Complete) (r : ∀ i, (R i).Complete)
    {d : o.S ⟶ p.S} {k : C ⟶ D} {g : o.S ⟶ C} {f : p.S ⟶ D}
    (hd : ∀ i, d.Shows (o.price i) (p.price i) 1)
    (hk : ∀ i, k.Shows (Q i) (R i) 1)
    (hg : ∀ i, g.Shows (o.price i) (Q i) 1)
    (hf : ∀ i, f.Shows (p.price i) (R i) 1)
    (a : Shade d o.gen p.gen)
    (e : g ≫ k = d ≫ f) :
    ∃ w : p.S ⟶ C, d ≫ w = g ∧ w ≫ k = f := by
  have cm (m : Seal.Mode) i : m.Complete (Q i) :=
    ⟨fun _ => (c i).direct, fun _ => (c i).inverse⟩
  have rm (m : Seal.Mode) i : m.Complete (R i) :=
    ⟨fun _ => (r i).direct, fun _ => (r i).inverse⟩
  have sx : Shade g o.gen (g.rep.comp o.gen) := ⟨Iso.refl _⟩
  have sy : Shade f p.gen (f.rep.comp p.gen) := ⟨Iso.refl _⟩
  have t := a.comp.mpr sy
  rw [←e] at t
  obtain ⟨w,h,l,b⟩ := shade_lift sp inh (cm _) (rm _) hk hf (sx.comp.mp t) sy
  refine ⟨w,shade_eq so (cm _) ?_ hg (a.comp.mpr h) sx,l⟩
  exact fun i => by simpa only [one_mul] using (hd i).trans (b i)

lemma mirror_close {I : Type} {U : UFrame I}
    {P Q : Price C.triCat} {K : BUP U (fun _ => C)}
    (m : K.Mirror P) (h : ∃ k, P.Close Q k) : K.Mirror Q := by
  obtain ⟨k,h⟩ := h
  exact m.close (.of_forall fun _ => h)

lemma has_mirror {I : Type} (U : UFrame I) (P : Price C.triCat) :
    ∃ K : BUP U (fun _ => C), K.Mirror P :=
  ⟨_,BUP.matches_now U _ _⟩

lemma show_mk {P : Price C.triCat} {Q : Price D.triCat} {d : Enh C D}
    (disp : P.Display Q d.h) : (DMap.mk d).Shows P Q 1 :=
  DMap.shows_one.mpr (disp.of_iso (underlyingIso (DMap.mkRepIso d)).symm)

lemma full_complete {P : Price C.triCat} (h : Seal.Mode.full.Complete P) :
    P.Complete :=
  ⟨h.direct trivial, h.inverse trivial⟩

theorem turn_proof [BUP.Law] : TurnLaw where
  turn {B o p d} so sp disp cmp inh close := by
    have hd i := show_mk (disp i)
    have reg i := (full_complete (sp.complete i)).regular
    have cl (i j) : ∃ k, (o.price i).Close (o.price j) k := by
      obtain ⟨k,h⟩ := close i j
      exact ⟨k,(disp i).close (disp j) h⟩
    let i := inh.some
    obtain ⟨K,m⟩ := has_mirror UFrame.omega (o.price i)
    obtain ⟨L,n⟩ := has_mirror UFrame.omega (p.price i)
    have M j := mirror_close m (cl i j)
    have N j := mirror_close n (close i j)
    refine ⟨i,ℕ,UFrame.omega,⟨inferInstance⟩,K,L,m,n,?_⟩
    exact return_sq so sp inh
      (Q := fun j => (M j).fare) (R := fun j => (N j).fare)
      (fun j => (M j).complete) (fun j => (N j).complete) hd
      (fun j => (M j).send_shows (N j) Filter.tendsto_id (.of_forall fun _ => hd j))
      (fun j => (M j).diagonal_shows ((disp j).regular (reg j)))
      (fun j => (N j).diagonal_shows (reg j)) (shade cmp) (m.square n (hd i))

/-! ## Using mirrors at the output -/

section
variable {I : Type} {U : UFrame I} [BUP.Law] [U.CI]
    {A : Set (Price C.triCat)} {K : BUP U (fun _ => C)}

lemma Pool.diagonal (pool : Pool A) {P} (hp : P ∈ A) (m : K.Mirror P) :
    ∃ H, Finish H ∧ Displays A H K.diagonal.rep := by
  refine ⟨{R | R.Complete}, ⟨fun h => h⟩, ?_⟩
  intro Q hq
  have n := mirror_close m (pool.close hp hq)
  exact ⟨n.fare, n.complete, DMap.shows_one.mp
    (n.diagonal_shows (pool.complete hq).regular)⟩

abbrev beam {I : Type} {U : UFrame I}
    (K : BUP U (fun _ => C)) (L : BUP U (fun _ => D))
    (f : C ⟶ D) : K.cat ⟶ L.cat :=
  K.send L id (fun _ => f)

variable {L : BUP U (fun _ => D)}
  {P : Price C.triCat} {Q : Price D.triCat}

lemma beam_via (m : K.Mirror P) (n : L.Mirror Q)
    {f : C ⟶ D} (b : P.MapBounded Q f.h) :
    K.Via L id (fun _ => f) (beam K L f) := by
  obtain ⟨k,h⟩ := DMap.exists_toll b
  exact m.via_moves n Filter.tendsto_id (DSeries.moves_of_toll (.of_forall fun _ => h))

lemma beam_diagonal (m : K.Mirror P) (n : L.Mirror Q)
    {f : C ⟶ D} (b : P.MapBounded Q f.h) :
    K.diagonal ≫ beam K L f = f ≫ L.diagonal := by
  rw [← BUP.Via.diagonal_roll id (fun _ => f) _ (beam_via m n b) m.exec_diagonal]
  apply BUP.Exec.roll_eq
  simpa using n.exec_diagonal.pre f

lemma beam_comp {E : DGCat.{0}} [Stable E] {R : Price E.triCat}
    {M : BUP U (fun _ => E)} (m : K.Mirror P) (n : L.Mirror Q) (t : M.Mirror R)
    {f : C ⟶ D} (b : P.MapBounded Q f.h)
    {g : D ⟶ E} (c : Q.MapBounded R g.h) :
    beam K M (f ≫ g) = beam K L f ≫ beam L M g :=
  m.valid.send_eq ((beam_via m n b).trans (beam_via n t c))

lemma beam_shows (m : K.Mirror P) (n : L.Mirror Q)
    {f : C ⟶ D} {k : ℝ} (b : f.Shows P Q k) :
    (beam K L f).Shows m.fare n.fare k :=
  m.send_shows n Filter.tendsto_id (.of_forall fun _ => b)

end

/-! ## Ascent of display-compatible functors -/

lemma return_scale {o p : Seal B}
    (so : o.Spec .direct) (sp : p.Spec .full)
    (inh : Nonempty B.I)
    {Q : B.I → Price C.triCat} {R : B.I → Price D.triCat} {k : B.I → ℝ}
    (c : ∀ i, (Q i).Complete) (r : ∀ i, (R i).Complete)
    {d : o.S ⟶ p.S} {t : C ⟶ D} {g : o.S ⟶ C} {f : p.S ⟶ D}
    (hd : ∀ i, d.Shows (o.price i) (p.price i) 1)
    (ht : ∀ i, t.Shows (Q i) (R i) 1)
    (hg : ∀ i, g.Shows (o.price i) (Q i) (k i))
    (hf : ∀ i, f.Shows (p.price i) (R i) (k i))
    (a : Shade d o.gen p.gen)
    (e : g ≫ t = d ≫ f) :
    ∃ w : p.S ⟶ C, d ≫ w = g ∧ ∀ i, w.Shows (p.price i) (Q i) (k i) := by
  have pos i : 0 < (k i)⁻¹ := inv_pos.mpr (hg i).pos
  obtain ⟨w,h,l⟩ := return_sq so sp inh
    (fun i => (c i).scale (pos i) 0) (fun i => (r i).scale (pos i) 0) hd
    (fun i => by simpa only [mul_one, div_self (pos i).ne'] using (ht i).scale (pos i) (pos i) 0)
    (fun i => DMap.shows_one.mpr (hg i).display')
    (fun i => DMap.shows_one.mpr (hf i).display') a e
  refine ⟨w,h,fun i => DMap.shows_of_trans (ht i) ?_⟩
  rw [l,mul_one]
  exact hf i

namespace Upgrade

variable {o p : Seal B} {d : Enh o.S p.S}

lemma shows (h : Upgrade o p d) (i) :
    (DMap.mk d).Shows (o.price i) (p.price i) 1 := show_mk (h.display i)

variable [BUP.Law] (h : Upgrade o p d)
    (clp : ∀ i j, ∃ a, (p.price i).Close (p.price j) a)

include h clp

lemma via_return :
    ∃ (_ : B.I) (I : Type) (U : UFrame I), Nonempty U.CI ∧
    ∃ (K : BUP U (fun _ => o.S)) (L : BUP U (fun _ => p.S))
      (r : p.S ⟶ K.cat),
      DMap.mk d ≫ r = K.diagonal ∧
      r ≫ beam K L (DMap.mk d) = L.diagonal ∧
      ∀ i, L.Mirror (p.price i) ∧
        ∃ m : K.Mirror (o.price i), r.Shows (p.price i) m.fare 1 := by
  obtain ⟨b,I,U,⟨t⟩,K,L,m,n,r,e,f⟩ := h.back
  refine ⟨b,I,U,⟨t⟩,K,L,r,e,f,fun i => ?_⟩
  have v := mirror_close n (clp b i)
  obtain ⟨k,c⟩ := clp b i
  have w := mirror_close m ⟨k,(h.display b).close (h.display i) c⟩
  refine ⟨v,w,DMap.shows_of_trans (beam_shows w v (h.shows i)) ?_⟩
  rw [beam,f,one_mul]
  exact v.diagonal_shows (h.pin.regular i)

theorem ascent {Q : B.I → Price C.triCat}
    (comp : ∀ i, (Q i).Complete)
    (cl : ∀ i j, ∃ a, (Q i).Close (Q j) a)
    {f : o.S ⟶ C} {k : B.I → ℝ}
    (hf : ∀ i, f.Shows (o.price i) (Q i) (k i)) :
    ∃ g : p.S ⟶ C, DMap.mk d ≫ g = f ∧
      ∀ i, g.Shows (p.price i) (Q i) (k i) := by
  obtain ⟨b,I,U,⟨u⟩,K,L,r,e,-,t⟩ := h.via_return clp
  obtain ⟨M,m⟩ := has_mirror U (Q b)
  have n i := mirror_close m (cl b i)
  refine return_scale h.original h.pin.spec ⟨b⟩ comp
    (R := fun i => (n i).fare) (fun i => (n i).complete)
    h.shows (fun i => (n i).diagonal_shows (comp i).regular)
    hf (f := r ≫ beam K M f) (fun i => ?_) (shade h.compare) ?_
  · obtain ⟨v,hv⟩ := (t i).2
    simpa only [one_mul] using hv.trans (beam_shows v (n i) (hf i))
  · obtain ⟨v,-⟩ := (t b).2
    rw [←Category.assoc,e]
    exact (beam_diagonal v m (hf b).bounded).symm

theorem extrapolate {i : B.I} {Q : Price C.triCat}
    (reg : Q.Regular)
    {g : p.S ⟶ C} {k : ℝ}
    (b : (p.price i).MapBounded Q g.h)
    (s : (DMap.mk d ≫ g).Shows (o.price i) Q k) :
    g.Shows (p.price i) Q k := by
  obtain ⟨-,I,U,⟨u⟩,K,L,r,-,e,t⟩ := h.via_return clp
  obtain ⟨n,m,hv⟩ := t i
  obtain ⟨M,v⟩ := has_mirror U Q
  refine DMap.shows_of_trans (v.diagonal_shows reg) ?_
  have s' := hv.trans (beam_shows m v s)
  rw [beam_comp m n v (h.shows i).bounded b, ←Category.assoc,
    e, beam_diagonal n v b, one_mul] at s'
  rwa [mul_one]

end Upgrade

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Carousel
