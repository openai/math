module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Carousel.Torch
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Carousel.Climb
public import OAI.NumberTheory.Langlands.BUP.SendD
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Carousel.Bands
public import OAI.NumberTheory.Langlands.DG.HubNested

/-!
# Through a return; assembly of carousel proofs
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Carousel

open _root_.CategoryTheory DG DG.Brand

open LatticeModifications

set_option backward.isDefEq.lazyProjDelta false

variable {R S C : DGCat.{0}} [Stable R] [Stable S] [Stable C]
    {I : Type} {U : UFrame I}
    {K : BUP U (fun _ => R)} {L : BUP U (fun _ => S)} {M : BUP U (fun _ => C)}
    {P : Price R.triCat} {Q : Price S.triCat} {H : Price C.triCat}

open Filter

private lemma mirror_iso (m : M.Mirror H) {x y} (b : M.Bulk x)
    (e : ∀ i, x i ≅ y i) : M.Bulk y ∧ (M.Neg x → M.Neg y) := by
  choose z s using fun i => C.triCat.exists_susp (x i)
  have ex : ∀ᶠ i in U.f, C.triCat.susp (x i) (z i) := .of_forall s
  have ey : ∀ᶠ i in U.f, C.triCat.susp (y i) (z i) :=
    .of_forall fun i => (s i).of_iso (e i) (Iso.refl _)
  let t := BUP.series U (C := fun _ => C) (fun _ => H)
  have by' := m.bulk.mpr ((t.bulk_susp_iff ey).mp ((t.bulk_susp_iff ex).mpr (m.bulk.mp b)))
  exact ⟨by', fun n => (m.neg by').mpr
    ((t.neg_susp_iff ey).mp ((t.neg_susp_iff ex).mpr ((m.neg b).mp n)))⟩

private lemma admits (m : K.Mirror P) (a : R ⟶ (arrow ⤇ C))
    (h : ∀ i, ∃ H : Price C.triCat, M.Mirror H ∧ P.MapBounded H (a ≫ leg C i).h) :
    K.AdmitsD M arrow id (fun _ => a) := by
  have both (x : I → R.Obj) (b : K.Bulk x) (i : arrow.Obj) :
      M.Bulk (fun j => (a.obj (x j)).ob i) ∧
        (K.Neg x → M.Neg (fun j => (a.obj (x j)).ob i)) := by
    obtain ⟨H,t,bnd⟩ := h i
    obtain ⟨k,hk⟩ := DMap.exists_toll bnd
    have r : K.Admits M id (fun _ => a ≫ leg C i) :=
      m.admits t tendsto_id (DSeries.moves_of_toll (.of_forall fun _ => hk))
    obtain ⟨bulk,neg⟩ := mirror_iso t (r.bulk x b) (y := fun j => (a.obj (x j)).ob i)
      (fun j => a.objComp _ (x j) ≪≫ (vert C i).hArr.app _)
    exact ⟨bulk,fun n => neg (r.neg x b n)⟩
  exact ⟨fun x b i => (both x b i).1, fun x b n i => (both x b i).2 n⟩

variable [BUP.Law]

section

variable [U.CI]

lemma lamps (m : K.Mirror P) (n : L.Mirror Q)
    {d : R ⟶ S} (hd : P.MapBounded Q d.h)
    {r : S ⟶ K.cat} (rd : d ≫ r = K.diagonal)
    (rb : r ≫ beam K L d = L.diagonal)
    {x y : S ⟶ C}
    (hx : ∃ H : Price C.triCat, M.Mirror H ∧ Q.MapBounded H x.h)
    (hy : ∃ H : Price C.triCat, M.Mirror H ∧ Q.MapBounded H y.h) :
    Lamps d x y M.diagonal := by
  intro a ex ey
  have bd (i) : ∃ H : Price C.triCat, M.Mirror H ∧ P.MapBounded H (a ≫ leg C i).h := by
    cases i with
    | false =>
        obtain ⟨H,t,b⟩ := hx
        rw [ex]
        exact ⟨H,t,(hd.trans b).of_iso (d.hComp _).symm⟩
    | true =>
        obtain ⟨H,t,b⟩ := hy
        rw [ey]
        exact ⟨H,t,(hd.trans b).of_iso (d.hComp _).symm⟩
  obtain ⟨_,t,_⟩ := bd false
  let z := K.sendD M arrow id (fun _ => a)
  have v : K.ViaD M arrow id (fun _ => a) z := (admits m a bd).via m.valid t.valid
  have vert (i) : z ≫ leg M.cat i = beam K M (a ≫ leg C i) :=
    (m.valid.send_eq (v.atV i)).symm
  have burn {g : S ⟶ C} (hg : ∃ H : Price C.triCat, M.Mirror H ∧ Q.MapBounded H g.h)
      {i} (e : a ≫ leg C i = d ≫ g) :
      (r ≫ z) ≫ leg M.cat i = g ≫ M.diagonal := by
    obtain ⟨_,t',b⟩ := hg
    rw [Category.assoc,vert,e,beam_comp m n t' hd b, ← Category.assoc,rb,
        beam_diagonal n t' b]
  refine ⟨r ≫ z, ?_, burn hx ex, burn hy ey⟩
  rw [← Category.assoc, rd]
  apply (v.after m.exec_diagonal).unique
  simpa only [DMap.diag_id,Category.comp_id,Category.id_comp] using
    (t.exec_diagonal.diag arrow).pre a

end

variable [Seal.RelativeLaw]

theorem jack_proof : JackLaw where
  separates := light
  spots := flash
  returns {B o s d C _ A F G} u pool c := by
    obtain ⟨i,J,V,⟨inst⟩,K,L,m,n,r,rd,rb⟩ := u.back
    obtain ⟨P,p,b⟩ := c.first.bounded i
    obtain ⟨M,t⟩ := has_mirror V P
    obtain ⟨H,h,dis⟩ := pool.diagonal p t
    apply u.returns_lamps pool.toFinish h c dis
    rw [DMap.mk_rep]
    obtain ⟨Q,q,b'⟩ := c.second.bounded i
    exact lamps m n (u.shows i).bounded rd rb
      ⟨P,t,b.of_iso (DMap.hMk F).symm⟩
      ⟨Q,mirror_close t (pool.close p q),b'.of_iso (DMap.hMk G).symm⟩

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Carousel

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Carousel

open _root_.CategoryTheory DG DG.Brand

set_option backward.isDefEq.lazyProjDelta false

variable (r : Type) [SmallCategory r] [Preadditive r] [Linear ℚ r]
variable {I : Type} {C E D : DGCat.{0}}
    {w : I → Enh C E} {n : Enh D E} (U : Stage w n) (T : DGCat.{0})

lemma send_eq {R X Y Z : DGCat.{0}} (f : Enh Y Z) (A : Act R X Y) :
    send f A = ((f.post X.bar).post R.bar).h.obj A := rfl

lemma sig_link₂ (K L : Shape) (i : I) (b : Diag K (L ⤇ U.cat)) (v : K.Obj) :
    vertex v (sig (U.link₂ K L i b)) = pre (b.ob v) (bond U i) := by
  rw [← sig_vertex, ← sig_link]
  apply Brand.aligned
  exact Aligned.of_eq (U.link₂_vertex K L i b v)

def ringing : Ringing r U T where
  ring b i := sig (U.link₂ (cpx r).bar T.bar i b)
  fits b i := by
    simp only [send_eq]
    exact fits (U.link₂ (cpx r).bar T.bar i b)
  cell b i q := sig_link₂ U _ _ i b (cpx.single r q)
  ess {b k z} h := by
    simp only [send_eq] at *
    exact bond_ess (U.post₂ (cpx r).bar T.bar) (x := b) (y := k) h
  full left right sq := by
    simp only [send_eq] at *
    exact bond_full (U.post₂ (cpx r).bar T.bar) left right sq

theorem seat_proof [MoritaLaw] [JackLaw] : SeatLaw where
  seat := by
    intro r _ _ _ _ _ _ _ x o p _ _ _ _ _ _ _ _ _ _ H U
    exact (ringing r U _).seat U x o p H
  again := by
    intro r _ _ _ _ _ _ s _ _ _ _ _ _ _ _ U
    exact (ringing r U _).again U

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Carousel
