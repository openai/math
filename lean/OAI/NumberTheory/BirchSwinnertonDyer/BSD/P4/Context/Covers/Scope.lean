module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Context.Covers.Licence
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.QuotConc
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Station.Works
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX.Macros
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Active.Active

/-! ## Notch -/

namespace OAI.NumberTheory.BirchSwinnertonDyer

@[expose] public noncomputable section
set_option maxHeartbeats 30000

namespace BSD.P4.Context.Covers

open P6 Motion P2 _root_.CategoryTheory CategoryTheory SharedCat _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound Log

variable {C : Context} {k} {G : EdgeKit C.R.W.arch (Cab k)}
variable {s t z : Finset ℝ} {I J : Type} {u : I → ℝ} {v : J → ℝ}
variable {h : C.Covers G s}

variable {x y : Wrd ↥s} {D E : ScaleD s} {g : h.Lock}

/-- Slot lowering from E to D (or empty gate). -/
structure Lock.Notch (g : h.Lock) (D E : ScaleD s) : Prop where
  le : D ≤ E
  cuts : g.ps = [] ∨
    ∃ p, g.ps = [p] ∧ h.seat D = h.seat E - p.1

lemma notch_self (D : ScaleD s) : h.openLock.Notch D D :=
  ⟨le_rfl,.inl rfl⟩

abbrev Lock.π (g : h.Lock) (x : Wrd ↥s) (D : ScaleD s) :
    h.openLock.sec x D ⟶ g.sec x D :=
  (Γmap (QSlot.π _ g.ps)).app _

abbrev Read.hole (A : Read h.openLock x D) (B : Read g x D) : A.out ⟶ B.out :=
  (A.rep.send B.rep (g.π _ _)).raw ()

namespace Lock.Notch

variable (n : g.Notch D E)

lemma ship (n : g.Notch D E) (Q : ScaleD s) : g.Notch (D+Q) (E+Q) := by
  refine ⟨add_le_add n.le le_rfl,?_⟩
  rcases n.cuts with q | ⟨p,u,v⟩
  · exact .inl q
  · exact .inr ⟨p,u,by rw [map_add,map_add,v]; abel⟩

open scoped Classical

abbrev rise (A : Read h.openLock x D) (B : Read h.openLock x E) : A.out ⟶ B.out :=
  if g.ps = [] then 0 else A.map B (.up _ _ n.le)

section
variable {V : Type*} [Category.{0} V] [Preadditive V]

private lemma repsAbs {X Y Z : Obj V} {f : X ⟶ Y} {k : Y ⟶ Z}
    (h : IsSES f k) {i j l} (a : RepBy X i) (b : RepBy Y j) (c : RepBy Z l) :
    AbsCokernel (a.send b f) (b.send c k) := by
  have : Epi k := h.epi
  exact ⟨absExact_of_reps (h.toExactPair.of_iso a.iso b.iso c.iso
    (a.rel_send ..).hom.symm (b.rel_send ..).hom.symm), inferInstance⟩

end

private lemma ses {X : Sh h.solo.I h.solo.T (Obj h.solo.vp)} {ps}
    (r : QSlot.Regular X ps) (t : ∃ p, ps = [p] ∧ h.seat D = h.seat E - p.1)
    (hx : Concentrated X (h.seat D)) (l : h.seat D ≤ h.seat E) :
    IsSES ((Γ X).map (homOfLE l)) ((Γmap (QSlot.π X ps)).app _) := by
  generalize h.seat D = d at *
  obtain ⟨p,rfl,rfl⟩ := t
  exact (QSlot.regular_singleton.mp r).ses_sections hx

lemma k_abs (hx : Concentrated (h.openLock.book x) (h.seat D))
    (A : Read h.openLock x D) (B : Read h.openLock x E) (Z : Read g x E) :
    AbsCokernel (n.rise A B) (B.hole Z) := by
  unfold rise
  split_ifs with e
  · have : IsIso (g.π x E) := by
      unfold Lock.π
      suffices ∀ ps, ps = [] →
        IsIso ((Γmap (QSlot.π (h.openLock.book x) ps)).app (h.seat E)) from this _ e
      rintro _ rfl
      erw [QSlot.π_nil,Γmap_id]
      exact inferInstanceAs (IsIso (𝟙 _))
    have : IsIso (B.hole Z) := inferInstanceAs
      (IsIso ((VP.eval ()).map (B.rep.send Z.rep (g.π x E))))
    exact ⟨AbsExact.left_zero_iff.mpr inferInstance,inferInstance⟩
  · rw [Read.map,Licence.eval_up]
    exact (repsAbs (ses (g.slot x).reg (n.cuts.resolve_left e) hx _) A.rep B.rep Z.rep).map (VP.eval ())

lemma read (n : g.Notch D E) (hx : Concentrated (h.openLock.book x) (h.seat D))
    (hy : Concentrated (h.openLock.book x) (h.seat E)) :
    Nonempty (Read g x E) := by
  apply Read.exists_read
  apply (g.slot x).reg.concentrated
  rcases n.cuts with q|⟨p,q,e⟩
  · rw [q]
    simpa using! hy
  · rw [q]
    rw [e] at hx
    simpa using! And.intro hy hx

end Lock.Notch

lemma Lock.Notch.square {F J}
    (n : g.Notch D E) (m : g.Notch F J)
    (A : Read h.openLock x D) (B : Read h.openLock x E)
    (L : Read h.openLock y F) (M : Read h.openLock y J)
    (a : Signal h.openLock x D y F) (b : Signal h.openLock x E y J)
    (t : a.tip = b.tip) :
    n.rise A B ≫ B.map M b = A.map L a ≫ m.rise L M := by
  unfold rise
  split_ifs
  · simp
  · rw [← Read.map_comp,← Read.map_comp]
    exact A.map_eq _ _ _ (by rw [Licence.before _ _ (Licence.clear_up _),
      Licence.after _ _ (Licence.clear_up _),t])

lemma Read.base_hole_map (A : Read h.openLock x D) (B : Read h.openLock y E)
    (L : Read g x D) (M : Read g y E)
    (a : Signal h.openLock x D y E) (b : Signal g x D y E)
    (e : g.π x D ≫ b.eval = a.eval ≫ g.π y E) :
    A.hole L ≫ L.map M b = A.map B a ≫ B.hole M := by
  have := congrArg (A.rep.send M.rep) e
  rw [RepBy.send_comp (s := L.rep),RepBy.send_comp (s := B.rep)] at this
  exact congrArg (VP.eval ()).map this

lemma Licence.π_eval (a : Signal h.openLock x D y E) (g : h.Lock) :
    g.π x D ≫ (a.peep g).eval = a.eval ≫ g.π y E := by
  have z := congrArg (fun t => (Sat.Γ t).app _ _ a.paid)
    (a.has.π_eval (g.slot _) (g.slot _))
  rw [Sat.Γ_prepend,Sat.Γ_append] at z
  exact z

lemma Read.hole_map (A : Read h.openLock x D) (B : Read h.openLock y E)
    (L : Read g x D) (M : Read g y E)
    (a : Signal h.openLock x D y E) (b : Signal g x D y E)
    (e : a.tip = b.tip) :
    A.hole L ≫ L.map M b = A.map B a ≫ B.hole M :=
  A.base_hole_map B L M a b (by rw [b.eq (a.peep g) e.symm,a.π_eval])

end BSD.P4.Context.Covers
end

/-! ## Climb -/

@[expose] public noncomputable section
set_option maxHeartbeats 30000

namespace BSD.P4.Context.Covers

open P6 Motion P2 _root_.CategoryTheory CategoryTheory SharedCat _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound Log

variable {C : Context} {k} {G : EdgeKit C.R.W.arch (Cab k)}
variable {s t z : Finset ℝ} {I J : Type} {u : I → ℝ} {v : J → ℝ}
variable {h : C.Covers G s}

variable {x y z' : Wrd ↥s} {D E : ScaleD s} {g : h.Lock}

lemma up_monic (l : D ≤ E) : Mono (Licence.up h.openLock x l).eval := by
  let f := homOfLE (h.seat.monotone' l)
  let q := Cut.ofLE f.le
  have hr : QSlot.Reg (h.openLock.book x) q := by
    let p : Cut (Twist _ _ _) := ⟨q.val.twist,q.2.1⟩
    have e : q = LegTwist.plainCut p := Subtype.ext (LegTwist.ext rfl
      (show (0 : h.solo.I → h.solo.L) - 0 = 0 from sub_self _))
    rw [e]
    exact (h.solo.frameG (.clear _) (h.validSolo x)).reg_plain
      (h.solo.isPMatG _ (h.validSolo x)).toIsSheaf p
  rw [Licence.eval_up]
  exact hr.sections.mono_map f (by simp [q,Cut.ofLE])

abbrev hatchArch (h : C.Covers G s) (i : ↥s) (p : Cut (Ctrl h.solo.b.u ℝ)) : h.Lock :=
  ⟨.arch i p,trivial⟩

lemma seesArch (h : C.Covers G s) (x : Wrd ↥s) (i : ↥s) (D : ScaleD s) :
    ∃ p, Mono ((h.hatchArch i p).π x D) := by
  let m := h.solo.margins (h.validSolo x) 0
  let d := (h.seat D).twist
  let p : Cut (Ctrl h.solo.b.u ℝ) := ⟨_, le_sup_left (a := 0) (b := d.width i + m i)⟩
  let q := (atlas h.solo.P).cut false p
  refine ⟨p,(h.solo.reg_pin (.clear _) (h.validSolo x) i q).mono_sections ?_⟩
  let b := h.seat D - (LegTwist.pinCut i q).1
  have e : b.leg = 0 := sub_self _
  have wd : (-b.twist).BigOn {i} (h.solo.margins (h.validSolo x) b.leg) := by
    rw [e]
    change (-(d - Twist.unary i q.val)).BigOn {i} m
    simp [q]
    exact le_sub_iff_add_le'.mpr le_sup_right
  exact Γ_zero_of_ge (((h.solo.frameG _ (h.validSolo x)) b.leg).toInertia.lower wd) (by simp)

def Grip (g : h.Lock) (k : h.solo.T) (x y : Wrd ↥s) :=
  ∃ a : WOp x y, h.solo.station.Works g.gate k (fun _ => a) ∧ (depict a).Clear

open scoped Kronecker in
private lemma sides {R : Type} [Semiring R] {a b : Shape} {f : Matrix b a R}
    (c : Shape) (e : b = a) (z : HEq f (1 : Matrix a a R)) :
    HEq ((1 : Matrix c c R) ⊗ₖ f) (1 : Matrix (c.prod a) (c.prod a) R) ∧
    HEq (f ⊗ₖ (1 : Matrix c c R)) (1 : Matrix (a.prod c) (a.prod c) R) := by
  subst b; rw [eq_of_heq z,Matrix.one_kronecker_one,Matrix.one_kronecker_one]
  exact ⟨HEq.rfl,HEq.rfl⟩

variable {fee : h.solo.T}

lemma Grip.left (a : Grip g fee x y) (z : Wrd ↥s) : Grip g fee (z * x) (z * y) := by
  obtain ⟨a,hf,t⟩ := a
  obtain ⟨e,b⟩ := Tip.clear_mk.mp t
  have := h.solo.standard
  refine ⟨_,hf.left (h.validSolo z),Tip.clear_mk.mpr ⟨congrArg (z.ι.prod ·) e,fun p r => ?_⟩⟩
  erw [WOp.mat_left]
  exact (sides _ e (b p r)).1

lemma Grip.right (a : Grip g fee x y) (z : Wrd ↥s) : Grip g fee (x * z) (y * z) := by
  obtain ⟨a,hf,t⟩ := a
  obtain ⟨e,b⟩ := Tip.clear_mk.mp t
  have := h.solo.standard
  refine ⟨_,hf.right (h.validSolo z),Tip.clear_mk.mpr ⟨congrArg (·.prod z.ι) e,fun p r => ?_⟩⟩
  erw [WOp.mat_right]
  exact (sides _ e (b p r)).2

lemma Grip.permit (a : Grip g fee x y) {A B : h.solo.T} (l : A + fee ≤ B) :
    ∃ f : Licence g x A y B, f.tip.Clear := by
  obtain ⟨a,hf,t⟩ := a
  exact ⟨⟨_,_,hf.single (),hf.has,l⟩,t⟩

lemma Grip.op (a : Grip g 0 x y) (D : ScaleD s) :
    ∃ f : Signal g x D y D, f.tip.Clear := a.permit (add_zero _).le

def Rung (h : C.Covers G s) (x y : Wrd ↥s) :=
  Grip h.openLock 0 x y ∧ ∃ i, ∀ p, Grip (h.hatchArch i p) 0 y x

lemma Rung.op (a : h.Rung x y) (D : ScaleD s) :
    ∃ f : Signal h.openLock x D y D, f.tip.Clear ∧ Mono f.eval := by
  obtain ⟨hf,i,t⟩ := a
  obtain ⟨f,c⟩ := hf.op D
  obtain ⟨p,hp⟩ := h.seesArch x i D
  let g := h.hatchArch i p
  obtain ⟨j,d⟩ := (t p).op D
  have e : (f.peep g).eval ≫ j.eval = 𝟙 _ := by
    rw [← Licence.eval_comp]
    exact (Licence.eq _ (.up g x le_rfl)
      (Licence.eq_clear _ _ ((f.peep g).clear_comp j c d) (Licence.clear_up _))).trans
      ((Licence.eval_up _).trans ((Γ _).map_id _))
  have : Mono (f.peep g).eval := mono_of_mono_fac e
  have : Mono (g.π x D) := hp
  exact ⟨f,c,mono_of_mono_fac (f.π_eval g).symm⟩

abbrev Climb (h : C.Covers G s) := Relation.ReflTransGen (h.Rung)

namespace Climb

lemma mul {w z : Wrd ↥s} (a : h.Climb x y) (b : h.Climb w z) :
    h.Climb (x * w) (y * z) := by
  refine Relation.ReflTransGen.trans (.lift (· * w) ?_ _ _ a) (.lift (y * ·) ?_ _ _ b)
  · rintro _ _ ⟨f,i,t⟩
    exact ⟨f.right _,i,fun p => (t p).right _⟩
  · rintro _ _ ⟨f,i,t⟩
    exact ⟨f.left _,i,fun p => (t p).left _⟩

lemma ins (h : C.Covers G s) (a : Letter) (i : ↥s) (c d : ℝ) (l : a.Before c d) :
    h.Climb (.ins a i c) (.ins a i d) := by
  have := h.solo.ports
  refine .single ⟨?_, i, fun p => ?_⟩
  · exact ⟨_,Station.Ports.cutoff a i (fun _ => c) (fun _ => d) (fun _ => l)
      (h.validSolo _) (h.validSolo _),
      Tip.clear_mk.mpr ⟨rfl,fun _ _ => heq_of_eq (WOp.mat_cutoff ..)⟩⟩
  · have j := Station.Ports.bettiOut (S := h.solo.station) a i (fun _ => d) p
      (h.validSolo _) (fun _ => Poly.const _ (p.val () / Real.exp d))
    have r := Station.Ports.bettiIn (S := h.solo.station) a i (fun _ => c) p
      (h.validSolo _) (fun _ => Poly.const _ (p.val () / Real.exp c))
    refine ⟨(WAtom.bettiOut (Wrd.ins a i d) i (p.atIndex ())).op.comp
      (WAtom.bettiIn (Wrd.ins a i c) i (p.atIndex ())).op,
      j.comp0 r,Tip.clear_mk.mpr ⟨rfl,fun q z => heq_of_eq ?_⟩⟩
    erw [WOp.mat_comp]
    change a.coeff.act q (ArchSector.ofRep (z i)).gal⁻¹ *
      a.coeff.act q (ArchSector.ofRep (z i)).gal = 1
    rw [← map_mul,inv_mul_cancel,map_one]

lemma op (a : h.Climb x y) (l : D ≤ E) :
    ∃ f : Signal h.openLock x D y E, f.tip.Clear ∧ Mono f.eval := by
  induction a with
  | refl => exact ⟨_,Licence.clear_up l,up_monic l⟩
  | tail _ r ih =>
    obtain ⟨f,c,e⟩ := ih
    obtain ⟨b,d,m⟩ := r.op E
    exact ⟨_, f.clear_comp b c d, (f.eval_comp b).symm ▸ mono_comp _ _⟩

end Climb

structure Above (h : C.Covers G s) (x : Wrd ↥s) (D : ScaleD s) (y : Wrd ↥s) (E : ScaleD s) : Prop where
  climb : h.Climb x y
  le : D ≤ E

namespace Above

lemma up (l : D ≤ E) : h.Above x D x E :=
  ⟨.refl,l⟩

lemma trans {F} (a : h.Above x D y E) (b : h.Above y E z' F) :
    h.Above x D z' F :=
  ⟨a.climb.trans b.climb,a.le.trans b.le⟩

def op (a : h.Above x D y E) (g : h.Lock) : Signal g x D y E :=
  (Climb.op a.climb a.le).choose.peep g

lemma clear (a : h.Above x D y E) (g : h.Lock) :
    (a.op g).tip.Clear :=
  (Climb.op a.climb a.le).choose_spec.1

lemma split (a : h.Above x D y E)
    (A : Read h.openLock x D) (B : Read h.openLock y E) :
    IsSplitMono (A.map B (a.op _)) := by
  have : Mono (a.op h.openLock).eval := (Climb.op a.climb a.le).choose_spec.2
  exact inferInstanceAs (IsSplitMono ((VP.eval ()).map (A.rep.send B.rep _)))

end Above

end BSD.P4.Context.Covers
end

/-! ## Scope -/

@[expose] public noncomputable section
set_option maxHeartbeats 30000

namespace BSD.P4.Context.Covers

open P6 Motion P2 _root_.CategoryTheory CategoryTheory SharedCat _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound Log

variable {C : Context} {k} {G : EdgeKit C.R.W.arch (Cab k)}
variable {s t z : Finset ℝ} {I J : Type} {u : I → ℝ} {v : J → ℝ}
variable {h : C.Covers G s}

structure Scope (h : C.Covers G s) (U : C.R.sat.C) where
  axes : Finset ℝ
  test : P3.Mask.Test C.R axes U
  active : Active test h.solo ()

namespace Scope

open Active
variable {U : C.R.sat.C} (S : Scope h U)
variable {g g' : h.Lock} {x y x' y' : Wrd ↥s} {D E D' E' : ScaleD s}

abbrev Touch (D E : ScaleD s) :=
  Match S.test h.solo () (h.seat D) (h.seat E)

structure Fits (g : h.Lock) (x : Wrd ↥s) (D : ScaleD s) (g' : h.Lock) (y : Wrd ↥s) (E : ScaleD s) : Prop where
  word : WW.Matched S.test.band.slope x y
  cuts : Corners (Match S.test h.solo ()) g.ps g'.ps (h.seat D) (h.seat E)

abbrev Fits.paired {S : Scope h U} (c : S.Fits g x D g' y E) :
    Paired S.test h.solo () (fun _ => x) (fun _ => y) := c.word

def reading (c : S.Fits g x D g' y E) :
    (Active.Filter h.solo U ()).obj (g.sec x D) ⟶
    (Active.Filter h.solo U ()).obj (g'.sec y E) :=
  ((S.active.flow.move c.paired).qslot _ _).Γ.app _ _ c.cuts

abbrev point (h : C.Covers G s) (U : C.R.sat.C) :=
  (VP.eval () : h.solo.vp ⥤ _) ⋙ C.R.gauge U 0

def call (A : Read g x D) (B : Read g' y E) (c : S.Fits g x D g' y E) :
    (C.R.gauge U 0).obj A.out ⟶ (C.R.gauge U 0).obj B.out :=
  (A.rep.change (point h U)).send (B.rep.change _) (S.reading c)

lemma between {P T : Type*} [Category.{0} P] [Category.{0} T]
    [Preadditive P] [Preadditive T] {X Y X' Y' : Obj P}
    {i j l m} (a : RepBy X i) (b : RepBy Y j) (c : RepBy X' l) (d : RepBy Y' m)
    (F : P ⥤ T) [F.Additive]
    (f : X ⟶ X') (g : Y ⟶ Y')
    {w : (Obj.change F).obj X ⟶ (Obj.change F).obj Y}
    {z : (Obj.change F).obj X' ⟶ (Obj.change F).obj Y'}
    (e : (Obj.change F).map f ≫ z = w ≫ (Obj.change F).map g) :
    F.map (a.send c f) ≫ (c.change F).send (d.change F) z =
      (a.change F).send (b.change F) w ≫ F.map (b.send d g) := by
  rw [← RepBy.change_send,← RepBy.change_send,← RepBy.send_comp,
    ← RepBy.send_comp,e]

lemma square
    (c : S.Fits g x D g' y E) (c' : S.Fits g x' D' g' y' E')
    (a : Signal g x D x' D') (b : Signal g' y E y' E')
    (p : g.key.Parallel g'.key) (e : a.tip = b.tip) :
    (Active.Filter h.solo U ()).map a.eval ≫ S.reading c' =
      S.reading c ≫ (Active.Filter h.solo U ()).map b.eval :=
  S.active.coherent.square c.paired c'.paired
    (a.has.horizontalGate default g.wf a.sg)
    (b.has.horizontalGate _ g'.wf b.sg) p
    ((Tip.eq.mp e).2.2 _) c.cuts c'.cuts a.paid b.paid

lemma call_map
    (A : Read g x D) (B : Read g' y E)
    (A' : Read g x' D') (B' : Read g' y' E')
    (c : S.Fits g x D g' y E) (c' : S.Fits g x' D' g' y' E')
    (a : Signal g x D x' D') (b : Signal g' y E y' E')
    (p : g.key.Parallel g'.key) (e : a.tip = b.tip) :
    (C.R.gauge U 0).map (A.map A' a) ≫ S.call A' B' c' =
      S.call A B c ≫ (C.R.gauge U 0).map (B.map B' b) :=
  between A.rep B.rep A'.rep B'.rep (point h U) a.eval b.eval
    (w := S.reading c) (z := S.reading c')
    (S.square c c' a b p e)

variable {S}

lemma Fits.top (c : S.Fits g x D g' y E) :
    S.Fits h.openLock x D h.openLock y E :=
  ⟨c.word,.nil c.cuts.top⟩

lemma reading_open (c : S.Fits h.openLock x D h.openLock y E) :
    S.reading c = (S.active.flow.move c.paired).Γ.app _ _ c.cuts.top :=
  Across.qslot_nil_Γ ..

variable (S)

lemma call_hole
    (A : Read h.openLock x D) (B : Read h.openLock y E)
    (A' : Read g x D) (B' : Read g' y E)
    (c : S.Fits g x D g' y E) :
    (C.R.gauge U 0).map (A.hole A') ≫ S.call A' B' c =
      S.call A B c.top ≫ (C.R.gauge U 0).map (B.hole B') := by
  refine between A.rep B.rep A'.rep B'.rep (point h U) (g.π _ _) (g'.π _ _)
    (w := S.reading c.top) (z := S.reading c) ?_
  rw [reading_open]
  exact (S.active.flow.move c.paired).π_qslot_Γ _ _ _ _ c.cuts

end Scope

variable (h)
abbrev pointRef (_h : C.Covers G s) : ScaleD s := Twist.base C.R.ref

lemma seat_pointRef : h.seat h.pointRef = .base h.solo.ref := rfl

abbrev centerRead : Read h.openLock 1 h.pointRef :=
  ⟨_,h.solo.unitRep (.clear _)⟩

variable {h}

namespace Scope
variable {U : C.R.sat.C} (S : Scope h U)

lemma centerFits : S.Fits h.openLock 1 h.pointRef h.openLock 1 h.pointRef :=
  ⟨.one,.nil (Active.match_base ..)⟩

abbrev pedal := S.call h.centerRead h.centerRead S.centerFits

private lemma repUnit {P : Type*} [Category.{0} P] [Preadditive P] {X : Obj P}
    {Y Z : P} (r : RepBy X Y) (e : Y ≅ Z) (a : X ⟶ X) (u : Z ⟶ Z)
    (h : ((reps P).map e.inv ≫ r.iso.inv) ≫ a =
      (reps P).map u ≫ (reps P).map e.inv ≫ r.iso.inv) :
    r.send r a ≫ e.hom = e.hom ≫ u := by
  rw [← Category.assoc _ _ r.iso.inv, Category.assoc, ← (r.rel_send r a).inv,
    ← Category.assoc, cancel_mono,← Functor.map_comp,← Functor.map_comp] at h
  rw [← cancel_epi e.inv,← Category.assoc, (reps P).map_injective h]
  simp

lemma pedal_nom :
    S.pedal ≫ (C.R.gaugeUnit U 0).hom =
      (C.R.gaugeUnit U 0).hom ≫ S.test.nom := by
  refine repUnit (h.centerRead.rep.change (point h U)) (C.R.gaugeUnit U 0)
    (S.reading S.centerFits) S.test.nom ?_
  rw [reading_open]
  exact S.active.normal

end Scope

variable {U : C.R.sat.C}
variable {g g' : h.Lock} {x y : Wrd ↥s} {D E d e : ScaleD s}

private lemma Lock.glob_of (p : g.key.Parallel g'.key) (t : g'.ps = []) :
    g.ps = [] := by
  rcases g with ⟨a,h⟩
  rcases g' with ⟨b,k⟩
  cases b
  · cases a
    · rfl
    all_goals cases p
  all_goals cases t

lemma Scope.fits (S : Scope h U)
    (p : g.key.Parallel g'.key)
    (n : g.Notch d D) (m : g'.Notch e E)
    (wx : WW.Matched S.test.band.slope x y)
    (up : S.Touch D E) (low : S.Touch d e) :
    S.Fits g x D g' y E := by
  refine ⟨wx,?_⟩
  rcases n.cuts with q | ⟨i,qi,ei⟩
  · rw [q]; exact .nil up
  rcases m.cuts with q | ⟨j,qj,ej⟩
  · rw [Lock.glob_of p q]; exact .nil up
  rw [qi,qj]
  exact .single up (by rw [← ei,← ej]; exact low)

end BSD.P4.Context.Covers
end

end OAI.NumberTheory.BirchSwinnertonDyer
