module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Weight.Graph.Geo
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Weight.Act

/-!
# The setting of one graph calculation

For a pullback square and compatible steps on the bundle, base B,
and a family of fibers ("stations"). Lifts of the step on B to steps
on the cover E are called twists. If E is a joint kernel cover at
one station, twists are simply transitive between sheets.
-/

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Weight.Graph
open Plate Common CategoryTheory Function
open scoped Analytic

@[expose] public noncomputable section



/-- A stepped bundle u over B, a connected cover p of B,
and their fiber product X. -/
structure Camp where
  B : QP K
  Y : QP K
  E : QP K
  X : QP K
  u : Y ⟶ B
  p : E ⟶ B
  a : X ⟶ Y
  g : X ⟶ E
  sq : QP.PB a g u p
  plane : PlaneLike (PC B)
  hu : IsBundle (cmap u)
  cover : p.hom.IsEtCover
  connected : ConnectedSpace (PC E)
  σ : K →+* K
  sB : Step B.space σ
  sY : Step Y.space σ
  uw : sY.Over sB u.hom

variable (C : Camp)

structure Station where
  b : P C.B
  fixed : C.sB.run b = b
  F : QP K
  j : F ⟶ C.Y
  hj : Fib C.u b j
  s : Step F.space C.σ
  w : s.Over C.sY j.hom

structure Deck where
  iso : C.E ≅ C.E
  w : iso.hom ≫ C.p = C.p

structure Twist where
  t : Step C.E.space C.σ
  w : t.Over C.sB C.p.hom

instance : PathConnectedSpace (PC C.B) := C.plane.pathConnectedSpace

instance : PathConnectedSpace (PC C.E) :=
  have := C.connected
  PathConnectedSpace.of_locallyPathConnectedSpace

variable {C} (S : Station C)

/-- Sheets at a station. -/
abbrev Station.sh := Sheet C.p S.b

instance : Nonempty S.sh := sheet_nonempty C.cover S.b
instance : Fintype S.sh := have := sheet_finite C.cover S.b; Fintype.ofFinite _

def Station.res (e : S.sh) : S.F ⟶ C.X :=
  (exists_lift_sheet C.sq S.hj e).choose

lemma Station.res_a (e) : S.res e ≫ C.a = S.j :=
  (exists_lift_sheet C.sq S.hj e).choose_spec.1

lemma Station.fiber (e) : Fib C.g e.val (S.res e) :=
  (exists_lift_sheet C.sq S.hj e).choose_spec.2


variable {S}

namespace Deck

variable (d : Deck C)

abbrev hom := d.iso.hom

def atSh (d : Deck C) (S : Station C) : Equiv.Perm S.sh :=
  sheetMap (kmap d.hom) id (kmap_iso_bij d.iso) injective_id
    (fun _ ↦ by rw [← kmap_comp,d.w]; rfl) rfl

/-- Identity deck. -/
def refl (C : Camp) : Deck C :=
  ⟨Iso.refl _,rfl⟩



lemma exists_above :
    ∃ v : C.X ⟶ C.X, v ≫ C.a = C.a ∧ v ≫ C.g = C.g ≫ d.hom :=
  exists_lift C.sq _ _ (by rw [Category.assoc,d.w,C.sq.comm])

def above := d.exists_above.choose
lemma above_a : d.above ≫ C.a = C.a := d.exists_above.choose_spec.1
lemma above_g : d.above ≫ C.g = C.g ≫ d.hom := d.exists_above.choose_spec.2

lemma res_above (e : S.sh) : S.res e ≫ d.above = S.res (d.atSh S e) :=
  C.sq.isPullback.hom_ext (by rw [Category.assoc,above_a,S.res_a,S.res_a]) (by
    rw [Category.assoc,above_g,← Category.assoc,(S.fiber _).over,(S.fiber _).over,const_comp]
    rfl)

end Deck


namespace Twist

def atSh (t : Twist C) (S : Station C) : Equiv.Perm S.sh :=
  sheetMap t.t.run C.sB.run (t.t.run_bijective σ_bij) (C.sB.run_bijective σ_bij).injective
    (run_k t.w) S.fixed

lemma square {t t' : Twist C} {d d' : Deck C} {e : S.sh}
    (h : d'.atSh S (t.atSh S e) = t'.atSh S (d.atSh S e)) :
    t.t.Square t'.t d.hom.hom d'.hom.hom :=
  deck_square C.cover t.w t'.w d.w d'.w e.val (congrArg Subtype.val h)


lemma unique (e : S.sh) : Injective (fun t : Twist C ↦ t.atSh S e) := by
  intro t t' h
  have z := square (t := t) (t' := t') (d := Deck.refl C) (d' := Deck.refl C) (e := e) h
  have : t.t = t'.t := Step.Square.eq z
  cases t; cases t'; cases this; rfl


variable (t : Twist C)

def above := (Step.exists_pb C.sq C.uw t.w).choose

lemma above_a : t.above.Over C.sY C.a.hom :=
  (Step.exists_pb C.sq C.uw t.w).choose_spec.1

lemma above_g : t.above.Over t.t C.g.hom :=
  (Step.exists_pb C.sq C.uw t.w).choose_spec.2

lemma res_above (e : S.sh) :
    S.s.Square t.above (S.res e).hom (S.res (t.atSh S e)).hom := by
  apply Step.square_pb C.sq t.above_a t.above_g
  · rw [← QP.comp_hom,← QP.comp_hom,S.res_a,S.res_a]; exact S.w
  · rw [← QP.comp_hom,← QP.comp_hom,(S.fiber _).over,(S.fiber _).over]
    exact Graph.square fun x ↦ by rw [kmap_const,kmap_const]; rfl

end Twist


namespace Station

lemma twist_finite (S : Station C) : Finite (Twist C) :=
  Finite.of_injective _ (Twist.unique (Classical.ofNonempty : S.sh))

abbrev Kernel (S : Station C) (ℓ n : ℕ) [Fact ℓ.Prime] :=
  IsKernelCover C.hu ℓ n (ofK S.b) C.p

namespace Kernel

variable {ℓ n : ℕ} [Fact ℓ.Prime] (h : S.Kernel ℓ n)
include h


lemma res_surjective {S' : Station C} (e : S'.sh) :
    Surjective ((S'.res e).B cx (ZMod (ℓ^n))) :=
  (h.surj C.plane C.sq (S'.fiber e).topFiber).2

lemma deck (e e' : S.sh) : ∃ d : Deck C, d.atSh S e = e' := by
  obtain ⟨d,w,eq⟩ := iso_sheets C.cover C.cover e e'
    (by rw [h.sheet C.plane C.sq,h.sheet C.plane C.sq])
  exact ⟨⟨d,w⟩,Subtype.ext eq⟩


omit [Fact ℓ.Prime] h in
private lemma shifted_surj {X Y : QP K} {A : Type} [CommRing A] [GalTag A]
    (σ : K →+* K) (v : X ⟶ Y) (hv : Surjective (v.B cx A)) :
    Surjective ((v.bc σ).B cx A) := by
  intro y
  obtain ⟨y,rfl⟩ := (move_bijective A X (σ := σ)).surjective y
  obtain ⟨x,rfl⟩ := hv y
  exact ⟨_,(move_B A v x).symm⟩

lemma twist (e e' : S.sh) : ∃ t : Twist C, t.atSh S e = e' := by
  let p' := twistBase C.sB C.p
  have hp' : p'.hom.IsEtCover :=
    (C.cover.bc C.σ).comp (Sch.NatHom.IsEtCover.of_isIso (twistIso C.sB).hom.hom)
  let f : S.sh ≃ Sheet p' S.b :=
    sheetMap (shift C.σ) C.sB.run shift_bij (C.sB.run_bijective σ_bij).injective
      (kmap_twist C.p) S.fixed
  have card : Nat.card (p'.hom.app cx ⁻¹' {ofK S.b}) =
      (jointKernel C.hu ℓ n (ofK S.b)).index :=
    (Nat.card_congr (((Equiv.ofBijective _ (sheet_bijective hp' S.b)).symm.trans f.symm).trans
      (Equiv.ofBijective _ (sheet_bijective C.cover S.b)))).trans h.card

  have surj := h.surj C.plane C.sq (S.fiber e).topFiber
  obtain ⟨_,eq⟩ := kernel_from_surj C.plane hp' card.le (pb_twist C.sq C.uw)
    (sheetCx (f e)).property ((S.fiber e).shifted C.σ).topFiber
    ⟨shifted_surj C.σ (S.res e) surj.1,shifted_surj C.σ (S.res e) surj.2⟩
  obtain ⟨d,w,move⟩ := iso_sheets hp' C.cover (f e) e'
    (eq.trans (h.sheet C.plane C.sq _).symm)
  let t := Step.ofIso ((QP.toSch K).mapIso d)
  have wt : t.Over C.sB C.p.hom := Step.square_iff.mpr (by
    unfold t; rw [Step.hom_ofIso]; exact congrArg QP.Hom.hom w)
  exact ⟨⟨t,wt⟩,Subtype.ext move⟩


/-- Twists act simply transitively on the sheets at every station. -/
lemma twist_bijective {S' : Station C} (e : S'.sh) : Bijective (fun t : Twist C ↦ t.atSh S' e) := by
  obtain ⟨f⟩ := sheet_equiv C.cover S.b S'.b
  obtain ⟨x⟩ := (inferInstance : Nonempty S.sh)
  let g := (Equiv.ofBijective _ ⟨Twist.unique x,h.twist x⟩).trans f
  exact ⟨Twist.unique e,Surjective.of_comp (Finite.surjective_of_injective
    ((Twist.unique e).comp g.symm.injective))⟩


end Kernel
end Station



section Transport

open Sing QP

variable {S' : Station C}

lemma exists_carry (e : S.sh) (e' : S'.sh) :
    ∃ f : S'.F.pt cx ≃ₜ S.F.pt cx, ∀ (A : Type) (_ : AddCommGroup A) x,
      bPull f.continuous A ((S.res e).B cx A x) = (S'.res e').B cx A x :=
  (C.hu.pull (C.sq.topPB cx)).exists_carry (S.fiber e).topFiber (S'.fiber e').topFiber
    (PathConnectedSpace.joined ..)

def carry (e : S.sh) (e' : S'.sh) :=
  (exists_carry e e').choose

lemma carry_res (e : S.sh) (e' : S'.sh) (A : Type) [AddCommGroup A] (x) :
    bPull (carry e e').continuous A ((S.res e).B cx A x) = (S'.res e').B cx A x :=
  (exists_carry e e').choose_spec _ _ _


namespace Twist

variable (t : Twist C) (e : S.sh)
variable (A : Type) [CommRing A] [GalTag A]

/-- The operator at e: act on S.F and continue from the image sheet back to e. -/
def operator : (S.F.B cx A).Hom (S.F.B cx A) :=
  (bPull (carry (t.atSh S e) e).continuous A).comp (act A S.F S.s)

lemma operator_linear : (t.operator e A).Linear A :=
  (bPull_linear _ _ _).comp (act_linear A S.F S.s)


variable {A}

lemma coeff_operator {R : Type} [CommRing R] [GalTag R] (v : A →+* R) (x) :
    bCoeff _ v.toAddMonoidHom (t.operator e A x) =
      t.operator e R (bCoeff _ v.toAddMonoidHom x) := by
  rw [operator,DG.Hom.comp_apply,← bPull_bCoeff,bCoeff_act S.F S.s v x]
  rfl

variable (A)


lemma operator_res_other {t' : Twist C} {z : S.sh} (h : t'.atSh S z = t.atSh S e) (x) :
    t.operator e A ((S.res z).B cx A x) = (S.res e).B cx A (act A C.X t'.above x) := by
  rw [operator,DG.Hom.comp_apply,act_square _ _ _ (t'.res_above z),h,carry_res]

lemma operator_res (x) :
    t.operator e A ((S.res e).B cx A x) = (S.res e).B cx A (act A C.X t.above x) :=
  operator_res_other t e A rfl x

lemma operator_res_deck {t' : Twist C} {d : Deck C}
    (h : t'.atSh S (d.atSh S e) = d.atSh S (t.atSh S e)) (x) :
    t.operator e A ((S.res (d.atSh S e)).B cx A x) =
      (S.res (d.atSh S e)).B cx A (act A C.X t'.above x) := by
  rw [operator,DG.Hom.comp_apply,act_square _ _ _ (t'.res_above (d.atSh S e)),h,
    ← d.res_above,← Hom.B_B,carry_res,Hom.B_B,d.res_above]


end Twist
end Transport

end
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Weight.Graph
