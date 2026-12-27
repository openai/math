module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.OpenPortBeacon
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.OpenPortLit
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Price.ArchPrice
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Deal
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.ComplexCost

/-!
# Evaluating integral bands

Complexified archimedean realization, and evaluation at a complex parameter
of polynomial-moment arrows. In particular on singleton streams coming from
literal integral bands.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory BSD.Depth BSD.P3.Vol BSD.Log BSD.Bound

namespace BSD.P5

variable {P : Probe} [P.Saturated] {W : Lat P}
variable {I : Type*} {u : I → ℝ} {r : Rate}

section
variable {X Y : I → Ban ℝ P} {f : ∀ i, X i ⟶ Y i}

lemma Affordable.complex (h : Affordable r u f) :
    Affordable r u (fun i => (f i).complex) := by
  rw [affordable_iff_ocost] at *
  intro M
  obtain ⟨s,hs,h⟩ := h (M + Real.log 2)
  refine ⟨_, hs.add (.const _ _ (Real.log 2)), fun i => ?_⟩
  refine (Ban.ocost_complex ..).trans
    ((mul_le_mul' le_rfl (h i)).trans ?_)
  rw [← ENNReal.ofReal_ofNat, ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2)]
  refine ENNReal.ofReal_le_ofReal ?_
  conv_lhs => lhs; rw [← Real.exp_log (by norm_num : (0 : ℝ) < 2)]
  rw [← Real.exp_add, Real.exp_le_exp]
  have : 1 ≤ pace (u i) := le_add_of_nonneg_right (abs_nonneg _)
  linarith [le_mul_of_one_le_right (Real.log_nonneg (by norm_num : (1:ℝ) ≤ 2)) this]

lemma Ordinary.complex (h : Ordinary u f) :
    Ordinary u (fun i => (f i).complex) :=
  ordinary_iff_weight.mpr (ordinary_iff_weight.mp h).complex

lemma Deal.complex (h : Deal r u f) :
    Deal r u (fun i => (f i).complex) :=
  ⟨h.ordinary.complex,h.affordable.complex⟩

end

namespace Transfer

@[reducible] def starR (W : Lat P) : Raw W.A ⥤ Ban ℝ P :=
  Ban.evalRaw W.actArchA

@[reducible] def stellar (W : Lat P) : Raw W.A ⥤ Ban ℂ P :=
  starR W ⋙ Ban.complexify _

@[reducible] def rational (W : Lat P) : Raw W.Λ ⥤ Ban ℂ P :=
  Ban.evalRaw W.actArch ⋙ Ban.complexify _

lemma preserve_complex (P : Probe) [P.Saturated] :
    (tameSys _).PreservesAll (tameSys _) (Ban.complexify P) where
  obj _ := trivial
  map_all h := ScaledWeight.complex h

lemma preserve_stellar (W : Lat P) :
    W.tameA.PreservesAll (tameSys _) (stellar W) :=
  W.preservesArchA.comp (preserve_complex P)

lemma preserve_rational (W : Lat P) :
    W.tameΛ.PreservesAll (tameSys _) (rational W) :=
  W.preservesArchΛ.comp (preserve_complex P)

end Transfer

open Transfer

section
variable {X Y : I → Raw W.A} {f : ∀ i, X i ⟶ Y i}

lemma Ordinary.stellar (h : Ordinary u f) :
    Weight u (fun _ => 0) (fun i => (stellar W).map (f i)) :=
  ordinary_iff_weight.mp (.complex (f := fun i =>
    (Ban.evalRaw W.actArchA).map (f i)) h)

lemma Affordable.stellar (h : Affordable r u f) :
    Affordable r u (fun i => (stellar W).map (f i)) :=
  .complex (f := fun i => (Ban.evalRaw W.actArchA).map (f i)) h

lemma Deal.stellar (h : Deal r u f) :
    Deal r u (fun i => (stellar W).map (f i)) :=
  ⟨ordinary_iff_weight.mpr h.ordinary.stellar, h.affordable.stellar⟩

end

section
variable {X Y : I → Raw W.Λ} {f : ∀ i, X i ⟶ Y i}

lemma Ordinary.rational (h : Ordinary u f) :
    Weight u (fun _ => 0) (fun i => (rational W).map (f i)) :=
  ordinary_iff_weight.mp (.complex (f := fun i =>
    (Ban.evalRaw W.actArch).map (f i)) h)

lemma Affordable.rational (h : Affordable r u f) :
    Affordable r u (fun i => (rational W).map (f i)) :=
  .complex (f := fun i => (Ban.evalRaw W.actArch).map (f i)) h

lemma Deal.rational (h : Deal r u f) :
    Deal r u (fun i => (rational W).map (f i)) :=
  ⟨ordinary_iff_weight.mpr h.ordinary.rational, h.affordable.rational⟩

end

namespace Transfer
open P4.OpenPort

@[reducible] def glimmer (z : ℂ) : PMCat (Ban ℝ P) ⥤ PropCat (Ban ℂ P) :=
  beam P ⋙ EntCat.eval z

lemma glimmer_static (z : ℂ) {U V : PropCat (Ban ℝ P)} (f : U ⟶ V) :
    (glimmer z).map ((PMCat.static _).map f) = (PropCat.complexify P).map f := by
  change (EntCat.eval z).map ((beam P).map _) = _
  rw [beam_static]
  exact EntCat.eval_static ..

@[reducible] def frost (W : Lat P) : Raw W.A ⥤ PMCat (Ban ℝ P) :=
  litCore W ⋙ PMCat.static _

variable {X Y Z : Raw W.A}
abbrev Ice (X Y : Raw W.A) := (frost W).obj X ⟶ (frost W).obj Y

/-- Cash out an arrow between frozen bands in PM. -/
def cash (z : ℂ) (f : Ice X Y) : (stellar W).obj X ⟶ (stellar W).obj Y :=
  ((glimmer z).map f).mat () ()

lemma cash_frost (z : ℂ) (f : X ⟶ Y) :
    cash z ((frost W).map f) = (stellar W).map f := by
  exact congrArg (fun g => g.mat () ()) (glimmer_static z ((litCore W).map f))

lemma cash_comp (z : ℂ) (f : Ice X Y) (g : Ice Y Z) :
    cash z (f ≫ g) = cash z f ≫ cash z g := by
  unfold cash
  rw [Functor.map_comp,MatSystem.mat_comp,Mat.comp_apply]
  let : Unique (((glimmer z).obj ((frost W).obj Y))).seq.ι := inferInstanceAs (Unique Unit)
  rw [tsum_fintype,Fintype.sum_unique]
  rfl

lemma cash_id (z : ℂ) (X : Raw W.A) : cash z (X := X) (𝟙 _) = 𝟙 _ := by
  rw [← (frost W).map_id X,cash_frost,(stellar W).map_id]

lemma cash_add (z : ℂ) (f g : Ice X Y) :
    cash z (f + g) = cash z f + cash z g := by
  unfold cash
  rw [Functor.map_add]
  rfl

def cashAdd (z : ℂ) : Ice X Y →+ ((stellar W).obj X ⟶ (stellar W).obj Y) :=
  AddMonoidHom.mk' _ (cash_add z)

lemma cash_sum (z : ℂ) (f : I → Ice X Y) (s : Finset I) :
    cash z (∑ i ∈ s, f i) = ∑ i ∈ s, cash z (f i) :=
  map_sum (cashAdd z) ..

end Transfer

lemma Affordable.cash_frost {X Y : I → Raw W.A} {f : ∀ i, X i ⟶ Y i}
    (h : Affordable r u f) (z : I → ℂ) :
    Affordable r u (fun i => cash (z i) ((frost W).map (f i))) :=
  h.stellar.congr (fun _ => (Transfer.cash_frost ..).symm)

end BSD.P5

end OAI.NumberTheory.BirchSwinnertonDyer
