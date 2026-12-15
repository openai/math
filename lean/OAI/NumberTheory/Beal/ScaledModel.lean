module

public import OAI.NumberTheory.Beal.Asymptotic.Iteration
public import OAI.NumberTheory.Beal.LocalModel
public import OAI.NumberTheory.Transcendence.Arith.Place.Defs
public import OAI.SetTheory.CountableIncompleteness

@[expose] public section
noncomputable section

open NumberField OAI.NumberTheory.Transcendence.Arith Filter Topology

namespace OAI.NumberTheory.Beal

variable {K : Type} [Field K] [NumberField K]

/-- A zoom lab with limiting temperature `κ`. -/
structure ScaledModel (v : FinPlace K) (κ : ℝ) where
  /-- Arena field at each zoom index -/
  B : Type
  [field : Field B]
  [charZero : CharZero B]
  emb : K →+* B
  I : Type
  /-- Outer (zoom) ultrafilter -/
  u : Ultrafilter I
  lab : I → LocalModel B v.resPrime
  b : I → ℝ
  b_pos : ∀ i, 0 < b i
  t : I → ℝ
  t_pos : ∀ i, 0 < t i
  tendsto_b : Tendsto b u atTop
  tendsto_bt : Tendsto (fun i => b i * t i) u (𝓝 κ)
  bt_eq (hκ : 0 < κ) (i : I) : b i * t i = κ
  av_emb (i : I) (x : K) : (lab i).av (emb x) = v.abv x ^ t i
  emb_mem (x : 𝓞 K) (i : I) (j : LocalModel.ι B) : emb x ∈ (lab i).S j

attribute [instance] ScaledModel.field ScaledModel.charZero

namespace ScaledModel

variable {v : FinPlace K} {κ : ℝ} (L : ScaledModel v κ)

include L in
theorem nonneg : 0 ≤ κ :=
  ge_of_tendsto' L.tendsto_bt fun i => (mul_pos (L.b_pos i) (L.t_pos i)).le

theorem tendsto_t : Tendsto L.t L.u (𝓝 0) :=
  (L.tendsto_bt.div_atTop L.tendsto_b).congr fun i =>
    mul_div_cancel_left₀ _ (L.b_pos i).ne'

/-- Total index type -/
abbrev ι := L.I × LocalModel.ι L.B

/-- Both ultrafilters in succession -/
abbrev U : Ultrafilter L.ι := tensor L.u (LocalModel.U L.B)

theorem eventually_iff {P : L.ι → Prop} :
    (∀ᶠ j in L.U, P j) ↔ ∀ᶠ i in L.u, ∀ᶠ k in LocalModel.U L.B, P (i,k) := Iff.rfl

theorem eventually_fst {P : L.I → Prop} :
    (∀ᶠ j in L.U.toFilter, P j.1) ↔ (∀ᶠ i in L.u, P i) := by
  rw [L.eventually_iff]
  simp

theorem tendsto_fst : Tendsto Prod.fst L.U.toFilter L.u.toFilter :=
  fun _ => L.eventually_fst.mpr

/-- The integer part of the scale tends to infinity along the total ultrafilter. -/
instance countablyIncomplete : Fact (¬ CountableInterFilter L.U.toFilter) :=
  ⟨(OAI.SetTheory.not_countableInterFilter_iff_exists_tendsto_atTop L.U).mpr
    ⟨_, tendsto_nat_floor_atTop.comp (L.tendsto_b.comp L.tendsto_fst)⟩⟩

theorem map_fst : Filter.map Prod.fst L.U.toFilter = L.u.toFilter :=
  Filter.ext fun _ => L.eventually_fst

variable (j : L.ι)

/-- Stage finite ring -/
abbrev R := (L.lab j.1).R j.2

abbrev red : L.B → L.R j := (L.lab j.1).red j.2

/-- Global integers embedded at each stage -/
def glob : 𝓞 K →+* L.R j :=
  ((L.lab j.1).π j.2).comp <|
    (L.emb.comp (algebraMap _ _)).codRestrict _ fun x => L.emb_mem x _ _

@[simp] theorem red_emb (x : 𝓞 K) : L.red j (L.emb x) = L.glob j x :=
  (L.lab _).red_of_mem (L.emb_mem x _ _)

end ScaledModel
end OAI.NumberTheory.Beal
