module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters.RailImage
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters.Paper.Issue
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters.Battery.Chorus
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Slot

/-!
# Vector pages encoded in rails
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters

open Digit _root_.NumberField First Measurements

namespace Paper

open ArithmeticGeometry.Langlands

variable {p : ℕ} [Fact p.Prime]
variable {K : Type} [Field K] [NumberField K]
variable (I : Type) [Fintype I] (l : ℕ+)
variable (σ : K →+* Cp p) (q : ℕ)

local notation "T" => AinfOrder p K
local notation "A" => AinfC p
local notation "D" => (I → OKMod K l)

omit [NumberField K] in
lemma eval_page (x : I → T) (i : I) :
    DA.map p (Pi.evalAddMonoidHom _ i) (page p K I l x) = mark p K l (x i) := by
  induction x using orderPage_induction with
  | coe x => rw [page_coe,DA.map_ι,Function.comp_apply,mark_coe];rfl
  | add _ _ h k => rw [map_add,map_add,h,k,Pi.add_apply,map_add]
  | smul _ _ h => rw [map_smul,map_smul,h,Pi.smul_apply,map_smul]

def Prism (w : ℝ) (rs : List (Row p D)) :=
  ∀ (x : I → T) t, t ≤ w →
    (inc p _ (page p K I l x) ∈ imageAt rs t ↔ ∀ i, x i ∈ slit σ q t)

lemma prism [ProfileAPI] {k} (hk : (l:ℕ) = p^k) {a : ℚ}
    (h : ((l:ℕ) : T) ∈ slit σ q (a*Real.log p)) :
    ∃ rs, Prism I l σ q (a*Real.log p) rs := by
  obtain ⟨rs,H⟩ := branchRail p K l σ q hk h
  obtain ⟨bs,B⟩ := array rs I
  refine ⟨bs,fun x t ht => ?_⟩
  rw [B]
  exact forall_congr' fun i => by rw [eval_page,H _ _ ht]

variable {I l σ q} {w : ℝ} {rs : List (Row p (I → OKMod K l))} {X : Type} [Finite X]

omit [NumberField K] in
lemma Prism.ink (h : Prism I l σ q w rs) {t} (ht : t ≤ w) :
    ink p K I l (slit σ q t) = imageAt rs t := by
  refine le_antisymm ?_ ?_
  · rintro _ ⟨x,hx,rfl⟩
    exact (h _ _ ht).mpr ((mem_plate ..).mp hx)
  intro z hz
  obtain ⟨v,rfl⟩ := imageAt_le _ _ hz
  obtain ⟨x,rfl⟩ := page_surjective p K I l v
  exact ⟨x,(mem_plate ..).mpr ((h _ _ ht).mp hz),rfl⟩

open Measurements.Reading

lemma Prism.routes [ProfileAPI] (h : Prism I l σ q w rs) (y : X → 𝓞 K) {w'} (le : w' ≤ w) :
    ((drum σ q y).chorus I).Routes
      (fun x i => OKMod.mk K l (y (x i))) rs w' := by
  intro z d _ hd k
  rw [Battery.holds_chorus] at k
  let f (x : I → X) (i : I) := algebraMap (𝓞 K) T (y (x i))
  let := Fintype.ofFinite (I → X)
  have e : page p K I l (combine p f z) =
      combine p (DA.ι p ∘ fun x i => OKMod.mk K l (y (x i))) z := by
    rw [combine_apply,combine_apply,finsum_eq_sum_of_fintype,finsum_eq_sum_of_fintype,map_sum]
    exact Finset.sum_congr rfl fun _ _ => by rw [map_smul]; congr 1; exact page_coe p K I l _
  rw [spanned,LinearMap.comp_apply,← e,h _ _ (hd.trans le)]
  intro i
  specialize k i
  rw [drum,Battery.holds_one] at k
  change combine p _ (Measurements.Reading.gather p _ z) ∈ slit σ q d at k
  rw [← LinearMap.comp_apply,combine_gather,combine_apply,finsum_eq_sum_of_fintype] at k
  rw [combine_apply,finsum_eq_sum_of_fintype,Finset.sum_apply]
  exact k

end Paper
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters
