module
public import OAI.NumberTheory.EllipticRank.Oscillator.Shed

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Square.Station.Scope
open NSA Growth HX HX.Obj Params
set_option synthInstance.maxSize 4096

open scoped Classical
variable {z : Station} (p : z.Scope)

/-- Full as seen by the masks. -/
def Solid (s : IPred z.coords) := p.shade s = 1

theorem solid_all (s : IPred z.coords) (h : ∀ i, i ∈ s) : p.Solid s := p.shade_all s h

theorem tint_slice {σ τ : HPerm z.coords} (s : IPred z.coords)
    (e : ∀ i, i ∈ s → σ i = τ i) :
    (p.tint σ).hom * p.shade s = (p.tint τ).hom * p.shade s := by
  simp only [tint_hom,shade,p.head_mul (z.prism_thin _) (z.slat_thin _)]
  refine congrArg _ (z.grid_ext fun i j => ?_)
  rw [z.slat_right,z.slat_right]
  by_cases a : j ∈ s
  · simp [a,e j a]
  · simp [a]

variable {p} {s : IPred z.coords} {I J : Type*} {U : p.tape.Sub} {key : z.coords → I}

theorem Solid.tint_eq (g : p.Solid s) {σ τ : HPerm z.coords}
    (e : ∀ i, i ∈ s → σ i = τ i) : p.tint σ = p.tint τ :=
  Iso.hom_injective (by simpa only [(show p.shade s = 1 from g), mul_one] using p.tint_slice s e)

theorem Solid.shade_eq (g : p.Solid s) {u v : IPred z.coords}
    (e : ∀ i, i ∈ s → (i ∈ u ↔ i ∈ v)) :
    p.shade u = p.shade v := by
  let n : IPred z.coords := ★(fun i => s i ∧ u i)
  have f : ∀ i, i ∈ n ↔ i ∈ s ∧ i ∈ u := by standardize; exact fun _ => Iff.rfl
  unfold Solid at g
  rw [← one_mul (p.shade u), ← one_mul (p.shade v), ← g, p.shade_mul _ _ _ f, p.shade_mul _ _ n]
  exact fun i => by rw [f]; exact and_congr_right (e i)

theorem Solid.slide (g : p.Solid s) (σ : HPerm z.coords) (u v : IPred z.coords)
    (e : ∀ i, i ∈ s → (i ∈ u ↔ σ i ∈ v)) :
    (p.tint σ).hom * p.shade u = p.shade v * (p.tint σ).hom := by
  let t : IPred z.coords := ★(fun i => v (σ i))
  have f : ∀ i, i ∈ t ↔ σ i ∈ v := by standardize; exact fun _ => Iff.rfl
  rw [← p.slide σ t v f,g.shade_eq (u:=u) (v:=t) (fun i a => by rw [f]; exact e i a)]

/-- Reduce testing to matrices supported on good rows and good columns. -/
theorem Solid.test (g : p.Solid s)
    (h : ∀ M, p.Affordable M → (∀ i j, M i j ≠ 0 → key i = key j ∧ i ∈ s ∧ j ∈ s) →
      ∀ b, (p.digit b M).image U ≤ U) : p.Buttoned key U := by
  intro M a e b
  unfold Solid shade at g
  have l := a.mul_left (z.slat_thin s)
  rw [← one_mul (p.digit b M), ← mul_one (1 * _), ← g, p.digit_left _ a, p.digit_right l]
  · refine h _ (l.mul_right (z.slat_thin s)) (fun i j => ?_) b
    rw [z.slat_right,z.slat_left]
    split_ifs <;> simp_all only [ne_eq,not_true_eq_false,false_implies,and_true]
    exact e i j
  all_goals exact z.slat_thin s

namespace Buttoned
variable (h : p.Buttoned key U)
include h

theorem refineKey {key' : z.coords → J}
    (e : ∀ i j, key' i = key' j → key i = key j) :
    p.Buttoned key' U :=
  fun M a q => h M a fun i j n => e _ _ (q i j n)

theorem onGood (g : p.Solid s) {key' : z.coords → J}
    (e : ∀ i j, i ∈ s → j ∈ s → key' i = key' j → key i = key j) :
    p.Buttoned key' U :=
  g.test fun M a q => h M a fun i j n =>
    (q i j n).elim fun ij gi => e i j gi.1 gi.2 ij

theorem shade_le (t) : (p.shade t).image U ≤ U := by
  refine h _ (p.thin_affordable (z.slat_thin t)) (fun i j n => ?_) false
  rw [z.slat_val] at n
  split at n
  next a => rw [a.1]
  exact (n rfl).elim

theorem tint_fix (σ : HPerm z.coords) (e : ∀ i, key (σ i) = key i) :
    (p.tint σ).image U = U := by
  refine Sub.eq_of_le_of_dim_ge ?_ ((p.tint σ).dim_image U).ge
  refine h _ (p.thin_affordable (z.prism_thin σ)) (fun i j n => ?_) false
  rw [z.prism_val] at n
  split at n
  next a => rw [a,e]
  exact (n rfl).elim

end Buttoned

variable {M : z.intGrid}

/-- Pull matrix back along the tint. -/
@[internal] def tuneGrid (z : Station) (σ : HPerm z.coords) (M : z.intGrid) :=
  z.prism σ⁻¹ * (M * z.prism σ)

@[simp] theorem tuneGrid_val (σ) (M : z.intGrid) (i j) :
    tuneGrid z σ M i j = M (σ i) (σ j) := by simp [tuneGrid]

theorem Affordable.tune (a : p.Affordable M) (σ) :
    p.Affordable (tuneGrid z σ M) :=
  (a.mul_right (z.prism_thin _)).mul_left (z.prism_thin _)

theorem digit_tune (a : p.Affordable M) (σ) (b) :
    p.digit b M * (p.tint σ).hom = (p.tint σ).hom * p.digit b (tuneGrid z σ M) := by
  unfold tuneGrid
  rw [tint_hom, ← p.digit_left (z.prism_thin _) (a.mul_right (z.prism_thin _)),
    ← mul_assoc,p.head_mul (z.prism_thin _) (z.prism_thin _),
    ← z.prism_mul,mul_inv_cancel,z.prism_one,p.head_one,one_mul,p.digit_right a (z.prism_thin _)]

theorem Buttoned.tint_key (h : p.Buttoned key U) (σ : HPerm z.coords)
    {key' : z.coords → J}
    (e : ∀ i j, key' (σ i) = key' (σ j) → key i = key j) :
    p.Buttoned key' ((p.tint σ).image U) := by
  intro M a q b
  have d : (p.digit b M).comp _ = _ := digit_tune a σ b
  change (p.digit b M).comp (p.tint σ) =
    (p.tint σ).hom.comp (p.digit b (tuneGrid z σ M)) at d
  rw [← Hom.image_comp,d,Hom.image_comp,Iso.image_le_image]
  exact h _ (a.tune _) (fun i j n => e i j (q _ _ (by simpa using n))) b

end OAI.NumberTheory.RankCircuits.Square.Station.Scope

namespace OAI.NumberTheory.RankCircuits.Square.Station.Scope
open NSA Growth HX HX.Obj Params
set_option synthInstance.maxSize 4096

variable {z : Station} {p : z.Scope} {s : IPred z.coords}

theorem Solid.slice (g : p.Solid s) (σ τ : HPerm z.coords) (t : IPred z.coords)
    (e : ∀ i, i ∈ t → i ∈ s → σ i = τ i) (U) :
    (p.tint σ).image ((p.shade t).image U) = (p.tint τ).image ((p.shade t).image U) := by
  let u : IPred z.coords := ★(fun i => t i ∧ s i)
  have r : ∀ i, i ∈ u ↔ i ∈ t ∧ i ∈ s := by standardize; exact fun _ => Iff.rfl
  rw [g.shade_eq (u:=t) (v:=u) (fun i a => by simp [r,a]),← Hom.image_comp,← Hom.image_comp]
  exact congrArg (fun f : p.tape.End => f.image U)
    (p.tint_slice (σ:=σ) (τ:=τ) u fun i a => e i ((r i).mp a).1 ((r i).mp a).2)

theorem split_test {f : p.tape.End} {U V : p.tape.Sub} (t)
    (a : f.image ((p.shade t).image U) ≤ V)
    (b : f.image ((p.shade (otherSide t)).image U) ≤ V) :
    f.image U ≤ V := by
  apply (f.image_mono ((p.shade_proj t).le_sup_compl U)).trans
  rw [Hom.image_sup]
  rw [shade_other] at b
  exact sup_le a b

end OAI.NumberTheory.RankCircuits.Square.Station.Scope
