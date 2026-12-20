module
public import OAI.NumberTheory.EllipticRank.Oscillator.Louver
public import OAI.NumberTheory.EllipticRank.Oscillator.Partition
public import OAI.NumberTheory.RankCircuits.Lens.Projector

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Square.Station.Scope
open NSA Growth HX HX.Obj Params
set_option synthInstance.maxSize 4096

open scoped Classical
variable {z : Station} (p : z.Scope)

/-- Mask via first digit. -/
def shade (t : IPred z.coords) : p.tape.End := p.head (z.slat t)

def tintHom : (HPerm z.coords) →* p.tape.End where
  toFun σ := p.head (z.prism σ)
  map_one' := by simp
  map_mul' σ τ := by rw [z.prism_mul, p.head_mul (z.prism_thin _) (z.prism_thin _)]

/-- Permutation via first digit. -/
def tint (σ : HPerm z.coords) : p.tape.Aut :=
  ⟨p.head (z.prism σ), Hom.isUnit_iff.mp ((Group.isUnit σ).map p.tintHom)⟩

@[legal] theorem legal_shade : Legal p.shade := by unfold shade; legal
@[legal] theorem legal_tint : Legal p.tint := by unfold tint; legal

@[simp] theorem tint_one : p.tint 1 = 1 := Iso.hom_injective p.tintHom.map_one

theorem tint_mul (σ τ) : p.tint (σ*τ) = p.tint σ * p.tint τ :=
  Iso.hom_injective (p.tintHom.map_mul σ τ)

theorem tint_inv (σ) : p.tint σ⁻¹ = (p.tint σ)⁻¹ := by
  apply eq_inv_of_mul_eq_one_left
  rw [← tint_mul,inv_mul_cancel,tint_one]

theorem tint_hom (σ) : (p.tint σ).hom = p.head (z.prism σ) := rfl

@[simp] theorem other_mem {I : NSA.Obj} (t : IPred I) (i : I) :
    i ∈ otherSide t ↔ i ∉ t := by standardize; rfl

theorem shade_all (t : IPred z.coords) (h : ∀ i, i ∈ t) : p.shade t = 1 := by
  have e : z.slat t = 1 := z.grid_ext fun i j => by simp [h]
  rw [shade,e,head_one]

theorem shade_none (t : IPred z.coords) (h : ∀ i, i ∉ t) : p.shade t = 0 := by
  have e : z.slat t = 0 := z.grid_ext fun i j => by simp [h]
  rw [shade,e,head_zero]

theorem shade_mul (s t u : IPred z.coords) (h : ∀ i, i ∈ u ↔ i ∈ s ∧ i ∈ t) :
    p.shade s * p.shade t = p.shade u := by
  unfold shade
  rw [p.head_mul (z.slat_thin _) (z.slat_thin _)]
  exact congrArg _ (z.grid_ext fun i j => by
    rw [z.slat_left]; by_cases a : i ∈ s <;> simp [a,h])

theorem shade_square (s) : p.shade s * p.shade s = p.shade s :=
  p.shade_mul _ _ _ fun _ => by simp

theorem shade_proj (s) : (p.shade s).Projector := p.shade_square _

theorem shade_comm (s t) : p.shade s * p.shade t = p.shade t * p.shade s := by
  let u : IPred z.coords := ★(fun i => s i ∧ t i)
  rw [p.shade_mul s t u, p.shade_mul t s u]
  · standardize; exact fun _ => and_comm
  · standardize; exact fun _ => Iff.rfl

theorem shade_add (s t u : IPred z.coords) (h : ∀ i, i ∈ u ↔ i ∈ s ∨ i ∈ t)
    (g : ∀ i, i ∈ s → i ∉ t) :
    p.shade s + p.shade t = p.shade u := by
  have e : z.slat s + z.slat t = z.slat u := z.grid_ext fun i j => by
    by_cases a : i ∈ s
    · simp [h,a,g i a]
    · simp [h,a]
  unfold shade
  rw [← p.head_add (z.slat_thin _) (z.slat_thin _) (by rw [e]; exact z.slat_thin _),e]

theorem shade_other (s) : p.shade (otherSide s) = 1 - p.shade s := by
  let u : IPred z.coords := ★(fun _ => True)
  have a : ∀ i, i ∈ u := by standardize; exact fun _ => trivial
  rw [eq_sub_iff_add_eq,p.shade_add _ _ u,p.shade_all _ a]
  · intro i; by_cases v : i ∈ s <;> simp [a,v]
  · simp

theorem slide (σ : HPerm z.coords) (s t : IPred z.coords) (e : ∀ i, i ∈ s ↔ σ i ∈ t) :
    (p.tint σ).hom * p.shade s = p.shade t * (p.tint σ).hom := by
  rw [tint_hom,shade,shade,p.head_mul (z.prism_thin _) (z.slat_thin _),
    p.head_mul (z.slat_thin _) (z.prism_thin _),z.prism_slat σ _ _ e]

open HFinset

@[internal] def onSet {I : NSA.Obj} (s : HFinset I) : IPred I := ★(fun i => i ∈ s)

theorem shade_rank (s : HFinset z.coords) :
    (p.shade (onSet s)).rank = z.G.res (share s) * p.tape.dim := by
  have : Nonempty z.coords := z.coords_nonempty
  refine Hom.rank_uniform (fun s => p.shade (onSet s)) (by legal)
    (p.shade_all _ (by zstd z; simp)) (fun _ => p.shade_square _) ?_ ?_ ?_ s
  · intro u v h
    let n : IPred z.coords := ★(fun _ => False)
    rw [p.shade_mul _ _ n,p.shade_none n (by standardize; simp)]
    standardize with h
    exact fun _ => ⟨False.elim,fun a => Finset.disjoint_left.mp h a.1 a.2⟩
  · intro u v h
    symm
    apply p.shade_add
    · standardize; simp
    · standardize with h; exact fun _ a => Finset.disjoint_left.mp h a
  · intro u v h
    obtain ⟨σ,e⟩ : ∃ σ : HPerm z.coords, ∀ i, i ∈ onSet u ↔ σ i ∈ onSet v := by
      standardize with h
      exact (Glaze.swap_finset _ _ h).imp (fun _ e i => (e i).symm)
    refine ⟨(p.tint σ⁻¹).hom,(p.tint σ).hom,?_⟩
    rw [← p.slide σ _ _ e,← mul_assoc, ← Iso.hom_mul, ← tint_mul,
      inv_mul_cancel,tint_one,Iso.hom_one,one_mul]

end OAI.NumberTheory.RankCircuits.Square.Station.Scope
