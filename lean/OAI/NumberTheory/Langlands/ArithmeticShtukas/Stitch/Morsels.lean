module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Stitch.Rental
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Stitch.Pitch
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Plaid.API

/-!
# Plaid cells at an averageable booth
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Stitch

set_option autoImplicit false

open DG _root_.CategoryTheory
open LatticeModifications Cache Sweep Detect Mountain
open Filter Topology MeasureTheory UpperHalfPlane

variable {W : Type} {Y : Dial}

variable {G : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G] {μ : Measure G}

variable [NormedAddCommGroup W] [NormedSpace ℝ W]

variable {Ω : Jordan μ} {z : ℕ → Finpartition Ω}
  {b : Booth W (Jordan μ) Y} {U V : Set G}
  {s : Climate G W} {l : G → ℝ}

structure Morsels (s : Climate G W) (b : Booth W (Jordan μ) Y)
    (l : G → ℝ) (U V : Set G) (z : ℕ → Finpartition Ω) where
  meal (m : ℕ) : Lots G W (z m).parts
  positive (m : ℕ) (j : (z m).parts) : 0 < μ.real j.val
  share (m : ℕ) (j : (z m).parts) : (meal m).share j = μ.real j.val / μ.real Ω
  avg (m : ℕ) (j : (z m).parts) (w) : b.terms.avg j.val w ((meal m).avg j w)
  fits (m : ℕ) : Lots.Fits s U (meal m)
  sharp (δ : ℝ) : 0 < δ → ∀ᶠ m in atTop, Lots.Sharp l V m δ (meal m)

abbrev Morsels.row (d : Morsels s b l U V z) (m : ℕ) : Row G W where
  J := (z m).parts
  lots := d.meal m

lemma Booth.Avgs.morsels [IsFiniteMeasureOnCompacts μ]
    (h : b.Avgs s Ω) (pos : 0 < μ.real Ω) (sub : (Ω:Set G) ⊆ U)
    (fast : Plaid.Fast l z) (cv : IsCompact V) :
    Nonempty (Morsels s b l U V z) := by
  have p (m) (j : (z m).parts) : 0 < μ.real j.val := fast.1 m j.val j.property
  have mem (m) (j : (z m).parts) : ∃ x, x ∈ (j.val:Set G) := by
    by_contra h'
    have em := Set.not_nonempty_iff_eq_empty.mp h'
    exact (p m j).ne' (by rw [em]; simp)
  choose x hx using mem
  choose avg av eqn using
    (fun m (j : (z m).parts) => h j.val ((z m).le j.property) (p m j))
  have fits (m) (j : (z m).parts) : (j.val:Set G) ⊆ U :=
    fun _ hy => sub ((z m).le j.property hy)
  let meal (m) : Lots G W (z m).parts :=
    ⟨fun j => μ.real j.val / μ.real Ω, fun j => j.val, x m, avg m⟩
  refine ⟨⟨meal,p,fun _ _ => rfl,eqn,?_,?_⟩⟩
  · intro m
    refine ⟨fun j => div_nonneg (p m j).le pos.le,?_,av m,
      fun j => fits m j (hx m j),fits m⟩
    change ∑ j ∈ (z m).parts.attach, μ.real j.val / μ.real Ω = 1
    simp only [div_eq_mul_inv]
    rw [← Finset.sum_mul,Finset.sum_attach _ (fun X : Jordan μ => μ.real X),
      (Jordan.maskAdd_real μ).sum_parts,mul_inv_cancel₀ pos.ne']
  · obtain ⟨ε,t,f⟩ := fast.2 V cv
    intro δ d
    filter_upwards [t.eventually (ge_mem_nhds d)] with m hδ
    intro g hg j a ha
    change _ * l (g⁻¹ * (a * ((x m j)⁻¹ * g))) ≤ _
    have := f m g hg j.val j.property a ha (x m j) (hx m j)
    simpa only [mul_assoc] using this.trans hδ

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Stitch
