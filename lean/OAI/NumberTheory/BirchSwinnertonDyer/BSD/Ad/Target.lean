module
public import OAI.NumberTheory.BirchSwinnertonDyer.ABasic
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Norms
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.TF.TFKind
public import Mathlib.Algebra.BigOperators.Expect

/-! A10 target: global TF with archimedean prices and bridge inequality.
The construction in `OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.exists_archGood` adapts §§A7–A10 of
OpenAI, *Adelic comparison for tensors and Hodge filtrations*. It first
establishes the integral product bound over number fields, then uses a
translation-invariant state to obtain the bridge and sharp triangle bounds. -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open BSD.H BSD.Flat Filter Topology
open scoped BigOperators

namespace BSD.Ad

variable {E K : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {Ω : Type} [Field Ω] [Field K] {lam : ℝ}

/-- Price over `σ`, via some extension to Ω. -/
def Price.Over (P : Price E lam) (H : TF E Ω) (τ : K →+* Ω) (σ : K →+* ℂ) : Prop :=
  ∃ ρ : Ω →+* ℂ, ρ.comp τ = σ ∧ P.Fits H ρ

/-- Global archimedean comparison package. Uniform choice of geometric
tensor functional H, all scales, all number fields embedded in Ω.

* At each embedding prices exist.
* Product inequality. Choose one price per embedding of the number field,
  allowed to depend on the test tensor t.
* Bridge inequality with a moving hub, width-scale determined by total
  cloud dimension D, hub dimension ≤ D. Improvement when gain is 2d·log D
  and 0 < lam < d (D>1; moving distance 2d). One test at a time. -/
structure ArchGood (H : TF E Ω) : Prop where
  triv : H.Triv
  realizes : H.Realizes
  exists_fits {lam : ℝ} (hl : 0 < lam) (ρ : Ω →+* ℂ) :
    ∃ P : Price E lam, P.Fits H ρ
  product {lam : ℝ} (hl : 0 < lam) {K : Type} [Field K] [NumberField K] [Places K]
    (τ : K →+* Ω) (t : Ten E K) (ht : t.NZ)
    (a : FPlace K → ℝ) (ha : (Function.support a).Finite)
    (hb : ∀ v i, FPlace.abs v (t.val i) ≤ Real.exp (a v)) :
    ∃ P : (K →+* ℂ) → Price E lam, (∀ σ, (P σ).Over H τ σ) ∧
      H.real (t.mapCoeff τ) ≤
        (𝔼 σ, (P σ).real (t.mapCoeff σ)) + lam * ∑ᶠ v, wf v * a v
  bridge {lam : ℝ} (hl : 0 < lam) {K : Type} [Field K] [NumberField K] [Places K]
    (τ : K →+* Ω) (h g : E) (hg : g ≠ 0)
    (b : Box E) {R : Type} [Finite R] (hr : Nat.card R ≤ Nat.card b.I)
    (x : R × b.I → K) (hx : x ≠ 0)
    (a : FPlace K → ℝ) (ha : (Function.support a).Finite)
    (hb : ∀ v i, FPlace.abs v (x i) ≤ Real.exp (a v)) :
    let t := ((Box.leg h R).prod b).tensor x
    let t' := ((Box.leg (h + (g + g)) R).prod b).tensor x
    ∃ P : (K →+* ℂ) → Price E lam, (∀ σ, (P σ).Over H τ σ) ∧
      2 * H.real (t'.mapCoeff τ) ≤
        H.real (t.mapCoeff τ) + (𝔼 σ, (P σ).real (t.mapCoeff σ))
          + (4 * ‖g‖ - lam / 2 + lam ^ 2 / (2 * ‖g‖)) * Real.log (Nat.card b.I)
          + lam * ∑ᶠ v, wf v * a v

namespace Price

variable {P : Price E lam} {H : TF E Ω} {τ : K →+* Ω} {σ : K →+* ℂ}

theorem Over.sharp (h : P.Over H τ σ) : P.Sharp := by
  obtain ⟨_,_,h⟩ := h
  exact h.sharp

theorem Over.inherits (h : P.Over H τ σ) : P.Inherits (H.pullCoeff τ) σ := by
  obtain ⟨_,rfl,h⟩ := h
  exact h.inherits.pullCoeff τ

theorem Over.real_le (h : P.Over H τ σ) (t : Ten E K) :
    P.real (t.mapCoeff σ) ≤ H.real (t.mapCoeff τ) + lam * Real.log (t.mapCoeff σ).frob :=
  h.inherits.real_le t

theorem Over.comp {L : Type} [Field L] (h : P.Over H τ σ) (α : L →+* K) :
    P.Over H (τ.comp α) (σ.comp α) := by
  obtain ⟨ρ,rfl,h⟩ := h
  exact ⟨ρ,rfl,h⟩

theorem fits_limit {ι : Type*} {l : Filter ι} [l.NeBot] {Ps : ι → Price E lam}
    {Hs : ι → TF E Ω} {ρs : ι → Ω →+* ℂ} {ρ : Ω →+* ℂ}
    (hp : Tendsto Ps l (𝓝 P)) (hh : Tendsto Hs l (𝓝 H))
    (hr : ∀ x, ∀ᶠ i in l, ρs i x = ρ x)
    (good : ∀ᶠ i in l, (Ps i).Fits (Hs i) (ρs i)) :
    P.Fits H ρ := by
  refine ⟨isClosed_sharp.mem_of_tendsto hp (good.mono fun _ g => g.sharp), ?_⟩
  intro c b _ M x
  apply le_of_tendsto_of_tendsto (tendsto_iff.mp hp _)
    (((tendsto_iff.mp hp _).add (TF.tendsto_iff.mp hh _)).add tendsto_const_nhds)
  have h : ∀ᶠ i in l, ∀ j k, ρs i (M j k) = ρ (M j k) :=
    eventually_all.mpr fun _ => eventually_all.mpr fun _ => hr _
  filter_upwards [h, good] with i e g
  have a := g.inherits c b M x
  rwa [show M.map (ρs i) = M.map ρ from Matrix.ext e] at a

theorem isClosed_fits (H : TF E Ω) (ρ : Ω →+* ℂ) :
    IsClosed {P : Price E lam | P.Fits H ρ} :=
  isClosed_iff_ultrafilter.mpr fun _ _ h hs =>
    fits_limit (tendsto_id'.mpr h) tendsto_const_nhds
      (fun _ => Eventually.of_forall fun _ => rfl) hs

end Price

variable [Algebra ℚ Ω] [Algebra.IsAlgebraic ℚ Ω]

theorem finite_values (x : Ω) : (Set.range fun ρ : Ω →+* ℂ => ρ x).Finite := by
  apply (Polynomial.rootSet_finite (minpoly ℚ x) ℂ).subset
  rintro _ ⟨ρ,rfl⟩
  change ρ.toRatAlgHom x ∈ _
  rw [Polynomial.mem_rootSet, Polynomial.aeval_algHom_apply, minpoly.aeval, map_zero]
  exact ⟨minpoly.ne_zero (Algebra.IsAlgebraic.isAlgebraic x).isIntegral,rfl⟩

theorem exists_limit_hom {ι : Type*} (u : Ultrafilter ι) (ρs : ι → Ω →+* ℂ) :
    ∃ ρ : Ω →+* ℂ, ∀ x, ∀ᶠ i in u, ρs i x = ρ x := by
  have h (x : Ω) : ∃ z, ∀ᶠ i in u, ρs i x = z := by
    obtain ⟨z, -, hz⟩ := (Ultrafilter.eventually_exists_mem_iff (finite_values x)
      (P := fun z i => ρs i x = z) (f := u)).mp
      (Eventually.of_forall fun i => ⟨ρs i x, ⟨_,rfl⟩, rfl⟩)
    exact ⟨_,hz⟩
  choose f hf using h
  exact ⟨{
    toFun := f
    map_one' := by obtain ⟨i,e⟩ := (hf 1).exists; rw [← e, map_one]
    map_zero' := by obtain ⟨i,e⟩ := (hf 0).exists; rw [← e, map_zero]
    map_mul' x y := by
      obtain ⟨i,e,a,b⟩ := ((hf (x*y)).and ((hf x).and (hf y))).exists
      rw [← e, ← a, ← b, map_mul]
    map_add' x y := by
      obtain ⟨i,e,a,b⟩ := ((hf (x+y)).and ((hf x).and (hf y))).exists
      rw [← e, ← a, ← b, map_add]
  }, hf⟩

theorem Price.isClosed_over (H : TF E Ω) (τ : K →+* Ω) (σ : K →+* ℂ) :
    IsClosed {P : Price E lam | P.Over H τ σ} := by
  rw [isClosed_iff_ultrafilter]
  intro P u h hs
  change ∀ᶠ Q : Price E lam in u, Q.Over H τ σ at hs
  have : Nonempty (Ω →+* ℂ) := by
    obtain ⟨_,ρ,_,_⟩ := hs.exists
    exact ⟨ρ⟩
  choose! ρs eq fit using (fun (Q : Price E lam) (h : Price.Over Q H τ σ) => h)
  obtain ⟨ρ,e⟩ := exists_limit_hom u ρs
  refine ⟨ρ,?_,Price.fits_limit (tendsto_id'.mpr h) tendsto_const_nhds e (hs.mono fit)⟩
  ext x
  obtain ⟨Q,e,hQ⟩ := ((e (τ x)).and hs).exists
  rw [RingHom.comp_apply, ← e, ← RingHom.comp_apply, eq Q hQ]

variable [Algebra ℚ K]

theorem exists_extend_hom (τ : K →+* Ω) (σ : K →+* ℂ) :
    ∃ ρ : Ω →+* ℂ, ρ.comp τ = σ := by
  let := τ.toAlgebra
  let := σ.toAlgebra
  have : Algebra.IsAlgebraic K Ω := Algebra.IsAlgebraic.tower_top (K := ℚ) _
  let e : Ω →ₐ[K] ℂ := IsAlgClosed.lift
  exact ⟨e.toRingHom, RingHom.ext e.commutes⟩

theorem ArchGood.exists_over {H : TF E Ω} (h : ArchGood H)
    (hl : 0 < lam) (τ : K →+* Ω) (σ : K →+* ℂ) :
    ∃ P : Price E lam, P.Over H τ σ := by
  obtain ⟨ρ,e⟩ := exists_extend_hom τ σ
  obtain ⟨P,hp⟩ := h.exists_fits hl ρ
  exact ⟨P,ρ,e,hp⟩

omit [Algebra ℚ K] in
theorem Price.isClosed_over_alg (H : TF E (AlgebraicClosure ℚ))
    (τ : K →+* AlgebraicClosure ℚ) (σ : K →+* ℂ) :
    IsClosed {P : Price E lam | P.Over H τ σ} := by
  have : Algebra.IsAlgebraic ℚ (AlgebraicClosure ℚ) := AlgebraicClosure.isAlgebraic ℚ
  exact Price.isClosed_over ..

theorem ArchGood.exists_over_alg {H : TF E (AlgebraicClosure ℚ)} (h : ArchGood H)
    (hl : 0 < lam) (τ : K →+* AlgebraicClosure ℚ) (σ : K →+* ℂ) :
    ∃ P : Price E lam, P.Over H τ σ := by
  have : Algebra.IsAlgebraic ℚ (AlgebraicClosure ℚ) := AlgebraicClosure.isAlgebraic ℚ
  exact h.exists_over hl τ σ

end BSD.Ad

end OAI.NumberTheory.BirchSwinnertonDyer
