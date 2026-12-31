module

public import OAI.NumberTheory.Langlands.BlochKato.GCC.Porch
public import OAI.NumberTheory.Langlands.FRep.Continuous
import Mathlib.Analysis.Normed.Field.Lemmas

/-!
A continuous SL lifting on an open subgroup.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.GCC

namespace Porch

open Filter Topology Module FRep

variable {k : Type} [NontriviallyNormedField k]
variable {V : Type} [AddCommGroup V] [Module k V] [FiniteDimensional k V]
variable {G : Type} [Group G] [TopologicalSpace G]
variable {α : Representation k G (Module.End k V)} {g : G}

def Shows (α : Representation k G (Module.End k V)) (g : G) (A : Module.End k V) : Prop :=
  ∀ (T : Module.End k V) x, α g T (A x) = A (T x)

def sketch (α : Representation k G (Module.End k V)) (v : V) (ℓ : Module.Dual k V)
    (g : G) : Module.End k V :=
  (LinearMap.flip LinearMap.id v).comp ((α g).comp (LinearMap.smulRightₗ ℓ))

section
omit [TopologicalSpace G] [FiniteDimensional k V]

variable {A B : Module.End k V}

lemma Shows.mul {h : G} (a : Shows α g A) (b : Shows α h B) : Shows α (g * h) (A * B) := by
  intro T x
  rw [map_mul]
  exact (a _ _).trans (congrArg A (b T x))

lemma Shows.smul (a : Shows α g A) (c : k) : Shows α g (c • A) := by
  intro T x
  rw [LinearMap.smul_apply, map_smul, a T]; rfl

lemma Shows.rel (a : Shows α g A) (b : Shows α g B)
    (s : Function.Surjective A) (v : V) (ℓ : Dual k V) (e : ℓ v = 1) :
    ∃ c : k, B = c • A := by
  obtain ⟨w, hw⟩ := s (B v)
  refine ⟨ℓ w, LinearMap.ext fun x => ?_⟩
  have := a (ℓ.smulRight x) w
  rwa [hw, b _ v, LinearMap.smulRight_apply, e, one_smul, LinearMap.smulRight_apply,
    map_smul] at this

variable (v : V) (ℓ : Dual k V)

lemma sketch_shows (m : ∀ g T U, α g (T * U) = α g T * α g U) :
    Shows α g (sketch α v ℓ g) := by
  intro T x
  change (α g T * α g (ℓ.smulRight x)) v = α g (ℓ.smulRight (T x)) v
  have eq : T * ℓ.smulRight x = ℓ.smulRight (T x) := LinearMap.ext fun _ => map_smul T _ _
  rw [← m, eq]

lemma sketch_one (e : ℓ v = 1) (h : α g = 1) : sketch α v ℓ g = 1 := by
  refine LinearMap.ext fun x => ?_
  change α g (ℓ.smulRight x) v = x
  rw [h]
  change ℓ v • x = x
  rw [e, one_smul]
end

variable {I : Type} [Fintype I] [DecidableEq I] (b : Basis I k V)

lemma sketch_cont (h : (FRep.of α).IsContinuous) (v : V) (ℓ : Dual k V) :
    Continuous (fun g => LinearMap.toMatrixAlgEquiv b (sketch α v ℓ g)) := by
  apply continuous_matrix
  intro i j
  simp only [LinearMap.toMatrixAlgEquiv_apply]
  exact h (ℓ.smulRight (b j)) ((b.coord i).comp (LinearMap.flip LinearMap.id v))

omit [TopologicalSpace G] in
lemma unique_limit {S : Type} {l : Filter S} {f : S → G} {A B : S → Module.End k V}
    (ha : Tendsto (fun s => LinearMap.toMatrixAlgEquiv b (A s)) l (𝓝 1))
    (hb : Tendsto (fun s => LinearMap.toMatrixAlgEquiv b (B s)) l (𝓝 1))
    (ok : ∀ᶠ s in l, Shows α (f s) (A s) ∧ Shows α (f s) (B s) ∧
      LinearMap.det (A s) = 1 ∧ LinearMap.det (B s) = 1) (d : 0 < finrank k V) (i : I) :
    ∀ᶠ s in l, A s = B s := by
  let val (M : Module.End k V) := LinearMap.toMatrixAlgEquiv b M i i
  have aux (C : S → Module.End k V)
      (h : Tendsto (fun s => LinearMap.toMatrixAlgEquiv b (C s)) l (𝓝 1)) :
      Tendsto (fun s => val (C s)) l (𝓝 1) := by
    simpa [val] using! (((continuous_id' (X := Matrix I I k)).matrix_elem i i).tendsto 1).comp h
  filter_upwards [ok, separate d (aux _ ha) (aux _ hb), (aux _ ha).eventually_ne one_ne_zero]
    with s hok sep n
  obtain ⟨a, h, ea, eb⟩ := hok
  have surj : Function.Surjective (A s) := ((Module.End.isUnit_iff _).mp
    ((LinearMap.isUnit_iff_isUnit_det _).mpr (ea.symm ▸ isUnit_one))).2
  obtain ⟨c, e⟩ := a.rel h surj (b i) (b.coord i) (by simp)
  rw [e, LinearMap.det_smul, ea, mul_one] at eb
  have ev : val (B s) = c * val (A s) := by
    unfold val
    rw [e, map_smul]; rfl
  have q := sep (by rw [ev, mul_pow, eb, one_mul])
  have : c = 1 := mul_right_cancel₀ n (by rw [← ev, one_mul, q])
  rw [e, this, one_smul]

variable [IsAlgClosed k] [IsTopologicalGroup G]

lemma small_piece (d : 0 < finrank k V) (m : ∀ g T U, α g (T * U) = α g T * α g U)
    (hc : (FRep.of α).IsContinuous) (i : I) :
    ∃ A : G → Module.End k V,
      Tendsto (fun g => LinearMap.toMatrixAlgEquiv b (A g)) (𝓝 1) (𝓝 1) ∧
      (∀ g, Shows α g (A g)) ∧ (∀ g, α g = 1 → A g = 1) ∧
      ∀ᶠ t in 𝓝 (1, 1), LinearMap.det (A t.1) = 1 ∧ A (t.1 * t.2) = A t.1 * A t.2 := by
  let B := sketch α (b i) (b.coord i)
  have B1 g (hg : α g = 1) : B g = 1 := sketch_one _ _ (by simp) hg
  let p := LinearMap.toMatrixAlgEquiv b
  let D g := LinearMap.det (B g)
  have cb : Continuous fun g => p (B g) := sketch_cont b hc _ _
  have hd : Tendsto D (𝓝 1) (𝓝 1) := by
    have cd : Continuous D := by
      change Continuous (fun g => LinearMap.det (B g))
      simp_rw [← LinearMap.det_toMatrix b]
      exact cb.matrix_det
    simpa only [D, B1 1 (map_one _), map_one] using cd.tendsto 1
  obtain ⟨r, hr, ht, h1⟩ := sprout (k := k) d
  let A g := (r (D g))⁻¹ • B g
  have ha : Tendsto (fun g => p (A g)) (𝓝 1) (𝓝 1) := by
    simp only [A, map_smul]
    simpa [B1 1 (map_one _)] using! ((ht.comp hd).inv₀ one_ne_zero).smul (cb.tendsto 1)
  have hs g : Shows α g (A g) := (sketch_shows _ _ m).smul _
  refine ⟨A, ha, hs, fun g hg => by simp [A, D, B1 g hg, h1], ?_⟩
  have eq : ∀ᶠ g in 𝓝 1, LinearMap.det (A g) = 1 := by
    filter_upwards [hd.eventually_ne one_ne_zero] with g n
    rw [LinearMap.det_smul, inv_pow, hr]
    exact inv_mul_cancel₀ n
  have hm : Tendsto (fun t : G × G => t.1 * t.2) (𝓝 (1, 1)) (𝓝 1) :=
    by simpa using! (continuous_fst.mul continuous_snd).tendsto ((1 : G), (1 : G))
  have ha2 : Tendsto (fun t : G × G => p (A t.1 * A t.2)) (𝓝 (1, 1)) (𝓝 1) := by
    simp only [map_mul p]
    simpa using! (ha.comp (continuous_fst.tendsto (1, 1))).mul
      (ha.comp (continuous_snd.tendsto _))
  refine ((continuous_fst.tendsto (1, 1)).eventually eq).and
    (unique_limit (α := α) (f := fun t => t.1 * t.2) b (ha.comp hm) ha2 ?_ d i)
  filter_upwards [hm.eventually eq, (continuous_fst.tendsto _).eventually eq,
    (continuous_snd.tendsto _).eventually eq] with t hm' hl hr'
  exact ⟨hs _, (hs _).mul (hs _), hm', by rw [map_mul, hl, hr', one_mul]⟩

variable {F : Type} [Field F] [NumberField F]

/-- Continuous lift to determinant one on an open subgroup. -/
lemma lift {α : Representation k (AbsGal F) (Module.End k V)}
    (d : 0 < finrank k V) (m : ∀ g T U, α g (T * U) = α g T * α g U)
    (hc : (FRep.of α).IsContinuous) :
    ∃ (E : Type) (_ : Field E) (_ : NumberField E) (f : ClosureHom F E)
      (ρ : Representation k (AbsGal E) V),
      (FRep.of ρ).IsContinuous ∧ (FRep.of ρ).det = 1 ∧
      ρ.linHom ρ = α.comp f.galMap.toMonoidHom ∧
      (α.comp f.galMap.toMonoidHom).ker ≤ ρ.ker := by
  let b := finBasis k V
  obtain ⟨A, ha, hs, h1, h⟩ := small_piece b d m hc ⟨0, d⟩
  obtain ⟨E, _, _, f, hf⟩ :=
    pass (P := fun g l => LinearMap.det (A g) = 1 ∧ A (g * l) = A g * A l) h
  let ρ : Representation k (AbsGal E) V := {
    toFun := fun g => A (f.galMap g)
    map_one' := by rw [map_one, h1 _ (map_one _)]
    map_mul' := by intro x y; rw [map_mul, (hf x y).2]}
  refine ⟨E, _, inferInstance, f, ρ, ?_, MonoidHom.ext fun g => (hf g g).1, ?_, fun g hg => h1 _ hg⟩
  · apply (isContinuous_iff_matrix (X := FRep.of ρ) b).mpr
    let r := (LinearMap.toMatrixAlgEquiv b).toAlgHom.toMonoidHom.comp ρ
    change Continuous r
    apply continuous_of_continuousAt_one
    rw [ContinuousAt, map_one]
    exact ha.comp (by simpa using f.galMap.continuous.tendsto 1)
  · refine MonoidHom.ext fun g => LinearMap.ext fun T => LinearMap.ext fun x => ?_
    change A (f.galMap g) (T (ρ g⁻¹ x)) = α (f.galMap g) T x
    rw [← hs]
    change α _ _ ((ρ g * ρ g⁻¹) x) = _
    rw [← map_mul, mul_inv_cancel, map_one]
    rfl

end Porch
end OAI.NumberTheory.Langlands.BlochKato.GCC
