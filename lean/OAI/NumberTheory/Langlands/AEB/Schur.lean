module

public import OAI.NumberTheory.Langlands.AEB.Simple
import Mathlib.Analysis.Complex.Cardinality
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.LinearAlgebra.Eigenspace.Triangularizable

/-!
# Schur for HC modules

Here we do not even need compactness.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.AEB

set_option autoImplicit false

open Filter Topology TopologicalSpace MGL

variable {n : ℕ} {F : Type} [Field F] [NumberField F]

local notation "G" => MGL n (Adele F)
local notation "A" => ArchGL n F

variable {K : Subgroup (ArchGL n F)}
  {W : Submodule ℂ (MGL n (Adele F) → ℂ)}

lemma right_apply (g : G) (f : G → ℂ) (h : G) : right g f h = f (h * g) := rfl

lemma right_mul (g h : G) (f : G → ℂ) :
    right (g * h) f = right g (right h f) :=
  funext fun _ => congrArg f (mul_assoc ..).symm

lemma fg_span_iff {I E E' : Type}
    [AddCommGroup E] [Module ℂ E] [AddCommGroup E'] [Module ℂ E']
    (f : I → E) {T : E →ₗ[ℂ] E'} (inj : Function.Injective T) :
    (Submodule.span ℂ (Set.range f)).FG ↔ (Submodule.span ℂ (Set.range (T ∘ f))).FG := by
  rw [Set.range_comp, ← Submodule.map_span, Submodule.fg_map_iff T inj]

lemma ArchSmooth.diff {f : G → ℂ} (h : ArchSmooth f) (g : G) :
    DifferentiableAt ℝ (fun X : LieAlg A => f (g * ofArch (1 * LieAlg.exp X))) 0 :=
  (h g 1).differentiable (by simp) _

namespace HC

open LieTheory.Langlands

variable (h : HC K W)

/-- Linearity on an HC module. -/
def op (i : Cmd K) : W →ₗ[ℂ] W where
  toFun := h.simple.stable.op i
  map_add' x y := Subtype.ext (by
    cases i with
    | rt g _ => exact map_add (right g) _ _
    | lie X =>
      funext g
      exact congrArg (fun D => D X) (fderiv_fun_add
        ((h.smooth x.property).diff g) ((h.smooth y.property).diff g)))
  map_smul' c x := Subtype.ext (by
    cases i with
    | rt g _ => exact map_smul (right g) _ _
    | lie X =>
      funext g
      exact congrArg (fun D => D X)
        (fderiv_fun_const_smul ((h.smooth x.property).diff g) c))

def kact (k : K) : W →ₗ[ℂ] W :=
  h.op (.rt (ofArch k.val) (by rw [arch_ofArch]; exact k.property))

lemma fg (x : W) : (Submodule.span ℂ (Set.range fun k => h.kact k x)).FG :=
  (fg_span_iff _ W.subtype_injective).mpr (h.kfinite x.property)

private lemma fgD (x : W) : (Submodule.span ℂ (Set.range fun X => h.op (.lie X) x)).FG :=
  let L : LieAlg A →ₗ[ℝ] W :=
    { toFun := fun X => h.op (.lie X) x
      map_add' _ _ := Subtype.ext (funext fun _ => map_add (leftD _ _) _ _)
      map_smul' _ _ := Subtype.ext (funext fun _ => map_smul (leftD _ _) _ _) }
  have : (LinearMap.range L).FG := Module.Finite.iff_fg.mp inferInstance
  this.span

/-- The outputs of all commands on a given input span at most countable dimension:
finite-factor translates are exhausted on a dense sequence, then use K-finiteness
(and for Lie commands, finite dimension of the Lie algebra). -/
private lemma count (x : W) :
    ∃ y : ℕ → W, ∀ i, h.op i x ∈ Submodule.span ℂ (Set.range y) := by
  have : SecondCountableTopology (FinGL n F) :=
    inferInstanceAs (SecondCountableTopology (FinGL n F : Set G))
  let d := denseSeq (FinGL n F)
  let z (j : ℕ) := h.op (.rt (d j).val (by rw [arch_coe_finGL]; exact K.one_mem)) x
  have hz (g : FinGL n F) : ∃ j, right g.val x.val = (z j).val := by
    have ht : Tendsto (g⁻¹ * ·) (𝓝 g) (𝓝 1) := by
      rw [← inv_mul_cancel g]
      exact ((continuous_const (y := g⁻¹)).mul continuous_id').tendsto g
    obtain ⟨j, hj⟩ := (denseRange_denseSeq _).mem_nhds (ht.eventually (h.base x.property).level)
    change right (g⁻¹ * d j).val x.val = x.val at hj
    refine ⟨j, ?_⟩
    rw [← hj, ← right_mul, ← Subgroup.coe_mul, mul_inv_cancel_left]
    rfl
  obtain ⟨T, hT⟩ := h.fgD x
  choose S hS using fun j => h.fg (z j)
  obtain ⟨y, hy⟩ := ((T.countable_toSet.union (Set.countable_iUnion fun j =>
    (S j).countable_toSet)).insert x).exists_eq_range (Set.insert_nonempty ..)
  refine ⟨y, fun i => ?_⟩
  rw [← hy]
  cases i with
  | lie X =>
    refine Submodule.span_mono (s := T) ?_ ?_
    · exact fun _ a => Or.inr (Or.inl a)
    rw [hT]
    exact Submodule.subset_span ⟨X, rfl⟩
  | rt g hg =>
    obtain ⟨j, hj⟩ := hz (finite g)
    refine Submodule.span_mono (s := S j) ?_ ?_
    · exact fun _ a => Or.inr (Or.inr (Set.mem_iUnion.mpr ⟨j, a⟩))
    rw [hS j]
    apply Submodule.subset_span
    refine ⟨⟨arch g, hg⟩, Subtype.ext ?_⟩
    change right (ofArch (arch g)) (z j).val = right g x.val
    rw [← hj, ← right_mul, ofArch_mul_finite]

include h in
lemma rank_le : Module.rank ℂ W ≤ Cardinal.aleph0 := by
  choose y hy using h.count
  have := h.simple.nontrivial
  obtain ⟨x, hx⟩ := exists_ne (0 : W)
  let f := List.foldr (fun i w => y w i) x
  let V := Submodule.span ℂ (Set.range f)
  have hV : V = ⊤ := by
    refine h.simple.top ?_ (nonzero (Submodule.subset_span ⟨[], rfl⟩) hx)
    intro i
    change V ≤ V.comap (h.op i)
    apply Submodule.span_le.mpr
    rintro _ ⟨l, rfl⟩
    change h.op i (f l) ∈ V
    exact Submodule.span_mono (s := Set.range (y (f l))) (t := Set.range f)
      (Set.range_subset_iff.mpr fun j => ⟨j :: l, rfl⟩)
      (hy (f l) i)
  rw [← rank_top, ← hV]
  have := (Set.countable_range f).to_subtype
  exact (rank_span_le _).trans Cardinal.mk_le_aleph0

end HC

/-! The Dixmier trick. As in `SmRep.Schur` (same span lemma).
If all T-z bijective, solve (T-z) y(z) = x for a given nonzero x.
If x not in the span of these vectors, projecting off of x makes
y(z) genuine eigenvectors—too many! Thus x is even in the span
of finitely many y(z), hence in a finite-dimensional invariant subspace;
impossible because there must be an eigenvalue there.
-/

section
variable {V : Type} [AddCommGroup V] [Module ℂ V]

private lemma span_resolvent (hr : Module.rank ℂ V ≤ Cardinal.aleph0)
    (T : Module.End ℂ V) (x : V) (hx : x ≠ 0) (y : ℂ → V)
    (hy : ∀ z, T (y z) = x + z • y z) :
    x ∈ Submodule.span ℂ (Set.range y) := by
  by_contra h
  obtain ⟨l, hl, hly⟩ := Submodule.exists_dual_map_eq_bot_of_notMem h inferInstance
  have hy0 z : l (y z) = 0 := by
    apply (Submodule.mem_bot ℂ).mp
    rw [← hly]
    exact ⟨_, Submodule.subset_span (Set.mem_range_self z), rfl⟩
  let P : Module.End ℂ V := LinearMap.id - l.smulRight ((l x)⁻¹ • x)
  have px : P x = 0 := by simp [P, smul_smul, hl]
  have py z : P (y z) = y z := by simp [P, hy0]
  have li : LinearIndependent ℂ y := by
    refine (P * T).eigenvectors_linearIndependent' id Function.injective_id y (fun z => ⟨?_, ?_⟩)
    · rw [Module.End.mem_eigenspace_iff, Module.End.mul_apply, hy, map_add, px, map_smul,
        py, zero_add]
      rfl
    · intro hz
      exact hx (by simpa [hz] using (hy z).symm)
  have lt : Cardinal.aleph0 < Cardinal.mk ℂ := by
    rw [Cardinal.mk_complex]; exact Cardinal.aleph0_lt_continuum
  exact lt.not_ge (li.cardinal_le_rank.trans hr)

private lemma dixmier [Nontrivial V] (hr : Module.rank ℂ V ≤ Cardinal.aleph0)
    (T : Module.End ℂ V) :
    ∃ z : ℂ, ¬ Function.Bijective (T - z • (1 : Module.End ℂ V)) := by
  by_contra! h
  obtain ⟨x, hx⟩ := exists_ne (0 : V)
  choose y hy using fun z => (h z).surjective x
  have e z : T (y z) = x + z • y z := sub_eq_iff_eq_add.mp (hy z)
  obtain ⟨s, hs, hxs⟩ := Submodule.mem_span_finite_of_mem_span
    (span_resolvent hr T x hx y e)
  let S := Submodule.span ℂ (s : Set V)
  have hS : S ≤ S.comap T := by
    apply Submodule.span_le.mpr
    intro u hu
    obtain ⟨z, rfl⟩ := hs hu
    change T (y z) ∈ S
    rw [e]
    exact S.add_mem hxs (S.smul_mem _ (Submodule.subset_span hu))
  have : Nontrivial S := Submodule.nontrivial_iff_ne_bot.mpr (nonzero hxs hx)
  let L : Module.End ℂ S := T.restrict hS
  obtain ⟨z, hz⟩ := L.exists_eigenvalue
  obtain ⟨v, hv, hn⟩ := hz.exists_hasEigenvector
  rw [Module.End.mem_eigenspace_iff] at hv
  refine hn (Subtype.ext ((h z).injective ?_))
  rw [Submodule.coe_zero]
  rw [map_zero, LinearMap.sub_apply, sub_eq_zero]
  exact congrArg Subtype.val hv

end

lemma HC.scalar (h : HC K W) (T : W →ₗ[ℂ] W) (hT : Respects (act K) (act K) T) :
    ∃ c : ℂ, ∀ w, T w = c • w := by
  have := h.simple.nontrivial
  obtain ⟨c, hc⟩ := dixmier h.rank_le T
  have comm i x : h.op i (T x) = T (h.op i x) :=
    (hT.comm h.simple.stable h.simple.stable i x).symm
  have : T = c • LinearMap.id := by
    by_contra hn
    refine hc (h.simple.bijective h.simple (fun i => ?_) ?_ (sub_ne_zero.mpr hn))
    · exact congrArg Subtype.val (map_zero (h.op i))
    · intro i x y e
      have he : h.op i x = y := Subtype.ext e
      exact congrArg Subtype.val (show h.op i (T x - c • x) = T y - c • y from
        by rw [map_sub, map_smul, comm, he])
  exact ⟨c, fun w => DFunLike.congr_fun this w⟩

end OAI.NumberTheory.Langlands.AEB
