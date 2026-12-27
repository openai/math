module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P1.Xi
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Duty.Global
import OAI.NumberTheory.BirchSwinnertonDyer.Arch
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.ArtinRep.Cyclic
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.CFT.Reciprocity
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.CFT.Ray.Tate
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Artin

/-!
# Hecke's theorem in Artin normalization

Transport a one-dimensional Artin representation, via class field theory,
to an idele class character to which Tate's theorem applies.

By reciprocity the Euler products and archimedean factors agree exactly.
For conductors we match place by place (Duty: compute the conductor of
the local symbol character), then use the log conductor induction formula.
-/

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P1.Hecke

open Common ArtinRep CFT
open Topology Filter
open scoped ComplexConjugate

variable {K : Type} [Field K] [NumberField K] [Places K]

section Ship

variable (m : GChar K)

/-- Compatibility of a finite-order Hecke character with a finite-order
Galois character, as supplied by Artin reciprocity. -/
structure Match (r : Ray K) : Prop where
  ker : r.χ.ker = m.classNorm
  unr (v) : r.Unr v ↔ m.unr v
  pi (v) (h : m.unr v) :
    r.atV (.finite v) (DVR.π v) = QZ.e (m.χ v.arithFrob)
  arch (w : IPlace K) : r.atV (.infinite w) (-1) = 1 ↔ m.χ w.conj = 1
  loc (v) (x) : r.atV (.finite v) x = 1 ↔ x ∈ m.N (.finite v)

theorem partner : ∃ r, Match m r := by
  obtain ⟨b⟩ := exists_artinLift m.χ m.small
  have norm v x : b.loc v x = 1 ↔ x ∈ m.N v := b.norm v x
  have cont v : Continuous (b.loc v) := by
    refine continuous_of_continuousAt_one _ (tendsto_const_nhds.congr' ?_)
    filter_upwards [(m.N_open v).mem_nhds (m.N v).one_mem] with x hx
    exact (map_one _).trans ((norm v x).mpr hx).symm
  obtain ⟨f, _, prod, loc⟩ := assemble b.loc cont
    (m.N_tail.mono fun v hv x hx => (norm _ _).mpr (hv hx)) b.prod
  have ho : IsOpen (f.ker : Set (Classes K)) := by
    refine Subgroup.isOpen_mono ?_ m.classNorm_open
    rintro _ ⟨x, hx, rfl⟩
    have hv v := (norm _ _).mpr (hx v)
    exact (prod x).trans (by simp [hv])
  have matchV v (h : m.unr v) : m.Match f v := by
    refine ⟨h, fun x => (loc _ _).trans ?_⟩
    exact b.frob v h _ _ (DVR.mod v x)
  have ke : m.classNorm = f.ker := m.reciprocity f ho (m.tail.mono matchV)

  let r : Ray K := {
    χ := QZ.e.comp f
    small := by
      filter_upwards [ho.mem_nhds f.ker.one_mem] with x hx
      exact (map_eq_one_iff _ QZ.inj).mpr hx
    finite := ⟨_, m.pos, fun x => by
      rw [← map_pow, MonoidHom.comp_apply, map_eq_one_iff _ QZ.inj, ← m.classNorm_index, ke]
      exact f.ker.pow_index_mem x⟩ }
  have eq v x : r.atV v x = 1 ↔ b.loc v x = 1 :=
    (map_eq_one_iff _ QZ.inj).trans (by rw [MonoidHom.comp_apply, loc])
  refine ⟨r, ?_, ?_, ?_, ?_, fun v x => (eq _ _).trans (norm _ _)⟩
  · rw [ke]
    ext x; exact map_eq_one_iff _ QZ.inj
  · intro v
    simp_rw [Ray.Unr, eq]
    refine Iff.trans ?_ (b.unram v).symm
    exact forall_congr' fun x => imp_congr (U_finite v x) Iff.rfl
  · intro v h
    change QZ.e (f (lip _ _)) = _
    rw [(matchV v h).2, DVR.ord_pi, zpow_one]
  · intro w
    rw [eq, norm, m.arch_minus]

variable {m}

lemma Match.triv {r : Ray K} (g : Match m r) : r.χ = 1 ↔ m.χ.ker = ⊤ := by
  have : r.χ = 1 ↔ r.χ.ker = ⊤ := by
    constructor
    · intro h
      rw [h]; exact top_unique (fun _ _ => rfl)
    · intro h
      apply DFunLike.ext; intro x; change x ∈ r.χ.ker
      rw [h]; trivial
  rw [this, g.ker, ← Subgroup.index_eq_one, m.classNorm_index, GChar.order,
    ← Subgroup.index_ker, Subgroup.index_eq_one]

end Ship

variable (A : ArtinRep K) (d : A.dim = 1)

omit [Places K] in
include d in
lemma lift : ∃ m : GChar K,
    (∀ g, QZ.e (m.χ g) = A.character g) ∧ m.χ.ker = A.ρ.ker := by
  obtain ⟨μ, h⟩ := QZ.lift_hom (A.linearCharacter d)
    (fun g => ⟨_, A.imageOrder_pos, A.character_pow_imageOrder d g⟩)
  have k : μ.ker = A.ρ.ker := by
    ext g
    rw [MonoidHom.mem_ker, ← map_eq_one_iff _ QZ.inj, h]
    exact A.character_eq_one_iff d _
  exact ⟨⟨μ, k.symm ▸ A.openKer⟩, h, k⟩

def line : GChar K := (lift A d).choose

omit [Places K] in
lemma line_e (g) : QZ.e ((line A d).χ g) = A.character g :=
  (lift A d).choose_spec.1 _

omit [Places K] in
lemma line_ker : (line A d).χ.ker = A.ρ.ker := (lift A d).choose_spec.2

def ray : Ray K := (partner (line A d)).choose

lemma ray_match : Match (line A d) (ray A d) := (partner (line A d)).choose_spec

lemma ray_triv : (ray A d).χ = 1 ↔ A.ρ.ker = ⊤ := by rw [(ray_match A d).triv, line_ker]

open Module

lemma inv_zero {G V : Type} [Group G] [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (ρ : Representation ℂ G V) (hd : finrank ℂ V = 1) (h : ρ.ker ≠ ⊤) :
    finrank ℂ ρ.invariants = 0 := by
  by_contra e
  have b : ρ.invariants = ⊤ :=
    Submodule.eq_top_of_finrank_eq (le_antisymm (Submodule.finrank_le _) (by omega))
  refine h (top_unique (fun g _ => ?_))
  ext x
  exact (show x ∈ ρ.invariants by rw [b]; trivial) g

lemma pole : (ray A d).pole = A.invDim := by
  unfold Ray.pole FiniteRep.invDim
  split
  next h =>
    have e : A.ρ.invariants = ⊤ := by
      refine top_unique (fun x _ g => ?_)
      have : A.ρ g = 1 := show g ∈ A.ρ.ker by rw [(ray_triv _ _).mp h]; trivial
      rw [this]; rfl
    rw [e, finrank_top]
    exact d.symm
  next h => rw [inv_zero _ d ((ray_triv _ _).not.mp h)]

open Polynomial

omit [Places K] [NumberField K] in
include d in
lemma charpoly (g) : (A.ρ g).charpoly = X - C (A.character g) := by
  rw [A.action d]
  simpa only [neg_smul, neg_neg, zero_add, LinearMap.charpoly_zero,
    show finrank ℂ A = 1 from d, pow_one, X_comp, map_neg, sub_eq_add_neg] using
      LinearMap.charpoly_sub_smul (0 : Module.End ℂ A) (-A.character g)

lemma euler : (ray A d).euler = A.euler := by
  funext v
  have g := ray_match A d
  unfold ArtinRep.euler
  have k : (line A d).unr v ↔ v.inertia ≤ A.ρ.ker := by rw [GChar.unr, line_ker]
  by_cases h : (line A d).unr v
  · rw [Ray.euler_unr _ ((g.unr v).mpr h), g.pi _ h, line_e,
      frobPoly_unramified _ _ _ (k.mp h), FPlace.frob_false, charpoly A d]
  · rw [Ray.euler_ram _ ((g.unr v).not.mpr h)]
    refine ((frobPoly_monic ..).natDegree_eq_zero.mp ?_).symm
    rw [frobPoly_eq, LinearMap.charpoly_natDegree]
    apply inv_zero _ d
    intro e
    apply h
    refine k.mpr (fun x hx => ?_)
    exact e.ge (show (⟨x, hx⟩ : v.inertia) ∈ (⊤ : Subgroup _) from trivial)

lemma sign (w : IPlace K) :
    (ray A d).pos w = A.dPlusAt w ∧ (ray A d).neg w = A.dMinusAt w := by
  have t : (ray A d).atV (.infinite w) (-1) = 1 ↔ A.character w.conj = 1 :=
    ((ray_match A d).arch w).trans (by rw [← line_e A d, map_eq_one_iff _ QZ.inj])
  unfold Ray.pos Ray.neg
  by_cases h : w.IsReal
  · rcases A.sign_even_odd w h d with ⟨c, p, n⟩ | ⟨c, p, n⟩ <;>
      norm_num [t, w.localDegree_eq_one_iff.mpr h, c, p, n]
  · simp [w.localDegree_eq_one_iff, h, A.dPlusAt_complex _ h, A.dMinusAt_complex _ h, d]

lemma plus : (ray A d).plus = (A.coind ℚ).dPlus := by
  let := Fintype.ofFinite (IPlace K)
  rw [Ray.plus, finsum_eq_sum_of_fintype, dPlus_coind]
  exact Finset.sum_congr rfl (fun w _ => (sign A d w).1)

lemma minus : (ray A d).minus = (A.coind ℚ).dMinus := by
  let := Fintype.ofFinite (IPlace K)
  rw [Ray.minus, finsum_eq_sum_of_fintype, dMinus_coind]
  exact Finset.sum_congr rfl (fun w _ => (sign A d w).2)

lemma triv_ray (h : (triv K).dim = 1) : (ray (triv K) h).χ = 1 :=
  (ray_triv ..).mpr (top_unique (fun _ _ => rfl))

include d in
public theorem line_continuation :
    ∃ f : ℂ → ℂ,
      (∀ s : ℂ, 1 < s.re →
        f s = (s * (s-1)) ^ A.invDim * Y (A.coind ℚ) s * A.euler.L s) ∧
      Differentiable ℂ f ∧
      (∃ C : ℝ, 0 < C ∧ ∀ z : ℂ, z.re ∈ Set.Icc (-1) 2 → ‖f z‖ ≤ C * (1 + ‖z‖)^2) ∧
      ∃ ε : ℂ, ‖ε‖ = 1 ∧ (A = ArtinRep.triv K → ε = 1) ∧
        ∀ z : ℂ, conj (f (1 - conj z)) = ε * f z := by
  obtain ⟨f, h⟩ := (ray A d).continuation
  obtain ⟨ε, u, t, e⟩ := h.fe
  refine ⟨f, fun s hs => ?_, h.diff, h.growth, ε, u, ?_, e⟩
  · rw [h.right _ hs, pole, Ray.completed, Ray.unscaled, plus, minus, euler,
      Duty.line_logConductor A d _ (line_ker A d) _ (ray_match A d).loc, Y, arch]
    ring
  · rintro rfl
    exact t (triv_ray d)

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P1.Hecke
