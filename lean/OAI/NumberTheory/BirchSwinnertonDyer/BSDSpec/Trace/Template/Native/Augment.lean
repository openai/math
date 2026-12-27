module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace.Template.Table

/-!
# Cyclotomically augmented columns

Adjoin u entries to accommodate polynomial responses of degree <u.
The columns generate a full lattice: after g ↦ g⁻¹, a dependence
would yield a linear combination of χ-powers in the translation span.
Translation by Frobenius acts with distinct eigenvalues on these powers.
Choose actual basis columns. Their coordinate map, multiplied by
π^loss, will be used in the spreading construction.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open Filter Topology NumberField
open Function Set

open Matrix Module

namespace BSDSpec.Trace.Template

open BSD BSD.P7
open scoped Abelian

variable {ℓ : Nat.Primes} {Γ E : Type} [Algebra ℚ_[ℓ] ℂ]
  [Group Γ] [TopologicalSpace Γ] [Field E] [NumberField E] [Places E]

namespace Native

variable {T : Template ℓ Γ E} {v : FPlace E} (d : Native T v)
local notation "A" => LocalInt v.Completion

include d in
lemma independent_powers :
    LinearIndependent ℂ (fun j : ℕ => (translates T.c).mkQ (T.χ^j)) := by
  obtain ⟨r⟩ := d.runs
  obtain ⟨p,hp⟩ : ∃ p : Nat.Primes, p ∉ r.bad := Infinite.exists_notMem_finset _
  let g := r.π (ratPlace p).arithFrob
  let F := LinearMap.funLeft ℂ ℂ (g * ·)
  let S := translates T.c
  have hF : S ≤ S.comap F := by
    rw [show S = Submodule.span _ _ from rfl, Submodule.span_le]
    rintro _ ⟨x,rfl⟩
    exact Submodule.subset_span ⟨x*g, funext fun y => congrArg T.c (mul_assoc _ _ _)⟩
  apply Module.End.eigenvectors_linearIndependent' (S.mapQ S F hF) (fun j : ℕ => (p.val:ℂ)^j)
  · intro i j e
    dsimp only at e
    have : p.val^i = p.val^j := by exact_mod_cast e
    exact (pow_right_strictMono₀ p.property.one_lt).injective this
  · intro j
    refine ⟨Module.End.mem_eigenspace_iff.mpr ?_, ?_⟩
    · change S.mkQ (F (T.χ^j)) = _
      rw [← S.mkQ.map_smul]
      congr 1
      funext x
      change T.χ (g*x)^j = (p.val:ℂ)^j * T.χ x ^ j
      rw [← d.iχ, map_mul, d.cyclo r p hp, map_mul, map_natCast, d.iχ, mul_pow]
    · exact fun h => T.excludes _ (Submodule.Quotient.mk_eq_zero _ |>.mp h)

variable (u : ℕ)

/-- Last entries (u responses). -/
def aug (g : Γ) (j : Fin u) := d.χ g⁻¹ ^ j.val

/-- Augmented column. -/
def full (g : Γ) := Fin.append (d.col g) (d.aug u g)

lemma col_shift (j) : (fun g => d.i (d.col g⁻¹ j)) ∈ translates T.c := by
  let h := d.functionalRow (d.sink.pivot j)
  have e : h.1 = fun g => d.i (d.col g⁻¹ j) := by
    funext g
    rw [col, inv_inv, d.central _ (d.sink.pivot j)]
    exact d.func_eq _ _
  exact e ▸ h.property

lemma full_separates {x : Fin T.rank → A} {y : Fin u → A}
    (h : ∀ g, d.col g ⬝ᵥ x + y ⬝ᵥ d.aug u g = 0) : x = 0 ∧ y = 0 := by
  let S := translates T.c
  have mem : ∑ j, d.i (y j) • T.χ ^ j.val ∈ S := by
    have a : -(∑ j, d.i (x j) • (fun g => d.i (d.col g⁻¹ j))) ∈ S :=
      S.neg_mem (S.sum_mem (fun j _ => S.smul_mem _ (d.col_shift j)))
    refine Eq.mp (congrArg (· ∈ S) ?_) a
    funext g
    rw [Pi.neg_apply, neg_eq_iff_add_eq_zero]
    simp only [Finset.sum_apply, Pi.smul_apply, Pi.pow_apply, smul_eq_mul, ← d.iχ,
      ← map_pow d.i, ← map_mul, ← map_sum, ← map_add]
    rw [← map_zero d.i]
    specialize h g⁻¹
    rw [dotProduct_comm (d.col _)] at h
    simpa only [dotProduct, aug, inv_inv] using congrArg d.i h
  have hy : y = 0 := by
    have q : S.mkQ _ = 0 := (Submodule.Quotient.mk_eq_zero S).mpr mem
    simp only [map_sum, map_smul] at q
    have q0 := Fintype.linearIndependent_iff.mp
      (d.independent_powers.comp (Fin.val (n:=u)) Fin.val_injective) (fun j => d.i (y j)) q
    exact funext fun j => d.inj ((q0 j).trans (map_zero _).symm)
  refine ⟨d.col_separates _ (fun g => ?_), hy⟩
  simpa only [hy, zero_dotProduct, add_zero] using h g

lemma full_grid : Nonempty (Grid (d.full u)) := by
  apply Grid.exists_grid
  intro y h
  obtain ⟨l,r⟩ := d.full_separates u (x:= y ∘ Fin.castAdd u) (y:= y ∘ Fin.natAdd T.rank)
    (by
      intro g
      rw [dotProduct_comm (d.col _)]
      specialize h g
      rw [dotProduct, Fin.sum_univ_add] at h
      simp only [full, Fin.append_left, Fin.append_right] at h
      exact h)
  exact funext (Fin.addCases (fun j => congrFun l j) (fun j => congrFun r j))

def source := Classical.choice (d.full_grid u)

theorem exists_decoder :
    ∃ k : ℕ, ∃ D : Matrix (Fin (T.rank+u)) (Fin (T.rank+u)) A, ∀ g,
      D *ᵥ d.full u g = (v.base^k) • (d.source u).coord g := by
  let M := (d.source u).mat
  have hd : 0 < ‖M.det‖ := norm_pos_iff.mpr (d.source u).det
  obtain ⟨k,hk⟩ := (v.root_decay.eventually (gt_mem_nhds hd)).exists
  obtain ⟨a,e⟩ : M.det ∣ v.base ^ k := LocalInt.dvd_iff.mpr hk.le
  refine ⟨k,a • M.adjugate, fun g => ?_⟩
  rw [← (d.source u).eq, smul_mulVec, mulVec_mulVec, adjugate_mul, smul_mulVec, one_mulVec,
    smul_smul, e, mul_comm a]

def loss := (d.exists_decoder u).choose

def decoder := (d.exists_decoder u).choose_spec.choose

lemma decode (g) :
    d.decoder u *ᵥ d.full u g = (v.base ^ d.loss u) • (d.source u).coord g :=
  (d.exists_decoder u).choose_spec.choose_spec g

lemma coord_low {g h}
    (e : (v.locWord (d.loss u + 1)) ∘ d.full u g =
      (v.locWord (d.loss u + 1)) ∘ d.full u h)
    (j) :
    v.base ∣ (d.source u).coord g j - (d.source u).coord h j := by
  have ed :
      v.locWord (d.loss u + 1) ((d.decoder u *ᵥ d.full u g) j) =
      v.locWord (d.loss u + 1) ((d.decoder u *ᵥ d.full u h) j) := by
    rw [RingHom.map_mulVec, RingHom.map_mulVec, e]
  rwa [decode, decode, v.locWord_eq, Pi.smul_apply, Pi.smul_apply, smul_eq_mul,
    smul_eq_mul, ← mul_sub, pow_succ, mul_dvd_mul_iff_left (pow_ne_zero _ v.base_ne)] at ed

variable (b : ℕ)

local notation "W" => v.rad.W b

def D :
    ((Fin T.rank → W) × (Fin u → W)) →ₗ[W] (Fin (T.rank+u) → W) :=
  ((d.decoder u).map (v.locWord b)).mulVecLin.comp (σ₁₂ := RingHom.id W) {
    toFun := fun x => Fin.append x.1 x.2
    map_add' := by
      intro x y
      ext i; cases i using Fin.addCases <;> simp
    map_smul' := by
      intro x y
      ext i; cases i using Fin.addCases <;> simp
  }

lemma D_aug (g) :
    d.D u b (v.locWord b ∘ d.col g, v.locWord b ∘ d.aug u g) =
      (v.rad.t b ^ d.loss u) • (v.locWord b ∘ (d.source u).coord g) := by
  have e : Fin.append (v.locWord b ∘ d.col g) (v.locWord b ∘ d.aug u g) =
      v.locWord b ∘ d.full u g := by
    ext i
    cases i using Fin.addCases <;> simp [full]
  change ((d.decoder u).map _ *ᵥ Fin.append _ _) = _
  rw [e]
  ext j
  rw [← RingHom.map_mulVec, decode, Pi.smul_apply, Pi.smul_apply, smul_eq_mul,
    map_mul, map_pow, v.locWord_base]
  rfl

lemma D_surj (i) :
    ∃ x, d.D u b x = Pi.single i (v.rad.t b ^ d.loss u) := by
  refine ⟨_,(d.D_aug u b ((d.source u).pivot i)).trans ?_⟩
  rw [Grid.coord_pivot]
  ext j
  by_cases h : j=i
  · subst j; simp
  · simp [h]

end Native
end BSDSpec.Trace.Template

end OAI.NumberTheory.BirchSwinnertonDyer
