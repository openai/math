module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.LocalEps.Output
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.LocalEps.GaleSlope.Fan
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.LocalEps.GaleSlope.Snowfall
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.LocalEps.GaleSlope.Wheel.Sky
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.LocalEps.GaleSlope.GustTrace
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Hodge.Functor

/-!
# Inertial slope theorem

For positive eligible objects, every rational relation of inertia
traces on the potentially crystalline periods is a relation of slopes.
Compare to Artin representations by rotation.
-/

public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.LocalEps.GaleSlope
open Common Common.Hodge
open Module Filter Topology

variable {p : Nat.Primes}
variable {V : CRep ℚ_[p] (Gp p)} [Module.Finite ℚ_[p] V] [IsModuleTopology ℚ_[p] V]

theorem near_of_finite_range (h : (Set.range V.ρ).Finite) : ∀ᶠ g in 𝓝 1, V.ρ g = 1 := by
  -- finite collection of closed fibers
  have := IsModuleTopology.t2Space_of_free ℚ_[p] V
  have hc (f : End ℚ_[p] V) : IsClosed {g | V.ρ g = f} := by
    simp only [DFunLike.ext_iff, _root_.Set.ofPred_forall]
    exact isClosed_iInter fun x => isClosed_eq
      (CRep.continuous_ρ continuous_id' continuous_const) continuous_const
  have := h.fintype
  have hf (f : Set.range V.ρ) : ∀ᶠ g in 𝓝 1, V.ρ g = f → V.ρ g = 1 := by
    by_cases he : V.ρ 1 = f
    · exact Eventually.of_forall fun _ h' => h'.trans (he.symm.trans (map_one _))
    · filter_upwards [(hc f).isOpen_compl.mem_nhds he] with g hg hh
      exact (hg hh).elim
  filter_upwards [eventually_all.mpr hf] with g hg
  exact hg ⟨_,g,rfl⟩ rfl

omit [Module.Finite ℚ_[p] V] [IsModuleTopology ℚ_[p] V] in
lemma positive_of {a b : ℤ} (h : IsDR (base p) V)
    (w : Weights (base p) V a b) (ha : 0 < a) : Positive V :=
  ⟨h, bot_unique ((DR.fil_anti _ _ (show 1-a ≤ 0 by omega)).trans w.2.le)⟩

theorem artin_twist (h : ∀ᶠ g in 𝓝 1, V.ρ g = 1) (n : ℤ) (hn : 0 < n) :
    Positive (V.tateTwist p n) ∧ Weights (base p) (V.tateTwist p n) n n := by
  obtain ⟨a,b⟩ := artin_isPotST_weights (K := base p) (finite_range_of_near V.ρ h)
  have hw := b.twist n
  rw [zero_add] at hw
  exact ⟨positive_of (a.isDR.twist n) hw hn, hw⟩

variable (S : Slope p)

private def total (A : Snowfall p) : ℝ := ∑ i, S.s ((A.V i).tateTwist p 1)

private lemma total_eq (A B : Snowfall p)
    (hc : ∀ k : ℕ, ∀ t : localInertia ℚ_[p],
      A.char (localFrob ℚ_[p]^k * t) = B.char (localFrob ℚ_[p]^k * t)) :
    total S A = total S B :=
  S.join A.word B.word (A.join_of_char B hc).some
    (fun i => (artin_twist (A.near i) _ one_pos).1)
    (fun i => (artin_twist (B.near i) _ one_pos).1)
    (fun i => (artin_twist (B.near i) _ one_pos).2)

private def projects (m : ℕ) (f : localInertia ℚ_[p] → Snow p) (s : ℝ) : Prop :=
  ∃ A : Snowfall p, total S A = m * s ∧
    ∀ (k : ℕ) (τ : localInertia ℚ_[p]),
      algebraMap _ (Snow p) (A.char (localFrob ℚ_[p]^k * τ)) =
        if m ∣ k then m * f τ else 0

private lemma projects_single (hp : Positive V) (h : Eligible V) :
    ∀ᶠ n : ℕ in atTop, projects S n.factorial (smoke V) (S.s V) := by
  filter_upwards [h.eventually_fan] with n ⟨P⟩
  have : NeZero n.factorial := ⟨n.factorial_pos.ne'⟩
  let A : Snowfall p :=
    { ι := P.ι, V := fun i => (P.l i).hail, near := fun i => (P.l i).hail_near }
  refine ⟨A,?_,fun k τ => P.hail_trace τ k⟩
  obtain ⟨K,⟨R⟩⟩ := Wheel.exists_wheel P
  let b : Coord V := { ι := _, b := finBasis ℚ_[p] V }
  obtain ⟨m⟩ := R.join b h.full h.full.finrank_eq
  rw [← Fintype.card_fin n.factorial, ← nsmul_eq_mul, ← Finset.card_univ, ← Finset.sum_const]
  exact (S.join _ _ m (fun _ => hp)
    (fun i => (artin_twist (A.near i) _ one_pos).1)
    (fun i => (artin_twist (A.near i) _ one_pos).2)).symm

private lemma projects_sum {ι : Type} [Fintype ι] (f : ι → localInertia ℚ_[p] → Snow p) (s : ι → ℝ)
    (h : ∀ i, ∀ᶠ n : ℕ in atTop, projects S n.factorial (f i) (s i)) :
    ∀ᶠ n : ℕ in atTop, projects S n.factorial (∑ i, f i) (∑ i, s i) := by
  classical
  filter_upwards [eventually_all.mpr h] with n hn
  choose A ha hb using hn
  let B : Snowfall p :=
    { ι := Σ i, (A i).ι
      V := fun j => (A j.1).V j.2
      near := fun j => (A j.1).near j.2 }
  refine ⟨B,?_,fun k τ => ?_⟩
  · rw [total, Fintype.sum_sigma, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => ha i
  · have hc (g) : B.char g = ∑ i, (A i).char g := by
      rw [Snowfall.char, Fintype.sum_sigma]
      rfl
    rw [hc, map_sum]
    simp_rw [hb, Finset.sum_apply]
    split <;> simp [Finset.mul_sum]

theorem inertial :
    ∃ L : (localInertia ℚ_[p] → Snow p) →ₗ[ℚ] ℝ,
      ∀ V : CRep ℚ_[p] (Gp p), ∀ [Module.Finite ℚ_[p] V] [IsModuleTopology ℚ_[p] V],
        Positive V → Eligible V → L (smoke V) = S.s V := by
  let X := {u : (localInertia ℚ_[p] → Snow p) × ℝ //
    ∀ᶠ n : ℕ in atTop, projects S n.factorial u.1 u.2}

  suffices ∃ L : (localInertia ℚ_[p] → Snow p) →ₗ[ℚ] ℝ, ∀ x : X, L x.val.1 = x.val.2 by
    obtain ⟨L,hL⟩ := this
    exact ⟨L,fun _ _ _ h h' => hL ⟨(_, _),projects_single S h h'⟩⟩
  refine extend (fun x : X => x.val.1) (fun x => x.val.2) ?_
  · intro ι κ _ _ x y he
    have hx := projects_sum S _ _ (fun i => (x i).property)
    have hy := projects_sum S _ _ (fun j => (y j).property)
    obtain ⟨n,⟨A,ha,hax⟩,B,hb,hby⟩ := (hx.and hy).exists
    apply mul_left_cancel₀ (show (n.factorial : ℝ) ≠ 0 by positivity)
    rw [← ha, ← hb]
    apply total_eq S
    intro k τ
    apply (algebraMap _ (Snow p)).injective
    rw [hax, hby, he]

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.LocalEps.GaleSlope
