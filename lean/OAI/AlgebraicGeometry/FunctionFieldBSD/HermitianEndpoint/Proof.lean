module

public import OAI.AlgebraicGeometry.FunctionFieldBSD.HermitianEndpoint.Spec
public import OAI.NumberTheory.Transcendence.Deep.Et.LocalSpec
import OAI.AlgebraicGeometry.FunctionFieldBSD.HermitianEndpoint.LatticeRepresentatives.Tame
import OAI.AlgebraicGeometry.FunctionFieldBSD.HermitianEndpoint.SteinerBundles.Theorem
import OAI.AlgebraicGeometry.FunctionFieldBSD.CoherentSheaves.BoundBasic
import OAI.AlgebraicGeometry.FunctionFieldBSD.CoherentSheaves.BoundExists
import OAI.AlgebraicGeometry.FunctionFieldBSD.CoherentSheaves.DualVB
import OAI.AlgebraicGeometry.FunctionFieldBSD.IntersectionTheory.Basic

/-!
# Abundance at the endpoint
-/

noncomputable section

open _root_.AlgebraicGeometry CategoryTheory OAI.NumberTheory.Transcendence Function

namespace OAI.AlgebraicGeometry.FunctionFieldBSD.Endpoint

open Filter ModSh

variable {k : Type} [Field k] {d : ℕ} {P : Panel k d} (R : P.Path)
variable [Fact (ringChar k).Prime]
local notation "p" => ringChar k

variable {b : ℕ} (L : Fin b → P.X.Line)

/-- Shifted stabilizers. The caller controls the dual budget d₁; both
dual and plain regularity bounds are after lattice offset. -/
lemma shifted (d₁ : ℤ) :
    ∃ D, ∀ {j} (hj : 0 < j) (a : ℕ), j ≤ p^a →
      ∀ u : Fin b → Fin (p^a),
        let C := (lattice L u)⁻¹
        ∃ B : (R.Jet j).Mod, B.VBOfRank (3 * p^a) ∧
          ((B.pb (R.closed hj)).dual.twist C).Regular P.F.H d₁ ∧
          ((B.pb (R.closed hj)).twist C⁻¹).HasBound P.F.H D := by
  let L' (i : Option (Fin b)) := i.elim P.F.H L
  obtain ⟨A, v, stab⟩ := Steiner.stabilizers R L'
  obtain ⟨c₀, _, b₀⟩ := P.X.𝒪.vb_self.exists_bound P.polarized_X
  obtain ⟨c₁, _, b₁⟩ := v.vb.exists_bound P.polarized_X
  let c := max c₀ c₁
  let t := d₁ - c
  refine ⟨c + |t|, ?_⟩
  intro j hj a ge u C
  obtain ⟨S, _, ⟨_, _, seq⟩, lift⟩ := stab a
  have s : S.HasBound P.F.H c :=
    seq.hasBound_mid (.pi fun _ ↦ b₀.mono (le_max_left ..))
      (.pi fun _ ↦ b₁.mono (le_max_right ..))
  have incl (i) : L' i ∈ Subgroup.closure (Set.range L') :=
    Subgroup.subset_closure (Set.mem_range_self _)
  obtain ⟨B, v, ⟨e⟩⟩ := lift hj ge (C * P.F.H ^ t)
    (mul_mem (inv_mem (prod_mem fun i _ ↦ pow_mem (incl (some i)) _)) (zpow_mem (incl none) _))
  refine ⟨B, v, ?_, ?_⟩
  · apply Regular.of_equiv _ ((e.dual.trans (s.vb.fp.twistDual _)).symm.twist _)
    rw [twist_twist, mul_inv, mul_inv_cancel_left, ←zpow_neg]
    exact (s.regular_dual.twist _).mono (by omega)
  · apply HasBound.of_equiv _ (e.symm.twist _)
    rw [twist_twist, inv_mul_cancel_left]
    exact s.twist t

lemma scale (l : ℕ) (hl : 1 < l) (T b N : ℕ) :
    ∃ A, ∀ h : ℕ, 1 < h →
      ∃ a, let r := l^a
        h ≤ r ∧ T ≤ r ∧ r^b ≤ h^A ∧ r^N * (3*r) ≤ h^A := by
  let t := max T 3
  let d := max b (N + 2)
  refine ⟨(t + l)*d, fun h hh ↦ ?_⟩
  obtain ⟨a, low, high⟩ := exists_nat_pow_near (show 1 ≤ h^t from Nat.one_le_pow _ _ hh.le) hl
  refine ⟨a + 1, ?_⟩
  intro r
  have gt : t < r := (Nat.lt_pow_self hh).trans high
  have cap : r^d ≤ h^((t + l)*d) := by
    rw [pow_mul, pow_add]
    apply Nat.pow_le_pow_left
    rw [show r = _ from pow_succ l a]
    exact Nat.mul_le_mul low (Nat.lt_pow_self hh).le
  have step (m) (le : m ≤ d) : r^m ≤ h^((t + l)*d) :=
    le_trans (Nat.pow_le_pow_right (by omega) le) cap
  refine ⟨le_trans (Nat.le_self_pow (by omega) _) high.le, by omega, step _ (by omega),
    le_trans ?_ (step (N + 2) (by omega))⟩
  rw [pow_add, pow_two]
  gcongr
  omega

variable [IsAlgClosed k]
  [SmoothOfRelativeDimension 2 R.π] [Smooth (P.ι 1 ≫ P.π)]
attribute [local instance] Panel.integral_D IsProjective.comp_isClosedImmersion

theorem abundant [EtIntegralBC.{1}]
    (triv : ∀ i, (P.ι 1).lineMap (L i) = 1) :
    ∃ c A, 3 ≤ c ∧ Abundant R L c A := by
  obtain ⟨d₁, cmp⟩ := compare_samples R L
  obtain ⟨d₂, stab⟩ := shifted R L d₁
  obtain ⟨N, c, pos, sample⟩ := sampler P
  obtain ⟨T, sample⟩ := eventually_atTop.mp sample
  obtain ⟨C, hC, tame⟩ := tame R d₂ c
  obtain ⟨A, scale⟩ := scale p (Fact.out : Nat.Prime p).one_lt T b N
  refine ⟨C, A, hC, ?_⟩
  intro j m hj hm n hn cp I _ g ad
  obtain ⟨a, ge, gT, size, rank⟩ := scale (j + m) (by omega)
  let r := p ^ a
  have jr : j ≤ r := by omega
  have rp : 0 < r := by omega
  obtain ⟨s⟩ := return_exists R a hj jr (m:=m) (by omega)
  -- Get the finite choices to track.
  choose u T' M root small tors match_ using fun i ↦ rounded L triv hj hm s hn cp (ad i)
  have zero i : (M i).degree (P.πD 1) = 0 := by
    have := (tors i).degree_eq (P.πD 1)
    rw [LineBundle.degree_one, LineBundle.degree_pow _ P.surface.dim_D.le] at this
    exact (mul_eq_zero.mp this).resolve_left (by omega)
  obtain ⟨V, cl, tr⟩ := sample r gT M zero
  -- One shifted stabilizer for each lattice index in the little box.
  choose B vb reg bd using stab hj a jr
  have trivial (v : Fin b → Fin r) : (P.ι 1).lineMap (lattice L v)⁻¹ = 1 := by
    simp [lattice, map_prod, triv]
  let f := Fintype.equivOfCardEq (α:=Fin (r^b)) (β:=Fin b → Fin r) (by simp)
  let K : Templates R hj hm C ((j + m)^A) :=
    { a := 3*r
      b := r^N
      pos_a := by positivity
      pos_b := by positivity
      size := r^b
      size_le := size
      rank_le := rank
      model := fun x ↦ s.payload (B (f x)) V
      tame := fun x ↦ tame hj hm s cl (vb _) (trivial _) (bd _) (.refl _) }
  refine ⟨K, fun i ↦ ?_⟩
  rw [←root]
  apply cmp hj hm s K (small i) (match_ i) (vb (u i)) (reg _)
  · have := tame hj hm s (cloud_line pos (zero i)) (vb (u i)) (trivial _) (bd _)
      (s.payloadLine ..)
    rw [one_mul] at this
    exact this
  · refine ⟨f.symm (u i), ?_⟩
    change Tracks _ _ _ (s.payload (B (f (f.symm (u i)))) V)
    rw [f.apply_symm_apply]
    exact s.tracks hj hm (vb _).vb (tr i)

public instance [EtIntegralBC.{1}] : Available where
  abundant _ R _ _ _ _ L triv := abundant R L triv

end OAI.AlgebraicGeometry.FunctionFieldBSD.Endpoint
