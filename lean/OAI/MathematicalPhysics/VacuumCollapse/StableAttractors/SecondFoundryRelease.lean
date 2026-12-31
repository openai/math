module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Station.SecondNear
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Foundry.Anchor
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.EpochCarrierDefs
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Sat.CalcSaturation
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcCv

/-!
# From anchor to installation

Specification layer behind `Installed` and `Installable`:

* choice of cluster radius
* sequence released from the anchor
* jet control property for gate clusters
* `Depot`: what makes an anchor support the whole installation
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors

set_option autoImplicit false

@[expose] public section
noncomputable section

open Cyl

variable {c : Source.Config}

namespace Foundry

/-! ## Choosing a large index slowly -/

section
open Filter Topology

def Large (n : ℋ ℕ) := ∀ i, Ev (i ≤ n)

lemma diagonal {p : ℋ (ℕ → Prop)} (h : ∀ n, Ev (p n)) :
    ∃ n : ℋ ℕ, Large n ∧ Ev (p n) := by
  obtain ⟨n, hn⟩ := Sat.compact_ev_nat (X := ℕ) (fun i => fun j => i ≤ j ∧ p j)
    (fun n => ⟨n, fun _ hi => Ev.and (.all hi) (h n)⟩)
  exact ⟨n, fun i => (Ev.and_iff.mp (hn i)).1, (Ev.and_iff.mp (hn 0)).2⟩

def slack (n : ℕ) : ℝ := 1 / (n+1)

lemma slack_pos (n : ℕ) : 0 < slack n := by unfold slack; positivity

lemma Large.cv_slack {n : ℋ ℕ} (hn : Large n) : Cv (slack n) 0 :=
  tendsto_one_div_add_atTop_nhds_zero_nat.comp (tendsto_atTop.mpr hn)

lemma Large.slack_le {n : ℋ ℕ} (hn : Large n) {ε : ℝ} (hε : 0 < ε) :
    Ev (slack n ≤ ε) :=
  hn.cv_slack.eventually (ge_mem_nhds hε)

lemma mag_power (K : Scale) {e : ℋ ℝ} {a : ℝ} (h : Cv e a) :
    K.Mag a (K.val ^ e) := by
  constructor
  · refine fun b hb => (h.ev (ge_mem_nhds hb)).mono fun he => ?_
    rw [Real.norm_of_nonneg (Real.rpow_nonneg K.pos.le _)]
    exact Real.rpow_le_rpow_of_exponent_le K.one_lt.le he
  · refine fun b hb => (h.ev (le_mem_nhds hb)).mono fun he => ?_
    rw [Real.norm_of_nonneg (Real.rpow_nonneg K.pos.le _)]
    exact Real.rpow_le_rpow_of_exponent_le K.one_lt.le he

end

/-!
## Cluster radius

We want a shrinking neighborhood of the site where all readings are
negligible (when they vanish to all orders). This works on a ball of
any strictly negative-power radius; saturate between all such powers
and all standard radii. `Goal n` packages the constraints, testing
powers cofinally via `slack n = 1/(n+1)`.

Selection is for all candidate anchors, without requiring existence
of a good one yet. In particular positivity of the cluster scale will
hold for all epochs.
-/

def Intermediate (r : ℋ ℝ) : Prop :=
  (∀ [Cur], 0 < r) ∧ Ep.K.Mag 0 r ∧ Cv r 0

def Suitable (a : Anchor c) (r : ℋ ℝ) : Prop :=
  ∀ (j : ℕ) (x : ℋ (X 4)) (b : ℝ), 0 < b →
    Ev (dist x a.d.site ≤ r ^ b) →
    Ep.K.Negl (Gate.read j (a.s.G .inner) x)

section
open Filter Topology
open Ep (K)

def ToAllOrders (a : Anchor c) : Prop :=
  ∀ j n : ℕ, ∀ᶠ x in 𝓝 a.d.site,
    ‖Gate.read j (a.s.G .inner) x‖ ≤ dist x a.d.site ^ n

def radius (a : Anchor c) : ℋ ℝ :=
  @Classical.epsilon (ℋ ℝ) _ fun r => Intermediate r ∧ (ToAllOrders a → Suitable a r)

private def Goal (a : Anchor c) [Cur] (n : ℕ) : Prop :=
  let r := K.val ^ (-slack n)
  r ≤ slack n ∧
  ∀ j ≤ n, ToAllOrders a → ∀ x, dist x a.d.site ≤ r ^ slack n →
    ‖Gate.read j (a.s.G .inner) x‖ ≤ K.val ^ (-(n : ℝ))

private lemma finite_radius (a : Anchor c) (n : ℕ) : Ev (Goal a n) := by
  have cv (q : ℝ) (hq : 0 < q) : Cv (K.val ^ (-q)) 0 :=
    (tendsto_rpow_neg_atTop hq).comp (tendsto_atTop.mpr K.large)
  refine Ev.and ((cv _ (slack_pos n)).ev (ge_mem_nhds (slack_pos n)))
    ((Set.finite_Iic n).eventually_all.mpr fun j _ => eventually_all.mpr fun h => ?_)
  let q := slack n * slack n
  have hq : 0 < q := mul_pos (slack_pos n) (slack_pos n)
  obtain ⟨k, hk⟩ := exists_nat_gt ((n : ℝ) / q)
  obtain ⟨δ, hδ, hsmall⟩ := Metric.eventually_nhds_iff.mp (h j k)
  refine ((cv q hq).ev (gt_mem_nhds hδ)).mono fun he x hx => ?_
  rewrite [← Real.rpow_mul K.pos.le, neg_mul] at hx
  refine (hsmall (hx.trans_lt he)).trans ((pow_le_pow_left₀ dist_nonneg hx k).trans ?_)
  rw [← Real.rpow_mul_natCast K.pos.le, neg_mul]
  exact Real.rpow_le_rpow_of_exponent_le K.one_lt.le (neg_le_neg ((div_lt_iff₀' hq).mp hk).le)

/-- Infinitesimal radius whose every power already converts smooth flatness
to negligibility. Used for placing the whole gate cluster. -/
theorem radius_spec (a : Anchor c) :
    Intermediate (radius a) ∧ (ToAllOrders a → Suitable a (radius a)) := by
  obtain ⟨n, hn, hg⟩ := diagonal (p := Goal a) (finite_radius a)
  let r : ℋ ℝ := K.val ^ (-slack n)
  have hp [Cur] : 0 < r := Real.rpow_pos_of_pos K.pos _
  have hc := hn.cv_slack
  have hm : K.Mag 0 r := neg_zero (G := ℝ) ▸ mag_power K hc.neg
  refine Classical.epsilon_spec
    (p := fun r : ℋ ℝ => Intermediate r ∧ (ToAllOrders a → Suitable a r))
    ⟨r, ⟨hp, hm, squeeze_zero' (Ev.all hp.le) (hg.mono fun h => h.1) hc⟩, ?_⟩
  intro h j x b hb he _ z _
  evt [hg, hn j, hn.slack_le hb, he, hn ⌈-z⌉₊] with hg hj hs he hz
  have hr : r ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos K.one_lt.le (neg_nonpos.mpr (slack_pos _).le)
  exact (hg.2 j hj h x (he.trans (Real.rpow_le_rpow_of_exponent_ge hp hr hs))).trans
    (Real.rpow_le_rpow_of_exponent_le K.one_lt.le
      (neg_le.mp ((Nat.le_ceil _).trans (Nat.cast_le.mpr hz))))

end

/-! ## Released sequence -/

/-- Features arranged at every stage of release. The proximity `ε`
can be made arbitrarily small after fixing the desired moment count `n`.
On the whole flat-station interior there is exact agreement. -/
structure Released (a : Anchor c) (n : ℕ) (ε : ℝ) (S : Station c) : Prop where
  good : S.Good
  stable : S.Stable
  rates : S.v = a.s.v
  period : S.L = a.s.L
  settings : S.par = a.s.par
  slots : S.slots = a.s.slots
  inside : ∀ x, gap (a.s.H .inner) x ≤ 0 → S.g .inner x = a.s.g .inner x
  response : ∀ φ, Source.Valid φ →
    ∀ x y, a.s.orbit.LinOrbit (.ofProfile φ) x → S.orbit.LinOrbit (.ofProfile φ) y →
      ∀ p, gap (a.s.H .inner) p ≤ 0 → y.g p = x.g p
  scaling : ∀ x y,
    a.s.orbit.LinOrbit (.ofProfile a.s.profile) x →
    S.orbit.LinOrbit (.ofProfile S.profile) y →
      ∀ p, gap (a.s.H .inner) p ≤ 0 → y.g p = x.g p
  moments : ∃ φ, Source.Valid φ ∧ pds (List.replicate n 0) φ = S.profile
  near : Station.Near ε a.s S

def release (a : Anchor c) (n : ℕ) : Station c :=
  letI : Nonempty (Station c) := ⟨a.s⟩
  Classical.epsilon (Released a n (1 / (n + 1)))

end Foundry

/-!
## Supply for linear gate control

`Supply` is the ability, already at the anchor itself, to control gates
for any subpower-density cluster. Later (after
sampling from the released sequence; after gate placement) this will
produce the actual gate knobs.
-/

namespace PostOffice

open Foundry Set

/-- Targets: one block of jet readings per gate. -/
abbrev Bank (d : ℕ) (α : Type) := α → X (Gate.rank d)

/-- Cost p to order m, including the vanishing moments. -/
def Paid (m : ℕ) (B : Set (X 3)) (f : Source.Profile) (p : ℝ) : Prop :=
  ∃ u, Source.Valid u ∧ tsupport u ⊆ B ∧ CBd (2*m) u p ∧ pds (List.replicate m 0) u = f

section
variable {d : ℕ} {α : Type} [Fintype α]

/-- Exact gate control (linear solver φ for attaining readings k),
with the specified moment count and cost; B is the profile support box. -/
def Quota (s : Station c) (x : α → X 4) (B : Set (X 3)) (m : ℕ) (b : ℝ)
    (φ : Bank d α →ₗ[ℝ] Source.Profile) : Prop :=
  ∀ k : Bank d α, Source.Valid (φ k) ∧
    (∃ r, s.orbit.LinOrbit (.ofProfile (φ k)) r ∧
      ∀ a, Gate.readVar d (s.G .inner) (ER.tensor r.g) (x a) = k a) ∧
    (‖k‖ ≤ 1 → Paid m B (φ k) b)

end

/-- Control any cluster approaching x (common gate time, count and
inverse separation subpower in K). Each fixed gate depth d and
moment order m; cost exponent tends to zero with m. -/
structure Supply (s : Station c) (x : X 4) (B : Set (X 3)) : Prop where
  compact : IsCompact B
  off : ∀ z ∈ B, X.tail z ≠ 0
  quota {K : Scale} {A : ℋ (Set (X 4))} {δ : ℋ ℝ} {α : ℋ Type} [∀ [Cur], Fintype α]
      {z : ℋ (α → X 4)} :
    (∀ y : ℋ (X 4), Ev (y ∈ A) → Cv y x) →
    Ev (0 < δ) → K.Bd 0 δ⁻¹ → K.Bd 0 (Fintype.card α : ℋ ℝ) →
    Ev (∀ a, z a ∈ A) →
    Ev (∀ a b, b ≠ a → z b 0 = z a 0 ∧ δ ≤ dist (z b) (z a)) →
    ∀ d m : ℕ, Ev (∃ φ, Quota (d := d) s z B m (K.val ^ slack m) φ)

end PostOffice

namespace Foundry

/-- Complete installation. -/
structure Depot (κ : ℝ) (a : Anchor c) : Prop extends a.Good κ where
  released (n : ℕ) : Released a n (1 / (n + 1 : ℝ)) (release a n)
  supply : ∃ B, PostOffice.Supply a.s a.d.site B

end Foundry

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors
