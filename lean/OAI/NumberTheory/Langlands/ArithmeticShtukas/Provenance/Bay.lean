module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Provenance.Beach
import Mathlib.Tactic.Linarith
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Config.WindOps

/-!
Every finite family of parlors has a common beach.
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Provenance

open LatticeModifications Supply Travel Emission _root_.CategoryTheory

open Filter Topology

variable {F : Type} [Field F] [NumberField F]
variable {g : Config F} {L : Ac.{0}} [Tensor L]


variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Evaluators K]
variable (S : Finset Nat.Primes)

variable {S} {x : Parlor g}

private lemma gaps {r : Road g K (loose g)} {B : ℝ} (hb : 0 ≤ B)
    (h : r.Wide S (B+1)) :
    Spacing.Gaps (fun a => (r.pre a).1.toAdd) B (r.d.P - 1) where
  low := by
    let i : (loose g).Packet := g.pos 0
    linarith [h.gaps.stop i, h.gaps.start i]
  start i := by linarith [h.gaps.start i]
  stop i := by linarith [h.gaps.stop i]
  gap e := by linarith [h.gaps.gap e]

variable (S K)

private lemma eventual (hx : Allowed x) :
    ∀ᶠ B : ℝ in atTop,
    ∀ r : Road g K (loose g), r.Wide S (B+1) → g.frob r.d.F = 1 → Beach S x r := by
  have ha : ∀ᶠ B : ℝ in atTop, ∀ a : x.shape, ∃ c,
      Tendsto (x.col a) mainU.f (𝓝 c) ∧
      g.d.Packets g.clock (loose g).pack c ∧ ∀ j, |c j| ≤ B := by
    apply eventually_all.mpr
    intro a
    obtain ⟨c,t,m⟩ := hx.all a a.property
    have : ∀ᶠ B : ℝ in atTop, ∀ j, |c j| ≤ B :=
      eventually_all.mpr fun _ => eventually_ge_atTop _
    exact this.mono fun _ h => ⟨c,t,m,h⟩
  filter_upwards [ha,eventually_ge_atTop 0] with B hu hb
  intro r w e
  refine ⟨w.prime,e,w.kernel,fun a h => ?_⟩
  obtain ⟨c,t,m,b⟩ := hu ⟨a,h⟩
  exact ⟨_,Config.tendsto_relag tendsto_const_nhds t,
    Spacing.range m b (gaps hb w)⟩

lemma common_beach [HasDonors g K] {I : Type*} [Finite I] (x : I → Parlor g)
    (hx : ∀ i, Allowed (x i)) :
    ∃ r : Road g K (loose g), ∀ i, Beach S (x i) r := by
  obtain ⟨B,b,h⟩ := ((eventually_ge_atTop (0 : ℝ)).and
    (eventually_all.mpr fun i => eventual K S (hx i))).exists
  obtain ⟨r,w,e⟩ := Road.exists_wide g K (loose g) S (add_nonneg b zero_le_one) 1
  exact ⟨r,fun i => h i _ w e⟩

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Provenance
