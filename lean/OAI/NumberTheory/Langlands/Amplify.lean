module

public import OAI.NumberTheory.Langlands.Meter.Anchor
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Pricing.Clear
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.BackSplit
import OAI.NumberTheory.Langlands.WireSys.CocycleEmb
import OAI.NumberTheory.Langlands.OfCategoryIndependent
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.WireAttain
import OAI.MeasureTheory.Langlands.LocallyCompactPolish

/-!
# Amplification and balance: reducing to the fresh case

As usual normalize the wire size to 1 by adding an extra slot. Add
a Haar multiplier to the anchored splitting. It suffices to treat
these splittings (fresh in a system with spectator); since their
events are flat, seed elimination will yield this case.
-/

public section
namespace OAI.NumberTheory.Langlands

open MeasureTheory.Langlands
open scoped Ac
open WireSys

section

variable {C : Ac} [Tensor C]

/-- A splitting fresh after adding a spectator implies a splitting. -/
@[expose] def WireSys.FreshDescent (S : WireSys C) (G : Type) [Group G] [MeasurableSpace G]
    [MeasurableMul₂ G] [MeasurableInv G] : Prop :=
  ∀ {H X} (h : S.mass H = 1), S.mass X = 1 →
  ∀ (p : S.Label (X ⊗ₒ X) G) (u : (S.spectate H h).Label X G),
  u.Fresh → u.Sep u → (S.spectateEmb H h).label p = u.edge →
  S.CanSplit X p

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [T2Space G] [SecondCountableTopology G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G]

attribute [local instance 90] polishSpace_of_lc

theorem WireSys.FreshDescent.canSplit {S : WireSys C} [S.Attained] [S.Independent]
    (d : S.FreshDescent G) (rich : ∀ r : ℝ, 0 < r → ∃ Y, S.mass Y = r)
    (mask : ∃ Z, S.mass Z = 1 ∧ ∃ v : S.Label Z G, v.law = haarProb G)
    {X} {p : S.Label (X ⊗ₒ X) G} (hp : S.IsCocycle X p) :
    S.CanSplit X p := by
  obtain ⟨Z, hZ, v, hv⟩ := mask
  have hZ' : 0 < S.mass Z := by rw [hZ]; norm_num
  obtain ⟨Y, hY⟩ := rich _ (inv_pos.mpr hp.pos)
  have h : S.mass (X ⊗ₒ Y) = 1 := by rw [mass_tensor, hY, mul_inv_cancel₀ hp.pos.ne']
  have h' : 0 < S.mass (X ⊗ₒ Y) := by rw [h]; norm_num
  have hq : S.IsCocycle (X ⊗ₒ Y) (p.amplify Y) :=
    hp.place id (.inl (.leaf X) (.leaf Y)) h'
  have he : S.BundleEquiv X p (X ⊗ₒ Y) (p.amplify Y) :=
    hp.bundleEquiv_place id (.inl (.leaf X) (.leaf Y)) h'
  rw [he.canSplit, BundleEquiv.canSplit (hq.bundleEquiv_prebalance v hZ')]
  obtain ⟨h1, h2⟩ := Meter.masked_split h hq v
  exact d h (by rw [mass_tensor, h, hZ, one_mul]) _ _ (Meter.fresh_masked h _ hv hZ') h1 h2

end

namespace ArithmeticIntersections.Arith
variable {R : Arith} [Coherent R] [R.NeutralTensor] [R.wires.Attained]
  (t : R.Pricing) {G : Type} [Group G] [MeasurableSpace G]

theorem clearSplits_iff [MeasurableMul₂ G] [MeasurableInv G] [StandardBorelSpace G]
    {X} (p : t.clear.sys.Label (X ⊗ₒ X) G) :
    ClearSplits (t.clear.incl.label p) ↔ t.clear.sys.CanSplit X p := by
  constructor
  · rintro ⟨u, hu, hd⟩
    have h : t.clear.HasLabel u := fun D => t.mem_clear.mpr (hd D)
    obtain ⟨v, rfl⟩ := h.exists_lift
    exact ⟨v, t.clear.incl.label_splits.mp hu⟩
  · rintro ⟨v, hv⟩
    exact ⟨_, hv.emb _, fun D => t.mem_clear.mp (v.cell D).property⟩

attribute [local instance 90] polishSpace_of_lc

theorem clearSplits_of_fresh [TopologicalSpace G] [IsTopologicalGroup G]
    [T2Space G] [SecondCountableTopology G] [CompactSpace G] [BorelSpace G]
    (d : t.clear.sys.FreshDescent G) (s : R.DescentScope)
    (mask : ∃ Z, t.clear.sys.mass Z = 1 ∧ ∃ v : t.clear.sys.Label Z G, v.law = haarProb G)
    {X} {p : R.wires.Label (X ⊗ₒ X) G} (hp : R.wires.IsCocycle X p)
    (hc : ∀ D, R.wireDeg (p.cell D) = 0) :
    ClearSplits p := by
  have h : t.clear.HasLabel p := fun D => t.mem_clear.mpr (hc D)
  obtain ⟨q, rfl⟩ := h.exists_lift
  rw [clearSplits_iff]
  refine d.canSplit ?_ mask (t.clear.incl.label_isCocycle.mp hp)
  intro r hr
  obtain ⟨A, hA, e⟩ := s.2.2 r hr
  exact ⟨hA.inN, (neutral_mass _).trans e⟩

end ArithmeticIntersections.Arith
end OAI.NumberTheory.Langlands
