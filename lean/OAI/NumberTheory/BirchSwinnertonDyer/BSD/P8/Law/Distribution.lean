module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.Law.Big
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.Law.Mail
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.Law.Count.API

/-!
# Combining the two uniform laws
-/

public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.Law

open Common BSDSpec BSDSpec.Abelian BSDSpec.P8.Law BSDSpec.Conductor
open _root_.CategoryTheory CategoryTheory Filter _root_.Function Function Set


open MeasureTheory
open Module (finrank)

variable {A : AV ℚ} {P : Biext A.toGS A.toGS} {p : Nat.Primes}
local notation "G" => GalAbs ℚ

abbrev fixed (L : Auto A p) := finrank (ZMod p.val) (A.invSpace p.val L)

local instance finite_auto : Finite (Auto A p) :=
  Finite.of_injective _ DFunLike.coe_injective

theorem fixed_card (A : AV ℚ) (p : Nat.Primes) (f : G) :
    fixedCount A.spec p f = p.val ^ fixed (A.ρₙ p.val f) := by
  rw [fixedCount_eq, Module.natCard_eq_pow_finrank (K := ZMod p.val),
    Nat.card_eq_fintype_card, ZMod.card]

theorem fixed_of_mem {σ f : G} (hf : f ∈ byLinear A p σ) :
    fixed (A.ρₙ p.val f) = fixed (A.ρₙ p.val σ) := by
  have e := fixed_linear hf
  rw [fixed_card, fixed_card] at e
  exact (pow_right_strictMono₀ p.prop.one_lt).injective e

theorem Ground.finrank_relators (h : Ground P p)
    (L : Auto A p) (f : G) (e : A.ρₙ p.val f = L) (hf : A.TestOnto p.val f) :
    finrank (ZMod p.val) (A.relators p.val f) = A.rank - fixed L := by
  subst L
  have er := LinearMap.finrank_range_add_finrank_ker (A.locMap p.val _ f rfl)
  rw [LinearMap.range_eq_top.mpr hf, finrank_top, A.finrank_coin, h.rank] at er
  exact (Nat.sub_eq_of_eq_add' er.symm).symm

/-- One slice for linear Frobenius. -/
@[expose] def slice (L : Auto A p) : Set G :=
  split p ∩ {f | A.ρₙ p.val f = L}

theorem clopen_slice (L : Auto A p) : IsClopen (slice L) :=
  (clopen_split p).inter (clopen_of_lc (A.lc_ρₙ p.val) (· = L))

theorem slice_eq_of_mem {σ f : G} (hf : f ∈ byLinear A p σ) :
    byLinear A p σ ∩ {g | A.ρₙ p.val g = A.ρₙ p.val f} = slice (A.ρₙ p.val f) := by
  refine Subset.antisymm (fun _ h => ⟨h.1.1,h.2⟩) ?_
  intro g hg
  exact ⟨(linear_congr A p σ hg.2 (iff_of_true hg.1 hf.1)).mpr hf, hg.2⟩

variable {t : A.LiftProfile P p.val}
    [MeasurableSpace G] [BorelSpace G]
    (μ : Measure G) [IsProbabilityMeasure μ] [μ.IsMulLeftInvariant]

private theorem on_fiber (ht : Flat t)
    (L : Auto A p) (K : Submodule (ZMod p.val) (A.ShortMW p.val)) :
    let S := slice L ∩ {f | A.TestOnto p.val f} ∩ {f | A.relators p.val f = K}
    μ.real (S ∩ {f | t.Wins f}) =
      μ.real S * ((Nat.card {b : symmetricForms p K // LinearMap.Nondegenerate b.val} : ℝ)
        / Nat.card (symmetricForms p K)) := by
  intro S
  have e : S ∩ {f | t.Wins f} = S ∩ {f | t.Nondegenerate f} :=
    Set.ext fun _ => and_congr_right fun m => and_iff_right m.1.2
  rw [e]
  refine ht.nondegenerate K μ S ?_ ?_ ?_ ?_
  · exact ((clopen_slice L).inter ((clopen_iff_lc _).mpr (A.lc_testOnto _))).inter
      (clopen_of_lc (A.lc_relators p.val) (· = K))
  · exact fun _ m => m.1.1.1
  · exact fun _ m => m.2
  · intro a ha f
    have ag := ha.agrees f
    simp only [S, mem_inter_iff, slice, _root_.Set.mem_ofPred_eq, ha.split_iff f, ag.ρₙ,
      ag.testOnto_iff, ag.relators_eq]

private theorem on_vertical (h : Ground P p) (ht : Flat t) (L : Auto A p) :
    μ.real (slice L ∩ {f | t.Wins f}) =
      μ.real (slice L ∩ {f | A.TestOnto p.val f}) * beta p.val (A.rank - fixed L) := by
  let T := slice L ∩ {f | A.TestOnto p.val f}
  have e : slice L ∩ {f | t.Wins f} = T ∩ {f | t.Wins f} := Subset.antisymm
    (fun _ m => ⟨⟨m.1,m.2.1⟩,m.2⟩) (fun _ m => ⟨m.1.1,m.2⟩)
  have ho : MeasurableSet T :=
    ((clopen_slice L).inter ((clopen_iff_lc _).mpr (A.lc_testOnto _))).isOpen.measurableSet
  rw [e]
  refine slice_by (t := {f | t.Wins f}) μ
    (ho.inter ((clopen_iff_lc _).mpr t.lc_wins).isOpen.measurableSet) ho
    _ (A.lc_relators p.val) _ ?_
  intro f hf
  dsimp only [T]
  rw [on_fiber μ ht L, ← h.finrank_relators L f hf.1.2 hf.2]
  congr 1
  exact Count.nonsingular _ _

namespace Big

variable (d : Big A p)
include d

omit [MeasurableSpace G] [BorelSpace G] in
theorem ss : SS A p := by
  apply ss_of_transitive
  intro x y hx hy
  obtain ⟨⟨L,hL⟩,e⟩ := Count.transitive d.alt d.perfect hx hy
  obtain ⟨σ,_,rfl⟩ := (mem_splitImage A p L).mp ((d.full L).mp hL)
  exact ⟨σ,e⟩

omit [MeasurableSpace G] [BorelSpace G] in
theorem small : Small A p := by
  intro a ha
  refine Count.centralizer d.alt d.perfect a ?_
  rintro ⟨L,hL⟩
  obtain ⟨σ,_,rfl⟩ := (mem_splitImage A p L).mp ((d.full L).mp hL)
  exact ha σ

variable (h : Ground P p) (ha : 0 < A.dim)
include h ha

/-- For a fixed element L. -/
theorem on_slice (t : A.LiftProfile P p.val) (L : Auto A p) :
    μ.real (slice L ∩ {f | t.Wins f}) =
      μ.real (slice L) * conditional p.val A.rank (fixed L) := by
  have hinv : ∀ a : (A.ρₙ p.val).ker, ∀ f, a.val*f ∈ slice L ↔ f ∈ slice L := by
    intro a f
    simp only [slice, mem_inter_iff, shifted_split p
      (ker_split (short_nontrivial p A ha) h.perfect a), _root_.Set.mem_ofPred_eq,
      map_mul, MonoidHom.mem_ker.mp a.prop, one_mul]
  have ht := h.flat d.ss t d.small
  have hf := h.translation_full d.ss d.small
  rw [on_vertical μ h ht L, localization μ hf L _ (clopen_slice L)
    (fun _ m => m.2) hinv, conditional, mul_assoc]
  congr 1
  rw [mul_comm]
  congr 1
  rw [← h.rank, show fixed L = finrank (ZMod p.val) (A.Coin p.val L) from (A.finrank_coin _ L).symm]
  have : Finite (A.Coin p.val L) :=
    Finite.of_surjective _ (Submodule.mkQ_surjective _)
  exact Count.surjective _ _ _

/-- For a conjugacy class. -/
theorem on_linear (t : A.LiftProfile P p.val) (σ : G) :
    μ.real (byLinear A p σ ∩ {f | t.Wins f}) =
      μ.real (byLinear A p σ) * conditional p.val A.rank (fixed (A.ρₙ p.val σ)) := by
  have ho := (clopen_linear A p σ).isOpen.measurableSet
  refine slice_by (t := {f | t.Wins f}) μ
    (ho.inter ((clopen_iff_lc _).mpr t.lc_wins).isOpen.measurableSet) ho
    _ (A.lc_ρₙ p.val) _ ?_
  intro f hf
  dsimp only
  rw [slice_eq_of_mem hf, ← fixed_of_mem hf]
  exact d.on_slice μ h ha t _

omit h ha [MeasurableSpace G] [BorelSpace G] in
theorem average [Fintype (splitImage A p)] :
    (∑ L : splitImage A p, conditional p.val A.rank (fixed L.val))
      / Nat.card (splitImage A p) =
    proportion p.val A.dim A.rank := by
  let e : Count.Sp d.pairing ≃ splitImage A p :=
    Equiv.subtypeEquivRight d.full
  let := Fintype.ofEquiv _ e.symm
  rw [← Count.average d.alt d.perfect A.dim A.rank (A.finrank_short p.val),
    Finset.expect_eq_sum_div_card, ← Equiv.sum_comp e,
    ← Nat.card_congr e, Nat.card_eq_fintype_card, Finset.card_univ]
  rfl

/-- Overall, conditioning only on trivial cyclotomic action. -/
theorem on_split (t : A.LiftProfile P p.val) :
    μ.real (split p ∩ {f | t.Wins f}) =
      μ.real (split p) * proportion p.val A.dim A.rank := by
  let H := (cycMod ℚ p.val).ker
  have e : split p = (H : Set G) := Set.ext fun f => mem_split p f
  have ho : MeasurableSet (H : Set G) := e ▸ (clopen_split p).isOpen.measurableSet
  let := Fintype.ofFinite (splitImage A p)
  rw [← d.average, e]
  let : Fintype (H.map (A.ρₙ p.val)) := ‹Fintype (splitImage A p)›
  refine slice_average (t := {f | t.Wins f}) μ H ho _ (A.lc_ρₙ p.val)
    (ho.inter ((clopen_iff_lc _).mpr t.lc_wins).isOpen.measurableSet)
    (fun L => conditional p.val A.rank (fixed L.val)) ?_
  intro L
  rw [← e]
  exact d.on_slice μ h ha t _

end Big
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.Law
