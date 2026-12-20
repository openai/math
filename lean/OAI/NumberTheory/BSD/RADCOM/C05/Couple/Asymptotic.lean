module
public import OAI.NumberTheory.BSD.RADCOM.C05.Couple.Final
public import OAI.NumberTheory.BSD.RADCOM.C05.Couple.Tests
public import OAI.NumberTheory.BSD.RADCOM.Region.Theory
import OAI.NumberTheory.BSD.RADCOM.C05.Couple.RunsBasic
import OAI.NumberTheory.BSD.RADCOM.C05.Coupling.PairsBasic

/-!
# Asymptotic coupled volume law

* Choose increasingly fine rounds.
* The limiting one-pair volume is a hinge: see `Profile`.
* Thus the diagonal formula in the limit, then apply `VolumeDensity`.
* Convert to the required statement on padded volumes.
-/

noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.C05.Couple

open Filter Topology
section

variable [HMat.RegionTheory] {k : Kinds}

private theorem coupled_zero (L : Slot k) (c : ℝ) {A : HMat ℕ}
    (ha : L.shape.Valid false A) (hz : L.shape.cap ∅ A = 0) :
    L.width.relDelta (A + c • L.pair) = 0 := by
  by_contra h
  obtain ⟨ε,he,hle⟩ := (HMat.relDelta_pos L.nonneg
    (ha.rowLE.add (L.pairing.rowLE.smul c))).mp ((HMat.relDelta_nonneg ..).lt_of_ne (Ne.symm h))
  have side (d : Bool) := HMat.onSet_mono (k ⁻¹' {d}) hle
  have both := add_le_add (side false) (side true)
  simp only [HMat.onSet_smul, HMat.onSet_add, L.pairing.onSet_eq_zero,
    smul_zero, add_zero, ← smul_add, Slot.width, L.shape.width.add_onSet_bool,
    ha.width.add_onSet_bool] at both
  exact (ha.cap_empty_pos.mpr ⟨ε,he,both⟩).ne' hz

variable [SplitTheory]
variable {T : Tower} [T.Laws] {C : Sheet} [Ambient C] {l : Ultrafilter ℕ}

/-- Convert slot density limit to volume limit, including at non-positive widths. -/
private theorem vol_limit (L : Slot k) (c : ℝ) (V : ℕ → Grid T C)
    (hv : ∀ n, (V n).Runs L)
    (hd : ∀ S, L.Same S →
      Tendsto (fun n => (V n).dens S) (l : Filter ℕ)
        (𝓝 (S.width.relDelta (S.width + c • S.pair))))
    {A : HMat ℕ} (ha : L.shape.Valid false A) :
    Tendsto (fun n => (V n).vol L.shape ∅ A / (V n).massAt L)
      (l : Filter ℕ) (𝓝 (L.width.relDelta (A + c • L.pair))) := by
  rcases (L.shape.face_empty.cap_nonneg A).eq_or_lt with hz|hp
  · simp only [SplitTheory.vol_zero (hv _).toSound ha hz.symm, zero_div,
      coupled_zero L c ha hz.symm]
    exact tendsto_const_nhds
  obtain ⟨S,h,rfl⟩ := Slot.exists_change ha hp
  rw [h.pair]
  have he : L.width.relDelta (S.width + c • S.pair) =
      L.width.relDelta S.width * S.width.relDelta (S.width + c • S.pair) :=
    h.shape.relDelta _
  rw [he]
  refine ((hd S h).const_mul _).congr' (.of_forall ?_)
  intro n
  rw [(hv n).dens_ratio_change (hv n).ind h, Grid.ratio, Shape.cap_empty]
  rw [← div_div]
  exact mul_div_cancel₀ _ h.relDelta_pos.ne'

variable [AtomAPI] [VolumeDensity]
variable {p : Pairs} {pool : Set ℕ} {b : ℕ} {Y : PadGrid T C}

/-- Apply volume density at padding level s, using diagonal limits for the
ground grids. -/
private theorem padded_limit (hp : p.Valid k pool) (hb : 2 ≤ b)
    {W : ℕ → PadGrid T C} (hw : ∀ n, (W n).Runs p.pad Y (p.run k 0 b))
    {κ : ℝ} (hκ : 0 ≤ κ)
    (diag : ∀ a : Fin b → AtomPair k, (p.run k 0 b).Same (∑ i, (a i).slot 1) →
      ∀ t : Fin b → ℚ, (∀ i, 0 < t i) →
        Tendsto (fun n => (W n).ground.dens (∑ i, (a i).slot (t i)))
          (l : Filter ℕ) (𝓝 (∏ i, max ((t i : ℝ)-κ) 0 / (t i : ℝ))))
    (s) (hs : s ⊆ p.pad) (A) (ha : k.Valid (p.axes b ∪ s) false A) :
    Tendsto (fun n => ((W n).grid s).vol (k.coord (p.axes b ∪ s)) ∅ A /
        (W n).ground.massAt (p.run k 0 b))
      (l : Filter ℕ)
      (𝓝 (((A + Real.sqrt κ • p.form b).restr (p.axes b ∪ s)).detP)) := by
  let R := Slot.bare (k.coord s)
  let L := p.run k 0 b + R
  have shape : L.shape = k.coord (p.axes b ∪ s) := by
    rw [Slot.shape_add, hp.run_shape, Slot.shape_bare,
      k.coord_union ((hp.disjoint_axes_pad _).mono_right hs)]
  have pair : L.pair = p.form b := by
    rw [Slot.pair_add, hp.run_pair, Slot.pair_bare, add_zero]
  have width : L.width = HMat.diagId (p.axes b ∪ s) := congrArg Shape.I shape
  let V n := (W n).grid s
  have hv n : (V n).Runs L := (hw n).level hs
  have mass n : ((W n).grid s).massAt L = (W n).ground.massAt (p.run k 0 b) :=
    (hw n).mass_level hs
  rw [← shape, ← HMat.relDelta_diagId, ← width, ← pair]
  simp_rw [← mass]
  refine vol_limit L _ V hv ?_ (shape.symm ▸ ha.coord)
  intro S he
  simp_rw [← Grid.response_zero]
  refine VolumeDensity.tendsto_det hp b hb s hs R rfl L rfl l
    (fun n L => (V n).Runs L) (fun n L R => (V n).response L R)
    (fun n => SplitTheory.response (V n) k) hv κ hκ ?_ S he
  intro a ha t ht
  have hs' := ha.trans (Slot.Same.sum (fun i _ => (a i).same 1 (t i)))
  exact (diag a ha t ht).congr (fun n => (SplitTheory.padding ((hw n).change hs') s hs).symm)

end

public theorem asymptote
    [HMat.RegionTheory] [SplitTheory] [AtomAPI] [VolumeDensity] [FiniteWitness] :
    Asymptote where
  extract {T} _ {C} _ {k _ p} hp _ hc {Y} hy hz {b} hb {U} hu := by
    obtain ⟨r,hr⟩ := exists_refine hu
    obtain ⟨M,η,hη,get⟩ := FiniteWitness.get hp hc hy hz hb
    choose W h hw prof flat bound away diag using fun n => get (r n)
    obtain ⟨κ,hκ,lim⟩ := tendsto_hinge hr prof flat M bound
    have κpos : 0 < κ := by
      by_contra! he
      obtain rfl : κ = 0 := he.antisymm hκ
      have := le_of_tendsto (lim 1 one_pos) (.of_forall away)
      norm_num at this
      linarith only [this, hη]
    refine ⟨W, hw, Real.sqrt κ, Real.sqrt_pos.mpr κpos, padded_limit hp hb hw hκ ?_⟩
    intro a ha t ht
    have prod := tendsto_finsetProd Finset.univ (fun i _ => lim (t i) (ht i))
    have eps := hr.err.const_mul (b : ℝ)
    rw [mul_zero] at eps
    have tests : ∀ᶠ n in (U : Filter ℕ), ∀ i, t i ∈ (r n).tests :=
      eventually_all.mpr (fun i => hr.tests (ht i))
    have sandwich := tests.mono (fun n hnt => abs_sub_le_iff.mp (diag n a ha t hnt))
    have lo := prod.sub eps
    have hi := prod.add eps
    rw [sub_zero] at lo
    rw [add_zero] at hi
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' lo hi
      (sandwich.mono fun _ h => sub_le_comm.mp h.2)
      (sandwich.mono fun _ h => sub_le_iff_le_add'.mp h.1)

end OAI.NumberTheory.BSD.RADCOM.C05.Couple
