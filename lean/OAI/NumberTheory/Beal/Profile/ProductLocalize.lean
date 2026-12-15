module
public import OAI.NumberTheory.Beal.Profile.ProductTransfer

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Beal.LocalModel.H
open OAI.NumberTheory.Beal.LocalModel.G Cone Profile ProbeCalculus MeasureTheory Filter Set
open scoped Topology ENNReal

variable {B : Type} [Field B] [CharZero B] {p : Nat.Primes}
variable {L : LocalModel B p} {I J : Sector} {S : Shape}
variable {a : ℝ} {f : ℝ → ℝ}
variable {D : Type} [Finite D]

private lemma common {α : Type*} (R : α → α → Prop) [IsTrans α R]
    (p : α → Prop) (hp : ∃ x, p x)
    (hdir : ∀ x y, p x → p y → ∃ z, p z ∧ R x z ∧ R y z)
    (x : D → α) (hx : ∀ i, p (x i)) :
    ∃ z, p z ∧ ∀ i, R (x i) z := by
  have : Nonempty {x // p x} := ⟨hp.choose, hp.choose_spec⟩
  have hd : Directed R (fun x : {x // p x} => x.val) := by
    rintro ⟨x, hx⟩ ⟨y, hy⟩
    obtain ⟨z, hz, h⟩ := hdir x y hx hy
    exact ⟨⟨z, hz⟩, h⟩
  obtain ⟨z, hz⟩ := hd.finite_le (fun i => ⟨x i, hx i⟩)
  exact ⟨_, z.property, hz⟩

/-- A finite menu lattice rule. If at each radius satisfying
all demands under the target at that radius forces `good`,
the target itself is good.

Indeed join those demands for each realized signature, then meet
the resulting joins. -/
lemma lattice_rule (hf : Radial a f) (good : (ℝ → ℝ) → Prop)
    (mono : ∀ g, Radial a g → good g → (∀ r, 0 < r → g r ≤ f r) → good f)
    (inf : ∀ u v, Radial a u → Radial a v → good u → good v → good (u ⊓ v))
    (g : D → ℝ → ℝ) (hg : ∀ i, Radial a (g i))
    (h : ∀ r, 0 < r → ∀ j, Radial a j → (∀ i, g i r ≤ f r → g i ≤ j) → good j) :
    good f := by
  let sig (r : ℝ) := {i | g i r ≤ f r}
  have cover (d : Set D) (hd : d ∈ sig '' Ioi 0) :
      ∃ j, Radial a j ∧ good j ∧ ∀ r, 0 < r → sig r = d → j r ≤ f r := by
    let p j := Radial a j ∧ ∀ r, 0 < r → sig r = d → j r ≤ f r
    have hp : ∃ x, p x := ⟨_, .const _, fun _ hr _ => hf.le hr⟩
    have hdir : ∀ x y, p x → p y → ∃ z, p z ∧ x ≤ z ∧ y ≤ z := by
      rintro x y ⟨hx, hx'⟩ ⟨hy, hy'⟩
      exact ⟨x ⊔ y, ⟨hx.sup hy, fun r hr e => max_le (hx' r hr e) (hy' r hr e)⟩, le_sup_left, le_sup_right⟩
    obtain ⟨j, ⟨hj, hj'⟩, hij⟩ := common (· ≤ ·) p hp hdir (fun i : d => g i)
      (fun i => ⟨hg _, fun r _ e => show i.val ∈ sig r from e.symm ▸ i.property⟩)
    obtain ⟨r, hr, rfl⟩ := hd
    exact ⟨j, hj, h r hr j hj (fun i hi => hij ⟨i, hi⟩), hj'⟩
  choose j hj hc hle using fun d : sig '' Ioi 0 => cover d d.property
  let p v := Radial a v ∧ good v
  have hp : ∃ x, p x :=
    ⟨_, hj ⟨_, 1, mem_Ioi.mpr one_pos, rfl⟩, hc _⟩
  have hdir : ∀ x y, p x → p y → ∃ z, p z ∧ x ≥ z ∧ y ≥ z := by
    rintro x y ⟨hx, hx'⟩ ⟨hy, hy'⟩
    exact ⟨x ⊓ y, ⟨hx.inf hy, inf x y hx hy hx' hy'⟩, inf_le_left, inf_le_right⟩
  obtain ⟨z, ⟨hz, hz'⟩, hzj⟩ := common (· ≥ ·) p hp hdir j (fun d => ⟨hj d, hc d⟩)
  exact mono z hz hz' fun r hr => (hzj ⟨_, r, hr, rfl⟩ r).trans (hle _ r hr rfl)

/-- Additive localization for binary products. -/
structure Demand where
  height : ℝ
  score : ℝ

/-- A demand is eligible at a radius if the target energy strictly
exceeds the affine energy. This includes the test at zero. -/
def Demand.eligible (d : Demand) (f : ℝ → ℝ) (r : ℝ) : Prop :=
  r * (d.height - f r) < d.score

abbrev Val (W : World L.series) (S : Shape) :=
  W.Val (fun i => S.X (L.R i))

/-- `x` is ready at radius `r` if it has all eligible queries,
with scores shifted by `k` to account for a scalar. -/
def Ready (W : World L.series) (I : Sector) (S : Shape) (f : ℝ → ℝ)
    (d : D → Demand) (b r k : ℝ) (x : Val W S) : Prop :=
  ∀ j, (d j).eligible f r →
    0 < (d j).score + k ∧ W.Has (q L I S b (d j).height ((d j).score + k)) x

variable [Bose]

/-- To prove an additive property of a value satisfying profile `f`,
it suffices to check on scaled values that are ready (before scaling)
at a single radius. -/
theorem localize (hf : Radial a f) (d : D → Demand)
    (W : World L.series) (I : Sector) (S : Shape) :
    ∀ᶠ b in atBot,
      ∀ (p : Val W S → Prop),
      (∀ x y, p x → p y → p (x + y)) →
      (∀ r, 0 ≤ r → ∀ c k, Score L c k → ∀ x, Ready W I S f d b r k x →
        p (fun i w => sc L S c i (x i w))) →
      ∀ x, W.Has (L.raster I S a f) x → p x := by
  -- Choose a score shift making every score positive.
  have : ∀ᶠ k in (atTop : Filter ℝ), ∀ j, 0 < (d j).score + k := by
    rw [eventually_all]
    exact fun j => (eventually_gt_atTop (-(d j).score)).mono fun _ h => by linarith
  obtain ⟨k, hk, hk'⟩ := ((eventually_gt_atTop 0).and this).exists
  obtain ⟨c, hc⟩ := exists_score L hk
  -- Choose a single query dominating all positive-score demands.
  obtain ⟨h, hh⟩ := Finite.exists_le (fun j => (d j).height)
  have : ∀ᶠ s in 𝓝 (0 : ℝ), ∀ j, 0 < (d j).score → s ≤ (d j).score := by
    rw [eventually_all]
    exact fun j => eventually_imp_distrib_left.mpr fun h => ge_mem_nhds h
  obtain ⟨s, hs, hs'⟩ :=
    ((show ∀ᶠ s in 𝓝[>] (0 : ℝ), 0 < s from self_mem_nhdsWithin).and
      (this.filter_mono nhdsWithin_le_nhds)).exists
  filter_upwards [eventual_transfer_le (I := I) (S := S) (h := h) hf hc hk hs]
    with b hb p add test x hx
  obtain ⟨y, hy, hy'⟩ := World.has_transfer.mp (hx.mono hb)
  -- The residual satisfies every demand eligible at zero.
  let scale (z : Val W S) : Val W S := fun i w => sc L S c i (z i w)
  have hr : p (x - scale y) := by
    rw [raster_line hs] at hy'
    have rd : Ready W I S f d b 0 0 (x - scale y) := by
      intro j e
      have hj : 0 < (d j).score := by simpa [Demand.eligible] using e
      rw [add_zero]
      exact ⟨hj, hy'.mono (q_mono (hh _) hs.le (hs' _ hj))⟩
    simpa [sc] using! test 0 le_rfl 1 0 score_one _ rd
  -- For y itself, use the lattice rule and the tests at all positive radii.
  let good g := ∀ z, W.Has (L.raster I S b g) z → p (scale z)
  suffices good (bend b k f) by
    simpa using add _ _ hr (this y hy)
  have hf' : Radial b (bend b k f) := radial_bend_pos hf hk
  refine lattice_rule hf' good ?_ ?_
    (fun j => line b (d j).height ((d j).score + k)) (fun j => radial_line (hk' j)) ?_
  · exact fun _ hg h hle z hz => h z (hz.mono (raster_mono hg hf' hle))
  · intro u v hu hv u' v' z hz
    rw [← raster_inf hu hv, World.has_inf] at hz
    obtain ⟨w, uw, vw⟩ := hz
    have he : scale (z - w) + scale w = scale z := by
      funext i x
      simp [scale]
    exact he ▸ add _ _ (v' _ vw) (u' _ uw)
  · intro r hr g hg h z hz
    apply test r hr.le c k hc z
    intro j hj
    refine ⟨hk' j, ?_⟩
    rw [← raster_line (hk' j)]
    apply hz.mono
    apply raster_mono (radial_line (hk' j)) hg
    intro x _
    apply h j _ x
    unfold line bend
    apply max_le_max_left
    unfold Demand.eligible at hj
    rw [add_div, ← sub_sub]
    exact sub_le_sub_right (sub_le_comm.mpr ((le_div_iff₀' hr).mpr hj.le)) _

end OAI.NumberTheory.Beal.LocalModel.H
