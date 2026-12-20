module

public import OAI.NumberTheory.HeckeWeil.AR.Sun
public import OAI.NumberTheory.HeckeWeil.AR.Ultra
public import OAI.NumberTheory.HeckeWeil.AR.Cost

/-!
# Ultraproduct of costs

Relax nonnegative costs to the ultralimit space: take at each point
the least possible limiting value, over all representatives. More
precisely, use sublevel sets; the recovery property (realization of
that limit) and lower semicontinuity follow by diagonalization for
countably incomplete U. Used with unaugmented heights; see
`HeightTransfer`.

Also transfer of solar maps.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Schanuel.CAT.UL

open Filter Set OAI.NumberTheory.HeckeWeil.AR
open scoped Topology

section
variable {ι : Type*} (U : Ultrafilter ι)
  {X : ι → Type*} [∀ i, MetricSpace (X i)] (o : ∀ i, X i)
  (g : ∀ i, X i → WithTop ℝ)

/-- Levels at which a is in the ultralimit of the sublevel sets. -/
def levels (a : UL U o) : Set (WithTop ℝ) :=
  {r | a ∈ limSet (fun i => {x | g i x ≤ r})}

/-- Relaxed ultralimit cost. -/
def cost (a : UL U o) : WithTop ℝ :=
  sInf (levels U o g a)

variable {U o g} {a : UL U o} {x : ∀ i, X i}

lemma levels_nonempty : (levels U o g a).Nonempty :=
  ⟨⊤, _, a.lim_rep, .of_forall fun i => (show g i (a.rep i) ≤ ⊤ from le_top)⟩

variable (hg : ∀ i y, 0 ≤ g i y)
include hg

lemma zero_mem_lowerBounds_levels : 0 ∈ lowerBounds (levels U o g a) :=
  fun _ ⟨_, _, h⟩ => let ⟨_, hx⟩ := h.exists; (hg ..).trans hx

lemma levels_bddBelow : BddBelow (levels U o g a) :=
  ⟨0, zero_mem_lowerBounds_levels hg⟩

lemma cost_nonneg (a : UL U o) : 0 ≤ cost U o g a :=
  le_csInf levels_nonempty (fun _ h => zero_mem_lowerBounds_levels hg h)

lemma cost_le_level {r} (h : r ∈ levels U o g a) : cost U o g a ≤ r :=
  csInf_le (levels_bddBelow hg) h

lemma Lim.cost_lower (hx : Lim x a) {r} (h : r < cost U o g a) :
    ∀ᶠ i in (U : Filter ι), r < g i (x i) := by
  simp_rw [← not_le]
  exact Ultrafilter.eventually_not.mpr fun k => h.not_ge (cost_le_level hg ⟨_, hx, k⟩)

lemma Lim.cost_le_of_le (hx : Lim x a) {r : ι → WithTop ℝ} {b}
    (hr : Tendsto r U (𝓝 b)) (le : ∀ᶠ i in (U : Filter ι), g i (x i) ≤ r i) :
    cost U o g a ≤ b :=
  le_of_forall_lt_imp_le_of_dense fun _ ht =>
    ge_of_tendsto hr (((hx.cost_lower hg ht).and le).mono fun _ h => h.1.le.trans h.2)

lemma Lim.cost_le (hx : Lim x a) {b}
    (ht : Tendsto (fun i => g i (x i)) U (𝓝 b)) :
    cost U o g a ≤ b :=
  hx.cost_le_of_le hg ht (.of_forall fun _ => le_rfl)

omit [∀ i, MetricSpace (X i)] in
lemma exists_tendsto_cost (x : ∀ i, X i) :
    ∃ b, Tendsto (fun i => g i (x i)) U (𝓝 b) := by
  obtain ⟨b, _, hb⟩ := (isCompact_Icc (a := (0 : WithTop ℝ)) (b := ⊤)).ultrafilter_le_nhds
    (U.map (fun i => g i (x i))) (le_principal_iff.mpr
      (mem_map.mpr (mem_of_superset univ_mem fun _ _ => ⟨hg .., le_top⟩)))
  exact ⟨_, hb⟩

variable [Free U]

lemma cost_recovery (a : UL U o) :
    ∃ x, Lim x a ∧ Tendsto (fun i => g i (x i)) U (𝓝 (cost U o g a)) := by
  obtain ⟨r, _, hr, h⟩ := exists_seq_tendsto_sInf levels_nonempty (levels_bddBelow (a := a) hg)
  choose x hx hx' using (show ∀ n, ∃ x, Lim x a ∧
    ∀ᶠ i in (U : Filter ι), g i (x i) ≤ r n from h)
  obtain ⟨d, hd, k⟩ := diagonal fun n =>
    (hx' n).and ((a.lim_rep.dist_tendsto_zero (hx n)).eventually_lt_const
      (show 0 < 1 / ((n : ℝ) + 1) by positivity))
  have H : Lim (fun i => x (d i) i) a := a.lim_rep.congr_le
    (tendsto_one_div_add_atTop_nhds_zero_nat.comp hd) (k.mono fun _ hi => hi.2.le)
  exact ⟨_, H, tendsto_order.mpr ⟨fun _ => H.cost_lower hg, fun _ h =>
    (k.and ((hr.comp hd).eventually_lt_const h)).mono fun _ hi =>
      hi.1.1.trans_lt hi.2⟩⟩

lemma cost_lsc : LowerSemicontinuous (cost U o g) := by
  intro a r hr
  obtain ⟨s, hrs, hsa⟩ := exists_between hr
  have haunt : a ∉ limSet (fun i => {x | g i x ≤ s}) :=
    fun h => hsa.not_ge (cost_le_level hg h)
  filter_upwards [(isClosed_limSet _).isOpen_compl.mem_nhds haunt] with b hb
  obtain ⟨x, hx, h⟩ := cost_recovery hg b
  refine hrs.trans_le (le_of_not_gt fun k => hb ⟨_, hx, ?_⟩)
  exact (h.eventually_lt_const k).mono fun _ => le_of_lt

end

section
variable {ι : Type*} {U : Ultrafilter ι}
    {X Y : ι → Type*}

lemma Lim.solar [∀ i, Cone (X i)] [∀ i, Cat (Y i)] {x} {a : Ultra U X}
    (hx : Lim x a) {R : ∀ i, X i → Y i} (h : ∀ i, IsSolar (R i)) :
    Lim (fun i => R i (x i)) (UL.map 0 R a) :=
  hx.map_one _
    (by rw [show (fun i => R i ((0 : ∀ i, X i) i)) = 0 from funext fun i => (h i).zero])
    (.of_forall fun i => (h i).dist_le)

variable (U) [Free U] {R : ∀ i, X i → Y i}

lemma isSolar_map [∀ i, Cone (X i)] [∀ i, Cat (Y i)]
    (h : ∀ i, IsSolar (R i)) :
    IsSolar (map 0 R : Ultra U X → Ultra U Y) where
  size x := unique_real (x.lim_rep.solar h).size x.lim_rep.size fun i => (h i).size _
  dist_le x y := le_of_tendsto_of_tendsto'
    ((x.lim_rep.solar h).dist (y.lim_rep.solar h))
    (x.lim_rep.dist y.lim_rep) fun i => (h i).dist_le ..

lemma axialSolar_map [∀ i, AxialCone (X i)] [∀ i, Axial (Y i)]
    [RateBound U X] [RateBound U Y]
    (h : ∀ i, AxialSolar (R i)) :
    AxialSolar (map 0 R : Ultra U X → Ultra U Y) :=
  let g i := (h i).toIsSolar
  ⟨isSolar_map U g, fun x t => ((x.lim_rep.shiftConst t).solar g).eq
    ((x.lim_rep.solar g).shiftConst t) fun i => (h i).shift ..⟩

omit [Free U] in
lemma mono_map_solar [∀ i, WBTCone (X i)] [∀ i, WBT (Y i)]
    (h : ∀ i, IsSolar (R i)) (m : ∀ i, Monotone (R i)) :
    Monotone (map 0 R : Ultra U X → Ultra U Y) := by
  intro a b hab
  obtain ⟨x, y, hx, hy, hxy⟩ := exists_lim_le hab
  exact (hx.solar h).le' (hy.solar h) fun i => m i (hxy i)

end

end OAI.NumberTheory.Transcendence.Schanuel.CAT.UL
