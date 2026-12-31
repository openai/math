module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Rows.Load
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Rows.Probe

/-!
# Marginal value from row packing

Main argument for the upper bound on the intersection cost.
`step`: finite step in width; compare span quotes through `fit`,
`load`, `probe`.
`rise`: after telescoping and limits, increasing one width
yields at least energy at the opposite slot times the change in width.
`ask_nonneg`: positivity from rising away from a near-boundary corner.
`bound`: cap bound minus quote.

§ Restriction.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Rows

open Set _root_.Filter Function TimeGroup _root_.MeasureTheory
open scoped NNReal ENNReal Topology

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [MeasurableSpace G] [BorelSpace G] [CompactSpace G]
variable {S : Space} {T : Stage G ℝ S}

namespace Desk

variable [T2Space G] [SecondCountableTopology G] (b : Desk T)
  {f g k : Profile G} (hf : Fuel T f) (hg : Fuel T g)
  {x y i α p d e : ℝ}

include hf hg

/-- One step. The small increment in ambient row width makes
the quote go up. -/
lemma step (hx : 0 < x) (hy : 0 < y)
    (hd : f.mass + x ≤ d) (he : g.mass + y < e)
    {L u : ℝ} {P P' : Panel T} {a}
    (hp : P.At i L L) (hp' : P'.At i (L-x) (L-y))
    (ha : Arrow P P' a) (fl : (T.gauge i).Flat a) (hk : P.band k ≤ a.ker)
    (hu : 0 < u) (dl : d+u ≤ L) (el : e < L)
    {N : ℕ} (full : N*u = L) (sell : Selling P i f p u)
    (hα : 0 ≤ α) :
    b.ask i f g k (p + g.moment) d e + u * rate T g x y α L ≤
      b.ask i f g k (p + g.moment) (d+u) e := by
  have d₀ : 0 ≤ d := (add_nonneg f.mass_nonneg hx.le).trans hd
  have small : u ≤ L := (le_add_of_nonneg_left d₀).trans dl
  have hl := hu.trans_le small
  have npos : (0:ℝ) < N := pos_of_mul_pos_left (full.symm ▸ hl) hu.le
  obtain ⟨A, fa, ma⟩ := exists_fresh (G := G) (sub_nonneg.mpr dl) i
  let gain := g.moment * L + rate T g x y α L
  let F (v : ℝ) := b.ask i f g k (p + g.moment) v e
  let limit := N * (F (d+u) - F d + g.moment * (u*L))
  have approx (q : ℝ) (hq : q < g.moment) :
      L * gain ≤ limit + (g.moment - q) * P'.box.rk := by
    obtain ⟨Y,fy,my,clear⟩ := b.clear hp'.fresh hg.jordan hq (sub_pos.mpr el)
    have fit := b.fit ha hf hg hk hp sell
      (d := d+u) (by linarith only [hx,hd,hu]) (by linarith only [he,hy] : g.mass < e)
      small (by rw [hp'.left]; linear_combination hd) fa fy ma my
    rw [add_sub_cancel_right] at fit
    obtain ⟨Z,hz,pz,higher,lower,cost⟩ :=
      b.load hp.fresh g.moment_nonneg (ha.hom.rel.rev.has_image _) hu.le
        fit (full.trans hp.left.symm)
    refine le_trans ?_ (add_le_add_left cost _)
    refine b.probe ha fl hx.le hy.le hp hp' hg hq fy clear ?_ ?_ hz pz lower
      ((ha.hom.image_le_iff hz (b.has_den ..)).mpr higher) hα
    · linear_combination hd + dl + f.mass_nonneg + hu.le
    · rw [my]
      linear_combination he
  have lim : L*gain ≤ limit := by
    have trend : Continuous fun q => limit + (g.moment-q)*P'.box.rk := by fun_prop
    have := ge_of_tendsto (trend.continuousWithinAt (x := g.moment) (s := Iio g.moment))
      (eventually_mem_nhdsWithin.mono approx)
    simpa using this
  apply le_of_mul_le_mul_left _ npos
  change (N : ℝ) * (F d + _) ≤ N * F (d+u)
  dsimp only [limit,gain] at lim
  linear_combination lim + (g.moment*L + rate T g x y α L) * full

variable (hw : Wide T.slots.number k x y)
  (hd : f.mass + x ≤ d) (he : g.mass + y < e) {D : ℝ}
include hw hd he

lemma steps (i) (hdD : d < D)
    (price : p < f.moment) (hα : 0 ≤ α)
    {L} (dl : D < L) (el : e < L)
    {M : ℕ} (mult : M * (D-d) = L) :
    b.ask i f g k (p + g.moment) d e + (D-d) * rate T g x y α L ≤
      b.ask i f g k (p + g.moment) D e := by
  have hx : x < L := ((le_add_of_nonneg_left f.mass_nonneg).trans hd).trans_lt
    (hdD.trans dl)
  have hy : y < L := (le_add_of_nonneg_left g.mass_nonneg).trans_lt (he.trans el)
  obtain ⟨P,P',a,ha,ker,hp,hp',fl⟩ := b.sections hw hx hy i
  obtain ⟨n,u,hu,nu,sell⟩ := b.split hp.fresh hf.jordan price (sub_pos.mpr hdD)
  have full : ((M*n:ℕ):ℝ)*u = L := by rw [Nat.cast_mul, mul_assoc,nu,mult]
  let F (v : ℝ) := b.ask i f g k (p + g.moment) v e
  let r := rate T g x y α L
  suffices ∀ m : ℕ, d + m*u ≤ L → F d + (m*u)*r ≤ F (d + m*u) by
    simpa only [nu,add_sub_cancel] using this n (by simpa [nu] using dl.le)
  intro m
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Nat.cast_succ,add_mul,one_mul, ← add_assoc, add_mul, ← add_assoc]
    intro le
    exact le_trans (add_le_add_left (ih ((le_add_of_nonneg_right hu.le).trans le)) _)
      (b.step hf hg hw.1 hw.2.1 (hd.trans (le_add_of_nonneg_right (by positivity)))
        he hp hp' ha fl ker hu le el full sell hα)

/-- Remove the finite-step parameters. -/
lemma rise (i) (hdD : d ≤ D) :
    b.ask i f g k (f.moment + g.moment) d e + (D-d) * energy T g ≤
      b.ask i f g k (f.moment + g.moment) D e := by
  rcases hdD.eq_or_lt with rfl|lt
  · simp
  have Ask (v) :
      Tendsto (fun α => b.ask i f g k (f.moment - α + g.moment) v e)
        (𝓝[>] 0) (𝓝 (b.ask i f g k (f.moment + g.moment) v e)) := by
    apply (b.ask_cont ..).continuousAt.tendsto.comp
    simpa using ((tendsto_const_nhds (x := f.moment)).sub
      (tendsto_nhdsWithin_of_tendsto_nhds tendsto_id :
        Tendsto (fun a : ℝ => a) (𝓝[>] 0) (𝓝 0))).add_const g.moment
  have E : Tendsto (fun α => energy T g - α*(x+y)) (𝓝[>] 0) (𝓝 (energy T g)) := by
    have h : Continuous (fun α => energy T g - α*(x+y)) := by fun_prop
    simpa [ContinuousWithinAt] using h.continuousWithinAt (x := 0) (s := Ioi 0)
  apply le_of_tendsto_of_tendsto ((Ask d).add (E.const_mul _)) (Ask D)
  filter_upwards [self_mem_nhdsWithin] with α hα
  change 0 < α at hα
  have high : g.moment < g.moment + α := lt_add_of_pos_right _ hα
  have exc : Tendsto (excess T.slots.number g (g.moment+α)) atTop (𝓝 (energy T g)) := by
    refine Tendsto.congr' ?_ ((ENNReal.tendsto_toReal hg.fin).comp
      (b.pr.seams.market.tendsto_intercept_left b.tail hg.jordan high))
    filter_upwards [eventually_ge_atTop g.mass] with L h
    exact ENNReal.toReal_ofReal (b.pr.seams.market.excess_nonneg hg.jordan high.le h)
  have L : Tendsto (fun M : ℕ => (M:ℝ)*(D-d)) atTop atTop :=
    tendsto_natCast_atTop_atTop.atTop_mul_const (sub_pos.mpr lt)
  have gain : Tendsto (fun M : ℕ => rate T g x y α (M*(D-d))) atTop
      (𝓝 (energy T g - α*(x+y))) := (exc.comp L).sub_const _
  apply le_of_tendsto (tendsto_const_nhds.add (gain.const_mul _))
  filter_upwards [L.eventually (eventually_gt_atTop D), L.eventually (eventually_gt_atTop e)]
    with M h₁ h₂
  exact b.steps hf hg hw hd he i lt (sub_lt_self _ hα) hα.le h₁ h₂ rfl

end Desk

lemma closer_corner {N : Profile G → ℝ → ℝ → ℝ} (m : Market N)
    {k x y} (hw : Wide N k x y) :
    ∀ᶠ δ in 𝓝[>] (0:ℝ), ∃ z ≤ x, Wide N k z y ∧ z*y - N k z y = δ := by
  have lip : LipschitzWith (⟨y,hw.right.le⟩ : ℝ≥0) (fun z => N k z y) := by
    apply LipschitzWith.of_dist_le_mul
    intro u v
    wlog h : v ≤ u generalizing u v
    · rw [dist_comm _ (N k v y), dist_comm u v]
      exact this _ _ (le_of_not_ge h)
    rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr (m.mono_left _ h y)),
      Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr h)]
    rw [mul_comm]
    simpa only [max_eq_left hw.right.le] using! m.lip_left k h y
  have c : Continuous (fun z => z*y - N k z y) :=
    (continuous_id.mul continuous_const).sub lip.continuous
  filter_upwards [Ioc_mem_nhdsGT (sub_pos.mpr hw.lt)] with δ hδ
  have n := m.nonneg k 0 y
  have lo : 0*y - N k 0 y < δ := by
    rw [zero_mul]
    exact (sub_nonpos_of_le n).trans_lt hδ.1
  obtain ⟨z,⟨hz,zx⟩,eq⟩ := intermediate_value_Icc hw.left.le c.continuousOn ⟨lo.le,hδ.2⟩
  change z*y - N k z y = δ at eq
  rcases hz.eq_or_lt with rfl|hz
  · exact (lo.ne eq).elim
  · exact ⟨z,zx,⟨hz,hw.right, sub_pos.mp (eq.symm ▸ hδ.1)⟩,eq⟩

namespace Desk

variable [T2Space G] [SecondCountableTopology G] (b : Desk T)
  {f g k : Profile G} (hf : Fuel T f) (hg : Fuel T g)
  {x y d e : ℝ} (hw : Wide T.slots.number k x y)
include hf hg hw

lemma moves (hd : f.mass + x ≤ d) (he : g.mass + y ≤ e) (i) :
    b.ask i f g k (f.moment + g.moment) (f.mass+x) (g.mass+y) +
      (d-(f.mass+x))*energy T g + (e-(g.mass+y))*energy T f ≤
      b.ask i f g k (f.moment + g.moment) d e := by
  obtain ⟨x',hx,y',hy,w⟩ := b.pr.seams.market.wide_small hw
  have hx' : f.mass + x' < f.mass + x := by gcongr
  have hy' : g.mass + y' < g.mass + y := by gcongr
  have h := b.rise hg hf (b.pr.seams.market.wide_dual w)
    hy'.le (hx'.trans_le hd) i he
  rw [add_comm g.moment, b.ask_swap, b.ask_swap] at h
  exact le_trans (add_le_add_left (b.rise hf hg w hx'.le hy' i hd) _) h

lemma ask_nonneg (i) :
    0 ≤ b.ask i f g k (f.moment + g.moment) (f.mass+x) (g.mass+y) := by
  have lim : Tendsto (fun δ => -((f.moment + g.moment)*δ)) (𝓝[>] 0) (𝓝 0) := by
    simpa using ((tendsto_nhdsWithin_of_tendsto_nhds tendsto_id :
      Tendsto (fun a : ℝ => a) (𝓝[>] 0) (𝓝 0)).const_mul (f.moment + g.moment)).neg
  apply le_of_tendsto lim
  filter_upwards [closer_corner b.pr.seams.market hw] with δ data
  obtain ⟨z,hz,w,eq⟩ := data
  have floor := b.ask_floor (show f.mass ≤ f.mass+z by simpa using w.left.le)
    (show g.mass ≤ g.mass+y by simpa using w.right.le) i k (f.moment+g.moment)
  rw [add_sub_cancel_left,add_sub_cancel_left, eq] at floor
  have le : f.mass + z ≤ f.mass + x := by gcongr
  have move := b.moves hf hg w le le_rfl i
  rw [sub_self,zero_mul,add_zero] at move
  exact floor.trans ((le_add_of_nonneg_right
    (mul_nonneg (sub_nonneg.mpr le) (energy_nonneg ..))).trans move)

omit hf hg hw in
theorem bound (f g : Profile G) (jf : f.Jordan) (jg : g.Jordan) :
    Bound T.slots.number f g (b.table f g) := by
  intro ff fg i k d e x y w hx hy
  have tf : Fuel T f := ⟨jf,ff⟩
  have tg : Fuel T g := ⟨jg,fg⟩
  obtain ⟨P,hp⟩ := b.panel i d e
  refine (b.cap hp tf tg (sub_pos.mp (w.left.trans_le hx))
    (sub_pos.mp (w.right.trans_le hy)) k).2.trans (ENNReal.ofReal_le_ofReal ?_)
  have hd : f.mass + x ≤ d := by linear_combination hx
  have he : g.mass + y ≤ e := by linear_combination hy
  rw [show (intercept T.slots.number f).toReal = energy T f from rfl,
    show (intercept T.slots.number g).toReal = energy T g from rfl]
  linear_combination b.moves tf tg w hd he i + b.ask_nonneg tf tg w i

end Desk

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Rows
