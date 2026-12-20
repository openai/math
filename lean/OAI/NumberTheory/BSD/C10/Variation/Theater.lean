module

public import OAI.NumberTheory.BSD.C10.Variation.Ledger
public import OAI.NumberTheory.BSD.C10.Variation.Secant
public import OAI.NumberTheory.BSD.Prob.Crop.Basic
public import OAI.NumberTheory.BSD.Prob.Degree.RegularUSC
public import OAI.NumberTheory.BSD.Prob.Penalty.Endpoint
import OAI.NumberTheory.BSD.C09.Quaternion.Basic
import OAI.NumberTheory.RankCircuits.Cash

@[expose] public section
noncomputable section

open OAI.NumberTheory.HeckeWeil.AR Filter Set Topology
open scoped Matrix Matrix.Norms.Frobenius RealInnerProductSpace

namespace OAI.NumberTheory.BSD.C10.Var

open DualVariation Penalty

variable {ι : Type} [Fintype ι] {L M : Type*} [RankLat L] [RankLat M]

structure Surface (ι : Type) (L : Type*) where
  region : Set (QHerm ι)
  α : Pad L → L
  ρ : Pad L → QHerm ι → ℝ
  V : Penalty (Pad L) → Point ι → ℝ
  VR : ℝ → Penalty (Pad L) → Point ι → ℝ

variable (a : ℝ) (G : QHerm ι) (m : QHerm ι → ℝ)
    (D : QDegree ι L) (W : QCol ι → ℝ → Penalty L → ℝ)
    (i : L → M) (Y : QHerm ι) (E : Degree M) (s : Surface ι L)

namespace Surface

/-- A common cut at covariance zero controlling this pressure
step at `p`: rank, all reward overlaps, and right derivative.
The ambient vertical degree `E` is scalar for the chosen test `Y`. -/
def HasShadow (d : Ticket ι L) (R : ℝ) (p : Point ι) (v : QCol ι) : Prop :=
  let Δ := d.change (s.VR R)
  ∃ U, E.reg U ∧ Δ d.B p = d.ℓ * (len U - s.ρ d.A p.1) ∧
    (∀ C ∈ Icc d.A d.B, Δ C p ≤ d.ℓ * (len (U ⊓ i (s.α C)) - s.ρ d.A p.1)) ∧
    AtMost (fun t =>
      let q := p + t • ray a Y v
      (Δ d.B q + d.ℓ * s.ρ d.A q.1 - (Δ d.B p + d.ℓ * s.ρ d.A p.1)) / t)
      (𝓝[>] 0) (d.ℓ * E.d U)

structure Good : Prop where
  near : s.region ∈ 𝓝[≥] 0
  reg C : D.reg (s.α C)
  read C : s.ρ C 0 = len (i (s.α C))
  lip C : RadLip (s.ρ C)
  cont C : ContinuousOn (s.ρ C) s.region
  contV P : ContinuousOn (s.V P) (tube s.region)
  widthV P : LipWidth (s.V P) s.region
  eqv P P' : (∀ g, P.sum g = P'.sum g) →
    EqOn (s.V P) (s.V P') (tube s.region)
  originV P x t : s.V P (0,x,t-G.eval x) = W x t (P.push s.α)
  endV (b : ℝ) : 0 < b → ∀ p ∈ tube s.region,
    0 < p.2.2 → p.2.2 < 2*b - a * ‖p.2.1‖^2 →
    s.V (one (2*b) ⊤) p - s.V (one (2*b) ⊥) p = terminal m p
  contR R P : 0 < R → ContinuousOn (s.VR R P) (tube s.region)
  tendstoR P : ∀ p ∈ tube s.region,
    Tendsto (fun q => s.VR q.1 P q.2) (atTop ×ˢ 𝓝[tube s.region] p) (𝓝 (s.V P p))
  shadow (d : Ticket ι L) : d.A ≤ d.B → 0 < d.ℓ →
    ∀ R, 0 < R → ∀ p ∈ tube s.region, p.1.PD → ∀ v,
      s.HasShadow a i Y E d R p v

end Surface

/-- Net of good surfaces, recovering regular cuts along with
their degrees. The net can depend on the PSD test. -/
structure Theater (l : Filter (Surface ι L)) : Prop where
  usc : E.RegularUSC
  nonneg : 0 ≤ Y
  crop : E.Crops i (D.scalar Y nonneg) (-⟪G,Y⟫)
  ne : NeBot l
  good : ∀ᶠ s in l, s.Good a G m D W i Y E
  approx C : D.reg (melt C) →
    Tendsto (fun s => s.α C) l (𝓝 (melt C))
  recover C : D.reg (melt C) →
    Tendsto (fun s => effective (s.ρ C) Y) l (𝓝 (E.d (i (melt C))))

variable (d : Ticket ι L)

namespace Ticket

/-- Raw width in the price bound, absorbing the rewards. -/
def threshold : ℝ := d.f + d.r.mass + -⟪G,Y⟫

/-- The raw vertical price with endpoint penalties of size `H`.
Evaluates rewards at locations `f C`, relative to rank `z`. -/
def rawPrice (f : Pad L → M) (H z : ℝ) : ℝ :=
  let t := d.threshold G Y + H
  E.pressure t ((pairPen d.r d.A d.B H).push f) - t*z

def reward {X : Type*} (V : Penalty (Pad L) → X → ℝ) (p : X) : ℝ :=
  d.f * d.change V d.B p + d.r.sum (fun C => d.change V C p)

end Ticket

variable {a G m D W i Y E s d} {μ : Sampler (Probe ι)} {H : ℝ}

private theorem paid (ok : d.Ok a D Y μ)
    (F : Pad L → M) (hH : 0 ≤ H) (z : ℝ)
    (δ : Pad L → ℝ) (zero : δ d.A = 0)
    {U : M} (reg : E.reg U)
    (hb : δ d.B = d.ℓ * (len U - z))
    (hs : ∀ C ∈ Icc d.A d.B, δ C ≤ d.ℓ * (len (U ⊓ F C) - z)) :
    d.ℓ * E.d U ≤ d.ℓ * d.rawPrice G Y E F H z -
      (d.f * δ d.B + d.r.sum δ - ⟪G,Y⟫ * δ d.B) := by
  let p := pairPen d.r d.A d.B H
  have hp : ∀ C ∈ p, C ∈ Icc d.A d.B := by
    intro C hC
    rcases (mem_pairPen ..).mp hC with h|rfl|rfl
    · exact ok.range _ h
    · exact ⟨le_rfl, ok.le⟩
    · exact ⟨ok.le, le_rfl⟩
  have hsum : p.sum δ ≤ d.ℓ * (p.mass * (len U - z) - (p.push F).cost U) := by
    rw [push_cost, ← sum_const, ← sum_sub, ← sum_mul']
    apply p.sum_mono
    intro C hC
    rw [gap_eq]
    exact (hs C (hp C hC)).trans_eq (by ring)
  have e : p.sum δ = d.r.sum δ + H * δ d.B := by
    simp [p, pairPen, zero, max_eq_left hH]
  have e' : p.mass = d.r.mass + (H+H) := by
    simp [p, pairPen, max_eq_left hH]
  rw [e, e', hb] at hsum
  have h := mul_le_mul_of_nonneg_left
    (E.le_pressure reg (d.threshold G Y + H) (p.push F)) ok.pos.le
  rw [hb]
  simp only [Ticket.rawPrice, Ticket.threshold] at h ⊢
  cash only [hsum, h]

namespace Surface.Good

variable (g : s.Good a G m D W i Y E) (ok : d.Ok a D Y μ)
include g ok

private theorem secant_on (hH : 0 ≤ H)
    {u : Set (QHerm ι)} (hu : u ⊆ s.region) (hp : u ⊆ pdCone)
    {k : ℝ} (hk : ∀ Z ∈ u, d.ℓ * d.rawPrice G Y E (i ∘ s.α) H (s.ρ d.A Z) ≤ k) :
    StepSecant a G Y (d.change s.V d.B) (d.reward s.V)
      (fun Z => d.ℓ * s.ρ d.A Z) k u := by
  have hu' : tube u ⊆ tube s.region := preimage_mono hu
  have hc (C : Pad L) (p) (hp : p ∈ tube u) :
      Tendsto (fun q => d.change (s.VR q.1) C q.2)
        (atTop ×ˢ 𝓝[tube u] p) (𝓝 (d.change s.V C p)) :=
    ((g.tendstoR _ p (hu' hp)).sub (g.tendstoR _ p (hu' hp))).mono_left
      (Filter.prod_mono_right _ (nhdsWithin_mono p hu'))
  refine .limit (Δ' := fun R => d.change (s.VR R) d.B)
    (R' := fun R => d.reward (s.VR R)) (hc _) ?_ ?_
  · intro p hp
    exact ((hc _ p hp).const_mul _).add (d.r.tendsto_sum fun _ _ => hc _ p hp)
  filter_upwards [eventually_gt_atTop 0] with R hr
  refine .ofDini (((g.contR R _ hr).sub (g.contR R _ hr)).mono hu')
    (continuousOn_const.mul ((g.cont _).mono hu)) ?_
  intro p hz v
  obtain ⟨U,hU,hb,hc,hd⟩ := g.shadow d ok.le ok.pos R hr p (hu hz) (hp hz) v
  exact hd.mono ((paid ok (i ∘ s.α) hH (s.ρ d.A p.1)
    (fun C => d.change (s.VR R) C p) (sub_self _) hU hb hc).trans
    (sub_le_sub_right (hk _ hz) _))

end Surface.Good

private theorem through {X T : Type*} (L : SFunc X) (p : Penalty T)
    (f : T → X → ℝ) :
    L (fun x => p.sum (fun t => f t x)) = p.sum (fun t => L (f t)) := by
  simp only [sum_eq_sum_idx, SFunc.sum, SFunc.const_mul]

def readout (G : QHerm ι) (b : ℝ) (s : Surface ι L)
    (p : Penalty (Pad L)) (w : Probe ι) : ℝ :=
  s.V p (origin G b (0,w))

theorem Surface.Good.step (g : s.Good a G m D W i Y E) (ha : a ≠ 0)
    (ok : d.Ok a D Y μ) (b) (hH : 0 ≤ H) :
    AtMost (flux a G Y b μ (d.change s.V d.B)) limTH
      (d.ℓ * d.rawPrice G Y E (i ∘ s.α) H (len (i (s.α d.A))) -
        d.ℓ * effective (s.ρ d.A) Y -
        (d.price a Y μ (readout G b s) + d.ℓ * d.k)) := by
  rw [← g.read]
  let k := fun Z => d.ℓ * d.rawPrice G Y E (i ∘ s.α) H (s.ρ d.A Z)
  apply AtMost.of_eps
  intro ε hε
  let u := (s.region ∩ pdCone) ∩ {Z | k Z < k 0 + ε}
  have hu : u ∈ 𝓝[pdCone] 0 := by
    have hc : ContinuousOn k s.region :=
      continuousOn_const.mul (continuousOn_const.sub (continuousOn_const.mul (g.cont _)))
    have ht := (hc 0 (mem_of_mem_nhdsWithin le_rfl g.near)).tendsto
    have hs := pd_nhds_le g.near
    exact inter_mem (inter_mem hs self_mem_nhdsWithin) ((ht.mono_left
      (le_inf nhdsWithin_le_nhds (le_principal_iff.mpr hs)))
      (gt_mem_nhds (lt_add_of_pos_right _ hε)))
  have hs := g.secant_on ok hH (u := u) (fun _ h => h.1.1) (fun _ h => h.1.2)
    (k := k 0 + ε) (fun _ h => le_of_lt h.2)
  have hc (C) : ContinuousOn (d.change s.V C) (tube s.region) :=
    (g.contV _).sub (g.contV _)
  have hr : ContinuousOn (d.reward s.V) (tube s.region) :=
    (continuousOn_const.mul (hc _)).add fun p hp =>
      d.r.tendsto_sum (fun _ _ => hc _ p hp)
  have hd := (g.lip d.A).tendsto Y |>.const_mul d.ℓ
  simp only [← SFunc.const_mul] at hd
  refine (hs.flux_bound ha g.near (hc _) hr (continuousOn_const.mul (g.cont _))
    ((g.widthV _).sub (g.widthV _)) hu hd b ok.der).mono (le_of_eq ?_)
  unfold Ticket.reward
  rw [SFunc.add, SFunc.const_mul, through μ.mean d.r
    (fun C w => d.change s.V C (origin G b (0,w)))]
  rw [Ticket.price, sub_add_cancel]
  -- unify readout changes
  rw [← sub_add_eq_sub_sub, add_sub_right_comm (k 0), add_sub_right_comm]
  rfl

private theorem dist_pressure {T : Type*} (p : Penalty T)
    (j : L → M) (gj : ∀ x y, gap (j x) (j y) = gap x y)
    (f g : T → L) (t : ℝ) :
    dist (E.pressure t (p.push (fun x => j (f x))))
        (E.pressure t (p.push (fun x => j (g x)))) ≤
      p.sum (fun x => dist (f x) (g x)) := by
  rw [Real.dist_eq, abs_sub_le_iff]
  constructor
  · refine (E.pressureAx.move_push ..).trans (p.sum_mono fun x _ => ?_)
    rw [← gap_eq, gj, dist_eq_d1]
    exact gap_le_d1 ..
  · refine (E.pressureAx.move_push ..).trans (p.sum_mono fun x _ => ?_)
    rw [← gap_eq, gj, dist_comm, dist_eq_d1]
    exact gap_le_d1 ..

namespace Theater

variable {l : Filter (Surface ι L)} (h : Theater a G m D W i Y E l)
include h

private theorem sum_dist {p} (hp : Reg D p) :
    Tendsto (fun s => p.sum (fun x => dist (s.α x) (melt x))) l (𝓝 0) := by
  rw [← p.sum_zero]
  exact p.tendsto_sum fun x hx => tendsto_iff_dist_tendsto_zero.mp (h.approx x (hp _ hx))

private theorem limit_raw (ok : d.Ok a D Y μ) (H : ℝ) :
    Tendsto (fun s => d.rawPrice G Y E (i ∘ s.α) H (len (i (s.α d.A)))) l
      (𝓝 (d.rawPrice G Y E (i ∘ melt) H (len (i (melt d.A))))) := by
  refine Tendsto.sub (tendsto_iff_dist_tendsto_zero.mpr ?_)
    (tendsto_const_nhds.mul (((continuous_len.comp h.crop.continuous).tendsto _).comp
      (h.approx d.A ok.left)))
  have hp : Reg D (pairPen d.r d.A d.B H) := by
    simp [pairPen, ok.left, ok.right, ok.reward]
  exact squeeze_zero (fun _ => dist_nonneg)
    (fun s => dist_pressure _ i h.crop.gap_eq s.α melt _) (h.sum_dist hp)

private theorem limit_readout (box : BoxField a D W) (b : ℝ) {p} (hp : Reg D p)
    {T : SFunc (Probe ι)} {K} (bt : T.Bound K) :
    Tendsto (fun s => T (readout G b s p)) l (𝓝 (T (desk W b p))) := by
  apply bt.tendsto
  refine Metric.tendstoUniformlyOn_iff.mpr fun ε he => ?_
  filter_upwards [h.good, (h.sum_dist hp).eventually (gt_mem_nhds he)] with s hs hd w _
  obtain ⟨N,_,j,r,hr⟩ := box.horizontal w.1
  have gj (x y) : gap (j x) (j y) = gap x y := by
    rw [gap_eq, gap_eq, ← hr.embed.inf, hr.len_eq, hr.len_eq]
  rw [dist_comm, desk, readout, origin, raw, hs.originV,
    ← hr.pressure, ← hr.pressure, push_push, push_push]
  · exact (dist_pressure _ j gj s.α melt _).trans_lt hd
  · intro x hx
    obtain ⟨_,hy,rfl⟩ := (mem_push ..).mp hx
    exact hp _ hy
  · intro x hx
    obtain ⟨_,_,rfl⟩ := (mem_push ..).mp hx
    exact hs.reg _

private theorem limit_price (box : BoxField a D W) (ok : d.Ok a D Y μ) (b : ℝ) :
    Tendsto (fun s => d.price a Y μ (readout G b s)) l
      (𝓝 (d.price a Y μ (desk W b))) := by
  have claim {C} (hc : D.reg (melt C))
      {T : SFunc (Probe ι)} (bt : T.Bound μ.supp) :
      Tendsto (fun s => T (d.change (readout G b s) C)) l
        (𝓝 (T (d.change (desk W b) C))) := by
    unfold Ticket.change
    simp only [SFunc.sub]
    exact (h.limit_readout box b (by simp [Ticket.atLabel, hc, ok.fixed]) bt).sub
      (h.limit_readout box b (by simp [Ticket.atLabel, ok.left, ok.fixed]) bt)
  exact ((((claim ok.right μ.bound).const_mul _).add
    (d.r.tendsto_sum fun C hc => claim (ok.reward C hc) μ.bound)).add
    (claim ok.right (μ.bound_D _))).sub_const _

/-- True endpoint estimate on raw prices by the bid bound. -/
private theorem raw_bound (ok : d.Ok a D Y μ) :
    AtMost (fun H => d.rawPrice G Y E (i ∘ melt) H (len (i (melt d.A)))) atTop
      (E.d (i (melt d.A)) + d.k) := by
  let A := melt d.A
  let B := melt d.B
  have ab : A ≤ B := monotone_melt ok.le
  let p := d.r.push melt
  have zero : p.cost A = 0 := p.cost_eq_zero fun _ hx => by
    obtain ⟨C,hc,rfl⟩ := (mem_push ..).mp hx
    exact monotone_melt (ok.range C hc).1
  have bound : E.pressureBetween (i A) (i B) (d.threshold G Y) (p.push i) ≤ d.k := by
    rw [Ticket.threshold, ← h.crop.pressureBetween ok.left]
    refine Degree.pressureBetween_le _ ok.left ab fun U hu hlo hhi => ?_
    have hs : d.r.sum (fun C => len (U ⊓ melt C) - len A) =
        d.r.mass * (len U - len A) - p.cost U := by
      rw [show p.cost U = _ from push_cost d.r melt U, ← sum_const, ← sum_sub]
      exact d.r.sum_congr fun _ _ => by rw [gap_eq]; ring
    have hb := ok.bid U ⟨hlo,hhi⟩ hu
    rw [hs, inner_sub_left] at hb
    rw [QDegree.d_scalar, QDegree.d_scalar, zero]
    cash only [hb]
  have ra := h.crop.reg ok.left
  have rb := h.crop.reg ok.right
  have ht := E.tendsto_nudge ra (h.crop.mono ab) rb (h.usc _ ra) (h.usc _ rb)
    (d.threshold G Y) (p.push i)
  refine ((AtMost.of_tendsto (ht.const_add (E.d (i A)))).mono
    (add_le_add_right bound _)).congr (Eventually.of_forall fun H => ?_)
  unfold Degree.nudge Ticket.rawPrice
  rw [h.crop.cost_eq, zero]
  simp only [push_pairPen, p, push_push, Function.comp_def, A, B]
  ring

def potential (a : ℝ) (G Y : QHerm ι) (μ : Sampler (Probe ι)) (b : ℝ)
    (P : Penalty (Pad L)) (j : Surface ι L × (ℝ × ℝ)) : ℝ :=
  flux a G Y b μ (j.1.V P) j.2

theorem step (box : BoxField a D W) (ok : d.Ok a D Y μ) (b : ℝ) :
    Say (l.curry limTH) (potential a G Y μ b)
      (d.atLabel d.A) (d.atLabel d.B) (d.price a Y μ (desk W b)) := by
  let c := d.price a Y μ (desk W b)
  let z := E.d (i (melt d.A))
  intro r hr
  have hcost : d.ℓ * (z + d.k) < r + d.ℓ * z + (c + d.ℓ*d.k) := by
    change -c < r at hr
    cash only [hr]
  obtain ⟨H,hH,hk⟩ := ((eventually_ge_atTop 0).and
    ((h.raw_bound ok).const_mul ok.pos.le hcost)).exists
  have ht := (((h.limit_raw ok H).const_mul d.ℓ).sub
    ((h.recover _ ok.left).const_mul d.ℓ)).sub
    ((h.limit_price box ok b).add_const (d.ℓ*d.k))
  apply eventually_curry_iff.mpr
  filter_upwards [h.good, ht.eventually (gt_mem_nhds (a := r) (by cash only [hk]))]
    with s gs hs
  filter_upwards [gs.step box.pos.ne' ok b hH hs] with j hj
  rw [potential, potential, ← flux_sub]
  exact hj

open QHerm

theorem ledger (box : BoxField a D W) (hm : GoodRank m)
    (dm : ∀ X, fderiv ℝ m 0 X = m 0 * ⟪G,X⟫) (μ : Sampler (Probe ι)) :
    ∀ᶠ b in atTop,
      Ledger a D W Y μ b (l.curry limTH) (potential a G Y μ b)
        (generalized m - m 0 • contract a G) := by
  obtain ⟨r,hr⟩ := (μ.compact.image
    (by fun_prop : Continuous (fun w : Probe ι =>
      max (G.eval w.1 - w.2) (a * ‖w.1‖^2 + w.2 - G.eval w.1)))).bddAbove
  filter_upwards [eventually_gt_atTop 0, eventually_gt_atTop r] with b hb hr'
  let U : Set (Probe ι) := {w | 0 < w.2 ∧ w.2 < 2*b - a * ‖w.1‖^2}
  have op : IsOpen U := (isOpen_lt continuous_const continuous_snd).inter
    (isOpen_lt continuous_snd (by fun_prop))
  have maps : MapsTo (raw G b) μ.supp U := by
    intro w hw
    obtain ⟨h1,h2⟩ := max_lt_iff.mp ((hr ⟨w,hw,rfl⟩).trans_lt hr')
    simp only [U, mem_ofPred, raw]
    exact ⟨by cash only [h1], by cash only [h2]⟩
  have := h.ne
  refine ⟨curry_neBot .., ?_, fun _ ok => h.step box ok b, ?_⟩
  · intro P P' he
    apply eventually_curry_iff.mpr
    filter_upwards [h.good] with s gs
    change flux a G Y b μ (s.V P) =ᶠ[limTH] flux a G Y b μ (s.V P')
    apply flux_congr a G Y b μ op maps
    filter_upwards [pd_nhds_le gs.near] with Z hz w _
    exact gs.eqv _ _ he (x := (Z,w)) hz
  · apply tendsto_curry tendsto_const_nhds
    filter_upwards [h.good] with s gs
    simp only [potential, ← flux_sub]
    apply (tendsto_flux a G Y b μ hm dm).congr'
    apply flux_congr a G Y b μ op maps
    filter_upwards [pd_nhds_le gs.near] with Z hz w hw
    exact (gs.endV b hb (Z,w) hz hw.1 hw.2).symm

omit h in
theorem dual (box : BoxField a D W) (hm : GoodRank m)
    (dm : ∀ X, fderiv ℝ m 0 X = m 0 * ⟪G,X⟫)
    (many : ∀ Y, 0 ≤ Y → ∃ E l, Theater a G m D W i Y E l) :
    DualVariation a D W (generalized m - m 0 • contract a G) := by
  refine Ledger.dual box fun Y hY μ => ?_
  obtain ⟨_,_,h⟩ := many Y hY
  exact (h.ledger box hm dm μ).mono fun _ hb => ⟨_,_,_,hb⟩

end Theater
end OAI.NumberTheory.BSD.C10.Var
