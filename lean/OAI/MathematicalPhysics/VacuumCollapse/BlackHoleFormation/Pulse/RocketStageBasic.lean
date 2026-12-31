module

public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.RocketStage
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.Block.Ease
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.Cargo.Good
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.Edge.Front
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.Edge.CellAPI

/-!
# Stage transitions
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse

set_option autoImplicit false
@[expose] public section
noncomputable section

/-! ## Lemmas on stages -/

section
open Set Filter AP AP.Scri Block Edge
open scoped ContDiff Topology SmoothBranching.FastInstances SmoothBranching.FastInstances.Normed

theorem Cargo.Composed.bill_eq {c : Cargo} (h : c.Composed) :
    c.face.bill = c.inlet.bill := by
  funext u
  rw [h.bill]
  exact Prod.ext rfl (Prod.ext rfl (h.left u))

namespace Block.Cue.IsAffine
variable {d e : Cue Param}

theorem of_const (h : ∀ b y, d.S (b, y) = d.S (0, y)) : d.IsAffine := by
  intro b y z
  rw [h b, h 1, sub_self, mul_zero, add_zero]

theorem concat (h : d.IsAffine) (g : e.IsAffine) : (d.concat e).IsAffine := by
  intro b y z
  dsimp only [Cue.concat]
  rw [h b, g b, add_add_add_comm, ← mul_add, sub_add_sub_comm]

theorem pulse (h : d.IsAffine) (r : ℝ) : (d.pulse r).IsAffine := by
  intro b y z
  dsimp only [Cue.pulse]
  rw [h b, mul_add, mul_left_comm _ (b : ℂ), mul_sub]

end Block.Cue.IsAffine

namespace Rocket
variable {B : Set Cargo} {K : Set Param} {s : Stage} {k j : ℕ} {a : Shift} {W : ℝ}
  {x : Param → Face} {f : Param → Front}

theorem Stage.Valid.lower (h : s.Valid B k K) (le : j ≤ k) : s.Valid B j K :=
  { h with good := h.good.lower le, plays := h.plays.lower le }

theorem Stage.Valid.sphere (h : s.Valid B k K) :
    ∀ᶠ p in 𝓝ˢ K, (s.front p).OnSphere := by
  filter_upwards [h.rides] with p hp
  rw [← hp.2]
  exact hp.1.toCross.final.sphere

variable {ss : ℕ → Stage}

theorem Series.lower (h : Series B K k a W x f ss) (le : j ≤ k) :
    Series B K j a W x f ss :=
  ⟨h.valid.mono fun _ hz => ⟨hz.1.lower le, hz.2⟩,
    h.approx.weaken le Subset.rfl le_rfl,
    fun p hp => (h.front p hp).of_le (Nat.cast_le.mpr le)⟩

theorem Series.reindex (h : Series B K k a W x f ss)
    {g : ℕ → ℕ} (hg : Tendsto g atTop atTop) :
    Series B K k a W x f (ss ∘ g) :=
  ⟨hg.eventually h.valid,
    ⟨fun z hz => (h.approx.strong z hz).mono fun _ ht => ht.reindex hg,
      (hg.prodMap tendsto_id).eventually h.approx.ready⟩,
    fun p hp => (h.front p hp).reindex hg⟩

theorem Series.congr (h : Series B K k a W x f ss) {y : Param → Face}
    (he : ∀ᶠ p in 𝓝ˢ K, ∀ z : Sky, z.2 ≠ 0 → (x p).pack z = (y p).pack z) :
    Series B K k a W y f ss :=
  ⟨h.valid, h.approx.congr he, h.front⟩

/-- Compression on cue beams, linear even before imposing
the spin and regularity conditions. -/
def compress (r : ℝ) : Beam →ₗ[ℝ] Beam where
  toFun h z := r * h (z.1 / r^2, z.2)
  map_add' _ _ := funext fun _ => mul_add ..
  map_smul' a _ := funext fun _ => mul_left_comm _ (a:ℂ) _

end Rocket
end

/-!
## Extending a stage

This is the basic currency of the steering train. We incur a finite
regularity cost per step, independent of all design parameters.

* An ordinary step follows a fixed program on which we have a full
  reference solution.
* A jump uses a compressed program, with a weak shell as limit.

Both work given reachability, i.e. a sequence of stages approximating a
target face and front. There is also a jump from stationary
cargo. The costs cover the evolution interface and one extra derivative
for optical stability.
-/

namespace Rocket
open SmoothBranching SmoothBranching.Extensions

open _root_.Set _root_.Filter AP AP.Scri Block Edge
open scoped _root_.ContDiff Topology SmoothBranching.FastInstances SmoothBranching.FastInstances.Normed

variable {B : Set Cargo} {K : Set Param} {k : ℕ} {a : Shift} {W : ℝ}
  {x y : Param → Face} {f g : Param → Front}

/-- Front safe for a jump at final depth V. -/
def Stationed (f : Front) (V : ℝ) : Prop :=
  f.Regular ∧ ∀ y, (f y).2.1 ∈ Ioo 1.8 2.2 ∧ (f y).2.1⁻¹ < V

section
variable [EvolutionAPI]

def needStep (k : ℕ) : ℕ := EvolutionAPI.need (k + 1)

theorem needStep_ge (k : ℕ) : k ≤ needStep k :=
  le_trans ((Nat.le_succ k).trans (Nat.le_add_right _ 4)) (EvolutionAPI.need_ge _)

end

variable {ss : ℕ → Stage} {b : Shift} {V : ℝ}

/-- One exact transition via cue d with the energy of j. -/
structure Stride (K : Set Param) (k : ℕ) (a : Shift) (W : ℝ)
    (x : Param → Face) (f : Param → Front)
    (d j : Cue Param) (c : Cell Param) (b : Shift) (V : ℝ)
    (y : Param → Face) (g : Param → Front) : Prop where
  valid : c.Valid k K d x y
  start : d.start = a
  finish : d.finish = b
  initial : c.top 0 = W
  final : c.top d.T = V
  small : c.Small d
  rides : c.Rides d K f g
  mass : ∀ᶠ p in 𝓝ˢ K, ∀ u : Q, u ≠ 0 →
    (y p).mass u = ((x p).jump j p).mass u

/-- We can advance to the target in one step. -/
def Advance (K : Set Param) (k : ℕ) (a : Shift) (W : ℝ)
    (X : ℕ → Param → Face) (F : ℕ → Param → Front) (d j : ℕ → Cue Param)
    (b : Shift) (V : ℝ) (y : Param → Face) (g : Param → Front) : Prop :=
  ∃ Y G, ∃ c : ℕ → Cell Param,
    Face.Approximates k K V b atTop Y y ∧
    (∀ p ∈ K, Front.Tends k atTop G g p) ∧
    ∀ᶠ i in atTop, Stride K k a W (X i) (F i) (d i) (j i) (c i) b V (Y i) (G i)

/-- First stride: advance from cargo to a series of stages. -/
theorem Advance.first {d j : ℕ → Cue Param} {e : Cargo}
    (h : Advance K k (1, 0) W (fun _ _ => e.face) (fun _ _ => Front.seed e.edge)
      d j b V y g)
    (he : e ∈ B) (hgood : e.Good k) (hcomp : e.Composed) :
    ∃ t, Series B K k b V y g t ∧
      ∀ᶠ i in atTop, (t i).cargo = e ∧ (t i).cue = d i ∧
        ∀ᶠ p in 𝓝ˢ K, ∀ u : Q, u ≠ 0 →
          ((t i).face p).mass u = (e.face.jump (j i) p).mass u := by
  obtain ⟨Y, G, c, hy, hg, hc⟩ := h
  exact ⟨(fun i => ⟨e, d i, c i, Y i, G i⟩),
    ⟨hc.mono (fun _ h => ⟨⟨he, hgood, hcomp, h.start, h.valid, h.small, h.rides⟩,
      h.finish, h.final⟩), hy, hg⟩,
    hc.mono fun _ h => ⟨rfl, rfl, h.mass⟩⟩

private theorem Series.more [CellAPI] [JoinAPI] {d j : ℕ → Cue Param}
    (hs : Series B K k a W x f ss)
    (hK : IsCompact K) (hk : 3 ≤ k)
    (h : Advance K k a W (fun i => (ss i).face) (fun i => (ss i).front) d j b V y g) :
    ∃ t, Series B K k b V y g t ∧
      ∀ᶠ i in atTop, (ss i).Changes (t i) K (d i) (j i) := by
  obtain ⟨Y, G, _, hy, hg, hc⟩ := h
  let ext (i : ℕ) (c : Cell Param) : Stage :=
    ⟨(ss i).cargo, (ss i).cue.concat (d i), c, Y i, G i⟩
  have h : ∀ᶠ i in atTop, ∃ c,
      (ext i c).Valid B k K ∧
        (ext i c).cue.finish = b ∧ (ext i c).cell.top (ext i c).cue.T = V := by
    filter_upwards [hs.valid, hc] with i hv h
    obtain ⟨hv, ha, hW⟩ := hv
    have hm := ha.trans h.start.symm
    obtain ⟨c, hc, hj, _⟩ := JoinAPI.join (le_trans (by decide) hk) hK
      hv.plays h.valid hm (hW.trans h.initial.symm) one_pos
    exact ⟨c, {
      mem := hv.mem
      good := hv.good
      composed := hv.composed
      start := (Cue.start_concat _ _ hv.plays.good.pos).trans hv.start
      plays := hc
      small := hj.tiny hv.small h.small
      rides := (CellAPI.joined hv.rides h.rides hv.plays.good h.valid.good hm hk hc hj).1
    }, (Cue.finish_concat _ _ h.valid.good.pos).trans h.finish, hj.finish.trans h.final⟩
  obtain ⟨c, h⟩ := h.choice
  exact ⟨(fun i => ext i (c i)), ⟨h, hy, hg⟩, hc.mono fun _ hi => ⟨rfl, rfl, hi.mass⟩⟩

theorem Series.steady [EvolutionAPI] [CellAPI] [JoinAPI] {d : Cue Param}
    (hK : IsCompact K) (hk : 3 ≤ k) {c : Cell Param}
    (hs : Series B K (needStep k) d.start (c.top 0) x f ss)
    (hv : c.Valid (needStep k) K d x y) (hy : Face.CD (needStep k) K (c.top d.T) y)
    (ht : c.Small d) (hr : c.Rides d K f g) :
    ∃ t, Series B K k d.finish (c.top d.T) y g t ∧
      ∀ᶠ i in atTop, (ss i).Changes (t i) K d d := by
  obtain ⟨C, Y, hY, hC, h⟩ := EvolutionAPI.stabilize (k + 1) hK hv hy hs.approx
  have hs' := hs.lower (needStep_ge k)
  obtain ⟨hr, hg, _⟩ := CellAPI.stable (le_trans (by decide) hk) le_rfl hK hC
    (h.mono fun _ hi => hi.1) hs'.front (hs'.valid.mono fun _ hi => hi.1.sphere) hv hr
  refine hs'.more hK hk (d := fun _ => d) (j := fun _ => d)
    ⟨_, _, C, hY.weaken (Nat.le_succ k) Subset.rfl le_rfl, hg, ?_⟩
  filter_upwards [h, hr] with i hi hr
  refine ⟨hi.2.lower (Nat.le_succ k), rfl, rfl, congrFun hi.1 _, congrFun hi.1 _,
    ?_, hr, hi.2.paid.mono fun _ hp _ hu => congrArg Prod.fst (hp _ hu).symm⟩
  intro v hv
  rw [hi.1]
  exact ht v hv

section Lift

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {U : Set E}

private theorem regular_lift (h : RegularForPulse k K W x) :
    RegularForPulse k (K ×ˢ U) W (x ∘ Prod.fst) := by
  rcases h with h | ⟨c, d, x, y, hv, ht, he⟩
  · exact .inl (fun p => h p.1)
  exact .inr ⟨_, _, _, _, hv.reindex contDiff_fst (fun _ hp => hp.1), ht, fun p => he p.1⟩

private theorem slice (hK : IsCompact K) (hU : IsCompact U)
    {Y : ℕ → Param × E → Face} {y : Param × E → Face}
    (h : Face.Approximates k (K ×ˢ U) W b atTop Y y)
    {u : ℕ → E} {v : E} (hv : v ∈ U) (hu : Tendsto u atTop (𝓝 v)) :
    Face.Approximates k K W b atTop (fun i p => Y i (p, u i)) (fun p => y (p,v)) := by
  constructor
  · intro z hz
    have hq (z : Param × Sky) : TendsCAt k atTop
        (fun i p => ((p.1, u i), p.2)) (fun p => ((p.1,v), p.2)) z :=
      (contDiffAt_fst.tendsCAt.prodMk (tendsCAt_const hu)).prodMk contDiffAt_snd.tendsCAt
    filter_upwards [(hq z).contDiffAt.continuousAt.eventually (h.strong _ ⟨⟨hz.1, hv⟩, hz.2⟩)]
      with w hw using (hq w).andThen hw
  · have ht : Tendsto (fun z => (z.2, u z.1)) (atTop ×ˢ 𝓝ˢ K) (𝓝ˢ (K ×ˢ U)) := by
      rw [hK.nhdsSet_prod_eq hU]
      exact tendsto_snd.prodMk ((hu.mono_right (nhds_le_nhdsSet hv)).comp tendsto_fst)
    exact (tendsto_fst.prodMk ht).eventually h.ready

end Lift

private theorem pulse_stride {d : Cue Param} (hT : d.T = 1)
    (hlt : V < W) (hW : W < 2) {r : ℝ} (hr : r ≠ 0) {c : Cell Param}
    (htop : ∀ t, c.top t = taper W V (t / r ^ 2))
    (hv : c.Valid k K (d.pulse r) x y) (hride : c.Rides (d.pulse r) K f g)
    (hmass : ∀ p, (y p).mass = ((x p).jump d p).mass) :
    Stride K k d.start W x f (d.pulse r) d c d.finish V y g := by
  refine ⟨hv, d.start_pulse, d.finish_pulse hr, ?_, ?_, ?_, hride, ?_⟩
  · rw [htop, zero_div, taper.start]
  · rw [htop]
    change taper W V (r ^ 2 * d.T / r ^ 2) = V
    rw [mul_div_cancel_left₀ _ (pow_ne_zero _ hr), hT, taper.finish]
  · intro v hv
    rw [htop]
    exact lt_of_le_of_lt (taper.upper hlt (div_nonneg hv.1 (sq_nonneg _))) hW
  · exact .of_forall fun p u _ => congrFun (hmass p) u

variable [EvolutionAPI]

/-- Advance by an arbitrarily chosen member of a finite-dimensional
family of pulses. The choice may vary with pulse width. Provided it
converges, we still get a single weak limit. -/
theorem advance_jump [CellAPI] {E : Type} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] {d : Cue (Param × E)}
    (hK : IsCompact K) (hk : 3 ≤ k) {V : ℝ}
    {X : ℕ → Param → Face} {F : ℕ → Param → Front}
    (hx : Face.Approximates (needStep k) K W d.start atTop X x)
    (hf : ∀ p ∈ K, Front.Tends k atTop F f p)
    (hsp : ∀ᶠ i in atTop, ∀ᶠ p in 𝓝ˢ K, (F i p).OnSphere)
    {U : Set E} {u : ℕ → E} {v : E} (hU : IsCompact U)
    (hu : Tendsto u atTop (𝓝 v)) (hmem : ∀ᶠ i in atTop, u i ∈ U)
    (hd : d.Good (K ×ˢ U)) (hT : d.T = 1)
    {r : ℕ → ℝ} (hr : Tendsto r atTop (𝓝[≠] 0))
    (hV : 0 < V) (hlt : V < W) (hW : W < 2)
    (hprop : ∀ᶠ p in 𝓝ˢ K, (x p).Proper)
    (hreg : RegularForPulse (needStep k) K W x)
    (hf₀ : ∀ p ∈ K, Stationed (f p) V) :
    Advance K k d.start W X F (fun i => (d.atChoice (u i)).pulse (r i))
      (fun i => d.atChoice (u i)) d.finish V (fun p => (x p).jump d (p,v)) f := by
  -- Work in the full family.
  have hfst : MapsTo Prod.fst (K ×ˢ U) K := fun _ hp => hp.1
  have htend := continuous_fst.tendsto_nhdsSet hfst
  obtain ⟨C, Y, c, hY, hmass, hC, ht, hp, hv, h⟩ := EvolutionAPI.pulse (k + 1)
    (hK.prod hU) hV hlt hd hT hr (hx.reindex contDiff_fst hfst)
    (htend.eventually hprop) (regular_lift hreg)
  have hf' (p) (hp : p ∈ K ×ˢ U) :
      Front.Tends k atTop (fun i => F i ∘ Prod.fst) (f ∘ Prod.fst) p :=
    (hf p.1 hp.1).comp contDiffAt_fst.tendsCAt
  obtain ⟨G, hride, hg⟩ := CellAPI.pulse (le_trans (by decide) hk) le_rfl (hK.prod hU) hC
    (h.mono fun _ hi => hi.1.trans ht.symm) hf'
    (hsp.mono fun _ hi => htend.eventually hi) hv hp
    (fun _ hp => (hf₀ _ hp.1).1) (fun _ hp y =>
      ⟨((hf₀ _ hp.1).2 y).1, fun t htime =>
        ((hf₀ _ hp.1).2 y).2.trans_le (ht.symm ▸ taper.lower hlt (htime.2.trans_eq hT))⟩) hr
  -- Now specialize.
  have hv := hU.isClosed.mem_of_tendsto hu hmem
  refine ⟨(fun i p => Y i (p, u i)), (fun i p => G i (p, u i)),
    (fun i => ((C i).squeeze (r i)).reindex (fun p => (p, u i))),
    (slice hK hU hY hv hu).weaken (Nat.le_succ k) Subset.rfl le_rfl,
    (fun _ hp => (hg _ ⟨hp, hv⟩).comp (tendsCAt_id.prodMk (tendsCAt_const hu))), ?_⟩
  filter_upwards [h, hride, hmem, hr.eventually self_mem_nhdsWithin] with i hi hri hui he
  have hm : MapsTo (fun p => (p, u i)) K (K ×ˢ U) := fun _ hp => ⟨hp, hui⟩
  have hd := (hi.2.lower (Nat.le_succ k)).reindex (contDiff_id.prodMk contDiff_const) hm
  exact pulse_stride (d := d.atChoice _) hT hlt hW he (fun _ => congrFun hi.1 _) hd
    (((continuous_id.prodMk continuous_const).tendsto_nhdsSet hm).eventually hri)
    (fun p => hmass i (p, u i))

theorem Series.jump [CellAPI] [JoinAPI] {E : Type} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] {d : Cue (Param × E)}
    (hK : IsCompact K) (hk : 3 ≤ k) {V : ℝ}
    (hs : Series B K (needStep k) d.start W x f ss)
    {U : Set E} {u : ℕ → E} {v : E} (hU : IsCompact U)
    (hu : Tendsto u atTop (𝓝 v)) (hmem : ∀ᶠ i in atTop, u i ∈ U)
    (hd : d.Good (K ×ˢ U)) (hT : d.T = 1)
    {r : ℕ → ℝ} (hr : Tendsto r atTop (𝓝[≠] 0))
    (hV : 0 < V) (hlt : V < W) (hW : W < 2)
    (hprop : ∀ᶠ p in 𝓝ˢ K, (x p).Proper)
    (hreg : RegularForPulse (needStep k) K W x)
    (hf₀ : ∀ p ∈ K, Stationed (f p) V) :
    ∃ t, Series B K k d.finish V (fun p => (x p).jump d (p,v)) f t ∧
      ∀ᶠ i in atTop, (ss i).Changes (t i) K
        ((d.atChoice (u i)).pulse (r i)) (d.atChoice (u i)) := by
  have hs' := hs.lower (needStep_ge k)
  exact hs'.more hK hk (advance_jump hK hk hs.approx hs'.front
    (hs'.valid.mono fun _ hi => hi.1.sphere) hU hu hmem hd hT hr hV hlt hW hprop hreg hf₀)

end Rocket

end
end

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse
