module

public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Train.Closure
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.OpVert
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.ScreeningInAxialCoordinate
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.PlayBand
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Recover
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Derivative

/-!
# Packets on the front

Cutting before the region of fat atoms gives an ordinary packet
representative of the wave train through the active region. Recovery
makes startup weight bounds there intrinsic, and this procedure
preserves closedness (again by the packet isometry). The weighted
estimates of the train calculus follow by applying ordinary packet
calculus on this region.

## Two downstream cutoffs

We'll run a compact Picard iteration inverting scalar transport with
the perturbation from free travel multiplied by a guard. In a broad
solve, this leaves a residual deep in the wake to be solved separately.
To compare general trains with this solver on the front, we can cut
them with a tighter guard first.
-/

open OAI.Analysis.AsymptoticField.AnalyticDisc
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace HarmonicTransfer
open Analysis.AsymptoticField Set Packet Compact HarmonicTransfer.Frame
open scoped FastPack

variable [Scale]

namespace Wake

namespace Gate

variable {w : Width} {r : 𝓡}

abbrev flag : Width → Bool
  | .narrow => false
  | .wide => true

namespace Ok

variable (hr : Ok r)
include hr

lemma on_front {z} (h : Train.front w z) : value (flag w) r z = 1 :=
  hr.one (by cases w <;> exact h)

lemma compact : CompactSym w (mask (flag w) r) :=
  (hr.form _).compact

variable {μ : Bool}

lemma norm_value (μ z) : ‖value μ r z‖ ≤ 1 :=
  ((hr.form μ).jet z).ofReal.norm

lemma zero {x} (hx : x ∈ qSlab.dom) :
    mask μ r 0 x = value μ r (z x) :=
  (hr.form μ).fits.val hx

private lemma sole : Sole (mask μ r) :=
  (hr.form μ).fits.sole

lemma mul (f : Qpkt) (i) {x} (hx : x ∈ qSlab.dom) :
    (mask μ r * f) i x = value μ r (z x) * f i x := by
  rw [hr.sole.mul_apply, TrigonometricField.mul_apply, hr.zero hx]

lemma play {p} (hp : p ∈ physQ.dom) :
    (mask μ r).playQ p = value μ r (z p) := by
  rw [hr.sole.single, Packet.playQ_single _ hp]
  exact hr.zero (deckQ.dom hp)

end Ok

abbrev span : 𝓡 := cpowN 0.1405

lemma long : Ok span := ⟨by tfast, by tfast⟩

lemma admissible {z} (h : value (flag w) span z ≠ 0) :
    w = .narrow ∨ ¬ ZRight (Real.exp 0.141) z := by
  cases w
  · exact .inl rfl
  · exact .inr (fun hn => h (long.right (by tfast) hn))

variable {f : PhysQ}

/-- A mirror for `f` obtained by cutting with the nearer mask. -/
lemma focus (hf : Train w f) :
    ∃ p, Train.Mirror w f p ∧ p.playQ = (mask (flag w) Bc).playQ * f := by
  obtain ⟨p, hp, he⟩ := Train.cut hf near.compact fun hw _ hx hz => by
    subst w
    rw [near.play hx, near.right le_rfl hz]
  exact ⟨p, ⟨hp, fun x hx hz => by
    rw [he, TrigonometricField.mul_apply, near.play hx, near.on_front hz, one_mul]⟩, he⟩

/-- Mirror priced everywhere when dominated, including after the front.
Only the physical part of the estimate matters after the front. -/
lemma overGeneral {u : Coord → Wt} [Weight u] (R : 𝓡 → ℝ)
    (h : TrainScale w f u (fun x => R (z x)))
    {p} (hm : Train.Mirror w f p)
    (hd : ∀ x ∈ physQ.dom, ‖p.playQ x‖ ≤ ‖f x‖)
    (x) (hx : x ∈ qSlab.dom) :
    WAt p (u x) x (.const (R (z x))) := by
  by_cases hf : Train.front w (z x)
  · exact h.over hm x hx hf
  have hz : ZRight ‖Bs‖ (z x) := by
    cases w
    · exact (hf trivial).elim
    · exact not_not.mp hf
  have hu : u x = 1 := by
    rcases Weight.cases (u := u) with rfl | rfl
    · exact beamWeight_right (hz.mono (by tfast)) _
    · rfl
  rw [hu, WAt.one_iff]
  intro i
  rw [Cost.eval_const]
  refine deckQ.norm_apply_le_of_norm_play hm.compact.t hx (fun s _ y hy he => ?_) i
  have e : z (deckQ.base y) = z x := by rw [he]; simp
  rw [← e]
  exact (hd y hy).trans (h.bound y hy)

end Gate
end Wake

/-! ## Mirrors -/

section

open Train Filter Topology

variable {w : Width} {f g : PhysQ} {p q : Qpkt}

theorem Train.mirror (hf : Train w f) : ∃ p, Mirror w f p := by
  obtain ⟨p, hp, _⟩ := Wake.Gate.focus hf
  exact ⟨p, hp⟩

theorem Train.Mirror.unique (hp : Mirror w f p) (hq : Mirror w f q) (x) (hx : x ∈ qSlab.dom)
    (hr : Train.front w (z x)) (i) : p i x = q i x := by
  refine deckQ.apply_congr hp.compact.t hq.compact.t hx ?_ i
  intro s _ y hy e
  have ht : Train.front w (z (deckQ.base y)) := by simpa [e]
  exact (hp.eq y hy ht).trans (hq.eq y hy ht).symm

variable {u : Coord → Wt} {r s : Coord → ℝ} {M : ℝ}

private def Price (w : Width) (u : Coord → Wt) (r : Coord → ℝ) (p : Qpkt) : Prop :=
  ∀ x ∈ qSlab.dom, Train.front w (z x) → WAt p (u x) x (.const (r x))

theorem TrainScale.of_mirror (hf : Train w f) (hp : Mirror w f p)
    (hb : ∀ x ∈ physQ.dom, ‖f x‖ ≤ r (deckQ.base x))
    (ho : ∀ x ∈ qSlab.dom, Train.front w (z x) → WAt p (u x) x (.const (r x))) :
    TrainScale w f u r :=
  ⟨hf, hb, fun hq x hx hr i => Mirror.unique hq hp x hx hr i ▸ ho x hx hr i⟩

private theorem constantBound (hf : Train w f) (hp : Mirror w f p) (hb : ‖f‖ ≤ M)
    (ho : Price w u (fun _ => M) p) : TrainBound w f u M :=
  TrainScale.of_mirror hf hp (fun _ _ => (TrigonometricField.norm_apply_le ..).trans hb) ho

open Wake.Gate in
theorem TrainScale.closed (w u r) : IsClosed {f | TrainScale w f u r} := by
  let a (f : PhysQ) := (mask (flag w) Bc).playQ * f
  have hc : Continuous a := continuous_const.mul continuous_id
  have : {f | TrainScale w f u r} =
      {f | Train w f} ∩ {f | ∀ x ∈ physQ.dom, ‖f x‖ ≤ r (deckQ.base x)} ∩
        a ⁻¹' (deckQ.play '' ({p | CompactSym w p} ∩ {p | Price w u r p})) := by
    ext f
    constructor
    · intro (h : TrainScale w f u r)
      obtain ⟨p, hp, e⟩ := focus h.train
      exact ⟨⟨h.train, h.bound⟩, p, ⟨hp.compact, h.over hp⟩, e⟩
    · rintro ⟨⟨hf, hb⟩, p, ⟨hp, ho⟩, e⟩
      obtain ⟨q, hq, h⟩ := focus hf
      obtain rfl := (deckQ.play_inj hp.t hq.compact.t).mp (e.trans h.symm)
      exact TrainScale.of_mirror hf hq hb ho
  rw [this]
  refine ((Train.closed w).inter ?_).inter ((deckQ.isClosed_image (CompactSym.closed.inter ?_)
    (fun _ h => CompactSym.t h.1)).preimage hc)
  · simp only [ofPred_forall]
    exact isClosed_iInter fun _ => isClosed_iInter fun _ =>
      isClosed_le (TrigonometricField.continuous_apply _).norm continuous_const
  · simp only [Price, ofPred_forall]
    exact isClosed_iInter fun _ => isClosed_iInter fun _ => isClosed_iInter fun _ =>
      isClosed_wAt ..

theorem CompactSym.scale (hp : CompactSym w p)
    (h : ∀ x ∈ qSlab.dom, WAt p (u x) x (.const (r x))) :
    TrainScale w p.playQ u r := by
  refine TrainScale.of_mirror hp.train hp.mirror (fun x hx => deckQ.norm_play_apply_le hx ?_)
    (fun x hx _ => h x hx)
  intro i
  simpa only [Cost.eval_const] using (h _ (deckQ.dom hx)).plain i

theorem TrainBound.const (w u) (c : 𝓒) : TrainBound w (algebraMap 𝓒 PhysQ c) u ‖c‖ := by
  rw [← deckQ.playAlg.commutes c]
  exact CompactSym.scale (CompactSym.cconst c) fun _ _ =>
    (WAt.algebraMap_bound le_rfl).mono ⟨le_rfl, norm_nonneg _, norm_nonneg _⟩

theorem TrainScale.wide (h : TrainScale w f u r) : TrainScale .wide f u r := by
  cases w with
  | narrow =>
    obtain ⟨p, hp, rfl⟩ := h.train
    exact CompactSym.scale hp.wide fun x hx => h.over hp.mirror x hx trivial
  | wide => exact h

theorem TrainScale.add (hf : TrainScale w f u r) (hg : TrainScale w g u s) :
    TrainScale w (f + g) u (r ⊔ s) := by
  obtain ⟨_, hp⟩ := Train.mirror hf.train
  obtain ⟨_, hq⟩ := Train.mirror hg.train
  refine TrainScale.of_mirror (Train.add hf.train hg.train) ⟨hp.compact.add hq.compact, ?_⟩
    (fun _ h => um_add' (hf.bound _ h) (hg.bound _ h))
    (fun x hx hr => (hf.over hp x hx hr).add (hg.over hq x hx hr))
  intro x hx hr
  rw [map_add, TrigonometricField.add_apply, hp.eq x hx hr, hq.eq x hx hr]
  rfl

theorem TrainScale.mul (hf : TrainScale w f u r) (hg : TrainScale w g u s) :
    TrainScale w (f * g) u (r * s) := by
  obtain ⟨_, hp⟩ := Train.mirror hf.train
  obtain ⟨_, hq⟩ := Train.mirror hg.train
  refine TrainScale.of_mirror (Train.mul hf.train hg.train) ⟨hp.compact.mul hq.compact, ?_⟩ ?_ ?_
  · intro x hx hr
    rw [Deck.play_mul, TrigonometricField.mul_apply, hp.eq x hx hr, hq.eq x hx hr]
    rfl
  · intro x hx
    exact norm_mul_le_of_le (hf.bound x hx) (hg.bound x hx)
  · intro x hx hr
    rw [Pi.mul_apply, ← Cost.const_product]
    exact (hf.over hp x hx hr).mul (hg.over hq x hx hr)

theorem TrainScale.star (hf : TrainScale w f u r) : TrainScale w (Star.star f) u r := by
  obtain ⟨_, hp⟩ := Train.mirror hf.train
  refine TrainScale.of_mirror (hf.train.star) ⟨hp.compact.star, ?_⟩
    (fun x hx => by simpa using hf.bound x hx)
    (fun x hx hr => (hf.over hp x hx hr).star)
  intro x hx hr
  rw [Deck.play_star, TrigonometricField.star_apply, hp.eq x hx hr]
  rfl

theorem Train.bound_one (hf : Train w f) (hb : ‖f‖ ≤ M) : TrainBound w f 1 M := by
  refine ⟨hf, fun _ _ => (TrigonometricField.norm_apply_le ..).trans hb, fun hp x hx hr => ?_⟩
  rw [Pi.one_apply, WAt.one_iff]
  intro i
  rw [Cost.eval_const]
  refine deckQ.norm_apply_le_of_norm_play hp.compact.t hx ?_ i
  intro s _ y hy e
  have ht : Train.front w (z (deckQ.base y)) := by simpa [e]
  rw [hp.eq y hy ht]
  exact (TrigonometricField.norm_apply_le ..).trans hb

theorem TrainBound.over_bound [Weight u] (h : TrainBound w p.playQ u M) (hp : CompactSym w p) :
    WOver p u univ (.const M) :=
  fun x hx _ => Wake.Gate.overGeneral (fun _ => M) h hp.mirror (fun _ _ => le_rfl) x hx

/-! ## Vertical estimates -/

private theorem sameColumn (u : Coord → Wt) [Weight u] {x y} (ht : t x = t y) (hz : z x = z y) :
    u x = u y := by
  rcases Weight.cases (u := u) with rfl | rfl
  · simp [pWeight, ht, hz]
  · rfl

/-- Take a vertical operator through the mirror estimate. -/
private theorem rise [Weight u] (hf : TrainBound w f u M)
    {L : PhysQ →L[𝓒] PhysQ} (hv : FVert L) (ht : Train w (L f))
    {V : Qpkt → Qpkt} (hp : Vert V)
    (hc : ∀ {p}, CompactSym w p → CompactSym w (V p))
    (he : ∀ p, (V p).playQ = L p.playQ) :
    TrainBound w (L f) u M := by
  obtain ⟨p, hm⟩ := Train.mirror hf.train
  refine TrainScale.of_mirror ht ⟨hc hm.compact, ?_⟩
    (fun _ hx => hv.point f hx fun y hy _ _ => hf.bound y hy) ?_
  · intro x hx hr
    have : ‖L (p.playQ - f) x‖ ≤ 0 :=
      hv.point _ hx fun y hy _ hz => by simp [hm.eq y hy (hz ▸ hr)]
    rw [he]
    simpa [sub_eq_zero] using this
  · intro x hx hr i
    refine hp.point p hx fun y hy ht hz => ?_
    rw [← sameColumn u ht hz]
    exact hf.over hm y hy (hz ▸ hr) i

theorem Packet.Macro.trainLift {a : Ypk} (ha : Macro w a) (h : WOver a tWeight univ (.const M)) :
    TrainBound w (TrigonometricField.fst a.playY) pWeight M := by
  rw [← Packet.playQ_liftQ]
  refine CompactSym.scale ha.compactLift fun x hx i => ?_
  change ‖TrigonometricField.fst (a i) x‖ ≤ _
  rw [TrigonometricField.fst_apply _ hx]
  exact h.toP _ hx.1 trivial i

/-- Control a macro output by lifting it back to the compact strip. -/
private theorem edit (hf : TrainBound w f pWeight M)
    {L : PhysQ →L[𝓒] PhysY} (hv : FVert L) (ht : Record w (L f))
    {V : Qpkt → Ypk} (hp : Vert V)
    (hc : ∀ {p}, CompactSym w p → Macro w (V p))
    (he : ∀ p, (V p).playY = L p.playQ) :
    ∃ a : Ypk, Macro w a ∧ a.playY = L f ∧ WOver a tWeight univ (.const M) := by
  obtain ⟨a, ha, e⟩ := ht
  have h : TrainBound w (liftQ a).playQ pWeight M := by
    rw [Packet.playQ_liftQ, e]
    refine rise hf (FVert.fst.comp hv) ?_ (vert_liftQ.comp hp) (fun h => (hc h).compactLift)
      (fun p => by rw [Packet.playQ_liftQ, he]; rfl)
    rw [ContinuousLinearMap.comp_apply, ← e, ← Packet.playQ_liftQ]
    exact ha.compactLift.train
  refine ⟨a, ha, e, WOver.toT ?_ ha.core⟩
  intro x hx _ i
  have hq : (x, qBand.lo) ∈ qSlab.dom := ⟨hx, qBand.lo_mem⟩
  rw [← TrigonometricField.fst_apply (a i) hq]
  exact TrainBound.over_bound h ha.compactLift _ hq trivial i

theorem TrainBound.prim [Weight u] (hf : TrainBound w f u M) :
    TrainBound w (qBand.prim f) u M :=
  rise hf qBand.fvert_prim (Train.prim hf.train) vert_loQ CompactSym.loQ Packet.playQ_loQ

theorem TrainBound.upper [Weight u] (hf : TrainBound w f u M) :
    TrainBound w (qBand.upper f) u M :=
  rise hf qBand.fvert_upper (Train.upper hf.train) vert_hiQ CompactSym.hiQ Packet.playQ_hiQ

theorem TrainBound.total (hf : TrainBound w f pWeight M) :
    ∃ g : Ypk, Macro w g ∧ g.playY = qBand.total f ∧ WOver g tWeight univ (.const M) :=
  edit hf (qBand.fvert_integ ..) (Train.total hf.train) vert_intQ CompactSym.intQ Packet.playY_intQ

theorem TrainBound.edge (hf : TrainBound w f pWeight M)
    {c} (h : c = qBand.lo ∨ c = qBand.hi) :
    ∃ g : Ypk, Macro w g ∧ g.playY = TrigonometricField.slice c f ∧ WOver g tWeight univ (.const M) :=
  edit hf (FVert.slice _) (Train.edge hf.train h) (vert_dipQ c) (trace h) (played_edge _)

/-! ## Derivative estimates -/

private theorem frontNear {a b} (ha : Train.front w a) (h : ZNear .wide a b) :
    Train.front w b := by
  cases w
  · trivial
  · exact (h.right_iff (by tfast : Width.wide.zMax⁻¹ ≤ ‖Bs‖)).not.mpr ha

variable {v : Place}

private theorem stroke (hm : Mirror w f p) (hq : CompactSym w q)
    (he : q.playQ = TrigonometricField.pd v p.playQ) : Mirror w (TrigonometricField.pd v f) q := by
  refine ⟨hq, ?_⟩
  intro x hx hr
  have : p.playQ =ᶠ[𝓝 x] f := by
    have hw : ∀ᶠ y in 𝓝 x, ‖z y - z x‖ < Width.wide.zMax⁻¹ :=
      (z.continuous.sub continuous_const).norm.continuousAt.eventually
        (gt_mem_nhds (by simp only [Pi.sub_apply, sub_self, norm_zero]; tfast))
    filter_upwards [physQ.isOpen.mem_nhds hx, hw] with y hy hn
    exact hm.eq y hy (frontNear hr (.of_small hn.le))
  rw [he]
  exact TrigonometricField.pd_congr hx hx this v

variable {a : 𝓡} {k : Coord}

private theorem field_cap (f : PhysQ) (ha : a ≠ 0) (hv : a⁻¹ • v ∈ physQ.cap) (hf : ‖f‖ ≤ M) :
    ‖TrigonometricField.pd v f‖ ≤ ‖a‖ * M :=
  (TrigonometricField.pd_bound_of_cap v ha hv f).trans (mul_le_mul_of_nonneg_left hf (norm_nonneg _))

private theorem price_cap [Weight u] (hp : Price w u (fun _ => M) p)
    (ha : a ≠ 0) (hk : a⁻¹ • k ∈ qSlab.cap) :
    Price w u (fun _ => ‖a‖ * M) (Packet.pd k p) := by
  intro x hx hr i
  rw [Cost.eval_const, mul_left_comm, mul_comm]
  suffices h : TrigonometricField.RateAt (a⁻¹ • k) 1 (p i) x ((u x).eval i * M) by
    simpa only [smul_inv_smul₀ ha, mul_one] using! (h.smul_dir a).pd.val
  refine (TrigonometricField.Rate.of_cap hk _).promote (.of_cap hk) hx ?_
  intro s hs hy
  rw [inv_one] at hs
  have hz := Panel.near_of_cap .wide x hk hs.le
  rw [same_weight u hx hz ((Panel.step_t_cap x hk hs.le).trans_lt (by tfast))]
  simpa only [Cost.eval_const] using hp _ hy (frontNear hr hz) i

private theorem basePD [Weight u] (hf : TrainBound w f u M)
    (ha : a ≠ 0) (hv : a⁻¹ • v ∈ physQ.cap) (ht : deckQ.θ v = 0) (hs : deckQ.ψ v = 0) :
    TrainBound w (TrigonometricField.pd v f) u (‖a‖ * M) := by
  obtain ⟨p, hm⟩ := Train.mirror hf.train
  refine constantBound (Train.pd v hf.train) (stroke hm (hm.compact.pd _)
    (deckQ.play_pd rfl ht hs _)) (field_cap f ha hv hf.norm)
    (price_cap (hf.over hm) ha ?_)
  simpa using deckQ.cap hv

theorem Train.vertical_cap (y q : 𝓡) (hy : ‖y‖ ≤ 1) (hq : ‖q‖ ≤ 1) :
    ∃ r : 𝓡, r ≠ 0 ∧ yBand.radius⁻¹ = ‖r‖ ∧ r⁻¹ • ((0, y), q) ∈ physQ.cap := by
  obtain ⟨r, hr⟩ : ∃ r : 𝓡, ‖r‖ = yBand.radius⁻¹ :=
    ⟨_, norm_cpowN_log (inv_pos.mpr yBand.radius_pos)⟩
  have h (x : 𝓡) (hx : ‖x‖ ≤ 1) : ‖r⁻¹ • x‖ ≤ yBand.radius := by
    trop [hx, hr, yBand.radius_pos]
  exact ⟨r, norm_pos_iff.mp (hr.symm ▸ inv_pos.mpr yBand.radius_pos), hr.symm,
    ⟨by simpa using physS.zero_mem_cap, h _ hy⟩, h _ hq⟩

theorem TrainBound.dy [Weight u] (hf : TrainBound w f u M) :
    TrainBound w (PhysQ.dy f) u (yBand.radius⁻¹ * M) := by
  obtain ⟨r, hr, he, hv⟩ := Train.vertical_cap 1 0 (by simp) (by simp)
  rw [he]
  exact basePD hf hr hv rfl rfl

private theorem main_cap (vt vz va : 𝓡) (ht : ‖vt‖ ≤ 1) (hz : ‖vz‖ ≤ 1) (ha : ‖va‖ ≤ 1) :
    physK⁻¹ • (((((vt, vz), va), 0), 0), 0) ∈ physQ.cap := by
  have h (x) (hx : ‖x‖ ≤ 1) : ‖physK⁻¹ • (x : 𝓡)‖ ≤ ‖physK‖⁻¹ := by trop [hx]
  refine ⟨⟨⟨⟨⟨h _ ht, h _ hz⟩, h _ ha⟩, h 0 (by simp)⟩, ?_⟩, ?_⟩
  · simpa using yBand.radius_pos.le
  · simpa using qBand.radius_pos.le

theorem TrainBound.dt [Weight u] (hf : TrainBound w f u M) :
    TrainBound w (TrigonometricField.dt f) u (‖physK‖ * M) :=
  basePD hf (by tfast) (main_cap 1 0 0 (by simp) (by simp) (by simp)) rfl rfl

theorem TrainBound.dz [Weight u] (hf : TrainBound w f u M) :
    TrainBound w (TrigonometricField.dz f) u (‖physK‖ * M) :=
  basePD hf (by tfast) (main_cap 0 1 0 (by simp) (by simp) (by simp)) rfl rfl

theorem TrainBound.da (hf : TrainBound w f u M) :
    TrainBound w (PhysQ.da f) u (‖physK‖ * M) := by
  obtain ⟨p, hm⟩ := Train.mirror hf.train
  refine constantBound (Train.pd _ hf.train) (stroke hm hm.compact.da p.playQ_da) ?_ ?_
  · exact field_cap f (by tfast) (main_cap 0 0 1 (by simp) (by simp) (by simp)) hf.norm
  · have hm' : M ≤ ‖physK‖ * M := le_mul_of_one_le_left hf.nonneg (by tfast)
    exact fun x hx hr => (hf.over hm x hx hr).da.mono ⟨hm', hm', hm'⟩

theorem TrainBound.dq [Weight u] (hf : TrainBound w f u M) :
    TrainBound w (PhysQ.dq f) u (‖physK‖ * M) := by
  obtain ⟨p, hm⟩ := Train.mirror hf.train
  refine TrainScale.of_mirror (Train.pd (0, 1) hf.train) (stroke hm (hm.compact.pd eQ)
    (deckQ.play_pd (v := (0, 1)) (u := Compact.eQ) rfl rfl rfl p)) ?_ ?_
  · intro x hx
    rw [mul_comm]
    exact ((dqRate hf.train).promote physOK hx (fun _ _ hy => hf.bound _ hy)).pd.val
  · intro x hx hr i
    rw [Cost.eval_const, mul_left_comm, mul_comm]
    refine ((crude (hm.compact i).rad).promote (rate_q (by tfast)) hx ?_).pd.val
    intro s _ hy
    have hz : z x = z (x + s • eQ) := by rw [map_add, map_smul, z_eQ, smul_zero, add_zero]
    rw [sameColumn u (by rw [map_add, map_smul, t_eQ, smul_zero, add_zero]) hz]
    simpa only [Cost.eval_const] using hf.over hm _ hy (hz ▸ hr) i

end

/-! ## Algebra -/

section

open Train

variable {w : Width} {f g : PhysQ} {u : Coord → Wt} {r s : Coord → ℝ}
  {R S : ℝ}

theorem CompactSym.trainBound {p} (hp : CompactSym w p)
    (ho : Packet.WOver p u univ (.const R)) :
    TrainBound w p.playQ u R :=
  hp.scale fun x hx => ho x hx trivial

namespace TrainScale

theorem smul (hf : TrainScale w f u r) (c : 𝓒) :
    TrainScale w (c • f) u (fun x => ‖c‖ * r x) := by
  rw [Algebra.smul_def]
  exact mul (TrainBound.const _ _ _) hf

theorem neg (hf : TrainScale w f u r) : TrainScale w (-f) u r := by
  simpa using hf.smul (-1)

theorem sub (hf : TrainScale w f u r) (hg : TrainScale w g u s) :
    TrainScale w (f - g) u (r ⊔ s) := by
  rw [sub_eq_add_neg]
  exact hf.add hg.neg

end TrainScale

namespace TrainBound

theorem zero : TrainBound w 0 u 0 := by simpa using TrainBound.const w u 0
theorem one : TrainBound w 1 u 1 := by simpa using TrainBound.const w u 1

theorem closed (w u R) : IsClosed {f | TrainBound w f u R} := TrainScale.closed ..

theorem wide (hf : TrainBound w f u R) : TrainBound .wide f u R :=
  TrainScale.wide hf

theorem neg (hf : TrainBound w f u R) : TrainBound w (-f) u R :=
  TrainScale.neg hf

theorem star (hf : TrainBound w f u R) : TrainBound w (Star.star f) u R :=
  TrainScale.star hf

theorem add (hf : TrainBound w f u R) (hg : TrainBound w g u S) :
    TrainBound w (f + g) u (max R S) :=
  TrainScale.add hf hg

theorem sub (hf : TrainBound w f u R) (hg : TrainBound w g u S) :
    TrainBound w (f - g) u (max R S) :=
  TrainScale.sub hf hg

theorem mul (hf : TrainBound w f u R) (hg : TrainBound w g u S) :
    TrainBound w (f * g) u (R * S) :=
  TrainScale.mul hf hg

theorem smul (hf : TrainBound w f u R) (c : 𝓒) :
    TrainBound w (c • f) u (‖c‖ * R) :=
  TrainScale.smul hf c

theorem add_same (hf : TrainBound w f u R) (hg : TrainBound w g u R) :
    TrainBound w (f + g) u R := by simpa using hf.add hg

theorem sub_same (hf : TrainBound w f u R) (hg : TrainBound w g u R) :
    TrainBound w (f - g) u R := by simpa using hf.sub hg

theorem rsmul (hf : TrainBound w f u R) (c : 𝓡) :
    TrainBound w (c • f) u (‖c‖ * R) := by
  simpa using hf.smul (algebraMap 𝓡 𝓒 c)

theorem pow (hf : TrainBound w f u R) (n : ℕ) :
    TrainBound w (f ^ n) u (R ^ n) := by
  induction n with
  | zero => rw [pow_zero, pow_zero]; exact one
  | succ _ ih => simpa only [pow_succ] using ih.mul hf

theorem sum {ι : Type*} {t : Finset ι} {a : ι → PhysQ} (hR : 0 ≤ R)
    (h : ∀ i ∈ t, TrainBound w (a i) u R) :
    TrainBound w (∑ i ∈ t, a i) u R :=
  Finset.sum_induction _ (fun f => TrainBound w f u R) (fun _ _ => add_same) (zero.mono hR) h

end TrainBound

namespace Train

theorem one : Train w 1 := (TrainBound.one (u := 1)).train

theorem const (w) (c : 𝓒) : Train w (algebraMap 𝓒 PhysQ c) :=
  (TrainBound.const w 1 c).train

def algebra (w : Width) : Subalgebra 𝓒 PhysQ where
  carrier := {f | Train w f}
  add_mem' := add
  mul_mem' := mul
  algebraMap_mem' := const _

theorem neg (hf : Train w f) : Train w (-f) := (algebra w).neg_mem hf
theorem sub (hf : Train w f) (hg : Train w g) : Train w (f - g) :=
  (algebra w).sub_mem hf hg

theorem dt (hf : Train w f) : Train w (TrigonometricField.dt f) := hf.pd _
theorem dz (hf : Train w f) : Train w (TrigonometricField.dz f) := hf.pd _
theorem da (hf : Train w f) : Train w (PhysQ.da f) := hf.pd _
theorem dq (hf : Train w f) : Train w (PhysQ.dq f) := hf.pd _
theorem dy (hf : Train w f) : Train w (PhysQ.dy f) := hf.pd _

end Train
end

/-! ## Recovering moments

Through each compact speed strip a train integrates to a playable
macro packet, recovered canonically. This makes solutions comparable
across widths.
-/

open PhysQ

variable {w : Width} {f g : PhysQ}

namespace Train

private theorem spec (hf : Train w f) : Macro w (sumQ f) ∧ playY (sumQ f) = qBand.total f := by
  obtain ⟨_, hm, he⟩ := hf.total
  rw [PhysQ.sumQ_eq hm.t he]
  exact ⟨hm, he⟩

theorem sumQ (hf : Train w f) : Macro w (sumQ f) := (spec hf).1

theorem playY_sumQ (hf : Train w f) : playY (PhysQ.sumQ f) = qBand.total f :=
  (spec hf).2

theorem rig_sumQ (w) : RigOn PhysQ.sumQ {f | Train w f} := by
  refine (deckY.rigOn_play (w := w) ?_).mp ?_
  · exact fun _ hf => (sumQ hf).t
  intro p hp hm
  exact (hp.map (qBand.total.restrictScalars 𝓡)).congr fun _ hz =>
    (playY_sumQ (hm _ hz)).symm

theorem sumQ_sub (hf : Train w f) (hg : Train w g) :
    PhysQ.sumQ (f - g) = PhysQ.sumQ f - PhysQ.sumQ g := by
  apply PhysQ.sumQ_eq (hf.sumQ.t.sub hg.sumQ.t)
  rw [map_sub, map_sub, hf.playY_sumQ, hg.playY_sumQ]

theorem sumQ_real (hf : Train w f) (hr : Star.star f = f) :
    Star.star (PhysQ.sumQ f) = PhysQ.sumQ f := by
  symm
  apply PhysQ.sumQ_eq hf.sumQ.star.t
  rw [deckY.play_star, hf.playY_sumQ, ← qBand.total_star, hr]

theorem sumQ_column {Z : Set 𝓡} (hf : Train w f) (hg : Train w g)
    (h : EqOn f g (physQ.dom ∩ Column Z)) :
    Agree (Column Z) (PhysQ.sumQ f) (PhysQ.sumQ g) := by
  intro i y hy he
  refine deckY.apply_congr hf.sumQ.t hg.sumQ.t hy (fun s hs x hx hxy => ?_) i
  rw [hf.playY_sumQ, hg.playY_sumQ, qBand.total_apply _ hx, qBand.total_apply _ hx]
  have e : Frame.z (deckY.base x) = Frame.z y := by simp [hxy]
  have h' : Frame.z (deckY.base x) ∈ Z := by rw [e]; exact he
  exact intervalIntegral_congr fun _ hq => h ⟨⟨hx, qBand.uIcc_dom hq⟩, h'⟩

theorem sumQ_silent (hf : Train w f) (hg : Train w g)
    (h : EqOn f g (physQ.dom ∩ {x | Early (Frame.t x)}))
    (hs : Silent (PhysQ.sumQ g)) : Silent (PhysQ.sumQ f) := by
  apply (silent_playY_iff hf.sumQ.t).mp
  intro x hx he
  refine Eq.trans ?_ (hs.playY x hx he)
  rw [hf.playY_sumQ, hg.playY_sumQ, qBand.total_apply _ hx, qBand.total_apply _ hx]
  exact intervalIntegral_congr fun _ hq => h ⟨⟨hx, qBand.uIcc_dom hq⟩, he⟩

end Train

theorem TrainBound.sumQ {R} (hf : TrainBound w f pWeight R) :
    WOver (sumQ f) tWeight univ (.const R) := by
  obtain ⟨_, hm, he, hw⟩ := hf.total
  rw [PhysQ.sumQ_eq hm.t he]
  exact hw

end HarmonicTransfer

end

end OAI.MathematicalPhysics.NavierStokes
