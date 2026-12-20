module

public import OAI.NumberTheory.BSD.RADCOM.C07.E.Trials.Decoder
public import OAI.NumberTheory.BSD.RADCOM.C07.E.Trials.Coarea
public import OAI.NumberTheory.BSD.RADCOM.C07.E.Kernel
public import OAI.NumberTheory.BSD.RADCOM.C04.Slot.Theory
import OAI.NumberTheory.BSD.RADCOM.C04.Slot.Cost
import OAI.NumberTheory.BSD.RADCOM.C03.Quotient.Cost

/-!
# Paying for a directional score

On a trial realization, work at slot width equal to box mass: all
cut costs are nonnegative. Apply the coarea bound to averages of
weighted trial successes. Weights in [0,1] depending measurably on
the turn are uniformly affordable as the corresponding projectors
are integral.

This gives a directional score with a budget. Its positive-threshold
classifiers are profile hypographs and their costs there agree with
slot charges.
-/

open Filter Set MeasureTheory
open scoped ENNReal Topology Quaternion RealInnerProductSpace

noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Trials

open PhaseRF Decode

variable {W : Coh} [W.Here] {P : GoodSet} {G : QGroup} {F : PhaseRF W P G}

namespace Cell

@[expose] public def rate (c : Cell W.G) (F : PhaseRF W P G) (B : Box) (A : Set Ω) : ℝ≥0∞ :=
  (F.cutCost (F.fam.S B B.mass) (c.cut A)).toENNReal

variable {c : Cell W.G} {B : Box} {label : Zraw → Z G} {turn : Zraw → ℍ}

section Cost

local notation "S" => F.fam.S B B.mass
variable [SlotTheory] (v : F.Valid)
include v

private lemma nn {x} (hx : W.Reg S x) : 0 ≤ W.qdeg S x / F.fam.ρ :=
  div_nonneg (v.rf.qdeg_S_nonneg (v.rf.maxEval.eval_epi le_rfl) hx) v.ρ_pos.le

private lemma submod (x y) :
    (F.cutCost S (x ⊓ y)).toENNReal + (F.cutCost S (x ⊔ y)).toENNReal ≤
      (F.cutCost S x).toENNReal + (F.cutCost S y).toENNReal := by
  classical
  unfold cutCost
  by_cases hx : W.Reg S x
  swap; · simp [hx]
  by_cases hy : W.Reg S y
  swap; · simp [hy]
  simp only [ite_eq_left hx, ite_eq_left hy, ite_eq_left (hx.inf hy), ite_eq_left (hx.sup hy),
    EReal.real_coe_toENNReal]
  simp only [← Coh.qdeg.eq_def]
  rw [← ENNReal.ofReal_add (nn v (hx.inf hy)) (nn v (hx.sup hy))]
  exact le_trans (ENNReal.ofReal_le_ofReal (by
    rw [← add_div, ← add_div]
    exact div_le_div_of_nonneg_right (hx.qdeg_submod hy) v.ρ_pos.le)) ENNReal.ofReal_add_le

private lemma integral_bound {p} (hp : W.Integral S S p) :
    F.cutCost S p.ker ≤ ↑(W.d S / F.fam.ρ : ℝ) := by
  have b := hp.right.reg_bot
  have rk : W.Reg S p.ker := hp.reg_comap b
  have ri : W.Reg S p.im := by
    simpa only [p.map_full hp.on.src] using hp.reg_map hp.left.reg_full
  rw [F.cutCost_of_reg rk, EReal.coe_le_coe_iff, ← Coh.qdeg]
  refine le_trans (le_add_of_nonneg_right (nn v ri)) ?_
  rw [← add_div]
  apply div_le_div_of_nonneg_right _ v.ρ_pos.le
  simpa only [Sheet.Arr.ker, bot_sup_eq, hp.right.qdeg_bot] using hp.qdeg_comap b

end Cost

namespace Realizes
variable (h : c.Realizes F B label turn)
include h

public lemma cost [SlotTheory] [KernelTheory] (v : F.Valid) :
    Cost (range c.token) (c.rate F B) where
  toSeeds := c.seeds
  nil := by
    rw [rate, h.good.cut_empty, h.host, F.cutCost_of_reg (v.rf.bundle_S ..).reg_full,
      W.deg_full, sub_self, zero_div, EReal.coe_zero, EReal.toENNReal_zero]
  submod ha hb := by
    unfold rate
    rw [h.good.cut_union ha hb, h.good.cut_inter ha hb]
    exact submod v ..
  lsc ha hx l := by
    have ls := EReal.continuous_toENNReal.comp_lowerSemicontinuous
      (v.k.cutCost_lsc (v.rf.bundle_S B B.mass)) (fun _ _ => EReal.toENNReal_le_toENNReal)
    rw [le_liminf_iff]
    intro y hy
    exact (h.good.tendsto_cut_ae hx ha l).eventually (ls _ _ hy)

end Realizes

@[expose] public def raw (c : Cell W.G) (ω : Ω) : Zraw := (c.model.label ω).1

namespace Realizes
variable (h : c.Realizes F B label turn)
include h

section
omit [W.Here]
public lemma meas_out : Measurable (fun ω => label (c.raw ω)) :=
  h.measurable_label.comp h.good.label_law.measurable.fst

public lemma ae_turn : ∀ᵐ ω ∂c.μ,
    (label (c.raw ω)).t = (c.model.coord ω).1 ∧
    ((label (c.raw ω)).g : ℍ) = turn (c.raw ω) * c.model.g ω ∧
    ‖turn (c.raw ω)‖ = 1 :=
  h.good.label_law.quasiMeasurePreserving.ae h.turn_label

public lemma ae_coord : ∀ᵐ ω ∂c.μ, c.model.coord ω ∈ rect B := by
  rw [← h.box]
  exact h.good.laws.coord_law.quasiMeasurePreserving.ae
    (ae_restrict_mem (measurable_rect _))

public lemma ae_strip : ∀ᵐ ω ∂c.μ, label (c.raw ω) ∈ B.strip := by
  filter_upwards [h.ae_turn,h.ae_coord] with ω g b
  rw [Band.mem_strip,g.1]
  exact b.1

end
variable (v : F.Valid)
include v

lemma turn_cost [SlotTheory] {E : Set ℍ} (he : MeasurableSet E) :
    c.rate F B (c.maskEvent (turn ⁻¹' E)) ≤
      .ofReal (W.d (F.fam.S B B.mass) / F.fam.ρ) := by
  let := provideDecoder
  rw [rate, ← mask, ← (Decoder.decoded h.good).ker_proj (h.measurable_turn he)]
  exact EReal.toENNReal_le_toENNReal (integral_bound v (h.integral he))

private lemma level (Q : Profile G) (s : ℝ) (hs : s ∈ Icc 0 B.h) :
    ∃ A, c.Access A ∧ c.cut A = (F.check B B.mass Q s).ker ∧
      ∀ᵐ ω ∂c.μ, ω ∈ A ↔ (c.model.coord ω).2 < s ∧ s ≤ Q (label (c.raw ω)) := by
  have hz : MeasurableSet (B.zone Q s) := B.measurableSet_strip.inter (Q.measurable measurableSet_Ici)
  have hm := h.measurable_label hz
  have bh : B.box s ≤ B := Box.box_le.mpr ⟨le_rfl,hs.2⟩
  have clk := c.access_event (Trials.clock (B.box s))
  refine ⟨_, c.seeds.inter (h.good.access_mask hm) clk, ?_, ?_⟩
  · rw [← h.good.comap_cut hm clk, h.good.cut_event, check, v.proj_res _ _ _ hz,
      Sheet.Arr.ker_comp, h.proj hz, ← h.clock bh]
    · rfl
    · exact (F.proj_on ..).2.trans (W.η.arr_on (v.rf.valid.res ..)).1.symm
  · filter_upwards [h.ae_strip,h.ae_coord,h.good.laws.coord_ae
      (show B.box s ≤ c.box from h.box.symm ▸ bh)] with ω g b e
    rw [mem_inter_iff]
    refine (and_congr_right' e.to_iff.symm).trans ?_
    change ((label (c.raw ω) ∈ B.strip ∧ s ≤ Q (label (c.raw ω))) ∧
      ((c.model.coord ω).1 ∈ B.carrier ∧ 0 ≤ (c.model.coord ω).2 ∧ _ < (B.box s).h)) ↔ _
    rw [Band.h_box, max_eq_left hs.1, and_iff_right g, and_iff_right b.1,
      and_iff_right b.2.1, and_comm]

private lemma hypo (Q : Profile G) {X} (hx : c.Access X)
    (e : ∀ᵐ ω ∂c.μ, ω ∈ X ↔ (c.model.coord ω).2 < Q (label (c.raw ω))) :
    c.cut X = F.slotKer B B.mass Q := by
  have := h.good.finite
  have : Nonempty (Icc 0 B.h) := ⟨⟨0,le_rfl,B.h_nonneg⟩⟩
  apply le_antisymm
  · refine le_ciInf fun s => ?_
    obtain ⟨A,a,k,m⟩ := h.level v Q s s.2
    rw [← k]
    apply h.good.cut_anti a hx
    filter_upwards [e,m] with ω ex em ha
    exact ex.mpr ((em.mp ha).1.trans_le (em.mp ha).2)
  · let D := {q : ℚ // (q : ℝ) ∈ Icc 0 B.h}
    choose A a k m using fun q : D => h.level v Q q.1 q.2
    have hd : ∀ q, F.slotKer B B.mass Q ≤ c.cut (A q) := fun q => by
      rw [k]
      exact ciInf_le (OrderBot.bddBelow _) (⟨q.1,q.2⟩ : Icc 0 B.h)
    let z : D := ⟨0,by simpa using B.h_nonneg⟩
    refine (h.good.le_cut_iUnion a ((hd z).trans (h.good.cut_le (a z))) hd).trans ?_
    apply h.good.cut_anti hx (c.seeds.iUnion a)
    filter_upwards [h.ae_coord,e,ae_all_iff.mpr m] with ω b ex em hx
    obtain ⟨q,h1,h2⟩ := exists_rat_btwn (lt_min b.2.2 (ex.mp hx))
    exact mem_iUnion.mpr ⟨⟨q,b.2.1.trans h1.le,(lt_min_iff.mp h2).1.le⟩,
      (em _).mpr ⟨h1,(lt_min_iff.mp h2).2.le⟩⟩

public lemma charge_bound (Q : Profile G) {X} (hx : c.Access X)
    (e : ∀ᵐ ω ∂c.μ, ω ∈ X ↔ (c.model.coord ω).2 < Q (label (c.raw ω)))
    {r : ℝ} (hr : 0 ≤ r) (b : c.rate F B X ≤ .ofReal r) :
    F.charge B B.mass Q ≤ ↑r := by
  rw [rate, h.hypo v Q hx e] at b
  exact le_of_not_gt fun u => b.not_gt (EReal.toENNReal_lt_toENNReal (EReal.coe_nonneg.mpr hr) u)

end Realizes
end Cell

@[expose] public def score (w : Width) (e l t a p : ℝ) : ℝ :=
  max (w.A e l (t,a) + w.b * d e l (t,a) / 2 * p) 0

private def weight (q : ℍ) (i : Fin 4) (s : Bool) (R : ℍ) : ℝ :=
  max 0 (min ((1 + ⟪star R * q,ray i s⟫) / 8) 1)

private lemma weighted_prediction {q R : ℍ} (hq : ‖q‖ = 1) (hr : ‖R‖ = 1)
    (w : Width) (e l : ℝ) (x : ℝ × ℝ) (g : ℍ) :
    ∑ i, ∑ s, weight q i s R * prediction w e l i s x g =
      w.A e l x + w.b * d e l x / 2 * ⟪q,R*g⟫ := by
  have one i s : weight q i s R = (1 + ⟪ray i s,star R * q⟫) / 8 := by
    have := abs_real_inner_le_norm (star R * q) (ray i s)
    rw [norm_mul, norm_star, hq, hr, norm_ray, abs_le] at this
    rw [weight, min_eq_left (by linarith), max_eq_right (by linarith), real_inner_comm]
  have pair i :
      ∑ s, weight q i s R * prediction w e l i s x g =
        w.A e l x / 4 +
          w.b * d e l x / 2 * (⟪axis i,star R * q⟫ * ⟪axis i,g⟫) := by
    simp [one, prediction, ray, sign]
    ring
  have adj : ⟪star R * q,g⟫ = ⟪q,R*g⟫ := by
    simp [real_inner_quat_def', mul_assoc]
  simp only [pair, Finset.sum_add_distrib, ← Finset.mul_sum, Decode.dot, adj]
  simp; ring

namespace Cell

@[expose] public def signalY (c : Cell W.G) (label : Zraw → Z G)
    (w : Width) (e l : ℝ) (q : ℍ) (ω : Ω) : ℝ :=
  score w e l (label (c.raw ω)).t (c.model.coord ω).2 ⟪q,((label (c.raw ω)).g : ℍ)⟫

namespace Realizes

variable {c : Cell W.G} {B : Box} {label : Zraw → Z G} {turn : Zraw → ℍ}
  (h : c.Realizes F B label turn) (v : F.Valid)

omit [W.Here] in
include h in
private lemma meas_Y (w e l q) : Measurable (c.signalY label w e l q) := by
  have cont : Continuous (fun p : Z G × (ℝ × ℝ) => score w e l p.1.t p.2.2 ⟪q,(p.1.g : ℍ)⟫) := by
    unfold score
    fun_prop
  unfold signalY
  simpa only [Function.comp_def] using cont.measurable.comp (h.meas_out.prodMk h.good.laws.coord_law.measurable)

variable [SlotTheory] [KernelTheory] {K L : ℝ}
include h v

private lemma single (hk : 0 ≤ K) (hl : 0 ≤ L)
    (bd : W.d (F.fam.S B B.mass) / F.fam.ρ ≤ K)
    {q : ℍ} {i : Fin 4} {s : Bool} {t : Trial}
    (b : F.cutCost (F.fam.S B B.mass) (c.win t i s) ≤ ↑L)
    {r : ℝ} (hr : 0 ≤ r) :
    Affordable (range c.token) (c.rate F B)
      (fun ω => r * (weight q i s (turn (c.raw ω)) * successInd t i s ω)) (r * (K + L)) := by
  have := h.good.finite
  have mw : Measurable (weight q i s) := by
    unfold weight
    exact Continuous.measurable (by fun_prop)
  refine (h.cost v).weighted ?_ ?_ hk ?_ (c.access_event (success t i s)) hl ?_ hr
  · intro u
    exact h.good.access_mask (h.measurable_turn (mw (measurableSet_Ioi (a := u))))
  · exact fun _ => ⟨le_max_left .., max_le zero_le_one (min_le_right ..)⟩
  · intro u
    exact (h.turn_cost v (mw (measurableSet_Ioi (a := u)))).trans (ENNReal.ofReal_le_ofReal bd)
  · rw [rate, h.good.cut_event]
    exact EReal.toENNReal_le_toENNReal b

private lemma affordable (hk : 0 ≤ K) (hl : 0 ≤ L)
    (bd : W.d (F.fam.S B B.mass) / F.fam.ρ ≤ K)
    (t : ℕ → Trial) (ht : ∀ k, c.Legal (t k)) (inj : Function.Injective (fun k => (t k).n))
    {w : Width} (hw : ∀ k, c.w (t k).n = w)
    {e l} (le : Tendsto (fun k => (t k).e) atTop (𝓝 e))
    (ll : Tendsto (fun k => (t k).l) atTop (𝓝 l))
    (b : ∀ k i s, F.cutCost (F.fam.S B B.mass) (c.win (t k) i s) ≤ ↑L)
    {q : ℍ} (hq : ‖q‖ = 1) :
    Affordable (range c.token) (c.rate F B) (c.signalY label w e l q) (8 * (K + L)) := by
  have := h.good.finite
  let partialY n i s ω :=
    weight q i s (turn (c.raw ω)) * av n (fun k => successInd (t k) i s ω)
  have one n i s :
      Affordable (range c.token) (c.rate F B) (partialY n i s) (K + L) := by
    have a := (h.cost v).sum (block n) fun k =>
      h.single v hk hl bd (q := q) (b k i s) (r := ((4:ℝ)^n)⁻¹) (by positivity)
    rw [card_block, Nat.cast_pow, Nat.cast_ofNat, mul_inv_cancel_left₀ (by positivity)] at a
    unfold partialY
    simp_rw [← av_mul, av, smul_eq_mul, Finset.mul_sum]
    exact a
  have all n : Affordable (range c.token) (c.rate F B) (fun ω => ∑ i, ∑ s, partialY n i s ω)
      (8 * (K + L)) := by
    convert (h.cost v).sum Finset.univ (fun i => (h.cost v).sum Finset.univ (one n i)) using 1
    simp; ring
  apply (h.cost v).limit all (h.meas_Y ..) (fun _ => le_max_right ..)
  filter_upwards [h.ae_turn,
    ae_all_iff.mpr fun i => ae_all_iff.mpr (ae_limit h.good h.good.laws t ht inj hw le ll i)]
    with ω hr lim
  rw [signalY, score, hr.1, hr.2.1, Prod.mk.eta, ← weighted_prediction hq hr.2.2]
  have a := tendsto_finsetSum Finset.univ fun i _ => tendsto_finsetSum Finset.univ fun s _ =>
    (lim i s).const_mul (weight q i s (turn (c.raw ω)))
  rw [max_eq_left (ge_of_tendsto a (.of_forall fun n => (all n).nonneg ω))]
  exact a

public lemma offer {M} (hm : 0 < M) (hb : 0 < B.h) (hk : 0 ≤ K)
    (bd : W.d (F.fam.S B B.mass) / F.fam.ρ ≤ K * B.nuLo * B.h^2)
    (cheap : c.Cheap F B M L)
    {w} (hw : Width.Sized w B M) {q : ℍ} (hq : ‖q‖ = 1) :
    ∃ e ∈ Icc (M * B.nuLo * B.h) (2 * M * B.nuLo * B.h),
      Affordable (range c.token) (c.rate F B) (c.signalY label w e (2 * B.nuLo) q)
        (8 * (K + max L 0) * B.nuLo * B.h^2) := by
  obtain ⟨u,hu,wu⟩ := extraction_of_frequently_atTop (h.good.repeat_width w)
  choose E he b using fun k => cheap (u k) (by rwa [wu])
  obtain ⟨e,m,s,hs,t⟩ := isCompact_Icc.tendsto_subseq he
  refine ⟨e,m,?_⟩
  rw [show 8 * (K + max L 0) * B.nuLo * B.h^2 =
    8 * (K * B.nuLo * B.h^2 + max L 0 * B.nuLo * B.h^2) by ring]
  refine h.affordable v (by positivity) (by positivity) bd
    (fun k => ⟨u (s k), E (s k), 2 * B.nuLo⟩) ?_ (hu.comp hs).injective (fun _ => wu _) t
    tendsto_const_nhds (fun k i s => (b _ i s).trans (by gcongr; exact le_max_left ..)) hq
  intro k
  change (c.w (u (s k))).Legal c.box _ _
  rw [wu, h.box]
  exact Width.legal_of_sized hw hm hb (he _)

end Realizes
end Cell
end OAI.NumberTheory.BSD.RADCOM.Trials
