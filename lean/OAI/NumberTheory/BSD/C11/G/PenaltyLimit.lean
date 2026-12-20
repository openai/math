module
public import OAI.NumberTheory.BSD.C11.G.PairLimit
public import OAI.NumberTheory.BSD.C11.G.Deck
public import OAI.NumberTheory.BSD.C05.Energy.Limit.LimitAPI
import OAI.NumberTheory.BSD.C11.G.PairEnergy
import OAI.NumberTheory.BSD.Prob.Energy.Area
import OAI.NumberTheory.BSD.Prob.Law.Square
import OAI.NumberTheory.BSD.Cat.Ultra.LimitMore
import OAI.NumberTheory.RankCircuits.Cash

/-!
# Penalty at limit

Fix any b dominated by the strike K on-filter, which includes **all**
b in the slow-diagonal case. Use the receipt at K+s for s≥0.
-/

public section
noncomputable section
namespace OAI.NumberTheory.BSD.C11.G
open HeckeWeil.AR Filter Topology

variable {ι : Type*} {u : Ultrafilter ι}

private lemma core_at {H : Type*} [RankLat H] {D : Degree H} {C : ℝ}
    (h : D.Bound C)
    {K δ b s d n g : ℝ} (hb : b ≤ K) (hs : 0 ≤ s)
    (hn : 2 * g ≤ n)
    (hr : d + (K-δ)*n - (K+s+(K-δ))*g ≤ D.call s + D.put (-s)) :
    4 * s * (d + (b-δ)*n - (b+s+(b-δ))*g) ≤ 2 * C := by
  have hz := Law.call_put_le_second h.finite.sq_law hs
  rw [h.finite.call_law, h.finite.put_law, h.finite.second_law] at hz
  refine le_trans (mul_le_mul_of_nonneg_left (le_trans ?_ hr) (by positivity))
    (hz.trans (mul_le_mul_of_nonneg_left h.energy_le (by norm_num)))
  cash only [mul_nonneg (sub_nonneg.mpr hb) (sub_nonneg.mpr hn)]

private lemma core {H : ι → Type*} [∀ i, RankLat (H i)] {D : ∀ i, Degree (H i)}
    (h : ∃ C, ∀ᶠ i in (u : Filter ι), (D i).Bound C)
    {K δ d n g : ι → ℝ} {b d' n' : ℝ} (hb : ∀ᶠ i in (u : Filter ι), b ≤ K i)
    (hδ : Tendsto δ u (𝓝 0))
    (hd : Tendsto d u (𝓝 d')) (hn : Tendsto n u (𝓝 n')) (hg : Tendsto g u (𝓝 0))
    (hp : 0 < n')
    (hr : ∀ s, 0 ≤ s → ∀ᶠ i in (u : Filter ι),
      d i + (K i - δ i)*n i - (K i+s+(K i-δ i))*g i ≤ (D i).call s + (D i).put (-s)) :
    d' ≤ -b * n' := by
  obtain ⟨C,hC⟩ := h
  have hng := (hg.const_mul 2).eventually_lt hn (by simpa using hp)
  by_contra! k
  have hpos : 0 < 4 * (d' + b*n') := by cash only [k]
  obtain ⟨s,hs⟩ := exists_gt (max 0 (2*C / (4 * (d' + b*n'))))
  obtain ⟨h₀,hs⟩ := max_lt_iff.mp hs
  have hbδ := hδ.const_sub b
  have hlim := ((hd.add (hbδ.mul hn)).sub ((hbδ.const_add (b+s)).mul hg)).const_mul (4*s)
  have le := le_of_tendsto hlim (b := 2*C) (by
    filter_upwards [hC,hb,hng,hr s h₀.le] with i c p q r
    exact core_at c p h₀.le q.le r)
  cash only [le,(div_lt_iff₀ hpos).mp hs]

open ShaFiniteness Stage Obj Paints MatrixDegree Plane
variable {β : Set.Ioc (0 : ℝ) 1} {flip : Bool}
variable {C : ι → Stage} [∀ i, (C i).Full] {B : Stage} [B.Full]
variable {t : Transport C B} [t.Exact] {h : t.Ultra u}
variable {V : ∀ i, (C i).Obj} {W X Y : B.Obj}
variable {p : ∀ i, Platform β (V i)} {K δ : ι → ℝ}
variable {D : PlaneDegree β W.Cut} {E : PlaneDegree β X.Cut}

private lemma tails {Yd : PlaneDegree β Y.Cut}
    (pre : ∃ c, ∀ᶠ i in (u : Filter ι), (p i).pre.Bound c)
    (hδ : Tendsto δ u (𝓝 0))
    (r : ∀ i, Trial flip (p i) (K i - δ i) (K i))
    {m : t.Link (fun i => (r i).X) X}
    (lm : RankLimit (m.rLim h) (fun i => (r i).E) E)
    (g : Gamma flip E Yd)
    (hk : m.relCut (fun i => (inr ..).comap ((r i).L true false)) g.kernel)
    (hv : m.relCut (fun i => (snd ..).map ((r i).L true false)) g.image)
    {b : ℝ} (hb : ∀ᶠ i in (u : Filter ι), b ≤ K i) :
    g.Tails b := by
  have ea : ∀ᶠ _i in (u : Filter ι), 0 ≤ sw β (A flip) :=
    .of_forall fun _ => sw_nonneg _ (A_pd flip).nonneg
  have le (i s) : s ≤ K i + s :=
    le_add_of_nonneg_left ((r i).receipt.nn.trans (r i).receipt.le)
  constructor
  · intro x hx hle
    rcases (len_nonneg x).eq_or_lt with hz|hp
    · have he : ⊥ = x := eq_of_len_eq bot_le (by rw [len_bot,hz])
      simp [← he]
    obtain ⟨a,ha⟩ := lm.recover hx
    have hg := h.toLimit.tendsto_gap_one (show m.relCut a x from ha.lim) hk
    rw [gap_eq_zero.mpr hle] at hg
    refine core pre hb hδ (ha.d_view tendsto_const_nhds ea) ha.len hg hp (fun s hs => ?_)
    filter_upwards [ha.eventually_reg] with i hi
    exact ((r i).receipt.sub (le_add_of_nonneg_right hs)
      (by rw [reg_pp]; exact hi)).trans
      (((p i).pre.antitone_call (le i s)).trans
        (le_add_of_nonneg_right ((p i).pre.put_nonneg _)))
  · intro x hx hle
    have hz : (E.pp (A flip)).d ⊤ = 0 := by
      rw [E.d_pp (A_pd flip).nonneg, g.zero, inner_zero_right]
    rcases (show len x ≤ X.vol from len_le_total x).eq_or_lt with he|hp
    · rw [he,eq_of_len_eq le_top he,hz,sub_self,mul_zero]
    obtain ⟨a,ha⟩ := lm.recover hx
    have hg := h.toLimit.tendsto_gap_one hv (show m.relCut a x from ha.lim)
    rw [gap_eq_zero.mpr hle] at hg
    rw [← sub_zero ((E.pp _).d x), ← hz]
    refine core pre hb hδ ((ha.d_view tendsto_const_nhds ea).sub
      (lm.rec_top.d_view tendsto_const_nhds ea)) ((h.toLimit.tendsto_vol_one m).sub ha.len)
      hg (sub_pos.mpr hp) (fun s hs => ?_)
    filter_upwards [ha.eventually_reg] with i hi
    exact ((r i).receipt.quo (le_add_of_nonneg_right hs)
      (by rw [reg_pp]; exact hi)).trans
      (((p i).pre.monotone_put (neg_le_neg (le i s))).trans
        (le_add_of_nonneg_left ((p i).pre.call_nonneg _)))

lemma Carrier.gamma {l : t.Link V W} {P : Present W Y}
    (c : Carrier h l p D P flip)
    (pre : ∃ c, ∀ᶠ i in (u : Filter ι), (p i).pre.Bound c)
    (hδ : Tendsto δ u (𝓝 0))
    (r : ∀ i, Trial flip (p i) (K i - δ i) (K i))
    {m : t.Link (fun i => (r i).X) X}
    (lm : RankLimit (m.rLim h) (fun i => (r i).E) E)
    {F : PlaneDegree β (W ×ₒ X).Cut}
    (lf : RankLimit ((l.prod m).rLim h) (fun i => (r i).F) F) :
    ∃ g : Gamma flip E c.accord.target,
      ∀ b, (∀ᶠ i in (u : Filter ι), b ≤ K i) → g.Tails b := by
  have v : Tendsto (fun i => (r i).X.vol) u (𝓝 Y.vol) :=
    c.vol.congr fun i => (r i).vol.symm
  have z : E.d ⊤ = 0 :=
    tendsto_nhds_unique lm.rec_top.d (tendsto_const_nhds.congr fun i =>
      funext fun _ => (r i).zero.symm)
  let L a b := (l.prod m).cut (fun i => (r i).L a b)
  have good (a b) : F.reg (L a b) ∧ 0 ≤ F.d (L a b) :=
    lf.limit_lower (a := fun i => (r i).L a b) (.of_forall fun i => (r i).reg a b)
      tendsto_const_nhds (.of_forall fun i _ => (r i).good a b)
  let M : Mixed P D E := {
    mass := tendsto_nhds_unique (h.toLimit.tendsto_vol_one m) v
    zero := congrFun z ()
    F
    pair := Pairing.limit c.limit.toRankLimit lm lf (fun i => (r i).pair)
    L
    pattern := Pattern.limit (m := m) h.toLimit (fun i => (r i).pattern)
      c.mark c.cross v (fun _ _ => rfl)
    reg := fun a b => (good a b).1
    nonneg := fun a b => (good a b).2 ()
  }
  refine ⟨M.gamma c.accord,fun _ hb => tails pre hδ r lm _ ?_ ?_ hb⟩
  · rw [Mixed.kernel_gamma]
    exact (l.rel_inr m).comap ((l.prod m).rel_cut _)
  · rw [Mixed.image_gamma]
    exact (l.rel_snd m).map ((l.prod m).rel_cut _)

end OAI.NumberTheory.BSD.C11.G

namespace OAI.NumberTheory.BSD.C11.G.Deck

open HeckeWeil.AR ShaFiniteness Stage Obj Paints MatrixDegree Plane Filter Topology

variable {ι : Type} {u : Ultrafilter ι}
variable {β : Set.Ioc (0 : ℝ) 1} {flip : Bool}
variable {C : ι → Stage} [∀ i, (C i).Full] {B : Stage} [B.Full]
variable {t : Transport C B} [t.Exact] {h : t.Ultra u}
variable {V : ∀ i, (C i).Obj} {W Y : B.Obj}
variable {p : ∀ i, Platform β (V i)} {D : PlaneDegree β W.Cut} {P : Present W Y}
variable {l : t.Link V W} {e : (twoInk β).Euler}

variable {K δ : ι → ℝ}
variable (c : Deck h l p D P flip e)
variable (r : ∀ i, Trial flip (p i) (K i - δ i) (K i))
variable (b : ∃ C, ∀ᶠ i in (u : Filter ι), ((r i).E.pp (A flip)).Bound C)
include c b

private lemma fit : Fit u (fun i => (r i).E) e where
  ei := ⟨_, c.middle, .of_forall fun i => (r i).ei⟩
  bdd := by
    obtain ⟨M,g⟩ := b
    refine ⟨_, sw_pd _ (A_pd flip), M, g.mono fun i k => ?_⟩
    rw [← MatrixDegree.pp]
    exact k.energy_le

private lemma fit_both : ∃ e', Fit u (fun i => (r i).F) e' := by
  have a := (A_pd flip).nonneg
  obtain ⟨M,bM⟩ := c.limit.bdd_energy ‖sw β (A flip)‖
  obtain ⟨N,bN⟩ := b
  obtain ⟨e',he⟩ := c.both
  refine ⟨e', ⟨_, he, .of_forall fun i => (r i).mixed⟩, _, sw_pd _ (A_pd flip), M+N, ?_⟩
  filter_upwards [bM,bN,c.limit.eventually_finite_view] with i hi ki fi
  rw [← MatrixDegree.pp]
  have hf : ((p i).D.pp (A flip)).Finite := by
    rw [MatrixDegree.pp]
    exact fi _ (sw_nonneg _ a)
  rw [((r i).pair.pp a).energy hf ki.finite]
  refine add_le_add ?_ ki.energy_le
  rw [MatrixDegree.pp]
  exact hi _ (sw_nonneg _ a) le_rfl

/-- The limit fits both patterns:
bounded penalty gives comparison, diverging penalty gives isometry. -/
lemma take_limit [LimitAPI] [UFree u] (hδ : Tendsto δ u (𝓝 0)) :
    Fit u (fun i => (r i).E) e ∧
    ∃ (X : B.Obj) (R : RLim u 1 (fun i => (r i).X.Cut) X.Cut) (E : PlaneDegree β X.Cut),
      IsLimit R (fun i => (r i).E) E ∧
      ∃ g : Gamma flip E c.accord.target, ∀ k, (∀ᶠ i in (u : Filter ι), k ≤ K i) → g.Tails k := by
  have ha : t.adm (fun i => (r i).X) := by
    refine h.adm ⟨Y.vol + 1, ?_⟩
    refine (c.vol.eventually (ge_mem_nhds (lt_add_one _))).mono fun i k => ?_
    simpa only [Pi.one_apply, one_mul, (r i).vol] using k
  obtain ⟨X,⟨m⟩⟩ := t.has ha
  have hm := fit c r b
  have lm := hm.isLimit (m.rLim h)
  obtain ⟨e',he⟩ := fit_both c r b
  have lf := he.isLimit ((l.prod m).rLim h)
  exact ⟨hm,X,_,_,lm,c.toCarrier.gamma c.bound hδ r lm.toRankLimit lf.toRankLimit⟩

end OAI.NumberTheory.BSD.C11.G.Deck
