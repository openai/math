module
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Packet.Leakage
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Packet.Back

/-!
# Leakage for the back action

[EPacket.Symbol, Slice.3] The exact cancellation identity Y(J) = 0
lets us differentiate cleanly in the chart calculation:

* gauge action J is Lie derivative of metric, with a scale form;
* its variation along our chart arc is itself pure gauge minus chart
  action on J;
* hence Z = tester variation − test after chart action
  also annihilates gauge (`Z_J`);
* on graph Z agrees with the row of `Back`; as for generator
  leakage we infer the row's smallness in x columns, and thus
  agreement with the back symbol for waves with small constraints
  (`Z_back`).

Next `PlaneAPI` for comparison to general canonical variations on
physical representatives.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Packet

set_option autoImplicit false
open scoped Accelerate FastAdditive FastComplex

@[expose] public section
noncomputable section

open scoped Dominance Est Price

open ER PS Pad
open scoped Matrix Matrix.Norms.Elementwise

/-! ## Gauge variation

We now vary the extraction rule and the metric simultaneously, along
a chart orbit. The geometric identity needed here is elementary Lie
naturality. We prove it locally and in the frozen scale convention, by
direct differentiation. This calculation places no equation on the
gauge field.
-/

namespace Lie
open scoped PD

def L (G : Glass) (v : VecF) (h : TenF) : TenF := G.fr.J h v

def adv (w v : VecF) : VecF :=
  fun y => ∑ i, w y i • pd i v y

def br (w v : VecF) : VecF := fun y => adv w v y - adv v w y

section

variable {G : Glass} {w v : VecF} {h : TenF} {y : X 4}

theorem coord (i j : Fin 4) :
    L G v h y s(i, j) = ∑ k, (v y k * (pd k h y s(i, j) + 2 * G.z y k * h y s(i, j)) +
      pd i v y k * h y s(k, j) + pd j v y k * h y s(i, k)) := by
  unfold L Frozen.J Raw.J
  simp only [Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Raw.physD,
    Glass.z, grad4]
  have two : 2 * (half : ℝ) = 1 := by simp [half]
  simp only [ER.pack, Raw.mv, unpack, Sym2.lift_mk]
  rw [← mul_assoc 2 half, two, one_mul]
  simp only [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Sym2.eq_swap (a := j) (b := k)]
  ring

variable (hz : CAt 1 G.z y) (hv : CAt 2 v y) (hw : CAt 2 w y) (hh : CAt 2 h y)

include hz hv hh in
theorem reg : CAt 1 (L G v h) y := by
  refine contDiffAt_pi.mpr fun i => ?_
  induction i using Sym2.ind with
  | _ i j =>
    change CAt 1 _ _
    simp only [coord]
    est

include hz hv hh in
theorem pd_coord (a i j : Fin 4) :
    pd a (L G v h) y s(i, j) = ∑ k, (
      pd a v y k * (pd k h y s(i, j) + 2 * G.z y k * h y s(i, j)) +
      v y k * (pd a (pd k h) y s(i, j) + (2 * pd a G.z y k * h y s(i, j) +
        2 * G.z y k * pd a h y s(i, j))) +
      (pd a (pd i v) y k * h y s(k, j) + pd i v y k * pd a h y s(k, j)) +
      (pd a (pd j v) y k * h y s(i, k) + pd j v y k * pd a h y s(i, k))) := by
  have he : pd a (fun x => L G v h x s(i, j)) y = pd a (L G v h) y s(i, j) :=
    pd_clm a (.proj _) (reg hz hv hh).diff1
  rw [← he]
  simp only [coord]
  pdiff
  rfl

include hw hv in
theorem adv_reg : CAt 1 (adv w v) y := by unfold adv; est

include hw hv hz hh in
theorem comm (hc : ∀ i j, pd i G.z y j = pd j G.z y i) :
    L G w (L G v h) y - L G (adv w v) h y = L G v (L G w h) y - L G (adv v w) h y := by
  funext ij
  induction ij using Sym2.ind with
  | _ i j =>
    simp only [Pi.sub_apply]
    -- Only expand the outer L before using pd_coord.
    rw [coord, coord (v := v) (h := L G w h), coord (v := adv w v), coord (v := adv v w)]
    simp only [pd_coord hz hv hh, pd_coord hz hw hh, coord]
    have hp {w v : VecF} (hw : CAt 2 w y) (hv : CAt 2 v y) (k) :
        pd k (adv w v) y = ∑ a, (pd k w y a • pd a v y + w y a • pd k (pd a v) y) := by
      unfold adv
      pdiff
      rfl
    simp only [hp hw hv, hp hv hw]
    simp only [adv, Finset.sum_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      ← Finset.sum_add_distrib, Finset.mul_sum, Finset.sum_mul]
    -- Four double sums: advance direction outer in the first and third;
    -- inner in second and fourth.
    conv_lhs => rhs; rw [Finset.sum_comm]
    conv_rhs => lhs; rw [Finset.sum_comm]
    simp only [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    rw [pd_comm a b hh, pd_comm a i hv, pd_comm a j hv,
      pd_comm b i hw, pd_comm b j hw, hc a b]
    ring

include hw hv hz hh in
theorem comm' (hc : ∀ i j, pd i G.z y j = pd j G.z y i) :
    L G w (L G v h) y - L G v (L G w h) y = L G (br w v) h y := by
  have hvw := (adv_reg hw hv).diff1
  have hwv := (adv_reg hv hw).diff1
  rw [sub_eq_sub_iff_sub_eq_sub.mp (comm hz hv hw hh hc)]
  funext ij
  induction ij using Sym2.ind with
  | _ i j =>
    have pdbr k : pd k (br w v) y = _ := pd_sub k hwv hvw
    simp only [Pi.sub_apply, coord, br, pdbr, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun _ _ => ?_
    ring

end

section
variable {G : Glass} {v : VecF} {y : X 4} (hz : CAt 1 G.z y) (hv : CAt 2 v y)

def shift (G : Glass) (W : Change) (t : ℝ) := G.vary (t • G.changeDir W)

variable (W : Change)

theorem shift_g (t : ℝ) :
    (shift G W t).g = fun x =>
      G.g x + t • (-(L G W.v G.g x + W.l x • G.g x)) := rfl

theorem shift_z (t : ℝ) (i : Fin 4) :
    (shift G W t).z y i = G.z y i + t * ((1 / 2) * pd i W.l y) := rfl

def gauge (G : Glass) (v : VecF) : TenF := L G v G.g

/-- Variation of the gauge, expressed as gauge minus chart action. -/
def vary (G : Glass) (W : Change) (v : VecF) : TenF :=
  fun y => gauge G (br W.v v) y - G.act W (gauge G v) y

variable (hw : CAt 2 W.v y) (hl : CAt 1 W.l y) (hg : CAt 2 G.g y)
  (hc : ∀ i j, pd i G.z y j = pd j G.z y i)
include hz hv hw hl hg hc

theorem quad :
    ∃ q, ∀ t : ℝ, gauge (shift G W t) v y =
      gauge G v y + t • vary G W v y + t • t • q := by
  let A := L G W.v G.g
  have ha : CAt 1 A y := reg hz hw hg
  have dp t i : pd i (shift G W t).g y = pd i G.g y + t •
      (-(pd i A y + (pd i W.l y • G.g y + W.l y • pd i G.g y))) := by
    rw [shift_g]
    change pd i (fun x => G.g x + t • (-(A x + W.l x • G.g x))) y = _
    pdiff
    rfl
  refine ⟨∑ i, (v y i * pd i W.l y) • (-(A y + W.l y • G.g y)), fun t => ?_⟩
  have he : vary G W v y = -L G v A y - W.l y • L G v G.g y := by
    rw [vary, gauge, ← comm' hz hv hw hg hc]
    dsimp only [A]
    change _ - (L G W.v (L G v G.g) y + W.l y • L G v G.g y) = _
    abel
  rw [he]
  unfold gauge
  funext ij
  induction ij using Sym2.ind with
  | _ i j =>
    simp only [Pi.add_apply, Pi.sub_apply, Pi.neg_apply, Pi.smul_apply, smul_eq_mul]
    rw [coord, coord (h := G.g), coord (h := A)]
    simp only [shift_z, dp]
    simp only [shift_g, Finset.sum_apply, Pi.add_apply, Pi.neg_apply, Pi.smul_apply,
      smul_eq_mul, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib,
      ← Finset.sum_neg_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun _ _ => ?_
    dsimp only [A]
    ring

theorem fan_quad [Cur] (S : Scope) (t : ℝ) :
    S.fan • gauge (S.vary G W t) v y =
    S.fan • gauge G v y + t • vary G W v y +
    t • t • (S.fan • gauge (S.vary G W 1) v y - S.fan • gauge G v y - vary G W v y) := by
  obtain ⟨q, he⟩ := quad hz hv W hw hl hg hc
  have h (r : ℝ) :
      S.fan • gauge (S.vary G W r) v y =
      S.fan • gauge G v y + r • vary G W v y + r • r • S.fan⁻¹ • q := by
    have hr : S.vary G W r = shift G W (S.fan⁻¹ * r) := by
      rw [Scope.vary, shift, mul_comm, mul_smul]
    rw [hr, he, smul_add, smul_add, mul_smul, smul_inv_smul₀ S.fan_ne,
      mul_smul, smul_inv_smul₀ S.fan_ne, mul_smul, smul_comm S.fan⁻¹ r]
  rw [h, h, one_smul, one_smul, one_smul]
  rw [add_assoc (_ • gauge G v y) (vary G W v y), add_sub_cancel_left, add_sub_cancel_left]

end
end Lie

open Packet.Frame

variable {S : Scope} {P : Patch S} {a b m d : ℝ}

/-! ## Chart correction and variation on amplitudes -/

namespace Drift

variable (W : Drift P b) (N : Node P) (p : Pitch P)

/-- Chart action on waves. -/
def act (u : P.Av IdS) :=
  (W.action N).q ▶ u + ∑ i, (W.wind i).q ▶ p.diff i u

@[est]
theorem act_phys {u : P.Av IdS} {v : ℋ (CF IdS)} (hu : p.Phys u v) :
    p.Phys (W.act N p u) (cpx (N.g.act W.val) v) := by
  unfold act
  refine Pitch.Phys.congr (by est <;> intros <;> rfl) fun x hx => ?_
  evt [(hu.uc hx).diff le_top] with hd
  refine rp_ext fun r => ?_
  rw [rp_cpx, Glass.act_eq]
  dsimp only [action, wind, Back.wind]
  simp only [map_add, map_sum, Join.m_vec, Join.m_scalar, rp_mul, Complex.coe_smul, map_smul,
    pd_clm _ _ hd]

theorem act_miss (u : P.Av IdS) :
    W.act N p u =
    W.correct N 1 ▶ u + (W.wind 0).q ▶ N.miss .e p u := by
  have he : (W.wind 0).q ⋅₀ N.vel .e 1 =
      (W.wind 0).q ⋆[(1 : Coin P)] N.vel .e 1 :=
    (Coin.slow_left _ (f := Back.wind W.val 0) (W.wind 0).has).symm
  simp only [act, correct_eq, Coin.push_one, he,
    Pairing.add_left, scalar_play, star_play]
  rw [Fin.sum_univ_succ]
  simp only [breeze, Pairing.sum_left, play_xi p, Node.miss, Pairing.sub_right]
  abel

/-- Variation on symbol side, holding the waveform fixed. -/
def deltaY (u : P.Av IdS) :=
  test0.delta N W 1 ▶ u + test1.delta N W 1 ▶ p.diff 0 u

/-- Corrected tester variation. -/
def Z (u : P.Av IdS) := W.deltaY N p u - N.Y p (W.act N p u)

def remainder (v : P.Av IdS) :=
  test1.delta N W 1 ▶ v -
    (test1.q N 1 ▶ W.correct N 1 ▶ v + N.Y p ((W.wind 0).q ▶ v))

/-- `Z` reads with `row` on graph; exact miss formula useful for
approximate graph solutions. -/
theorem Z_miss (u : P.Av IdS) :
    W.Z N p u = W.row N 1 ▶ reading.q N 1 ▶ u + W.remainder N p (N.miss .e p u) := by
  rw [← star_play, row_read]
  simp only [Z, deltaY, act_miss, Node.Y_add, remainder, test_eq]
  rw [Node.Y, p.diff_play, N.fold_miss .e, N.fold_miss .e]
  simp only [Coin.push_one, star_play, Pairing.add_left, Pairing.add_right, Pairing.sub_left]
  abel

@[est]
theorem remainder_bd {v : P.Av IdS} (hv : v.Bd m) :
    (W.remainder N p v).Bd (m + b + P.ℓ / 2) := by
  unfold remainder; est; cash P

theorem Z_graph {u : P.Av IdS} (hu : N.Graph .e p u) :
    W.Z N p u = W.row N 1 ▶ reading.q N 1 ▶ u := by
  rw [Z_miss, hu.miss_zero]
  simp only [remainder, Node.Y, Pairing.zero_right, Arr.zero, add_zero, sub_zero]

def slope : (Fin 4 → X 4) →L[ℝ] Mx (Fin 4) (Fin 4) :=
  cxL.comp (ContinuousLinearMap.pi fun i => ContinuousLinearMap.pi fun j =>
    (.proj i : X 4 →L[ℝ] ℝ).comp (.proj j))

def slopeInk : P.amp.Ink (b + P.d) (Mx (Fin 4) (Fin 4)) where
  rep x := slope (grad4 W.val.v x)
  ok := (W.field_id.fst.grad.okMat.clm slope).spot

/-- Bracket on amplitudes. -/
def bracket (v : P.Av (Fin 4)) :=
  (∑ i, (W.wind i).q ▶ p.diff i v) - W.slopeInk.q ⋅₀ v

@[est]
theorem bracket_phys {u : P.Av (Fin 4)} {v : ℋ (CF (Fin 4))} (hu : p.Phys u v) :
    p.Phys (W.bracket p u) (cpx (Lie.br W.val.v) v) := by
  unfold bracket
  refine Pitch.Phys.congr (by est; intros; rfl) fun x hx => ?_
  evt [(hu.uc hx).diff le_top] with hd
  refine rp_ext fun r => ?_
  rw [rp_cpx]
  change rp r ((∑ i, (W.val.v x i : ℂ) • pd i v x) -
    cx (Matrix.of fun i j => pd j W.val.v x i) *ᵥ v x) = _
  simp only [Lie.br, Lie.adv, map_sub, map_sum, Complex.coe_smul, map_smul, rp_mul,
    pd_clm _ _ hd]
  funext k
  simp [Matrix.mulVec, dotProduct, mul_comm]

/-- Lie-algebra variation on amplitudes. -/
def gaugeLie (v : P.Av (Fin 4)) :=
  Body.J.send N p (W.bracket p v) - W.act N p (Body.J.send N p v)

end Drift

variable {N : Node P} {p : Pitch P} {u : P.Av IdS}

/-! ## Differentiating a page identity along an arc -/

/-- Based curve in geometry space. -/
structure Curve (N : Node P) where
  g : ℋ (ℝ → Glass)
  arc : P.Arc g
  base : ∀ [Cur], g 0 = N.g

namespace Curve

variable (C : Curve N)

def plus (r : Pad.Ray) : Node P := ⟨_, C.arc.fits (S.K.val ^ r.val)
  (by dominance [r.prop])⟩

def tip : Node P := ⟨_, C.arc.fits 1 (by dominance)⟩

section
variable {A : Type} [NormedAddCommGroup A] [NormedSpace ℝ A] (a : Pen S d A)

lemma line : P.pad.Line (d * P.ℓ) (fun t => a.fn (C.g t) 1) := a.reads (1 : Coin P) C.arc

lemma origin : (a.q N 1).Has (a.fn (C.g 0) 1) := by
  est; intro; rw [C.base]; rfl

def rate : P.pad.Ink (d * P.ℓ) A := ⟨_, (C.line a).coeff 1⟩

@[est high] theorem track_plus :
    Track (fun r => a.q (C.plus r) 1) (a.q N 1) (C.rate a).q :=
  (C.line a).track (by intro; est; intro; rfl) (C.origin a) (C.rate a).has

end

/-- Variation of the tester along the curve. -/
def dY (p : Pitch P) (u : P.Av IdS) :=
  (C.rate test0).q ▶ u + (C.rate test1).q ▶ p.diff 0 u

@[est]
theorem track_Y (p : Pitch P) {u : Pad.Ray → P.Av IdS} {j j' : P.Av IdS}
    (hu : Track u j j') :
    Track (fun r => (C.plus r).Y p (u r)) (N.Y p j) (C.dY p j + N.Y p j') := by
  simp only [dY, Node.Y]
  rw [add_add_add_comm]
  est

end Curve

namespace Drift
open scoped Pad.Q

variable (W : Drift P b) (N : Node P) (p : Pitch P) (v : P.Av (Fin 4))

def curve : Curve N := ⟨_, W.arc N, Scope.vary_zero _ _⟩

theorem delta (hf : S.K.Bd d S.fan) {A : Type} [NormedAddCommGroup A] [NormedSpace ℝ A]
    (t : Pen S a A) :
    t.delta N W 1 = push hf ((W.curve N).rate t).q := by
  leafwise
  rfl

theorem deltaY_rate (hf : S.K.Bd d S.fan) :
    (W.curve N).dY p (push hf u) = W.deltaY N p u := by
  simp only [Curve.dY, deltaY, W.delta N hf, Pairing.push_left, Pairing.push_right, Arr.push]

variable (hc : ∀ x : ℋ (X 4), P.near x →
  Ev (∀ i j, pd i N.g.z x j = pd j N.g.z x i))
include hc

/-- Derivative of gauge action along a chart curve.
Multiply by fan from the outset. Checking quadratic on
representatives *exactly* lets us directly exhibit the track. -/
theorem track_J (hf : S.K.Bd d S.fan) :
    Track (fun r => push hf (Body.J.send ((W.curve N).plus r) p v))
      (push hf (Body.J.send N p v)) (W.gaugeLie N p v) := by
  let q := push hf (Body.J.send (W.curve N).tip p v) -
    push hf (Body.J.send N p v) - W.gaugeLie N p v
  obtain ⟨e, hb⟩ := q.exists_bd
  refine ⟨e, fun r => ?_⟩
  refine ((boost r.val).bd ((boost r.val).bd hb)).reframe ?_ (by price)
  dsimp only [q]
  obtain ⟨f, h⟩ := Pitch.Phys.exists_phys p v
  symm
  rw [sub_eq_iff_eq_add', gaugeLie]
  -- Work on physical representatives.
  have hr : S.K.Bd r.val (S.K.val ^ r.val) := by dominance
  have hj (N : Node P) := (h.J N).scale hf
  have hd := ((W.bracket_phys p h).J N).sub (W.act_phys N p (h.J N))
  have hq := ((hj (W.curve N).tip).sub (hj N)).sub hd
  have hpol := ((hj N).add (hd.scale hr)).add ((hq.scale hr).scale hr)
  refine Pitch.Phys.eq ((hj _).congr ?_) hpol
  intro x hx
  have hn := (ball_box hx).1
  evt [(N.geo.z.okMat x hn).uc 1 le_top, h.uc hx 2 le_top,
    W.smooth_v hn 2, W.smooth_l hn 1,
    (N.geo.metric.okMat x hn).uc 2 le_top, hc x hn] with hz hv' hw hl hg hz'
  refine rp_ext fun tint => ?_
  simp only [map_add, map_sub, map_smul, rp_cpx]
  exact Lie.fan_quad hz (hv'.clm (rp tint)) W.val hw hl hg hz' S _

/-- Differentiate Y(J) = 0 along the chart arc. -/
theorem Z_J : W.Z N p (Body.J.send N p v) = 0 := by
  obtain ⟨_, hf⟩ := S.fan_modt
  have ht := (W.curve N).track_Y p (W.track_J N p v hc hf)
  simp only [Node.Y_push, Node.Y_J, Arr.zero] at ht
  have he := ht.uniq_zero.2
  rw [deltaY_rate, gaugeLie, Node.Y_sub, Node.Y_J, zero_sub, ← sub_eq_add_neg] at he
  exact he

end Drift

/-! ## Leakage -/

namespace Drift

variable (W : Drift P b) (N : Node P)

def xRow [Cur] : Symbol (Fin 2) (Fin 4) :=
  fun z => Back.row S N.g W.val 1 z * Frame.put BIndex.x

theorem has_xRow : (W.row N 1 ⋆[(1 : Coin P)] plant[.x]).Has (W.xRow N) := by
  rw [Coin.const_right]
  est; intros; rfl

theorem leak (hc : P.Clean m N.g) :
    S.K.Bd (m + (b + P.ℓ)) (W.xRow N P.z) := by
  refine N.x_leak hc (by est) ?_ (W.has_xRow N)
  intro v hv h
  have he := W.Z_miss N N.pitch (Body.J.send N N.pitch v)
  rw [W.Z_J N N.pitch v hc.closed] at he
  rw [eq_neg_of_add_eq_zero_left he.symm]
  est [(h.x_wave hv N.tuned_pitch hc).1]; price

theorem leak_cost (hc : P.Clean m N.g) :
    P.pad.Cost (m + (b + P.ℓ)) (W.xRow N) :=
  fun _ hz => leak (P := P.atBox hz) ⟨_, Patch.Field.atBox W.field hz, W.small⟩
    ⟨_, N.fits.atBox hz⟩ (hc.atBox hz)

/-- The variation after chart correction closes on the TT coordinates
to leakage accuracy (assuming small linear constraint). -/
theorem Z_back (h : N.Graph .e p u) (hu : u.Bd 0)
    (hc : P.Clean m N.g) (hm : (Body.C.send N p u).Bd m) :
    (W.Z N p u - W.back N 1 ▶ N.Y p u).Bd (m + b + 3 / 2 * P.ℓ) := by
  rw [W.Z_graph N p h, W.back_eq, ← Coin.const_right (1 : Coin P), star_play,
    ← play_part (reading.q N 1 ▶ u), h.Y, h.C_eq,
    Pairing.add_right, Pairing.add_right, add_sub_right_comm, add_sub_cancel_right]
  rw [← star_play (b := plant[.x])]
  est [play_cost (W.has_xRow N) (W.leak_cost N hc) (u := grab[.x] ▶ reading.q N 1 ▶ u)
    (by est)]
  cash P

end Drift

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Packet
