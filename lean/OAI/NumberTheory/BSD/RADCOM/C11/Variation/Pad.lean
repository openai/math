module
import OAI.NumberTheory.BSD.RADCOM.HMat.Cone
public import OAI.NumberTheory.BSD.RADCOM.C11.Variation.CellPressure
import OAI.NumberTheory.BSD.RADCOM.C11.Variation.CellEnergy
import OAI.NumberTheory.BSD.RADCOM.C10.Var.DivPull
import OAI.NumberTheory.BSD.RADCOM.Pressure.Basic

/-! Globalize Dual by padding each end with one move.
Then a boundary correction suffices regardless of the width hypothesis. -/

@[expose] public noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Variation
open OAI.NumberTheory.HeckeWeil.AR OAI.NumberTheory.ShaFiniteness C10 C10.DualVar Filter
open scoped RealInnerProductSpace Topology

variable {L : Type*} [RankLat L] {D : Type}

/-- Probe and width. -/
abbrev Loc (D : Type) := QCol D × ℝ

structure Petition (c : Cell L D) (N I J : Type) [Fintype I]
    [LinearOrder N] [OrderBot N] [OrderTop N] where
  Y : HMat D
  length : ℝ
  m : I → Move N
  B : N → L
  o : I → Offer D L J
  psd : 0 ≤ Y
  path : Path m length
  label : Label B (c.test Y) ⊥ ⊤
  offer : ∀ i, (o i).Ok (c.test Y)

namespace Petition
variable {N I J : Type} [Fintype N] [Fintype I] [Fintype J]
variable [LinearOrder N] [OrderBot N] [OrderTop N]
variable {c : Cell L D} (P : Petition c N I J)

def current {E : Type} (f : I → Loc E) (p : Loc D) : Loc E :=
  ∑ i, delta c.h P.B (P.m i) p • f i

def dirs (β : Beta) (i : I) := dir β.val⁻¹ P.Y (P.o i).twist

def price (p : Loc D) :=
  ∑ i, (cost (c.test P.Y) P.B (P.m i) (P.o i) - gain c.h P.B (P.m i) (P.o i) p)

/-- Horizontal endpoint pressure. -/
def pay (U : L) (p : Loc D) := (c.h p.1).P (.single P.length U) p.2

def cap (β : Beta) := β.val⁻¹ * P.Y.tr

def global (β : Beta) (p : Loc D) :=
  P.price p + P.cap β * (P.pay ⊥ p + P.pay ⊤ p - p.2 * total L)

def toll (e : QEuler D) (p : Loc D) := e p.1.cov P.Y

set_option linter.unusedSectionVars false

variable (hc : c.Base)
include hc

lemma continuous_current {E : Type} (f : I → Loc E) : Continuous (P.current f) :=
  continuous_finsetSum _ fun i _ =>
    (hc.continuous_delta (P.path.ok i) P.label.reg).smul continuous_const

lemma continuous_price : Continuous P.price :=
  continuous_finsetSum _ fun i _ =>
    continuous_const.sub (hc.continuous_gain (P.path.ok i) P.label.reg (P.offer i).reg)

lemma continuous_pay {U} (hU : c.d.Reg U) : Continuous (P.pay U) :=
  hc.pressure ((Pens.single_nonneg _ U).mpr P.path.pos.le) (fun _ => hU)
    continuous_fst continuous_snd

lemma continuous_global (β) : Continuous (P.global β) :=
  (P.continuous_price hc).add <| continuous_const.mul <|
    ((P.continuous_pay hc hc.ebase.bot).add (P.continuous_pay hc hc.ebase.top)).sub
      (continuous_snd.mul continuous_const)

omit hc in
lemma continuous_toll [Finite D] (e) : Continuous (P.toll e) := by
  unfold toll
  fun_prop

lemma global_eq {β : Beta} (hf : c.Fit β) {p : Loc D}
    (hp : p ∈ region β.val⁻¹ P.length) :
    P.global β p = P.price p := by
  rw [global, pay, pay, hc.start hf hp.2.le, hc.finish hf hp.1.le]
  ring

omit hc
/-! ## Padding -/

variable (h : ℝ)

def extra (N : Type) [LinearOrder N] [OrderTop N] [OrderBot N] (h : ℝ) : N → ℝ :=
  Pi.single ⊥ h + Pi.single ⊤ h

def pad (m : Move N) : Move N := { m with rest := m.rest + extra N h }

def side (n : N) : Move N := ⟨⊥, ⊤, h, Pi.single n (P.length + h)⟩

def padded : (I ⊕ Bool) → Move N :=
  Sum.elim (fun i => pad h (P.m i)) (fun b => if b then P.side h ⊤ else P.side h ⊥)

lemma pad_state (m : Move N) (n) :
    (pad h m).state n = m.state n + extra N h :=
  add_right_comm _ _ _

lemma side_lo : (P.side h ⊥).state ⊤ = Pi.single ⊥ P.length + extra N h := by
  simp [side, Move.state, extra, Pi.single_add, add_assoc]

lemma side_hi : (P.side h ⊤).state ⊥ = Pi.single ⊤ P.length + extra N h := by
  dsimp [side, Move.state, extra]
  rw [Pi.single_add, add_right_comm, add_assoc]

lemma side_eq (n : N) : (P.side h n).state n = Pi.single n (P.length + h + h) := by
  simp [side, Move.state, Pi.single_add]

lemma single_nn (n k : N) {t : ℝ} (ht : 0 ≤ t) : 0 ≤ (Pi.single n t : N → ℝ) k := by
  rw [Pi.single_apply]
  split_ifs <;> simp [ht]

lemma padded_path {h} (hh : 0 < h) : Path (P.padded h) (P.length + h + h) where
  pos := add_pos (add_pos P.path.pos hh) hh
  ok := by
    rintro (i|(_|_))
    · exact ⟨(P.path.ok i).le, (P.path.ok i).pos, fun k =>
        add_nonneg ((P.path.ok i).nonneg k)
          (add_nonneg (single_nn ⊥ k hh.le) (single_nn ⊤ k hh.le))⟩
    all_goals
      exact ⟨bot_le, hh, fun k => single_nn _ k (add_pos P.path.pos hh).le⟩
  telescope f := by
    rw [Fintype.sum_sum_type, Fintype.sum_bool]
    change (∑ i, (f ((pad h (P.m i)).state (P.m i).hi) -
        f ((pad h (P.m i)).state (P.m i).lo))) +
      ((f ((P.side h ⊤).state ⊤) - f ((P.side h ⊤).state ⊥)) +
        (f ((P.side h ⊥).state ⊤) - f ((P.side h ⊥).state ⊥))) = _
    simp only [pad_state]
    rw [P.path.telescope (fun y => f (y + extra N h)), side_hi, side_lo, side_eq, side_eq]
    ring

lemma loss_add (a b : N → ℝ) (U) :
    (Pens.mk (a + b) P.B).loss U = (Pens.mk a P.B).loss U + (Pens.mk b P.B).loss U := by
  simp [Pens.loss, add_mul, Finset.sum_add_distrib]

lemma loss_single (n) (U) :
    (Pens.mk (Pi.single n h) P.B).loss U = h * gap U (P.B n) := by
  simp [Pens.loss, Pi.single_apply, gap]

lemma loss_extra (a : N → ℝ) (U) :
    (Pens.mk (a + extra N h) P.B).loss U = (Pens.mk a P.B).loss U + h * len U := by
  rw [extra, loss_add, loss_add, loss_single, loss_single, P.label.bot, P.label.top_eq,
    gap_of_ge bot_le, len_bot, gap_of_le le_top, sub_zero, mul_zero, add_zero]

def rise (h : ℝ) (p : Loc D) : Loc D := (p.1, h + p.2)

def watch (a : N → ℝ) (p : Loc D) := (c.h p.1).P ⟨a,P.B⟩ p.2

lemma watch_single (n) (p) : P.watch (Pi.single n h) p =
    (c.h p.1).P (.single h (P.B n)) p.2 :=
  Deg.P_congr (fun _ => Iff.rfl) (fun _ _ => by
    rw [Deg.pObj, Deg.pObj, loss_single, Pens.loss_single])

lemma watch_extra (a) (p) : P.watch (a + extra N h) (rise h p) = P.watch a p :=
  Deg.P_congr (fun _ => Iff.rfl) (fun _ _ => by
    rw [Deg.pObj, Deg.pObj, loss_extra]; dsimp only [rise]; ring)

lemma delta_eq (m : Move N) (p) : delta c.h P.B m p =
    P.watch (m.state m.hi) p - P.watch (m.state m.lo) p := by
  unfold delta deltaAt
  refine congrArg₂ (· - ·) ?_ ?_ <;>
    exact Deg.P_congr (fun _ => Iff.rfl) (fun _ _ => by
      rw [Deg.pObj, Deg.pObj, Move.pen, Pens.loss_push, Move.state, loss_add, loss_single])

lemma pad_deltaAt (m : Move N) (U) (p) :
    deltaAt c.h P.B (pad h m) U (rise h p) = deltaAt c.h P.B m U p := by
  have aux (V) :
      (c.h p.1).P ((pad h m).pen P.B V) (h+p.2) = (c.h p.1).P (m.pen P.B V) p.2 := by
    refine Deg.P_congr (fun _ => Iff.rfl) (fun _ _ => ?_)
    rw [Deg.pObj, Deg.pObj, Move.pen, Pens.loss_push, Move.pen, Pens.loss_push]
    dsimp only [pad]
    rw [loss_extra]
    ring
  exact congrArg₂ (· - ·) (aux U) (aux (P.B m.lo))

lemma pad_delta (m : Move N) (p) :
    delta c.h P.B (pad h m) (rise h p) = delta c.h P.B m p :=
  P.pad_deltaAt h m _ p

lemma pad_gain (m) (o : Offer D L J) (p) :
    gain c.h P.B (pad h m) o (rise h p) = gain c.h P.B m o p := by
  simp only [gain, pad_delta, pad_deltaAt]
  rfl

def ask (L : Type*) (J D : Type) [Bot L] (t : ℝ) : Offer D L J :=
  ⟨t, ⟨fun _ => 0, fun _ => ⊥⟩, 0⟩

def padPet (hc : c.Base) {h : ℝ} (hh : 0 < h) (β : Beta) : Petition c N (I ⊕ Bool) J where
  Y := P.Y
  length := P.length + h + h
  m := P.padded h
  B := P.B
  o := Sum.elim P.o (fun b => ask L J D (if b then P.cap β else -P.cap β))
  psd := P.psd
  path := P.padded_path hh
  label := P.label
  offer := by
    rintro (i|b)
    · exact P.offer i
    · exact ⟨fun _ => le_rfl, fun _ => hc.ebase.bot⟩

lemma ask_gain (m) (t) (p) :
    gain c.h P.B m (ask L J D t) p = t * delta c.h P.B m p := by
  simp [gain, ask]

variable {β : Beta} (hf : c.Fit β) [Finite D]
include hc hf

lemma side_delta {p}
    (hp : rise h p ∈ region β.val⁻¹ (P.length + h + h)) :
    delta c.h P.B (P.side h ⊥) (rise h p) = P.pay ⊥ p ∧
      delta c.h P.B (P.side h ⊤) (rise h p) = (h+p.2)*total L - P.pay ⊤ p := by
  rw [delta_eq, delta_eq]
  change P.watch ((P.side h ⊥).state ⊤) _ - P.watch ((P.side h ⊥).state ⊥) _ = _ ∧
    P.watch ((P.side h ⊤).state ⊤) _ - P.watch ((P.side h ⊤).state ⊥) _ = _
  rw [side_lo, side_hi, side_eq, side_eq, watch_extra, watch_extra]
  simp only [watch_single, P.label.bot, P.label.top_eq]
  rw [hc.start hf hp.2.le, hc.finish hf hp.1.le, sub_zero]
  exact ⟨rfl, rfl⟩

lemma ask_cost {h} (hh : 0 < h) (n) {t a : ℝ}
    (bound : ∀ x, P.cap β * min x (total L - x) + t*x ≤ a) :
    cost (c.test P.Y) P.B (P.side h n) (ask L J D t) ≤ h * a := by
  apply mul_le_mul_of_nonneg_left _ hh.le
  rw [Deg.P_eq_sSup, sub_le_iff_le_add]
  refine csSup_le ⟨_, ⊥, hc.ebase.bot, rfl⟩ ?_
  rintro _ ⟨U,hU,rfl⟩
  simpa [ask, side, Deg.pObj, Pens.loss, P.label.bot, hc.ebase.deg_bot] using
    (add_le_add_left (hc.test_le hf P.psd (show c.d.Reg U from hU)) (t * len U)).trans
      (bound (len U))

lemma pad_price {h} (hh : 0 < h) {p} (hp : rise h p ∈ region β.val⁻¹ (P.length + h + h)) :
    (P.padPet hc hh β).price (rise h p) ≤ P.global β p := by
  rw [price, global, price, Fintype.sum_sum_type, Fintype.sum_bool]
  simp only [padPet, padded, Sum.elim_inl, Sum.elim_inr, Bool.false_eq_true, ↓reduceIte]
  simp only [pad_gain, ask_gain]
  apply add_le_add le_rfl
  rw [(P.side_delta hc h hf hp).1, (P.side_delta hc h hf hp).2]
  have nn : 0 ≤ P.cap β :=
    mul_nonneg (inv_nonneg.mpr β.pos.le) (HMat.tr_nonneg P.psd)
  have l (x) : P.cap β * min x (total L - x) + -P.cap β*x ≤ 0 := by
    linarith [mul_le_mul_of_nonneg_left (min_le_left x (total L - x)) nn]
  have r (x) : P.cap β * min x (total L - x) + P.cap β*x ≤ P.cap β * total L := by
    linarith [mul_le_mul_of_nonneg_left (min_le_right x (total L - x)) nn]
  linarith [P.ask_cost hc hf hh ⊤ r, P.ask_cost hc hf hh ⊥ l]

omit hf in
lemma pad_current {h} (hh : 0 < h) (p) :
    (P.padPet hc hh β).current ((P.padPet hc hh β).dirs β) (rise h p) =
      P.current (P.dirs β) p := by
  have hz : dir β.val⁻¹ P.Y 0 = 0 := by simp [dir]
  rw [current, current, Fintype.sum_sum_type]
  simp only [dirs, padPet, padded, Sum.elim_inl, Sum.elim_inr, ask, hz, smul_zero,
    Finset.sum_const_zero, add_zero, pad_delta]

variable [Nontrivial N] {e : QEuler D}

omit hc hf in
lemma local_bound (hd : c.Dual β e) : DivBound (region β.val⁻¹ P.length)
    (P.current (P.dirs β)) (fun p => P.price p - P.toll e p) :=
  hd P.psd P.path P.label P.offer

lemma global_bound (hd : c.Dual β e) : DivBound Set.univ
    (P.current (P.dirs β)) (fun p => P.global β p - P.toll e p) := by
  have ct := (P.continuous_global hc β).sub (P.continuous_toll e)
  refine DivBound.of_local (P.continuous_current hc _).continuousOn ct.continuousOn ?_
  intro p _
  let h := β.val⁻¹ * ‖p.1‖^2 + |p.2| + 1
  have hh : 0 < h := by have := β.pos; positivity
  let Q := P.padPet hc hh β
  let s := region (D := D) β.val⁻¹ Q.length
  have hs : IsOpen s :=
    (isOpen_lt (by fun_prop) continuous_snd).inter (isOpen_lt continuous_snd (by fun_prop))
  refine ⟨rise h ⁻¹' s, (hs.preimage (by unfold rise; fun_prop)).mem_nhds ?_, ?_⟩
  · change β.val⁻¹ * ‖p.1‖^2 < h + p.2 ∧
      h + p.2 < P.length + h + h - β.val⁻¹ * ‖p.1‖^2
    constructor <;> dsimp only [h] <;> linarith [P.path.pos, le_abs_self p.2, neg_le_abs p.2]
  have ha (q : Loc D) : (0,h) + ContinuousLinearMap.id ℝ _ q = rise h q := by
    ext : 1 <;> simp [rise]
  have maps : Set.MapsTo (fun q => (0,h) + ContinuousLinearMap.id ℝ _ q) (rise h ⁻¹' s)
      (interior s) := by simp_rw [ha, hs.interior_eq]; exact fun _ hq => hq
  have bd := Q.local_bound hd
  refine (bd.pull _ _ bd.continuousOn (fun _ _ => rfl) maps).change ct.continuousOn ?_ ?_
  · intro q _
    beta_reduce
    rw [ha]
    exact P.pad_current hc hh q
  · intro q hq
    rw [ha]
    exact sub_le_sub (P.pad_price hc hf hh hq) le_rfl

end Petition
end OAI.NumberTheory.BSD.RADCOM.Variation
