module
public import OAI.NumberTheory.BSD.RADCOM.C02.Compare.Form
public import OAI.NumberTheory.BSD.RADCOM.C02.Charge.Theory
public import OAI.NumberTheory.HeckeWeil.T.ScoreAPI
import OAI.NumberTheory.BSD.RADCOM.C02.Stamp.Basic
import OAI.NumberTheory.BSD.RADCOM.C02.BoxSquare
import OAI.NumberTheory.BSD.RADCOM.C02.Radio.Light
import OAI.NumberTheory.BSD.RADCOM.C02.Deliver.Pool
import OAI.NumberTheory.BSD.RADCOM.C02.Deliver.Slot

/-!
# Delivery for normal grammars

Assemble the `Tour` used in marking, scheduling fixed and moving
slots in both rooms and furnishing arithmetic comparisons for
every mixed list.
-/

noncomputable section

open Filter Topology
open scoped Classical
namespace OAI.NumberTheory.BSD.RADCOM.CT.Deliver
open Fan Stamp
open OAI.NumberTheory.Transcendence.Tensor (Plane)

variable {F : NF} {M : Tape.WeightPlan} {A : Finset Nat.Primes}
         {c : Camp F M A}
         {τ : Type} {D : Decor τ}


open OAI.NumberTheory.HeckeWeil.G

lemma lane_map {B : frame} (x : Blend B) (v : Tape.Local F A) :
    (x.map (Rat.castHom F)).lane v.val.2 = x.lane (Rat.castHom (K v)) := by
  funext i
  unfold Spin.lane Spin.map
  congr 1
  ext
  simp

/-! ## Fixed slots -/

/-- Alphabet of fixed queries: the square rational boxes. -/
structure Fixed (D : Decor τ) where
  L : Layout τ
  R : OAI.NumberTheory.HeckeWeil.G.Slots
  mat : Matrix (R × D.Let L) (R × D.Let L) ℚ
  score : R × D.Let L → ℝ
  det : mat.det ≠ 0

namespace Fixed

variable (f : Fixed D)

abbrev rc : QRC D :=
  ⟨f.L, f.R, QBox.square f.mat f.score, QBox.good_square _ _ f.det⟩

lemma covers (r : QRC D) :
    ∃ (b : QBox r.r (D.Let r.L)) (hb : b.Good), r.box ≤ b ∧ b ≤ r.box ∧
      ∃ f : Fixed D, f.rc = ⟨r.L, r.r, b, hb⟩ := by
  obtain ⟨m,s,hm,h,k⟩ := r.good.square
  exact ⟨_, QBox.good_square m s hm, h, k, ⟨r.L,r.r,m,s,hm⟩, rfl⟩

abbrev B : frame := frame.copy f.R

abbrev inv := f.mat⁻¹

abbrev blend : Blend (f.B ▣ ports D f.L) :=
  ⟨fun _ => f.mat, fun _ => f.inv, fun _ => f.score⟩

lemma light : f.blend.Light := by
  obtain ⟨b,hb⟩ := (Set.finite_range (fun p => |f.score p|)).bddAbove
  let : ∀ y, DecidableEq ((f.B ▣ ports D f.L) y) :=
    fun _ => inferInstanceAs (DecidableEq (f.R × D.Let f.L))
  refine ⟨.mk_mi _ (fun _ => Matrix.mul_nonsing_inv f.mat (isUnit_iff_ne_zero.mpr f.det))
    ⟨b, fun _ i => hb (Set.mem_range_self i)⟩, ?_⟩
  let s := Set.finite_range (Function.uncurry f.mat)
  let t := Set.finite_range (Function.uncurry f.inv)
  exact ⟨(s.union t).toFinset, fun _ i j =>
    ⟨(s.union t).mem_toFinset.mpr (.inl ⟨(i,j),rfl⟩),
      (s.union t).mem_toFinset.mpr (.inr ⟨(i,j),rfl⟩)⟩⟩

abbrev test (F : NF) : Test F f.B (D.Let f.L) :=
  f.blend.map (Rat.castHom _)

abbrev idle (F A) : Slot F A f.B where
  C := f.B
  P := blanks
  air _ _ _ _ := .wire _ _ 0
  spin := .trivial _ _
  cap := blank F A
  gate _ := .prodPUnit _
  replay _ v t y := by
    simp only [Spin.trivial, mul_zero, Matrix.map_one _ (map_zero _) (map_one _)]
    exact Replays.bare ..

abbrev tickets (F A) (H : ℝ) : Slots F A D :=
  fun _ v => f.rc.ticket (K v) Coord H

lemma tickets_eq (H : ℝ) (i : ℕ) :
    f.tickets F A H =
      (f.idle F A).tickets ⟨H,1,1⟩ (f.test F) i := by
  funext l v
  rw [Slot.tickets, test, lane_map]
  have e : (Span.mk H 1 1).distance l = H := by
    cases l <;> simp [Span.distance, Span.horizon, cut]
  rw [e]
  rfl

lemma fund [Fintype (Tape.Local F A)] [Charge.Theory]
    (G : Gala c) (g : ℕ → Grid) (dir : D.dir = zen)
    (i : ℕ) {H : ℝ} (hH : 0 < H) :
    Fund G g i (f.tickets F A H).one 0 := by
  rw [tickets_eq f H i]
  exact Funded.const fun n u ι =>
    (f.idle F A).light ⟨i,n,u,ι⟩ _ dir
      (Spin.light_trivial ..) (f.light.map _) ⟨hH,one_pos,one_pos,le_rfl⟩
      (Clears.blank ..)

end Fixed

/-! ## Moving slots -/

def temp (j : ℕ) : ℝ := j+4

lemma temp_big (j : ℕ) : 4 ≤ temp j := le_add_of_nonneg_left (Nat.cast_nonneg _)
lemma temp_one (j : ℕ) : 1 ≤ temp j := (by norm_num : (1:ℝ) ≤ 4).trans (temp_big _)
lemma temp_pos (j : ℕ) : 0 < temp j := one_pos.trans_le (temp_one _)

lemma temp_tends : Tendsto temp atTop atTop :=
  tendsto_atTop_mono (fun j => le_add_of_nonneg_right (by norm_num)) tendsto_natCast_atTop_atTop

def clock : Clock where
  J := temp
  T := temp
  L t j := 2 * temp t * temp j ^ 2
  j_pos := temp_pos
  t_pos := temp_pos
  l_pos t j := mul_pos (mul_pos (by norm_num) (temp_pos _)) (pow_pos (temp_pos _) _)
  tendsto_j := temp_tends
  tendsto_t := temp_tends
  tendsto_l t := ((tendsto_pow_atTop (by decide : 2 ≠ 0)).comp temp_tends).const_mul_atTop
    (mul_pos (by norm_num) (temp_pos _))

lemma small (j : ℕ) : (temp j)⁻¹ ∈ Set.Ioc (0:ℝ) (1/4) :=
  ⟨inv_pos.mpr (temp_pos _), by rw [← one_div]; exact one_div_le_one_div_of_le (by norm_num) (temp_big _)⟩

abbrev span (t j : ℕ) : Span :=
  ⟨clock.L t j, temp j, (temp j)⁻¹ ^ 2 / 2⟩

lemma good (t j : ℕ) : (span t j).Good := by
  obtain ⟨hp,hs⟩ := small j
  refine ⟨clock.l_pos .., temp_pos _, div_pos (pow_pos hp _) (by norm_num), ?_⟩
  change (temp j)⁻¹ ^ 2 / 2 ≤ 1
  nlinarith

lemma span_big (t j : ℕ) : temp j ^ 2 ≤ (span t j).T :=
  le_mul_of_one_le_left (sq_nonneg _) (one_le_mul_of_one_le_of_one_le (by norm_num) (temp_one _))

lemma horizon (l : Bool) (t j : ℕ) :
    clock.horizon l t j = (span t j).horizon l := by
  cases l
  · change temp t = (temp j)⁻¹ ^ 2 / 2 * (2 * temp t * temp j ^ 2)
    have := temp_pos j
    field_simp
  · exact (one_mul _).symm

variable {Z : Grammar (world F M A)}

abbrev test (q : Query Z D) : Test F q.A (D.Let q.L) :=
  q.y.map (Rat.castHom _)

abbrev moving (q : Query Z D) (i t j : ℕ) : Slots F A D :=
  fun l v => (q.ride (hop i l) v).ticket (clock.J j) (clock.horizon l t j)

variable [Fintype (Tape.Local F A)] {G : Gala c} {g : ℕ → Grid}

section Move
variable (q : Query Z D) (w : Form G g q.fee q.x)

abbrev slot : Slot F A q.A :=
  ⟨w.B,w.X,w.air,w.spin,w.cap,w.gate,w.replay⟩

lemma moving_eq (i t j : ℕ) :
    moving q i t j = (slot q w).tickets (span t j) (test q) i := by
  funext l v
  simp only [Slot.tickets, test, lane_map, w.trim, moving, horizon]
  rfl

def penalty (C : ℝ) (i j : ℕ) : ℝ :=
  rate i / c.rhythm.mass * (temp j)⁻¹ * ((1 + 3*(temp j)⁻¹)*w.captionFee) +
    Slot.matrixFee c i w.matrixFee C (temp j)

lemma pay (C : ℝ) (i : ℕ) :
    Tendsto (fun j => clock.J j * penalty q w C i j) atTop
      (𝓝 (rate i / c.rhythm.mass * q.fee)) := by
  have hm : Tendsto (fun j => w.matrixFee + C / Real.sqrt (temp j)) atTop (𝓝 w.matrixFee) := by
    simpa using ((Real.tendsto_sqrt_atTop.comp temp_tends).const_div_atTop C).const_add w.matrixFee
  have hc : Tendsto (fun j => (1 + 3*(temp j)⁻¹)*w.captionFee) atTop (𝓝 w.captionFee) := by
    simpa using ((temp_tends.inv_tendsto_atTop.const_mul 3).const_add 1).mul_const w.captionFee
  have h := (hm.add hc).const_mul (rate i / c.rhythm.mass)
  rw [w.fees] at h
  refine h.congr fun j => ?_
  rw [penalty, Slot.matrixFee, show clock.J = temp from rfl, mul_add, mul_add (temp j),
    mul_div_cancel₀ _ (temp_pos j).ne']
  rw [← mul_assoc (temp j), mul_left_comm (temp j), mul_inv_cancel₀ (temp_pos j).ne', mul_one, add_comm]

lemma moving_fund [Charge.Theory] (dir : D.dir = zen) :
    ∃ C, ∀ i t j, Fund G g i (moving q i t j).one (penalty q w C i j) := by
  obtain ⟨C,hC⟩ := (slot q w).paid (test q) dir G w.paid (q.light.map _)
  refine ⟨C, fun i t j => ?_⟩
  rw [moving_eq q w]
  let s := span t j
  have hs := good t j
  have h := w.allowed i (small j) hs.t (show 0 < s.H from mul_pos hs.t hs.j)
  rw [show s.T / s.H = (temp j)⁻¹ by rw [Span.H, div_mul_eq_div_div, div_self hs.t.ne', one_div]] at h
  exact h.add_const (fun n u ι r hr =>
    hC ⟨i,n,u,ι⟩ s hs (temp_one _) (span_big ..) r hr)

end Move

/-! ## Schedule and readiness -/

variable (w : ∀ q : Query Z D, Form G g q.fee q.x) (C : Query Z D → ℝ)

abbrev tour : Tour (c.venue D) (Fixed D) (Query Z D) where
  clock := clock
  constRC := Fixed.rc
  ride i v q := q.ride i v
  budget i q := rate i / c.rhythm.mass * q.fee
  penalty i q _ j := penalty q (w q) (C q) i j

abbrev tickets (i : ℕ) (p : Pattern (Fixed D) (Query Z D)) : Slots F A D :=
  fun l v => (tour w C).ticket l (hop i l) v p

lemma tickets_valid (i p l v) :
    ∃ b, (tickets w C i p l v).Valid (world F M A (hop i l) v).setup b := by
  cases p with
  | fixed f _ pos =>
    exact ⟨f.rc.box.radius, pos, caged_origin, live_origin, QBox.seqClose_origin _ f.rc.good⟩
  | move q t j =>
    obtain ⟨b,_,hv⟩ := q.ride_valid
    have hp : 0 < clock.horizon l t j := by
      cases l
      · exact clock.t_pos _
      · exact clock.l_pos ..
    exact ⟨b,mul_pos hp (clock.j_pos _),
      (hv _ _).caged hp, (hv _ _).live hp, (hv _ _).close⟩

theorem ready [OAI.NumberTheory.HeckeWeil.T.ScoreAPI] [TradeAPI] (reg : TicketRegularity) (hA : A.Nonempty)
    (fund : ∀ i p, Fund G g i (tickets w C i p).one ((tour w C).toll i p)) :
    (tour w C).Ready where
  covers := Fixed.covers
  same_layout q _ _ _ _ := Eq.trans (b := q.L) rfl rfl
  valid := Query.ride_valid
  pay i q _ := pay q (w q) _ i
  compare a ha ps i v d := by
    have h := fund_list _ _ (fund i) ps
    exact compare hA h (fun l v => reg ha (by
      intro t ht
      obtain ⟨p,_,rfl⟩ := List.mem_map.mp ht
      exact tickets_valid w C i p l v)) v d

public theorem delivery [OAI.NumberTheory.HeckeWeil.T.ScoreAPI] [TradeAPI] [Charge.Theory]
    (reg : TicketRegularity) : Delivery := by
  constructor
  intro F M A _ c _ hA G g Z normal closed τ D dir common
  let w (q : Query Z D) := (normal q.ok).some
  choose C hC using fun q => moving_fund q (w q) dir
  refine ⟨common, closed, Fixed D, tour w C, ready w C reg hA ?_, fun _ _ _ => rfl, fun _ _ => rfl⟩
  intro i p
  cases p with
  | fixed f _ pos => exact f.fund G g dir i pos
  | move q t j => exact hC q i t j

end OAI.NumberTheory.BSD.RADCOM.CT.Deliver
