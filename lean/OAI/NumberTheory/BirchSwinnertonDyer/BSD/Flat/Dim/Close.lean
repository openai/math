module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.Dim.Approx
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.Dim.Params.Front
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.Dim.Params.Static
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.Dim.Params.Fold
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.Dim.CompressAPI
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.Dim.Cataly.API
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.Dim.ReflAPI
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.Dim.Growth.Grow
import Mathlib.Tactic.Linarith

/-!
# Closing the diagonal

Here we insert the catalytic error guarantee into the diagonal identity.
Each term exits on the allowed budget of either a cheap rail tensor or
two-ended tail. We count terms on the *outer*, uncompressed side:
calls and cables, not compression or catalyst expansions.
The loss in rail gap is acceptable since cables take an arbitrarily small
fixed fraction; assignment and instruction costs are even lower-order.
-/

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.Dim
namespace Params
namespace Close

open scoped Classical
open Fintype (card)
open Filter

variable (p : Params)

abbrev Fixing := p.Call × p.Cables

-- Keep instance search small here (and use default instances on the factors).
local instance : Fintype (Fixing p) := instFintypeProd p.Call p.Cables

def logFix := 2*p.B + card p.CableRows * p.H

def coeff (f : p.Front) (t : p.Tape) (q : Fixing p) :=
  f.score t q.1 * 2 ^ q.1.1.2.val

def coeffSize := p.D * p.h + 10*p.c*p.E

def den := p.T*p.P*hpow p.n (20*p.a) + coeffSize p

lemma play_eq (w : p.Kernel) (f : p.Front) (t : p.Tape) (x : p.Rails) :
    p.play w (f.score t) t x =
      ∑ q, coeff p f t q * ∏ i, w (p.setupWorker t x q.1 q.2 i) := by
  rw [play, Fintype.sum_prod_type (α₁ := p.Call)]
  simp_rw [emit, agg, ← mul_assoc, Finset.mul_sum]
  rfl

lemma replay_eq (b : p.Blocks) (f : p.Front) (t : p.Tape) (x : p.Rails) :
    p.replay b f t x = ∑ q, coeff p f t q * b.val (p.setupWorker t x q.1 q.2) := by
  rw [replay, Fintype.sum_prod_type,
    Fintype.sum_prod_type (α₁ := p.Call), Fintype.sum_prod_type (α₂ := p.Instr)]
  refine Fintype.sum_congr _ _ fun y ↦ ?_
  simp only [Cataly.Blocks.val,body,Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Fintype.sum_congr _ _ fun i ↦ ?_
  rw [Finset.sum_comm]
  refine Fintype.sum_congr _ _ fun c ↦ Fintype.sum_congr _ _ fun d ↦ ?_
  simp only [coeff,adjustExp,chunk]
  rw [zpow_add₀ (by decide)]
  ac_rfl

lemma count (head : p.Headroom) : card (Fixing p) ≤ 2 ^ logFix p := by
  rw [Fintype.card_prod, logFix, pow_add]
  refine Nat.mul_le_mul head.calls.card ?_
  rw [Fintype.card_fun,Fintype.card_fun,p.card_lanes,Fintype.card_bool,pow_mul]

lemma coeff_ok (f : p.Front) (t : p.Tape) (q : Fixing p) :
    High (-(coeffSize p : ℤ)) (coeff p f t q) ∧ PowBd (coeffSize p) (coeff p f t q) := by
  have := Set.mem_Icc.mp q.1.1.2.property
  unfold coeff coeffSize
  exact ⟨((f.intVal _ _).high.mul High.two_zpow).mono (by omega),
    ((f.bound _ _).mul PowBd.two_zpow).mono (by omega)⟩

def sockets (y : p.Assign) (x : p.Rails) : Rail p.k (p.Worker × p.RailSlot) :=
  fun i d s ↦ p.railVal y x s.1 i d s.2

lemma local_sockets (y : p.Assign) (i : Fin p.k) (d : Bool)
    (x x' : p.Rails) (h : x i d = x' i d) :
    sockets p y x i d = sockets p y x' i d := by
  funext ⟨w,s,hi,l,o⟩
  simp only [sockets, railVal,h]

def loss := coeffSize p + logFix p

def price (d : ℝ) := (2-d)*p.E + logFix p * (2*(p.k : ℝ))

lemma approx (head : p.Headroom) (w : p.Kernel)
    (b : p.Blocks) (d : ℝ) (acc : b.Accurate d w) (f : p.Front) (t : p.Tape) :
    Approx (price p d) (den p) (((p.T*p.P*hpow p.n p.a : ℕ) : ℤ) - loss p)
      (p.play w (f.score t) t) (p.replay b f t) := by
  rw [funext (play_eq p w f t), funext (replay_eq p b f t),
    loss, den, Int.natCast_add, Int.natCast_add, ← sub_sub]
  refine Approx.sum (count p head) fun q ↦ ?_
  obtain ⟨hc,bc⟩ := coeff_ok p f t q
  exact ((acc (p.privateVal t q.1.2 q.2)).pre _ (local_sockets p q.1.1.1)).scale hc bc

structure Room : Prop where
  big : p.c ≤ card p.ExtSlot
  den : p.c * Close.den p ≤ (card p.ExtSlot)^2
  tail : 2*p.c*p.E + loss p ≤ p.T*p.P*hpow p.n p.a
  final : p.c * card p.ExtSlot + 1 ≤ 2*p.c*p.E
  small : 2^p.s * (logFix p + p.D + 1) ≤ 2 * (p.T*p.P)

lemma room : EventuallySized Room := by
  intro k a s c hk ha ha' hc
  abegin n =>
    intro p h
    have ext : card p.ExtSlot = p.T*p.P - p.D := by have := h.ext; omega
    constructor
    · rw [ext]
      grow
    · rw [ext]
      grow [den,coeffSize]
    · unfold loss logFix
      simp only [CableRows, Worker, CableBase, Fintype.card_prod, Fintype.card_fin]
      grow [cableRows, coeffSize]
    · have e : card p.ExtSlot ≤ p.E :=
        (Nat.le_add_right _ p.D).trans (by rw [h.ext]; exact Nat.le_mul_of_pos_left _ hk)
      have g : 1 ≤ p.c * p.E := by grow
      rw [mul_assoc, two_mul]
      exact Nat.add_le_add (Nat.mul_le_mul_left _ e) g
    · have e : 2^p.s * (2*p.B+p.D+1) ≤ p.T*p.P := by grow
      rw [two_mul (p.T*p.P)]
      refine le_trans ?_ (Nat.add_le_add e h.cable.le)
      rw [← mul_add]
      unfold logFix
      exact le_of_eq (by ac_rfl)

lemma gap_arith (tp ext D k log d factor : ℝ)
    (split : ext + D = tp) (hk : 0 ≤ k) (hD : 0 ≤ D) (hl : 0 ≤ log)
    (small : factor * (log + D + 1) ≤ 2 * tp)
    (hd : 0 < d) (rate : 8 ≤ factor * d) :
    (2-d)*(k*tp) + log * (2*k) + 2*k ≤ (2-d/2)*k*ext := by
  subst tp
  have h : 4*(log+D+1) ≤ d*(ext+D) := by
    have hn : 0 ≤ log+D+1 := by linarith
    linarith [mul_le_mul_of_nonneg_right rate hn,
      mul_le_mul_of_nonneg_right small hd.le]
  have e : (2-d)*(ext+D) + log*2 + 2 ≤ (2-d/2)*ext := by
    linarith [mul_nonneg hd.le hD]
  linarith [mul_le_mul_of_nonneg_right e hk]

lemma gap (hs : p.SocketSizes) (hr : Room p) (d : ℝ) (hd : 0 < d)
    (rate : 8 ≤ (2:ℝ)^p.s * d) :
    price p d + 2*p.k ≤ (2-d/2)*p.k*(card p.ExtSlot) := by
  rw [price,E,Nat.cast_mul]
  exact gap_arith _ _ p.D _ _ _ _
    (by exact_mod_cast hs.ext) (Nat.cast_nonneg _) (Nat.cast_nonneg _) (Nat.cast_nonneg _)
    (by exact_mod_cast hr.small) hd rate

lemma saved (hs : p.SocketSizes) (hr : Room p) (d : ℝ) (hd : 0 < d)
    (rate : 8 ≤ (2:ℝ)^p.s * d) (head : p.Headroom) (w : p.Kernel)
    (b : p.Blocks) (acc : b.Accurate d w) (f : p.Front) (t : p.Tape)
    (through : ∀ x, Through (2*p.c*p.E) (p.replay b f t x)
      (p.play w (f.score t) t x - railId x)) :
    Approx (k := p.k) ((2-d/2)*p.k*(card p.ExtSlot)) (den p)
      ((p.c * card p.ExtSlot : ℕ) : ℤ)
      (railId (Slot := p.ExtSlot)) (fun _ ↦ 0) := by
  have endgame :=
    ((approx p head w b d acc f t).mono le_rfl le_rfl
      (show (2:ℤ)*p.c*p.E ≤ _ by rw [le_sub_iff_add_le]; exact_mod_cast hr.tail)).trans
        (Approx.of_through through)
  exact (endgame.mono (gap p hs hr d hd rate) le_rfl
    (show ((p.c * card p.ExtSlot : ℕ) : ℤ) ≤ _ by
      rw [le_sub_iff_add_le]; exact_mod_cast hr.final)).congr (by intro; simp)

lemma close (k : ℕ) (step : Step k) : RailSaving k := by
  obtain ⟨a, ha, ha', noncat⟩ := exists_noncat step
  obtain ⟨d,hd,elim⟩ := Cataly.eventually_elim k step a ha
    (ha'.trans (by norm_num))
  refine ⟨d/2, half_pos hd, ?_⟩
  intro c hc
  obtain ⟨s,hs⟩ := pow_unbounded_of_one_lt (8/d) (show (1:ℝ) < 2 by norm_num)
  have rate := (div_le_iff₀ hd).mp hs.le
  have r := eventually_reflection k a s c ha (ha'.trans (by norm_num))
  have nc := noncat s c hc
  have head := eventually_headroom k a s c step.pos ha ha' hc
  have ready := eventually_static k a s c step.pos ha ha' hc
  have diag := eventually_diagonal k a s c step.pos ha ha' hc
  have scale := room k a s c step.pos ha ha' hc
  obtain ⟨n,h⟩ := ((((((r.and nc).and head).and ready).and diag).and scale).and elim).exists
  let p := Params.mk k a s c n
  rcases h with ⟨⟨⟨⟨⟨⟨⟨sizes,side,w,tag,ref⟩,nc⟩,head⟩,ready⟩,diag⟩,scale⟩,elim⟩
  obtain ⟨b,acc⟩ := elim s c sizes.rail w tag
  obtain ⟨f⟩ := getFront sizes (head sizes) side
  obtain ⟨t,through⟩ := diag sizes (head sizes) w ref nc b f (ready sizes b f)
  have hr := scale sizes
  exact ⟨p.ExtSlot, inferInstance, hr.big, den p, hr.den,
    saved p sizes hr d hd rate (head sizes) w b acc f t through⟩

end Close
end Params

public theorem dim_saving (k : ℕ) (step : Step k) : RailSaving k :=
  Params.Close.close k step

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.Dim
