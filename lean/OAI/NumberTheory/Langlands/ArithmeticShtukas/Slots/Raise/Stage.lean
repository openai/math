module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Slots.Raise.Grades
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Slots.Raise.Ramp
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Slots.Raise.FlagCross
import Mathlib.Tactic.Linarith

/-!
# Rows and columns for a Gauss interpolation stage

Column: into large slot via radix at prior s_i. Row: from large slot
via cut at target point. Raised between the appropriate coordinates,
with fees as in the ramp (column fee may be negative).
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Slots.Raise

open scoped Ac

open Filter Topology
variable [Serre.Available.{0}] [Brew]
variable {I : Type} {U : UFrame I} {B : Cloud}
local notation "E" => U.brew (fun _ => B)
local notation "K" => Wires.coeff (Cloud.W E)
local notation "R" => Active.wr (Wires.Running.active (Cloud.R E))
local notation "Δ" => Wires.Delay (Cloud.W E)
local notation "F" => U.bconst B
variable {D : DiskChart} {G : Pod.Gens B D} {S : Seed U G}

namespace Kit
variable [B.Central] (k : Kit S)
variable {c a b s : ℝ} {w : Wave D I}

structure Stage (k : Kit S) (w : Wave D I) (c t d a b : ℝ) (n : ℕ)
    extends Ramp D.val c t d a b n where
  high : High w c
  posb : 0 < b
  post : 0 < t
  td : t < d

def bridge (b v u s : ℝ) := rise (k.A v b) (k.A u b) s (aid _)

lemma rBridge {v u} (hv : 0 < v) (hu : 0 < u) (hb : 0 < b) (hs : max (v-u) 0 * b ≤ s) :
    Raised (k.A v b) (k.A u b) s (aid _) (k.bridge b v u s) :=
  (k.flag (.origin hv) hb).bridge (k.flag (.origin hu) hb) hs

namespace Stage
variable {k} {t d : ℝ} {N i j : ℕ}
variable (p : Stage k w c t d a b N)

def v (i : ℕ) := D.val (p.z i)
def pt (i : ℕ) : Wave D I := .fixed (p.z i)
lemma pos_v (i) : 0 < p.v i := p.high.pos.trans (p.v0 i)
lemma target (i) : High (p.pt i) (p.v i) := .fixed (p.pos_v i) le_rfl

lemma here (i) : High (p.pt i) c := .fixed p.high.pos (p.v0 i).le
lemma close (i) : w.Close (p.pt i) c := k.high_close p.high.deep (p.here i).deep
include p in
lemma posa : 0 < a := p.posb.trans_le p.width

def stem (i : ℕ) := S.incl b a ≫ₐ S.rad w (p.s i) a

def enter (i : ℕ) :=
  k.bridge b (p.v i) c (p.col i + c*p.s i) ≫ₐ k.incl c b a ≫ₐ k.rad c w (p.s i) a

def read (j : ℕ) :=
  k.cut c (p.pt j) a b ≫ₐ k.bridge b c (p.v j) (p.row j)

lemma rEnter (i) :
    Raised (k.A (p.v i) b) (k.A c a) (p.col i) (p.stem i) (p.enter i) := by
  have fee : max (p.v i - c) 0 * b ≤ p.col i + c*p.s i := by
    rw [max_eq_left (sub_nonneg.mpr (show c ≤ p.v i from (p.v0 i).le))]
    exact p.col_min i
  have r := (k.rBridge (p.pos_v i) p.high.pos p.posb fee).seq
    ((k.rIncl p.high.pos p.posb p.width).seq (k.rRad p.high (p.s0 i) p.posa))
  rw [Mor.aid_seq, zero_add, add_neg_cancel_right] at r
  exact r

lemma rRead (hj : j < N) :
    Raised (k.A c a) (k.A (p.v j) b) (p.row j) (S.cut (p.pt j) a b) (p.read j) := by
  have fee : max (c - p.v j) 0 * b ≤ p.row j := by
    rw [max_eq_right (sub_nonpos.mpr (show c ≤ p.v j from (p.v0 j).le)), zero_mul]
    exact p.row0 j hj
  have r := (k.rCut (p.here j) p.posb p.width).seq
    (k.rBridge p.high.pos (p.pos_v j) p.posb fee)
  rw [Mor.seq_aid, zero_add] at r
  exact r

lemma after_price (hi : i < N) (hj : j < N)
    {X Y : (E).N} {G : Gauge X} {H : Gauge Y}
    (fee : G.k = (k.A (p.v i) b).k)
    {f g f' g' : (E).W.Mat X Y}
    (r : Raised G H (p.col i + p.row j) f f')
    (r' : Raised G H (p.col i + p.row j) g g')
    (e : Δ (f-g) (c*(a-b))) :
    K f' d = K g' d := by
  rw [← (E).W.delay_sub_iff, (r.sub r').delay, fee, k.fee (p.pos_v i) p.posb]
  refine (dL (dR e _) _).mono ?_
  dsimp only [v]
  linarith only [p.clear i hi j hj]

lemma comm (hi : i < N) (hj : j < N) {n} {X Y} (f : G.Expr n X Y) :
    K (R (p.enter i) (F X) ≫ₐ k.act c w a f ≫ₐ R (p.read j) (F Y)) d =
      K (R (p.enter i) (F X) ≫ₐ R (p.read j) (F X) ≫ₐ
        k.act (p.v j) (p.pt j) b f) d := by
  have t₁ := ((p.rEnter i).wr _).seq
    ((k.rAct p.high p.posa f).seq ((p.rRead hj).wr _))
  have t₂ := ((p.rEnter i).wr _).seq
    (((p.rRead hj).wr _).seq (k.rAct (p.target j) p.posb f))
  rw [zero_add] at t₁
  rw [add_zero] at t₂
  symm
  refine p.after_price hi hj (by rfl) t₂ t₁ ?_
  rw [← Mor.seq_sub]
  exact dL (plain_cross k.h (p.close j) p.posb p.width f) _

lemma square (hi : i < N) (hj : j < N) {f}
    (r : Raised (k.A (p.v i) b) (k.A (p.v j) b) (p.col i + p.row j)
      (S.rad (p.pt j) (p.s i) b) f) :
    K (p.enter i ≫ₐ p.read j) d = K f d := by
  symm
  apply p.after_price hi hj rfl r ((p.rEnter i).seq (p.rRead hj))
  have e := dL (k.h.rad_cross (p.close j) (p.s0 i) p.posb p.width) (S.incl b a)
  rw [Mor.seq_sub, ← Mor.seq_assoc, k.h.incl_cut _ p.posb p.width,
    Mor.aid_seq, ← Mor.seq_assoc] at e
  exact e

end Stage

end Kit
end OAI.NumberTheory.Langlands.ArithmeticShtukas.Slots.Raise
