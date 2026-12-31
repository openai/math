module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Initial
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Slots.Raise.Bind
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Slots.Raise.Gauge

/-!
# Ordinary expressions on slots

Reading words without tilting. The commutation and delay-crossing
rules persist by induction.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Slots.Raise

open scoped Ac

open Filter Topology
variable [Serre.Available.{0}] [Brew]
variable {I : Type} {U : UFrame I} {B : Cloud}
local notation "E" => U.brew (fun _ => B)
local notation "R" => Active.wr (Wires.Running.active (Cloud.R E))
local notation "Δ" => Wires.Delay (Cloud.W E)
local notation "F" => U.bconst B
variable {D : DiskChart} {G : Pod.Gens B D} {S : Seed U G}
local notation "L" => Active.wl (Wires.Running.active (Cloud.R E))
variable {X Y Z : B.N} {n : ℕ}

def plain (S : Seed U G) (w : Wave D I) (a : ℝ) :
    {X Y : B.N} → G.Expr n X Y → (E).W.Mat (S.T a ⊗ₒ F X) (S.T a ⊗ₒ F Y)
  | _, _, .prim f => S.jet w a f
  | _, _, .const f => L (S.T a) ((U.bdiag B).mat f)
  | _, _, .add f g => plain S w a f + plain S w a g
  | _, _, .seq f g => plain S w a f ≫ₐ plain S w a g
  | _, _, .wr f Z => bind (plain S w a f) (F Z)

open Pod.Gens

variable {w v : Wave D I} {a b : ℝ}

lemma plain_lift (h : S.Laws) (ha : 0 < a) {m} (e : n ≤ m) (f : G.Expr n X Y) :
    plain S w a (f.lift e) = plain S w a f := by
  induction f <;> simp only [Expr.lift, plain, h.jet_lift w ha, *]

private lemma gap_delay {p : (E).W.Mat (S.T a) (S.T b)} (hp : (E).R.stored.Supports ⊥ p)
    {d} (h : ∀ {X Y : B.N} (f : G.Prim n X Y), Δ (gap p (S.jet w a f) (S.jet v b f)) d)
    (f : G.Expr n X Y) :
    Δ (gap p (plain S w a f) (plain S v b f)) d := by
  induction f <;> rw [plain, plain]
  case prim => exact h _
  case const => rw [gap_outside hp]; exact dNil
  case add i j => rw [gap_add]; exact dAdd i j
  case seq i j => rw [gap_seq]; exact dAdd (dL j _) (dR i _)
  case wr Z i => rw [gap_bind]; exact dBind i _

private lemma square {p : (E).W.Mat (S.T a) (S.T b)} (hp : (E).R.stored.Supports ⊥ p)
    (h : ∀ {X Y : B.N} (f : G.Prim n X Y),
      R p (F X) ≫ₐ S.jet w b f = S.jet w a f ≫ₐ R p (F Y)) (f : G.Expr n X Y) :
    R p (F X) ≫ₐ plain S w b f = plain S w a f ≫ₐ R p (F Y) := by
  apply (E).W.coeff_ext
  intro d
  symm
  rw [← (E).W.delay_sub_iff]
  exact gap_delay hp (fun g => by rw [gap, h g, sub_self]; exact dNil) f

lemma plain_cut (h : S.Laws) (hb : 0 < b) (ha : b ≤ a) (f : G.Expr n X Y) :
    R (S.cut w a b) (F X) ≫ₐ plain S w b f = plain S w a f ≫ₐ R (S.cut w a b) (F Y) :=
  square (h.cut_pure _ hb ha) (h.cut_jet _ hb ha) f

lemma plain_ins (h : S.Laws) (hb : 0 < b) (ha : b < a) (f : G.Expr n X Y) :
    R (S.ins w b a) (F X) ≫ₐ plain S w a f = plain S w b f ≫ₐ R (S.ins w b a) (F Y) :=
  square (h.ins_pure _ hb ha) (h.ins_jet _ hb ha) f

lemma plain_rad (h : S.Laws) {s} (hs : 0 ≤ s) (ha : 0 < a) (f : G.Expr n X Y) :
    R (S.rad w s a) (F X) ≫ₐ plain S w a f = plain S w a f ≫ₐ R (S.rad w s a) (F Y) :=
  square (h.rad_pure _ hs ha) (h.rad_jet _ hs ha) f

lemma plain_cross (h : S.Laws) {q} (e : w.Close v q)
    (hb : 0 < b) (ha : b ≤ a) (f : G.Expr n X Y) :
    Δ (R (S.cut v a b) (F X) ≫ₐ plain S v b f -
      plain S w a f ≫ₐ R (S.cut v a b) (F Y)) (q*(a-b)) := by
  rw [(E).W.delay_sub_iff, eq_comm, ← (E).W.delay_sub_iff]
  refine gap_delay (h.cut_pure v hb ha) ?_ f
  intro _ _ g
  rw [gap, (E).W.delay_sub_iff, eq_comm, ← (E).W.delay_sub_iff]
  exact h.jet_cross e hb ha g

lemma plain_move (h : S.Laws) (ha : 0 < a) (m : B.S.Move) (f : G.Expr n X Y) :
    plain S w a (f.move m) = (E).R.stored.move (U.cls fun _ => m) (plain S w a f) := by
  induction f <;> simp only [Expr.move, plain]
  case prim => exact (pure_fix (h.jet_pure _ ha _) _).symm
  case const =>
    rw [(E).R.stored.move_wl, U.bdiag_mat, U.bdiag_mat, ← U.bmat_move]
  case add i j => rw [i,j,(E).R.stored.move_add]
  case seq i j => rw [i,j,(E).R.stored.move_seq]
  case wr Z i => rw [i,bind_move]

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Slots.Raise
