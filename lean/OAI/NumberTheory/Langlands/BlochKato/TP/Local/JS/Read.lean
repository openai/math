module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Local.JS.Music.Stroke

/-!
# Pair reading: local and global
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Local.JS

open Studio DuoLight
open Real (exp)

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K]
  [MeasurableSpace K] [BorelSpace K] {E : Point} {p : ℕ} [Fact p.Prime]
  {F : Fabric E.R (Paint K)} (s : Scene p F)

structure Look where
  l : ℕ
  a : Intpt
  b : Intpt
  w : ℝ

abbrev Look.X (r : Look) : Nib Intpt := .read r.a r.w
abbrev Look.Y (r : Look) : Nib Intpt := .read r.b r.w

structure View {q : ℕ} [Fact q.Prime] (k : Set (Paint K)) (U V : Spot q) : Prop where
  left : Focus F (tack K s.x) U k
  right : Focus F (tack K s.y) V k

def Scene.arch (c : ℝ) : Paint K :=
  tack K s.y (c • Pin.H) + tack K s.x (c • Pin.H)

lemma Scene.arch_nonneg {c} (h : 0 ≤ c) : 0 ≤ s.arch c :=
  add_nonneg (map_nonneg _ (smul_nonneg h Pin.H_nonneg))
    (map_nonneg _ (smul_nonneg h Pin.H_nonneg))

namespace Music
open Fabric LinearMap

variable {s} (m : Music s)

structure Pays (r : Look) (c : ℝ) : Prop where
  nn : 0 ≤ c
  left : (m.G s.x).charge r.l r.X ≤ c
  right : (m.G s.y).charge r.l r.Y ≤ c

variable {q : ℕ} [Fact q.Prime] {k k' : Set (Paint K)} {U V : Spot q}

def readAt (view : View s k U V) (d) (r : Look) : Module.End E.R (Sec F k d) :=
  m.stroke view.left d r.l r.X * m.stroke view.right d r.l r.Y

def beat (i l : ℕ) (a : Nib Intpt) : DC.End F.A := (m.A i).run ((m.G i).op l a)

def echo (r : Look) : DC.End F.A := m.beat s.x r.l r.X * m.beat s.y r.l r.Y

private lemma carries_beat (i l : ℕ) (a : Nib Intpt) {c} (h : (m.G i).charge l a ≤ c) :
    F.Carries F (m.beat i l a) (tack K i (c • Pin.H)) :=
  (m.A i).carries ((m.G i).pays_mono ((m.G i).pays_op ..)
    (smul_le_smul_of_nonneg_right h Pin.H_nonneg))

lemma carries {r c} (pay : m.Pays r c) : F.Carries F (m.echo r) (s.arch c) :=
  CarryOp.comp (m.carries_beat _ _ _ pay.left) (m.carries_beat _ _ _ pay.right)

def paid (k : Set (Paint K)) (d) {r c} (pay : m.Pays r c) :
    Sec F k d →ₗ[E.R] Sec F k (d+s.arch c) :=
  (((m.carries pay).op k).map le_rfl).cycles 0

private lemma discount {r c} (v : View s k U V) (pay : m.Pays r c) :
    (m.carries pay).op k =
      (m.pen v.left r.l r.X * m.pen v.right r.l r.Y).pay (s.arch_nonneg pay.nn) := by
  have a := (m.A s.x).waived_zero (m.clear _) v.left ((m.G s.x).near_op U r.l r.X)
  have b := (m.A s.y).waived_zero (m.clear _) v.right ((m.G s.y).near_op V r.l r.Y)
  have g := m.carries pay
  rw [Op.mul_eq, Op.pay_pay]
  exact ((a.op_comp_pay b _ g.waived).trans (g.waived.op_carries g)).symm

variable {r : Look} {c : ℝ}

lemma paid_local (v : View s k U V) (pay : m.Pays r c) (d) :
    m.paid k d pay =
      (F.up k (le_add_of_nonneg_right (s.arch_nonneg pay.nn))).cycles 0 ∘ₗ m.readAt v d r := by
  let x := m.pen v.left r.l r.X * m.pen v.right r.l r.Y
  have e : m.readAt v d r = opSec k d x := (map_mul _ _ _).symm
  rw [paid,m.discount v pay,e,Op.pay_map,← x.post (add_zero d).le
    (le_add_of_nonneg_right (s.arch_nonneg pay.nn))]
  rfl

lemma paid_covers (i : F.Covers k k') (d) (pay : m.Pays r c) :
    (i.map _).cycles 0 ∘ₗ m.paid k d pay = m.paid k' d pay ∘ₗ (i.map d).cycles 0 := by
  have eq := ((m.carries pay).op k).restrict_map i i (d:=d) le_rfl
  rw [Carries.restrict_op] at eq
  exact congrArg (fun f => f.cycles 0) eq.symm

/-- Cutting a paid read gives zero iff the unpaid local
read of the cut vanishes. -/
lemma paid_zero (i : F.Covers k k') (v : View s k' U V) (d) (pay : m.Pays r c) (z) :
    (i.map _).cycles 0 (m.paid k d pay z) = 0 ↔
      m.readAt v d r ((i.map d).cycles 0 z) = 0 := by
  rw [← comp_apply,m.paid_covers,m.paid_local v,comp_apply,comp_apply,map_eq_zero_iff _]
  have w : F.Waive k' (s.arch c) := (v.right.arch (m.clear _) pay.nn).add (v.left.arch (m.clear _) pay.nn)
  intro _ _ h
  exact Subtype.ext (w.bij_of (le_add_of_nonneg_right (a:=d) w.nonneg) le_rfl |>.1 (congrArg Subtype.val h))

/-- Compare precision on any pair of guarded spots. -/
lemma taylor_pair (v : View s k U V) {l : ℕ} {a b a' b' : Intpt} {w w' x y u : ℝ}
    (ww : w ≤ w')
    (hx : 0 ≤ x) (hy : 0 ≤ y)
    (gx : F.Guard k (U.stepper (tack K s.x) x))
    (gy : F.Guard k (V.stepper (tack K s.y) y))
    (du : 0 ≤ u)
    (ax : (U.lens x).ge (a - a') u) (by_ : (V.lens y).ge (b - b') u)
    (costx : x ≤ (w'-w)*u) (costy : y ≤ (w'-w)*u) (d) :
    m.readAt v d ⟨l,a,b,w⟩ * m.readAt v d ⟨l,a',b',w'⟩ = m.readAt v d ⟨l,a,b,w⟩ := by
  rw [readAt,readAt,mul_assoc,
      (m.commute s.ne.symm v.right v.left ..).left_comm,← mul_assoc]
  have ex := (m.taylor _).guard U x hx gx l ax du ww costx v.left
  have ey := (m.taylor _).guard V y hy gy l by_ du ww costy v.right
  simp only [stroke,pen,Look.X,Look.Y,← map_mul,ex,ey]

end Music
end OAI.NumberTheory.Langlands.BlochKato.TP.Local.JS
