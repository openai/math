module

public import OAI.NumberTheory.Langlands.BlochKato.TP.ENV.Shader.Inlay.Script
import OAI.NumberTheory.Langlands.BlochKato.TP.BKF.Scalar

/-!
# Ledger of a pair of Light actions
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.ENV.Shader.Inlay

open Local
open scoped LiftChain
open Studio DC BKF

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K]
  [MeasurableSpace K] [BorelSpace K]
  {R : Type} [Ring R]
  {p : ℕ} [Fact p.Prime] {W : Warp R (Paint K)}
  {ι : Type} [Fintype ι] [DecidableEq ι]
  {V : Venue p W} {S : Shader p ι} {I J : Gap p} {w : ℤ}


structure Account (p : ℕ) [Fact p.Prime] (ι : Type) [Fintype ι] [DecidableEq ι] where
  S : Shader p ι
  ax : ℝ
  cx : ℝ
  ay : ℝ
  cy : ℝ

namespace Account

variable (D : Account p ι)

structure Frozen (I J : Gap p) (a b e f : Cut) : Prop where
  ax : ∀ z ∈ I.zone, ix p D.ax z = a
  cx : ∀ z ∈ I.zone, ix p D.cx z = b
  ay : ∀ z ∈ J.zone, ix p D.ay z = e
  cy : ∀ z ∈ J.zone, ix p D.cy z = f

def book (X Y : Light p →+* R) : Ledger ι R where
  P := (D.S.P D.ax).map X
  U := (D.S.U D.ay).map Y
  B := Y (D.S.B D.ay)
  x := X (D.S.Q D.cx)
  y := Y (D.S.Q D.cy)

variable {X Y : Light p →+* R}

lemma comm {z : R} (hx : ∀ a, Commute (X a) z) (hy : ∀ a, Commute (Y a) z) :
    Commute (D.book X Y).due z ∧ ∀ L i j, Commute ((D.book X Y).amount L i j) z := by
  have s : (D.book X Y).Sync (D.book X Y) (fun x _ => Commute x z) := {
    int := fun _ => Commute.intCast_left ..
    add := fun a b => a.add_left b
    mul := fun a b => a.mul_left b
    P := fun _ _ => hx _
    U := fun _ _ => hy _
    B := hy _
    x := hx _
    y := hy _ }
  exact ⟨s.due, s.amount⟩

variable {H : ℝ} {N : Trial p H}
  {act : N.A →ₙ+* R} (hp : N.Pass I J w X Y act)

def Models (act : N.A →ₙ+* R) (c : N.A) (x : R) : Prop :=
  ∀ z, act (c*z) = x * act z

private lemma frozen {a b : Light p} {I : Gap p} (h : ∀ z ∈ I.zone, a z = b z) :
    a * I.zone.ind = b * I.zone.ind := by
  classical
  ext z : 1
  simp only [Steps.mul_apply, Sector.ind_apply]
  split <;> simp [*]

include hp

private lemma x {c : AinfC p} {a : Light p} (h : ∀ z ∈ I.zone, a z = c) :
    Models act (N.T.x c) (X a) := by
  intro z
  have e : X a * act 1 = act (N.T.x c) := by
    rw [hp.x,hp.one,← mul_assoc,← map_mul,
      frozen (b:=Light.const c) h,map_mul,mul_assoc]
  rw [map_mul,← e,mul_assoc,← map_mul,one_mul]

private lemma y {c : AinfC p} {a : Light p} (h : ∀ z ∈ J.zone, a z = c) :
    Models act (yw N.T w c) (Y a) := by
  intro z
  have e : Y a * act 1 = act (yw N.T w c) := by
    change _ = act (N.T.y (phi p (-w) c))
    rw [hp.y,← phi_add,add_neg_cancel,phi_zero,hp.one,(hp.uv ..).eq,← mul_assoc,← map_mul,
      frozen (b:=Light.const c) h,map_mul,mul_assoc]
  rw [map_mul,← e,mul_assoc,← map_mul,one_mul]

lemma models {a b e f} (h : D.Frozen I J a b e f) :
    (bill D.S N.T w a b e f).Sync (D.book X Y) (Models act) where
  int n z := by rw [← zsmul_eq_mul, map_zsmul, zsmul_eq_mul]
  add hc hd z := by rw [add_mul,map_add,hc,hd,add_mul]
  mul hc hd z := by rw [mul_assoc,hc,hd,mul_assoc]
  P i j := x hp (fun z hz => by rw [P_apply,h.ax z hz])
  U i j := y hp (fun z hz => by rw [U_apply,h.ay z hz])
  B := y hp (fun z hz => by rw [B_apply,h.ay z hz])
  x := x hp (fun z hz => by rw [Q_apply,h.cx z hz])
  y := y hp (fun z hz => by rw [Q_apply,h.cy z hz])

end Account
end OAI.NumberTheory.Langlands.BlochKato.TP.ENV.Shader.Inlay
