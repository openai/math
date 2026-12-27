module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Snake.Perf.Player
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Transport
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Sat.Snip

/-!
# Physical wire formula

Nominal lead: realized integral stroke followed by phase.
Advance it to the actual cap change. This is canonical, with
no choices of denominator. We give comparison formulas for playing
on any forest, including with intermediate payment for just the stroke.

See [Harmony](Perf/Harmony.lean) for triangle and disjoint square laws.

-/

/-!
# Sensor matrix profile of a wire

For given coefficient (`Instruments`), the matrix for any wire step
at a sensor, in local gauges, depends **only on arities**. It does not
vary with the placement row. Matrix compatibility therefore reduces to
tiny arity-indexed calculations.

-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits BSD.SharedCat
open scoped Cut ZeroObject

section
namespace BSD.P4.Snake

open P2 _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound P6 P6.Motion
open Log (Budget)

variable {C : Context} {T : Theme} {I J : Type}
variable {v : I → ℝ} {u : J → ℝ}
variable {o : Voice} {s t : Finset ℝ} {x y : ℝ} {e : Edge ℝ}


open _root_.Matrix Matrix
open scoped Kronecker

section
variable (n : Shape) (R : Type*) [Semiring R]

/-- Add the doubled index at left. -/
def swell : Matrix (n × n × n) n R :=
  (coevalMat R n ⊗ₖ (1 : Matrix n n R)).submatrix
    (Equiv.prodAssoc _ _ _).symm (Equiv.punitProd n).symm

/-- Contract the doubled index at right. -/
def wane : Matrix n (n × n × n) R :=
  ((1 : Matrix n n R) ⊗ₖ evalMat R n).submatrix (Equiv.prodPUnit n).symm id

lemma swell_apply (i j k l : n) :
    swell n R (i,j,k) l = (if i = j then 1 else 0) * (if k = l then 1 else 0) := by
  simp [swell,one_apply]

lemma wane_apply (i j k l : n) :
    wane n R i (j,k,l) = (if i = j then 1 else 0) * (if k = l then 1 else 0) := by
  simp [wane,one_apply]

lemma wane_swell : wane n R * swell n R = 1 := by
  ext i j
  simp [Matrix.mul_apply,Fintype.sum_prod_type,wane_apply,swell_apply,one_apply]

/-- Local-gauge matrix of a wire step. -/
def chord : (a b : Arity) → Matrix (b.shape n) (a.shape n) R
  | .vac, .vac | .solo, .solo | .pair, .pair | .tri, .tri => 1
  | .vac, .pair => coevalMat R n
  | .pair, .vac => evalMat R n
  | .solo, .tri => swell n R
  | .tri, .solo => wane n R
  | _, _ => 0

lemma chord_self (a) : chord n R a a = 1 := by
  cases a <;> rfl

lemma Bend.chord_mul {a b c} (h : Bend a b c) :
    chord n R b c * chord n R a b = chord n R a c := by
  cases h with
  | first => rw [chord_self, Matrix.mul_one]
  | second => rw [chord_self, Matrix.one_mul]
  | snake => exact wane_swell ..

end

namespace Instruments
variable (c : Instruments) (p : Nat.Primes) (g : ↥s → GQ)

/-- Change of gauge at the state. -/
def gauge : (σ : State T s) →
    Matrix (σ.arity.shape c.ι) (σ.arity.shape c.ι) ℤ_[p]
  | .vac => 1
  | .pos hx => c.coeff.act p (g hx.axis)
  | .neg ha => c.coeff.dual.act p (g ha.axis)
  | .ba hi ha => c.coeff.act p (g hi.axis) ⊗ₖ c.coeff.dual.act p (g ha.axis)
  | .al ha hx => c.coeff.dual.act p (g ha.axis) ⊗ₖ c.coeff.act p (g hx.axis)
  | .tri hi ha hx =>
    c.coeff.act p (g hi.axis) ⊗ₖ (c.coeff.dual.act p (g ha.axis) ⊗ₖ c.coeff.act p (g hx.axis))

lemma gauge_one (σ : State T s) : c.gauge p 1 σ = 1 := by
  cases σ <;> simp only [gauge,Pi.one_apply,map_one,one_kronecker_one]

lemma gauge_mul (σ : State T s) (g') :
    c.gauge p (g*g') σ = c.gauge p g σ * c.gauge p g' σ := by
  cases σ <;> simp only [gauge,Pi.mul_apply,map_mul,mul_kronecker_mul,Matrix.mul_one]

/-- Required sensor matrix profile. -/
def profile (σ τ : State T s) :
    Matrix (τ.arity.shape c.ι) (σ.arity.shape c.ι) ℤ_[p] :=
  c.gauge p g τ * chord c.ι _ σ.arity τ.arity * c.gauge p g⁻¹ σ

lemma profile_self (σ : State T s) : c.profile p g σ σ = 1 := by
  rw [profile,chord_self,Matrix.mul_one,← gauge_mul,mul_inv_cancel,gauge_one]

lemma profile_mul (σ τ υ : State T s) (b : Bend σ.arity τ.arity υ.arity) :
    c.profile p g τ υ * c.profile p g σ τ = c.profile p g σ υ := by
  rw [profile,profile,profile,← Matrix.mul_assoc,← Matrix.mul_assoc,
    Matrix.mul_assoc _ (c.gauge p g⁻¹ τ),← gauge_mul,inv_mul_cancel,
    gauge_one,Matrix.mul_one,Matrix.mul_assoc (c.gauge p g υ),b.chord_mul _ ℤ_[p]]

end Instruments

namespace Perf
variable (X : Perf C T v u) (o : Voice)
variable {σ τ : State T (o.axes T)}

/-- A word operator. -/
abbrev Rod (σ τ : State T (o.axes T)) := ∀ k, WOp (X.word σ k) (X.word τ k)

/-- Such an operator realizes the wire profile with the required fee.
No explicit syntax choice needed. -/
structure Stroke (l : Live (o.axes T) e) (j : X.Rod o σ τ) : Prop where
  works : (X.W o).station.Works (X.gate l) (X.price o l) j
  mat (k p g) : (j k).mat p g = X.coeff.profile p g σ τ

lemma Stroke.has {l : Live (o.axes T) e} {j : X.Rod o σ τ} (h : X.Stroke o l j) :
    (X.W o).station.Has (X.cuts _ [e]) (X.price o l) j := by
  have p := h.works.has
  erw [X.gate_cuts] at p
  exact p

open Classical in
/-- The choice of operator realizing the wire stroke (irrelevant). -/
def rod (r : Run e σ τ) : X.Rod o σ τ :=
  if h : ∃ j : X.Rod o σ τ, X.Stroke o r.live j then h.choose
  else fun _ => .atom (.coeff _ _ 0)

lemma stroke_rod_of (r : Run e σ τ) (h : ∃ j : X.Rod o σ τ, X.Stroke o r.live j) :
    X.Stroke o r.live (X.rod o r) := by
  rw [rod,dite_eq_left h]
  exact h.choose_spec

/-- Actual integral wire. -/
def strike (r : Run e σ τ) :
    Sat (X.stave o σ [e]) (X.stave o τ [e]) (X.price o r.live) :=
  (X.W o).station.eval _ _ (X.rod o r)

/-- The explicit transport operator on unary words. -/
abbrev sail (l : Live (o.axes T) e) (k : J) :
    WOp (X.mark l.src k) (X.mark l.dst k) :=
  ((X.spoke e k).transport l.src l.dst (X.tone e.1 k) (X.tone e.2 k)).op

lemma coeff_act_tone (x) (k p g) :
    (X.tone x k).coeff.act p g = X.coeff.coeff.act p g := by
  change ((X.song.tune x).map
    (fun z => (z.1,z.2 + (X.place k).logLen))).coeff.act p g = _
  rw [WW.coeff_act_map]
  exact WW.coeff_act_map ..

lemma sail_mat (l : Live (o.axes T) e) (k p g) :
    (X.sail o l k).mat p g = X.coeff.coeff.act p (g l.dst / g l.src) := by
  rw [sail,Spoke.mat_transport]
  erw [Ribbon.align_self X.coeff.ι, Matrix.castInt_one, Matrix.one_mul]
  exact X.coeff_act_tone ..

/-- Integral unary transport. -/
def ferry (l : Live (o.axes T) e) :=
  (X.W o).station.eval (X.cuts (o.axes T) [e]) (X.price o l) (X.sail o l)

variable (hx : Note (o.axes T) T.posLists x)
  (hy : Note (o.axes T) T.posLists y)

lemma sail_profile (l : Live (o.axes T) (x,y)) (k p g) :
    (X.sail o l k).mat p g =
      X.coeff.profile p g (.pos hx) (.pos hy) := by
  rw [sail_mat,Instruments.profile,Instruments.gauge,Instruments.gauge]
  change _ = X.coeff.coeff.act p (g l.dst) * 1 * X.coeff.coeff.act p (g l.src)⁻¹
  rw [div_eq_mul_inv,map_mul,Matrix.mul_one]

end Perf
end BSD.P4.Snake

end


namespace BSD.P4.Snake

open P2 _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound P6 P6.Motion
open Log (Budget)

variable {C : Context} {T : Theme} {I J : Type}
variable {v : I → ℝ} {u : J → ℝ}
variable {o : Voice} {s t : Finset ℝ} {x y : ℝ} {e : Edge ℝ}


set_option maxHeartbeats 30000

namespace Perf

variable (X : Perf C T v u) (o : Voice)
variable {σ τ : State T (o.axes T)} {F G : List (Edge ℝ)}

/-- Strike on a smaller slot. -/
def strikeOn (r : Run e σ τ) (p : T.scene.Covers F [e]) :
    Sat (X.stave o σ F) (X.stave o τ F) (X.price o r.live) :=
  (X.strike o r).descend
    ((X.floor o σ).restr X o p) ((X.floor o τ).restr X o p)

lemma strikeOn_self (r : Run e σ τ) (p) :
    X.strikeOn (F := [e]) o r p = X.strike o r :=
  Sat.descend_self ..

/-- Total fee (transport + phase). -/
abbrev charge (l : Live (o.axes T) e) := X.price o l + X.fuel o l

lemma charge_nonneg (l : Live (o.axes T) e) : 0 ≤ X.charge o l :=
  add_nonneg (X.price_nonneg o l) (X.fuel_nonneg o l)

variable {X o}

lemma Clears.charge (l : Live (o.axes T) e) : X.Clears o (X.charge o l) :=
  (.add (.price l) (.fuel l))

namespace Player
variable (D : X.Player o)

/-- Phase on a smaller slot. -/
abbrev phaseOn (σ) (l : Live (o.axes T) e) (p : T.scene.Covers F [e]) :
    Sat (D.stave σ F) (D.stave σ F) (X.fuel o l) :=
  D.glow.descend l (X.valid_word o σ) p

lemma phaseOn_self (σ) (l : Live (o.axes T) e) (p) :
    D.phaseOn (F := [e]) σ l p = D.phase σ l :=
  D.glow.descend_self ..

/-- Full charged lead on a smaller slot. -/
def leadOn (r : Run e σ τ) (p : T.scene.Covers F [e]) :
    Sat (D.stave σ F) (D.stave τ F) (X.charge o r.live) :=
  (D.push (X.strikeOn o r p)).comp (D.phaseOn τ r.live p)

/-- Full charged lead. -/
def lead (r : Run e σ τ) :
    Sat (D.stave σ [e]) (D.stave τ [e]) (X.charge o r.live) :=
  (D.push (X.strike o r)).comp (D.phase τ r.live)

/-- Physical wire at actual cap change. -/
def play (r : Run e σ τ) :
    Sat (D.stave σ [e]) (D.stave τ [e]) (X.step o r.live) :=
  (D.lead r).advance _

/-- Physical wire on a smaller slot. -/
def playOn (r : Run e σ τ) (p : T.scene.Covers F [e]) :
    Sat (D.stave σ F) (D.stave τ F) (X.step o r.live) :=
  (D.play r).descend (D.restr σ p) (D.restr τ p)

variable (r : Run e σ τ)

lemma credit (σ) (l : Live (o.axes T) e) :
    Sat.Credit (D.stave σ [e]) (X.step o l - X.charge o l) :=
  (D.floor σ).credit_step X o (by simp) l .refl

lemma creditOn (σ) (fr : Forest F) (l : Live (o.axes T) e) (p : T.scene.Covers F [e]) :
    Sat.Credit (D.stave σ F) (X.step o l - X.charge o l) :=
  (D.floor σ).credit_step X o fr l p

lemma play_refines {q} (h : X.charge o r.live ≤ X.step o r.live + (q : Cut (X.W o).T)) :
    (D.play r).Refines (D.lead r) q :=
  (D.credit ..).refines _ h

lemma play_agrees : (D.play r).Agrees (D.lead r) :=
  (D.credit ..).agrees _

lemma play_save :
    ∃ g : Sat (D.stave σ [e]) (D.stave τ [e]) (X.step o r.live - X.gratuity o r.live),
    g.relax (sub_le_self _ (X.gratuity_nonneg o r.live)) = D.play r :=
  ⟨_, ((D.floor τ).credit_save X o (by simp) r.live .refl).advance_relax _ _⟩

lemma leadOn_self (p) : D.leadOn (F := [e]) r p = D.lead r := by
  rw [leadOn,strikeOn_self,phaseOn_self]
  rfl

lemma playOn_self (p) : D.playOn (F := [e]) r p = D.play r :=
  Sat.descend_self ..

variable (p : T.scene.Covers F [e])

lemma descend_lead :
    (D.lead r).descend (D.restr σ p) (D.restr τ p) = D.leadOn r p := by
  rw [lead,Sat.descend_comp _ _ _ (D.restr τ p),leadOn,strikeOn,push, push,
    WX.Paint.push_descend]
  rfl

lemma playOn_agrees : (D.playOn r p).Agrees (D.leadOn r p) := by
  rw [← descend_lead]
  exact (D.play_agrees r).descend _ _

lemma playOn_refines {q} (h : X.charge o r.live ≤ X.step o r.live + (q : Cut (X.W o).T)) :
    (D.playOn r p).Refines (D.leadOn r p) q := by
  rw [← descend_lead]
  exact (D.play_refines r h).descend _ _

lemma playOn_eq (fr : Forest F) :
    D.playOn r p = (D.leadOn r p).advance _ := by
  rw [← descend_lead]
  exact (D.credit ..).descend_advance (D.creditOn _ fr _ p) _ _ _

lemma descend_playOn (t : T.scene.Covers G F) :
    (D.playOn r p).descend (D.restr σ t) (D.restr τ t) =
      D.playOn r (t.trans p) :=
  Sat.descend_descend ..

@[reassoc]
lemma res_playOn (t : T.scene.Covers G F) (d d' h) :
    (D.res _ t).app _ ≫ (D.playOn r (t.trans p)).app d d' h =
      (D.playOn r p).app d d' h ≫ (D.res _ t).app _ := by
  rw [← D.descend_playOn r p t]; exact Sat.res_descend ..

/-- Alternative fee: stroke payable before phase. -/
def hop (d : (X.W o).T) :
    Sat (D.stave σ F) (D.stave τ F) (d + X.fuel o r.live) :=
  (D.push ((X.strikeOn o r p).advance d)).comp (D.phaseOn τ r.live p)

lemma hop_eq {d}
    (a : Sat.Credit (X.stave o τ F) (d - X.price o r.live))
    (b : Sat.Credit (D.stave τ F) (d - X.price o r.live)) :
    D.hop r p d = (D.leadOn r p).advance _ := by
  obtain ⟨q,reg,h⟩ := b.exists_regular
  have c : Sat.Credit (D.stave τ F)
      ((d + X.fuel o r.live) - X.charge o r.live) := by
    simpa only [charge,add_sub_add_right_eq_sub] using b
  apply c.eq_of_refines _ reg
  rw [← add_zero q]
  exact Sat.Refines.comp
    (D.paint.push_refines (a.refines (X.strikeOn o r p) h)) (.refl _ _)

variable {a b a' b' : (X.W o).Cap}

include p in
lemma credit_hop (fr : Forest F) (t : X.Pays e a b) :
    Sat.Credit (D.stave τ F)
      (X.stride o r.live a b + X.fuel o r.live - X.charge o r.live) := by
  rw [charge,add_sub_add_right_eq_sub]
  exact (D.floor τ).credit X o fr _ p t

lemma hop_paid (fr : Forest F) (t : X.Pays e a b) :
    D.hop r p (X.stride o r.live a b) = (D.leadOn r p).advance _ :=
  D.hop_eq r p ((X.floor o τ).credit X o fr _ p t) ((D.floor τ).credit X o fr _ p t)

lemma hop_agrees (fr : Forest F) (t : X.Pays e a b) :
    (D.hop r p (X.stride o r.live a b)).Agrees (D.playOn r p) := by
  rw [D.hop_paid _ _ fr t, D.playOn_eq _ _ fr]
  exact (D.credit_hop r p fr t).agrees₂ (D.creditOn _ fr _ p) _

lemma hop_agrees_hop (fr : Forest F) (t : X.Pays e a b) (t' : X.Pays e a' b') :
    (D.hop r p (X.stride o r.live a b)).Agrees (D.hop r p (X.stride o r.live a' b')) := by
  rw [D.hop_paid _ _ fr t, D.hop_paid _ _ fr t']
  exact (D.credit_hop r p fr t).agrees₂ (D.credit_hop r p fr t') _

/-- In a trivial-phase player the physical wire is pushed directly
from the integral stroke at same charge, including after descent to forests. -/
lemma playOn_dim (dim : D.glow = .dim ..) (fr : Forest F) :
    D.playOn r p = D.push ((X.strikeOn o r p).advance _) := by
  have l : X.price o r.live ≤ X.charge o r.live := le_add_of_nonneg_right (X.fuel_nonneg ..)
  have u : D.leadOn r p = (D.push (X.strikeOn o r p)).relax l := by
    rw [leadOn,phaseOn,dim,Glow.dim_descend,Sat.relax_comp_right,Sat.comp_id]; rfl
  obtain ⟨q,reg,h⟩ := (D.creditOn τ fr r.live p).exists_regular
  have v := D.playOn_refines r p h
  rw [u] at v
  have w : (D.playOn r p).Refines (D.push (X.strikeOn o r p)) q :=
    fun _ _ k => ⟨(add_le_add_right l _).trans (v _ _ k).le, (v _ _ k).eq⟩
  have c : Sat.Credit (X.stave o τ F) (X.step o r.live - X.price o r.live) :=
    (X.floor o τ).credit X o fr _ p (X.pays_raw r.active)
  exact w.unique (D.paint.push_refines (c.refines _ (l.trans h))) reg reg

lemma play_dim (dim : D.glow = .dim ..) :
    D.play r = D.push ((X.strike o r).advance _) := by
  simpa only [playOn_self,strikeOn_self] using D.playOn_dim r .refl dim (by simp)

end Player
end Perf
end BSD.P4.Snake

end OAI.NumberTheory.BirchSwinnertonDyer
