module

public import OAI.AlgebraicGeometry.ZilberPink.Jet.OrbitBasis
public import OAI.AlgebraicGeometry.ZilberPink.Jet.Order.Bound

/-!
# OrbitInputs seam
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.Jet

open OAI.NumberTheory.Transcendence Groups PeriodBounds MarkedSystems FormalFlags
open Grid
open Nonstandard Period Matrix
open scoped Matrix.Norms.Elementwise

variable [M : World] [Arith M] [BandRules M] [AutWorld M]

open FlagInterpolation Availability

variable {X : InternalSystem} {H : Hall'} {F : CField}

abbrev inc (F : CField) := F.val.toRingHom

/-- A transverse flag on a template. -/
structure OrbitData (X : InternalSystem) (y : X.Place)
    (t : ★ TensorExpr) [Finite (IxOf X t)]
    (S : ModuleFlag F (IxOf X t)) (c L n : ℕ) : Prop where
  stock : FinStock t
  bud : ☆(X.X.bud * Period.cost t) ≤ (L : ★ ℕ)
  cost : (c : ★ ℕ) * ☆(Period.cost t) ≤ (L : ★ ℕ)
  fits : Fits (L+n) S
  full : S L = ⊤
  griff (A) : TensorConnection (inc F) X t y A → ∀ D, S.Griff (covK A D)

/-- Betti flag at center. -/
def flash (P : PRoot X) {t : ★ TensorExpr} [Finite (IxOf X t)] (S : ModuleFlag F (IxOf X t)) :=
  push (center P t).val (S.vecScale (inc F))

/-- Respond to any small request and transverse flag with availability call payload. -/
def OrbitInputs (F : CField) (f : Pass' H X) (k δ b : ★ ℝ) (y : X.Place) (P : PRoot X) : Prop :=
  ∀ {I : Ix} [Finite I.E] {o : Ask H I}, Allows k δ o →
    ∀ {t : ★ TensorExpr} [Finite (IxOf X t)]
      {S : ModuleFlag F (IxOf X t)} {c L n}, OrbitData X y t S c L n →
    ∃ B α b₀ K x j cost d w G,
      Availability.Question X I B k α b₀ b K x j t cost d w G ∧
      c*cost ≤ L ∧ Fits L (std d : ModuleFlag (★ ℂ) _) ∧ OrderBound.Peak L n (flash P S) ∧
      (∀ v i (a : CardAt B i), NearFlags (sharp k v) (flash P S)
        (awake X t (rotate K (cardAut a)) G (landing X (j i a)))) ∧
      ∀ i (a : CardAt B i), ∃ g, Routes o i g ∧ jumpMove X t (j i a) = rider f g t

/-- A template and glass for a point on a power. -/
def Image (F : CField) (f : Pass' H X) (k : ★ ℝ) (G : GSpace X) (y : X.Place) (P : PRoot X)
    (c L n r q : ℕ) : Prop :=
  ∃ (t w : ★ TensorExpr) (_ : Finite (IxOf X t)) (_ : Finite (IxOf X w))
    (R E : Type) (_ : Fintype R) (_ : FrameIx R)
    (_ : Fintype E) (_ : DecidableEq E) (_ : FrameIx E)
    (S : ModuleFlag F (IxOf X t))
    (valve : Matrix (IxOf X w ⊕ E) (IxOf X t) (★ ℤ))
    (p : Z X w),
    OrbitData X y t S c L n ∧
    FinStock w ∧ Poly k ☆‖p‖ ∧ Lower G w p q ∧
    OrderBound.FlagMaps k L n r R (flash P S) valve (column p) ∧
    ∀ g, OrderBound.Shifts valve (rider f g t) (rider f g w)

/-- Putting the seams together. -/
theorem OrbitInputs.pay
    {f : Pass' H X} {k δ b : ★ ℝ} {y : X.Place} {P : PRoot X}
    (box : OrbitInputs F f k δ b y P)
    (good : ☆(X.X.Good)) (huge : Huge k) (pos : 0 < st δ)
    {G : GSpace X} (pay : Compensates k G f)
    {c L n r q} (im : Image F f k G y P c L n r q)
    (orb : OrbitColumns M) (rule : OrderBound.Rule X c) :
    (OrderBound.gap b * n - 6*(L : ★ ℝ)) * q ≤ n * r := by
  obtain ⟨t,w,_,_,R,E,_,_,_,_,_,S,valve,p,score,stock,small,low,glass,shifts⟩ := im
  obtain ⟨I,Q,_,_,o,pin,m,reach,A,large,allowed,life,width,hit⟩ :=
    orb good huge pos pay stock small low
  obtain ⟨_,_,_,_,_,_,_,_,_,_,question,cost,fits,peak,blur,route⟩ := box allowed score
  rcases le_total 0 (OrderBound.gap b * n - 6*(L : ★ ℝ)) with p|p
  · refine le_trans (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr large) p)
      (rule question cost fits peak glass blur life width A pin ?_)
    intro i a
    obtain ⟨g,served,e⟩ := route i a
    rw [e]
    exact ⟨_, shifts g, hit i g served⟩
  · exact (mul_nonpos_of_nonpos_of_nonneg p (by positivity)).trans (by positivity)

omit [BandRules M] [AutWorld M] in
/-- Jet rate extraction. L grows linearly in orbit power (we divide
power by h), q polynomially. Take n growing faster than L by a constant. -/
theorem rate {b} (l : Limited b) (u : st b < 1)
    {h Δ C : ℕ}
    (allPay : ∀ m n : ℕ, 0 < h → 0 < m →
      (OrderBound.gap b * n - 6*((C*m : ℕ) : ★ ℝ)) * (((m+1)^h : ℕ) : ★ ℝ) ≤
        n * (((n+1)^Δ : ℕ) : ★ ℝ)) :
    h ≤ Δ := by
  by_contra! e
  have ph : 0 < h := by omega
  obtain ⟨D,big⟩ : ∃ D : ℕ, 1 + 6*C ≤ OrderBound.gap b * D := by
    obtain ⟨d,hd⟩ := exists_nat_gt ((1 + 6*C)/(1-st b))
    rw [div_lt_iff₀ (by linarith only [u]),mul_comm (d : ℝ)] at hd
    have hx := (realEmbed (M := M)).monotone' hd.le
    refine ⟨d,?_⟩
    rw [OrderBound.gap,trim_of_limited l]
    simpa [map_ofNat] using hx
  let m := D*(D+1)^Δ+1
  have mp : 0 < m := Nat.succ_pos _
  have bill := allPay m (D*m) ph mp
  have inside : (m : ★ ℝ) ≤ OrderBound.gap b * ((D*m : ℕ) : ★ ℝ) - 6*((C*m : ℕ) : ★ ℝ) := by
    push_cast
    linarith only [mul_le_mul_of_nonneg_right big (show (0 : ★ ℝ) ≤ m by positivity)]
  have hle : m * (m+1)^h ≤ D*m*(D*m+1)^Δ := by
    rw [← Nat.cast_le (α := ★ ℝ),Nat.cast_mul,Nat.cast_mul]
    exact le_trans (mul_le_mul_of_nonneg_right inside (by positivity)) bill
  apply hle.not_gt
  calc
    _ ≤ D*m*((D+1)*m)^Δ := by gcongr; rw [add_mul,one_mul]; omega
    _ = m * (m^Δ * (D*(D+1)^Δ)) := by rw [mul_pow]; ring
    _ < m * (m^Δ * m) := by gcongr; unfold m; omega
    _ ≤ m * (m+1)^h := by rw [← pow_succ]; gcongr <;> omega

end OAI.AlgebraicGeometry.ZilberPink.Jet
