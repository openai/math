module

public import OAI.NumberTheory.BSD.C02.Pair.Defs
public import OAI.NumberTheory.BSD.C02.Transpose

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.C02

open Filter Topology MeasureTheory

namespace Bilateral

universe u

variable {I : Type u} {K S : Type} [Field K] {a : Atmos I K} {C D : Catalog S}
variable {L : Panel a C} {R : Panel a D} (B : Bilateral L R)
section
variable {A : Row I} {w : Rack C} {r : Rack D}

def cost (j : ℝ) (y : R.T r A) : ENNReal := B.P j (L.o 1 A) y

structure Trend (x : L.T w A) (y : R.T r A) (d : ℝ) : Prop where
  q_ne_top {j : ℝ} (hj : 0 < j) : B.q j x y ≠ ⊤
  q_ne_bot {j : ℝ} (hj : 0 < j) : B.q j x y ≠ ⊥
  coe_charge {j : ℝ} (hj : 0 < j) : (B.charge j x y : EReal) = B.q j x y
  ofReal_Qr {j : ℝ} (hj : 0 < j) : ENNReal.ofReal (B.Qr j x y) = B.Q j x y
  Qr_pos {j : ℝ} (hj : 0 < j) : 0 < B.Qr j x y
  Qr_eq {j : ℝ} (hj : 0 < j) : B.Qr j x y = Real.exp (B.charge j x y / j)
  le_charge {j : ℝ} (hj : 0 < j) : d ≤ B.charge j x y
  charge_le {j : ℝ} (hj : 0 < j) : B.charge j x y ≤ B.exposure j x y
  le_exposure {j : ℝ} (hj : 0 < j) : d ≤ B.exposure j x y
  tendsto_charge : Tendsto (fun j => B.charge j x y) atTop (𝓝 d)
  tendsto_exposure : Tendsto (fun j => B.exposure j x y) atTop (𝓝 d)
  tendsto_Qr : Tendsto (fun j => B.Qr j x y) atTop (𝓝 1)

variable [CharZero K] [a.Air]

def area (y y' : R.T r A) : ℝ :=
  ∫ t : ℝ in Set.Ioi 0, (B.v (y ⊔ R.shift y' (-t)) - B.v y)
end

variable [CharZero K] [a.Air]

structure Effects : Prop where
  valid : B.paint.Valid

  good_trend {A r} {y : R.T r A} :
    B.Good y → B.Trend (L.o 1 A) y (B.v y)
  safe_good {A r} {y : R.T r A} :
    B.Safe y → B.Good y
  safe_of_between {A r} {y : R.T r A} {s t : ℝ} :
    B.Mild y →
    R.shift (R.o r A) s ≤ y → y ≤ R.shift (R.o r A) t →
    B.Safe y
  derive_gen {A r} {y : R.T r A} {s t : ℝ} :
    B.Mild y →
    R.shift (R.o r A) s ≤ y → y ≤ R.shift (R.o r A) t →
    ∀ d : ℝ, (∃ k : ℝ, ∀ᶠ j in atTop, |B.charge j (L.o 1 A) y - d| ≤ k / j) →
    B.Gen y ∧ B.v y = d

  pair_aligned {A} {x : L.T 1 A} {y : R.T 1 A} :
    B.Pair x y → B.Aligned x y
  aligned_o (w r A) :
    B.Aligned (L.o w A) (R.o r A)
  aligned_v {A w r} {x : L.T w A} {y : R.T r A} :
    B.Aligned x y → B.op.v x + B.v y = 0
  aligned_shift {A w r} {x : L.T w A} {y : R.T r A} :
    B.Aligned x y → ∀ s, B.Aligned (L.shift x (-s)) (R.shift y s)
  aligned_via {A w r r'} (e : Rack.Iso r r') {x : L.T w A} {y : R.T r A} :
    B.Aligned x y → B.Aligned x (R.via e y)
  aligned_pad {A w} (r) {x : L.T w A} {y : R.T 1 A} :
    B.Aligned x y → B.Aligned x (R.pad r y)
  aligned_act {A A' w r} (g : Change a A A') {x : L.T w A} {y : R.T r A} :
    B.Aligned x y → B.Aligned (L.act g.symm.transpose x) (R.act g y)
  aligned_ten {A w r A' w' r'}
    {x : L.T w A} {x' : L.T w' A'} {y : R.T r A} {y' : R.T r' A'} :
    B.Aligned x y → B.Aligned x' y' → B.Aligned (L.ten x x') (R.ten y y')
  aligned_sum {A A' w r} (m : Row.Match a.U A A')
    {x : L.T w A} {x' : L.T w A'} {y : R.T r A} {y' : R.T r A'} :
    B.Aligned x y → B.Aligned x' y' → B.Aligned (L.sum x x') (R.sum y y')
  aligned_Qr {A w r} {x : L.T w A} {y : R.T r A} :
    B.Aligned x y → ∀ {j : ℝ}, 0 < j → B.Qr j x y = 1

  trend {A w r} {x : L.T w A} {y : R.T r A} :
    B.op.Gen x → B.Gen y →
    B.Trend x y (B.op.v x + B.v y)
  speed {A w r} {x : L.T w A} {y : R.T r A} :
    B.op.Gen x → B.Gen y →
    ∃ k : ℝ, ∀ᶠ j in atTop, j * (B.exposure j x y - (B.op.v x + B.v y)) ≤ k
  fold {A w r} {x : L.T w A} {y z : R.T r A} :
    B.Aligned x y → B.Gen z →
    ∀ {j : ℝ}, 0 < j → ∀ t : ℝ,
    B.v (y ⊔ R.shift z (-t)) - B.v y ≤ j * Real.exp (-t / j) * B.Qr j x z
  tail_exp {A r} {y z : R.T r A} :
    B.Gen y → B.Gen z →
    ∃ k : ℝ, 0 < k ∧ ∀ t : ℝ, 0 ≤ t →
      B.v (y ⊔ R.shift z (-t)) - B.v y ≤ k * Real.exp (-t / 2)
  rectangle {A w r} {x x' : L.T w A} {y y' : R.T r A} :
    B.op.Gen x → B.op.Gen x' → B.Gen y → B.Gen y' →
    ∀ ε : ℝ, 0 < ε → ∀ᶠ j : ℝ in atTop,
      j^2 * |B.Qr j x y + B.Qr j x' y' - B.Qr j x y' - B.Qr j x' y| ≤
        (B.op.area x x' + B.op.area x' x) + (B.area y y' + B.area y' y) + ε

  q_pad {j : ℝ} {A w} (hj : 0 < j) (r) (x : L.T w A) (y : R.T 1 A) :
    B.q j x (R.pad r y) = B.q j x y
  Qr_pad {j : ℝ} {A w} (hj : 0 < j) (r) (x : L.T w A) (y : R.T 1 A) :
    B.Qr j x (R.pad r y) = B.Qr j x y
  Qr_shift {j : ℝ} {A w r} (hj : 0 < j) (x : L.T w A) (y : R.T r A) (s : ℝ) :
    B.Qr j x (R.shift y s) = B.Qr j x y * Real.exp (s / j)
  Qr_via {j : ℝ} {A w r r'} (hj : 0 < j) (e : Rack.Iso r r') (x : L.T w A) (y : R.T r A) :
    B.Qr j x (R.via e y) = B.Qr j x y
  Qr_ten {j : ℝ} {A w r A' w' r'} (hj : 0 < j)
    {x : L.T w A} {x' : L.T w' A'} {y : R.T r A} {y' : R.T r' A'} :
    B.op.Gen x → B.Gen y → B.op.Gen x' → B.Gen y' →
    B.Qr j (L.ten x x') (R.ten y y') = B.Qr j x y * B.Qr j x' y'

  cost_bot {j : ℝ} (hj : 0 < j) (A r) :
    B.cost j (⊥ : R.T r A) = 0
  cost_mono {j : ℝ} {A r} (hj : 0 < j) {y z : R.T r A} :
    y ≤ z → B.cost j y ≤ B.cost j z
  cost_shift {j : ℝ} {A r} (hj : 0 < j) (y : R.T r A) (s : ℝ) :
    B.cost j (R.shift y s) = B.cost j y * ENNReal.ofReal (Real.exp (s / j))
  cost_via {j : ℝ} {A r r'} (hj : 0 < j) (e : Rack.Iso r r') (y : R.T r A) :
    B.cost j (R.via e y) = B.cost j y
  cost_pad {j : ℝ} {A} (hj : 0 < j) (r) (y : R.T 1 A) :
    B.cost j (R.pad r y) = B.cost j y
  cost_ten {j : ℝ} {A r A' r'} (hj : 0 < j) {y : R.T r A} {y' : R.T r' A'} :
    B.cost j y ≠ ⊤ → B.cost j y' ≠ ⊤ →
    B.cost j (R.ten y y') = B.cost j y * B.cost j y'
  cost_spectator {j : ℝ} {A r A' r'} (hj : 0 < j) (y : R.T r A) {y' : R.T r' A'} :
    B.Q j (L.o 1 A') y' = 1 →
    B.cost j (R.ten y y') = B.cost j y * ENNReal.ofReal (Row.wt a.U A')
  cost_sum {j : ℝ} {A r A'} (hj : 0 < j) (m : Row.Match a.U A A')
    (y : R.T r A) (y' : R.T r A') :
    B.cost j (R.sum y y') = B.cost j y + B.cost j y'
  cost_grade {j : ℝ} {A r A'} (hj : 0 < j) (m : Row.Match a.U A A')
    {y : R.T r A} {z : R.T r (A+A')} :
    R.post (Mat.inl a A A') y ≤ z →
    B.cost j y + B.cost j (R.post (Mat.snd a A A') z) ≤ B.cost j z
  cost_dim {j : ℝ} {A r} (hj : 0 < j) {y y' : R.T r A} (h : y ≤ y') (z : R.T r A) :
    B.cost j y + B.cost j (y' ⊔ z) ≤ B.cost j (y ⊔ z) + B.cost j y'
  cost_fold {j : ℝ} {A r} (hj : 0 < j) (y z : R.T r A) :
    B.cost j (y ⊔ z) ≤ B.cost j y + B.cost j z
  cost_post_le {j : ℝ} {A r A'} (hj : 0 < j) (e : Row.Match a.U A A')
    {m : Mat a A' A} (hm : m.Integral) (y : R.T r A) :
    B.cost j (R.post m y) ≤ B.cost j y
  cost_post {j : ℝ} {A r A'} (hj : 0 < j) (e : Row.Match a.U A A')
    {m : Mat a A' A} {n : Mat a A A'} (hm : m.Integral) (hn : n.Integral)
    (h : n * m = 1) (y : R.T r A) :
    B.cost j (R.post m y) = B.cost j y
  cost_act {j : ℝ} {A r A'} (hj : 0 < j) {g : Change a A A'} (hg : g.Integral)
    (y : R.T r A) :
    B.cost j (R.act g y) = B.cost j y
  cost_perm {j : ℝ} {A r A'} (hj : 0 < j) (e : Row.Iso A A') (y : R.T r A) :
    B.cost j (R.post (Mat.perm a e) y) = B.cost j y
  cost_inl {j : ℝ} {A r A'} (hj : 0 < j) (e : Row.Match a.U A A') (y : R.T r A) :
    B.cost j (R.post (Mat.inl a A A') y) = B.cost j y
  cost_inr {j : ℝ} {A r A'} (hj : 0 < j) (e : Row.Match a.U A A') (y : R.T r A') :
    B.cost j (R.post (Mat.inr a A A') y) = B.cost j y
  cost_ne_top {j : ℝ} {A r} (hj : 0 < j) {y : R.T r A} :
    B.Good y → B.cost j y ≠ ⊤
  cost_limit {A r} {y : R.T r A} :
    B.Good y →
    Tendsto (fun j => j * ((B.cost j y).toReal - Row.wt a.U A))
      atTop (𝓝 (Row.wt a.U A * B.v y))

end Bilateral

class PairAPI : Prop where
  effects {I : Type 1} {K S : Type} [Field K] {a : Atmos I K} {C D : Catalog S}
    {L : Panel a C} {R : Panel a D}
    [CharZero K] [a.Air] (B : Bilateral L R) [B.Sound] : B.Effects

namespace Bilateral

variable [api : PairAPI] {I : Type 1} {K S : Type} [Field K] {a : Atmos I K} {C D : Catalog S}
variable {L : Panel a C} {R : Panel a D} [CharZero K] [a.Air] (B : Bilateral L R) [B.Sound]

include api

theorem effects : B.Effects :=
  PairAPI.effects B

instance : B.paint.Valid :=
  B.effects.valid

end Bilateral

end OAI.NumberTheory.BSD.C02
