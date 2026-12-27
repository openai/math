module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Row.Rate

/-!
# Endpoint tanks and pencils
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Row

open Flat Mat
open scoped Classical ENNReal

variable {J K I : Type} [Field K] {m : Hub J K}
  {A B C D A' B' C' D' : Shape J}

/-- One separation; outputs viewed at zero, partner axis reversed. -/
structure Pulse (m : Hub J K) where
  axis : Axis
  d : ℝ
  pos : 0 < d

namespace Pulse

variable (r : Pulse m)

def remote := Row.pos (rev r.axis) r.d

variable (F : Col m A) (G : Col m B) (H : Col m C) (L : Col m D)

def bid (x : Mat A B K) := m.w r.d 0 F.deck (G.deck.atPos r.remote) x
structure FiniteBid (x : Mat A B K) : Prop where
  ne : r.bid F G x ≠ ∞
def val (x : Mat A B K) := (r.bid F G x).toReal
structure Sound (x : I → Mat A B K) : Prop where
  at_i (i : I) : r.FiniteBid F G (x i)

theorem val_nonneg (x : Mat A B K) : 0 ≤ r.val F G x := ENNReal.toReal_nonneg

@[simp] theorem bid_zero : r.bid F G 0 = 0 := m.w_zero ..
@[simp] theorem val_zero : r.val F G 0 = 0 := by simp [val]

theorem finite_zero : r.FiniteBid F G 0 := ⟨by simp⟩
theorem sound_zero : r.Sound F G (0 : I → Mat A B K) := ⟨fun _ => r.finite_zero ..⟩

@[simp] theorem bid_neg (x) : r.bid F G (-x) = r.bid F G x := Market.w_neg
@[simp] theorem val_neg (x) : r.val F G (-x) = r.val F G x := by simp [val]

theorem bid_smul {a v} (h : m.Pays a (fun _ => v)) (x) :
    r.bid F G (a • x) = ENNReal.ofReal (Real.exp (v/r.d)) * r.bid F G x := by
  unfold bid; rw [h.w_smul_const,fire_coe]

theorem val_smul {a v} (h : m.Pays a (fun _ => v)) (x) :
    r.val F G (a • x) = Real.exp (v/r.d) * r.val F G x := by
  rw [val,r.bid_smul _ _ h,ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity),val]

abbrev root (m : Hub J K) := m.here 1

@[simp] theorem bid_unit : r.bid (root m) (root m) 1 = 1 := by
  rw [bid,← show tariff (1 : Shape J).card ‖r.remote‖ = 0 by
    funext; simp [tariff, Shape.card]]
  exact m.here_wire _ (by simp [Shape.card])

@[simp] theorem val_unit : r.val (root m) (root m) 1 = 1 := by simp [val]

theorem finite_unit : r.FiniteBid (root m) (root m) 1 := ⟨by simp⟩

theorem bid_add (x y) : r.bid F G (x+y) ≤ r.bid F G x + r.bid F G y :=
  (m.pair_edge _ r.pos F G).band.add_le r.pos ..

theorem bid_bidi (x y) :
    r.bid (F.sum H) (G.sum L) (bidi x y) = r.bid F G x + r.bid H L y :=
  (m.pair_edge _ r.pos _ _).bidi r.pos (F.stack _).raw ((G.stack _).place _) ..

variable {F G H L}

theorem bid_left {a} (ha : H.Free F a) (G : Col m B) (x) :
    r.bid H G (a ◆ x) ≤ r.bid F G x := ha.raw.left r.pos ..

theorem bid_right {a} (ha : G.Free L a) (F : Col m A) (x) :
    r.bid F L (x ◆ a) ≤ r.bid F G x := (ha.place _).right r.pos ..

variable {r} {x y : Mat A B K} {z : Mat C D K}
namespace FiniteBid

theorem neg (hx : r.FiniteBid F G x) : r.FiniteBid F G (-x) :=
  ⟨by rw [bid_neg]; exact hx.ne⟩

theorem smul (hx : r.FiniteBid F G x) {a v} (h : m.Pays a (fun _ => v)) :
    r.FiniteBid F G (a • x) :=
  ⟨by rw [bid_smul _ _ _ h]; exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top hx.ne⟩

theorem cash (hx : r.FiniteBid F G x) (t) :
    r.FiniteBid F G (m.cash t • x) := hx.smul (m.pays_cash _)

theorem add (hx : r.FiniteBid F G x) (hy : r.FiniteBid F G y) :
    r.FiniteBid F G (x+y) := ⟨ne_top_of_le_ne_top
  (ENNReal.add_ne_top.mpr ⟨hx.ne,hy.ne⟩) (r.bid_add ..)⟩

theorem left (hx : r.FiniteBid F G x) {a} (ha : H.Free F a) :
    r.FiniteBid H G (a ◆ x) := ⟨ne_top_of_le_ne_top hx.ne (r.bid_left ha ..)⟩

theorem right (hx : r.FiniteBid F G x) {a} (ha : G.Free L a) :
    r.FiniteBid F L (x ◆ a) := ⟨ne_top_of_le_ne_top hx.ne (r.bid_right ha ..)⟩

theorem rows (hx : r.FiniteBid F G x) {y} (hy : r.FiniteBid H G y) :
    r.FiniteBid (F.sum H) G (rows x y) := by
  rw [rows_eq]; exact (hx.left (F.free_inl _)).add (hy.left (F.free_inr _))

theorem cols (hx : r.FiniteBid F G x) {y} (hy : r.FiniteBid F L y) :
    r.FiniteBid F (G.sum L) (cols x y) := by
  rw [cols_eq]; exact (hx.right (G.free_fst _)).add (hy.right (G.free_snd _))

theorem block (hx : r.FiniteBid F G x) {b c} (hb : r.FiniteBid F L b)
    (hc : r.FiniteBid H G c) (hz : r.FiniteBid H L z) :
    r.FiniteBid (F.sum H) (G.sum L) (block x b c z) :=
  (hx.cols hb).rows (hc.cols hz)

theorem val_bidi (hx : r.FiniteBid F G x) (hz : r.FiniteBid H L z) :
    r.val (F.sum H) (G.sum L) (bidi x z) = r.val F G x + r.val H L z := by
  rw [val, bid_bidi, ENNReal.toReal_add hx.ne hz.ne]; rfl

theorem bidi (hx : r.FiniteBid F G x) (hz : r.FiniteBid H L z) :
    r.FiniteBid (F.sum H) (G.sum L) (bidi x z) :=
  hx.block (r.finite_zero ..) (r.finite_zero ..) hz

theorem bid_kron (hx : r.FiniteBid F G x) (hz : r.FiniteBid H L z) :
    r.bid (F.prod H) (G.prod L) (x ⍟ z) = r.bid F G x * r.bid H L z := by
  rw [bid,Col.deck_prod,Col.deck_prod,Deck.atPos_prod]
  have h := Market.w_kron hx.ne hz.ne
  rw [add_zero] at h; exact h

theorem val_kron (hx : r.FiniteBid F G x) (hz : r.FiniteBid H L z) :
    r.val (F.prod H) (G.prod L) (x ⍟ z) = r.val F G x * r.val H L z := by
  rw [val,hx.bid_kron hz, ENNReal.toReal_mul]; rfl

theorem kron (hx : r.FiniteBid F G x) (hz : r.FiniteBid H L z) :
    r.FiniteBid (F.prod H) (G.prod L) (x ⍟ z) :=
  ⟨by rw [hx.bid_kron hz]; exact ENNReal.mul_ne_top hx.ne hz.ne⟩

end FiniteBid

namespace Sound
variable {x y : I → Mat A B K} {z : I → Mat C D K}

theorem neg (hx : r.Sound F G x) : r.Sound F G (-x) :=
  ⟨fun i => (hx.at_i i).neg⟩

theorem smul (hx : r.Sound F G x) {a v} (h : m.Pays a (fun _ => v)) :
    r.Sound F G (a • x) :=
  ⟨fun i => (hx.at_i i).smul h⟩

theorem cash (hx : r.Sound F G x) (t) :
    r.Sound F G (m.cash t • x) :=
  ⟨fun i => (hx.at_i i).cash t⟩

theorem add (hx : r.Sound F G x) (hy : r.Sound F G y) :
    r.Sound F G (x+y) :=
  ⟨fun i => (hx.at_i i).add (hy.at_i i)⟩

theorem left (hx : r.Sound F G x) {a} (ha : H.Free F a) :
    r.Sound H G (fun i => a ◆ x i) :=
  ⟨fun i => (hx.at_i i).left ha⟩

theorem right (hx : r.Sound F G x) {a} (ha : G.Free L a) :
    r.Sound F L (fun i => x i ◆ a) :=
  ⟨fun i => (hx.at_i i).right ha⟩

theorem rows (hx : r.Sound F G x) {y} (hy : r.Sound H G y) :
    r.Sound (F.sum H) G (fun i => rows (x i) (y i)) :=
  ⟨fun i => (hx.at_i i).rows (hy.at_i i)⟩

theorem cols (hx : r.Sound F G x) {y} (hy : r.Sound F L y) :
    r.Sound F (G.sum L) (fun i => cols (x i) (y i)) :=
  ⟨fun i => (hx.at_i i).cols (hy.at_i i)⟩

theorem block (hx : r.Sound F G x) {b c} (hb : r.Sound F L b)
    (hc : r.Sound H G c) (hz : r.Sound H L z) :
    r.Sound (F.sum H) (G.sum L) (fun i => block (x i) (b i) (c i) (z i)) :=
  ⟨fun i => (hx.at_i i).block (hb.at_i i) (hc.at_i i) (hz.at_i i)⟩

theorem bidi (hx : r.Sound F G x) (hz : r.Sound H L z) :
    r.Sound (F.sum H) (G.sum L) (fun i => bidi (x i) (z i)) :=
  ⟨fun i => (hx.at_i i).bidi (hz.at_i i)⟩

theorem kron (hx : r.Sound F G x) (hz : r.Sound H L z) :
    r.Sound (F.prod H) (G.prod L) (fun i => x i ⍟ z i) :=
  ⟨fun i => (hx.at_i i).kron (hz.at_i i)⟩

end Sound

theorem FiniteBid.cross (hx : r.FiniteBid F G x) {z : I → Mat C D K} (hz : r.Sound H L z) :
    r.Sound (F.prod H) (G.prod L) (fun i => x ⍟ z i) :=
  ⟨fun i => hx.kron (hz.at_i i)⟩

variable (r)

/-- Extended pencil evaluator. -/
structure Tune (I : Type) where
  price {A B : Shape J} : Col m A → Col m B → (I → Mat A B K) → ℝ
  nonneg {A B : _} (F : Col m A) (G : Col m B) (x : _) : 0 ≤ price F G x
  mono {A B C D : _} {F : Col m A} {G : Col m B} {H : Col m C} {L : Col m D}
    {x : I → Mat A B K} {a : _} {b : _} :
    r.Sound F G x → H.Free F a → G.Free L b →
    price H L (fun i => a ◆ x i ◆ b) ≤ price F G x
  bidi {A B C D : _} {F : Col m A} {G : Col m B} {H : Col m C} {L : Col m D}
    {x : I → Mat A B K} {z : I → Mat C D K} :
    r.Sound F G x → r.Sound H L z →
    price (F.sum H) (G.sum L) (fun i => bidi (x i) (z i)) = price F G x + price H L z
  cross {A B C D : _} {F : Col m A} {G : Col m B} {H : Col m C} {L : Col m D}
    {x : Mat A B K} {z : I → Mat C D K} :
    r.FiniteBid F G x → r.Sound H L z →
    price (F.prod H) (G.prod L) (fun i => x ⍟ z i) = r.val F G x * price H L z

  tri {A B C D E T : _} {F : Col m A} {G : Col m B} {H : Col m C} {L : Col m D}
    {N : Col m E} {V : Col m T}
    {x : I → Mat A B K} {a : _} {b : _} {c : _} {d : _} :
    r.Sound F G x → H.Free F a → G.Free L b → N.Free F c → G.Free V d →
    (∀ i, c ◆ x i ◆ b = 0) →
    price H L (fun i => a ◆ x i ◆ b) + price N V (fun i => c ◆ x i ◆ d) ≤ price F G x

end Pulse
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Row
