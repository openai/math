module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H2.Nest.Sort
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H2.Central
import Mathlib.Tactic.Linarith

/-!
# Windows of predicates
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.H2
open CAT
open P2.Count (Scale)
open CategoryTheory MonoidalCategory

open Set

namespace Nest

variable {σ : Scale} {W : Nest σ} {A B : Label σ}

namespace Bath

theorem box (x : W.Bath A) (t : ℝ) :
    W.Bounds 0 t x.val ↔ x ∈ Icc 0 (shift t 0) := by
  simp [window]

theorem box_pairUp (x : W.Bath A) (y : W.Bath B) (t : ℝ) :
    pairUp x y ∈ Icc 0 (shift t 0) ↔
      x ∈ Icc 0 (shift t 0) ∧ y ∈ Icc 0 (shift t 0) := by
  rw [mem_Icc, ← pairUp_anchor, pairUp_le, ← pairUp_zero, pairUp_le]
  exact and_and_and_comm

theorem ind_pairUp (x : W.Bath A) (y : W.Bath B) :
    IsInd (pairUp x y) ↔ IsInd x ∧ IsInd y := by
  have e : dist 0 (pairUp x y) ^ 2 = dist 0 x ^ 2 + dist 0 y ^ 2 :=
    W.norm_tensor ..
  constructor
  · intro h
    obtain ⟨hx,hy⟩ := (box_pairUp ..).mp ⟨h.nonneg,h.le⟩
    rw [h.dist_sq, vol_pairUp] at e
    have hx' := dist_sq_le_vol_unit hx.1 hx.2
    have hy' := dist_sq_le_vol_unit hy.1 hy.2
    exact ⟨⟨hx.1,hx.2,by linarith only [hx', hy', e]⟩,
      ⟨hy.1,hy.2,by linarith only [hx', hy', e]⟩⟩

  · rintro ⟨hx,hy⟩
    have h := (box_pairUp ..).mpr ⟨⟨hx.nonneg,hx.le⟩,⟨hy.nonneg,hy.le⟩⟩
    exact ⟨h.1,h.2, by rw [e, vol_pairUp, hx.dist_sq, hy.dist_sq]⟩

end Bath

/-- A family of closed sublattices, from cold to hot; stable under
gates and splitting. -/
structure Window (W : Nest σ) where
  t : ℝ
  nonneg : 0 ≤ t
  set (A : Label σ) : Set (W.Bath A)
  closed (A : _) : IsClosed (set A)
  sub (A : _) : set A ⊆ Icc 0 (shift t 0)
  cold (A : _) : 0 ∈ set A
  hot (A : _) : shift t 0 ∈ set A
  inf_mem {A : _} {x y} : x ∈ set A → y ∈ set A → x ⊓ y ∈ set A
  sup_mem {A : _} {x y} : x ∈ set A → y ∈ set A → x ⊔ y ∈ set A
  pair_mem {A B : _} (x : W.Bath A) (y : W.Bath B) :
    x.pairUp y ∈ set (A ⊗ B) ↔ x ∈ set A ∧ y ∈ set B
  turn_mem {A B : _} {x : W.Bath A} {e : A ≅ B} (h : W.Gate e) : x ∈ set A → x.turn h ∈ set B

theorem Bath.box_turn {t} {x : W.Bath A} {e : A ≅ B} (h : W.Gate e)
    (hx : x ∈ Icc 0 (shift t 0)) : x.turn h ∈ Icc 0 (shift t 0) :=
  (Bath.box ..).mp (((Bath.box ..).mpr hx).act h)

variable (W)

/-- Window including all entropy states in a box. -/
def all (s : ℝ) : Window W where
  t := max s 0
  nonneg := le_max_right ..
  set _ := Icc 0 (shift (max s 0) 0)
  closed _ := isClosed_Icc
  sub _ := Subset.rfl
  cold _ := ⟨le_rfl, by simpa using shift_mono (le_max_right s 0) le_rfl⟩
  hot _ := ⟨by simpa using shift_mono (le_max_right s 0) le_rfl, le_rfl⟩
  inf_mem hx hy := ⟨le_inf hx.1 hy.1, inf_le_left.trans hx.2⟩
  sup_mem hx hy := ⟨hx.1.trans le_sup_left, sup_le hx.2 hy.2⟩
  pair_mem x y := Bath.box_pairUp x y _
  turn_mem := Bath.box_turn

/-- Indicator window (for the generic site). -/
def spark [Conic W] : Window W where
  t := 1
  nonneg := zero_le_one
  set _ := {x | IsInd x}
  sub _ := fun _ hx => ⟨IsInd.nonneg hx, IsInd.le hx⟩
  cold _ := isInd_zero
  hot _ := isInd_top
  inf_mem := IsInd.inf
  sup_mem := IsInd.sup
  pair_mem := Bath.ind_pairUp

  turn_mem {A B x} {e} h hx := by
    change IsInd x at hx
    have k := Bath.box_turn h ⟨hx.nonneg,hx.le⟩
    have d : dist 0 (x.turn h) = dist 0 x := W.norm_act ..
    exact ⟨k.1,k.2,by rw [d,hx.dist_sq,Bath.vol_turn]⟩
  closed A := by
    have : {x : W.Bath A | IsInd x} = Icc 0 (shift 1 0) ∩ {x | dist 0 x ^ 2 = vol x} :=
      Set.ext fun _ => ⟨fun h => let ⟨a,b,c⟩ := h; ⟨⟨a,b⟩,c⟩, fun h => ⟨h.1.1,h.1.2,h.2⟩⟩
    rw [this]
    exact isClosed_Icc.inter (isClosed_eq (by fun_prop) continuous_vol)

variable {W}

namespace Window
variable (P : Window W)

theorem grade_mem {z : W.Bath (A ⊗ B)} (h : z ∈ P.set (A ⊗ B)) :
    z.fstGrade ∈ P.set A ∧ z.sndGrade ∈ P.set B := by
  have hb := (Bath.box ..).mpr (P.sub _ h)
  have ha := (P.pair_mem ..).mpr ⟨P.hot A,show shift 0 0 ∈ P.set B by simpa using P.cold B⟩
  have hi := P.inf_mem h ha
  have hu := P.sup_mem h ha
  rw [Bath.inf_axis hb, P.pair_mem] at hi
  rw [Bath.sup_axis hb, P.pair_mem] at hu
  exact ⟨hi.1,hu.2⟩

/-- A bounded predicate. Reverse of emitter order. -/
def Pane (X : Lab σ) : Type := P.set X.label

namespace Pane
variable {P} {X Y : Lab σ}

def val (x : P.Pane X) : W.Bath X.label := x.1

instance : Lattice (P.Pane X) :=
  letI : Lattice (P.set X.label) := Subtype.lattice (fun _ _ => P.sup_mem) (fun _ _ => P.inf_mem)
  inferInstanceAs (Lattice (OrderDual (P.set X.label)))

instance : MetricSpace (P.Pane X) := by unfold Pane; infer_instance

instance : CompleteSpace (P.Pane X) := (P.closed _).completeSpace_coe

@[simp] theorem val_le {x y : P.Pane X} : x.val ≤ y.val ↔ y ≤ x := .rfl

@[simp] theorem val_inf (x y : P.Pane X) : (x ⊓ y).val = x.val ⊔ y.val := rfl

@[simp] theorem val_sup (x y : P.Pane X) : (x ⊔ y).val = x.val ⊓ y.val := rfl

theorem isometry : Isometry (val : P.Pane X → W.Bath X.label) := fun _ _ => rfl

@[fun_prop] theorem continuous_val : Continuous (val : P.Pane X → W.Bath X.label) :=
  isometry.continuous

instance : TopologicalLattice (P.Pane X) where
  continuous_inf := isometry.isEmbedding.continuous_iff.mpr <|
    (continuous_val.comp continuous_fst).sup (continuous_val.comp continuous_snd)
  continuous_sup := isometry.isEmbedding.continuous_iff.mpr <|
    (continuous_val.comp continuous_fst).inf (continuous_val.comp continuous_snd)

theorem low (x : P.Pane X) : 0 ≤ x.val := (P.sub _ x.2).1
theorem high (x : P.Pane X) : x.val ≤ shift P.t 0 := (P.sub _ x.2).2

instance : BoundedOrder (P.Pane X) where
  top := ⟨0,P.cold _⟩
  bot := ⟨_,P.hot _⟩
  le_top := low
  bot_le := high

@[simp] theorem val_top : (⊤ : P.Pane X).val = 0 := rfl

@[simp] theorem val_bot : (⊥ : P.Pane X).val = shift P.t 0 := rfl

def weight (x : P.Pane X) : ℝ := P.t * X.label.rate - vol x.val

theorem continuous_weight : Continuous (weight : P.Pane X → ℝ) :=
  continuous_const.sub (continuous_vol.comp continuous_val)

@[simp] theorem weight_bot : weight (⊥ : P.Pane X) = 0 := by simp [weight]

@[simp] theorem weight_top : weight (⊤ : P.Pane X) = P.t * X.label.rate := by simp [weight]

theorem strict : StrictMono (weight : P.Pane X → ℝ) := fun x y h =>
  sub_lt_sub_left (vol_strictMono (show y.val < x.val from h)) _

theorem dist_sq_le {x y : P.Pane X} (h : x ≤ y) :
    dist x y ^ 2 ≤ (P.t+1) * (weight y - weight x) := by
  rw [dist_comm, ← isometry.dist_eq, weight, weight, sub_sub_sub_cancel_left]
  refine dist_sq_le_vol h (x.high.trans (shift_mono (by simp) y.low))

theorem close {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ x y : P.Pane X, x ≤ y → weight y - weight x < δ → dist x y < ε := by
  have h : 0 < P.t + 1 := by have := P.nonneg; positivity
  exact ⟨ε^2 / (P.t+1), by positivity, fun _ _ hxy hw =>
    (sq_lt_sq₀ dist_nonneg hε.le).mp ((dist_sq_le hxy).trans_lt ((lt_div_iff₀' h).mp hw))⟩

abbrev state (x : P.Pane X) := x.val.val

theorem bounds (x : P.Pane X) : W.Bounds 0 P.t x.state :=
  (Bath.box ..).mpr ⟨x.low,x.high⟩

theorem emitter (x : P.Pane X) : W.Emitter x.state := x.val.emitter x.bounds

theorem lower (x : P.Pane X) : W.Lower x.state := x.emitter.lower
theorem upper (x : P.Pane X) : W.Upper x.state := x.emitter.upper

def pair (x : P.Pane X) (y : P.Pane Y) : P.Pane (X.prod Y) :=
  ⟨x.val.pairUp y.val,(P.pair_mem ..).mpr ⟨x.2,y.2⟩⟩

def proj (z : P.Pane (X.prod Y)) : P.Pane X :=
  ⟨Bath.fstGrade z.val,(P.grade_mem z.2).1⟩

def ker (z : P.Pane (X.prod Y)) : P.Pane Y :=
  ⟨Bath.sndGrade z.val,(P.grade_mem z.2).2⟩

def shear {u : X ⟶ Y} {f : Lab.Map X Y} (hf : Lab.Rep u f)
    (z : P.Pane (Y.prod X)) : P.Pane (Y.prod X) :=
  ⟨_,P.turn_mem (.shearLeft hf.almostAdd) z.2⟩

end Pane
end Window

namespace Bath

variable {X Y : Lab σ} {u : X ⟶ Y} {f : Lab.Map X Y}

/-- Sheared pair for sorting along a label map. -/
def swirl (hf : Lab.Rep u f) (x : W.Bath X.label) (y : W.Bath Y.label) :
    W.Bath (Y.label ⊗ X.label) :=
  (y.pairUp x).turn (.shearLeft hf.almostAdd)

@[simp] theorem vol_swirl (hf : Lab.Rep u f) (x : W.Bath X.label) (y : W.Bath Y.label) :
    vol (swirl hf x y) = vol y + vol x := by simp [swirl]

variable (hf : Lab.Rep u f) {x : W.Bath X.label} {y : W.Bath Y.label}

theorem bounds_swirl {a b} (hx : W.Bounds a b x.val) (hy : W.Bounds a b y.val) :
    W.Bounds a b (swirl hf x y).val :=
  (hy.tensor hx).act (.shearLeft hf.almostAdd)

/-- The pull test even when the source isn't an entropy state. -/
theorem swirl_test (hx : W.Capped x.val) (hy : W.Capped y.val)
    {p : W.pt X.label} (hp : W.Lower p) :
    Emits p (swirl hf x y).sndGrade.val ↔ Emit p f y.val ∧ Emits p x.val := by
  let g : Label.Map X.label (Y.label ⊗ X.label) := fun n a => (-f n a,a)
  have e : (fun _ a => (0,a) : Label.Map X.label (Y.label ⊗ X.label)) =
      fun n => (Label.Sleft (show Label.Map X.label Y.label from f)).hom n ∘ g n := by
    funext n a
    exact Prod.ext (neg_add_cancel _).symm rfl
  rw [Emits, ← emit_inr, swirl, val_turn, val_pairUp]
  change Emit (B := Y.label ⊗ X.label) p (fun _ a => (0,a)) _ ↔ _
  rw [e, Therm.Gate.shearLeft hf.almostAdd hp (hy.tensor hx) g]
  refine (emit_col_iff p (-f) X.label.identity y x).trans ?_
  exact and_congr_left' ⟨fun h => by simpa using h.neg, Emit.neg⟩

end Bath
end Nest
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.H2
