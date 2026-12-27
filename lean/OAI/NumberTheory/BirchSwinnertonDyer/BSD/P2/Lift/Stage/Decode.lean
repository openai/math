module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Blueprint
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Wire.Marker
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Recognition

/-!
Decode unary labels on an object of the requested length into a wire,
depths, jets, and unary laws, through a given cap pole of that width.
We can thus allow for arbitrary translations of the cap by width-zero
poles from the start.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Lift.Stage

open _root_.CategoryTheory CategoryTheory Limits SharedCat
open BirchSwinnertonDyer.CategoryTheory.Subobject (push pull)

variable {K : Type} [Fintype K] {S : Stage K}
variable {C : Type*} [Category* C] [Abelian C] [Length C]


structure Decoder (S : Stage K) (X : C) where
  cap : Pole
  width : cap.width = S.t
  v : S.Uno → Subobject X
  fit : S.Fit v
  length : len X = S.t

namespace Decoder

variable {X : C} (D : Decoder S X)
variable {p q : Pole}

def offset := D.cap - (S.high : Pole)

lemma offset_width : D.offset.width = 0 := by
  rw [offset, Pole.width_sub, D.width]
  change S.t - (S.t • Pole.H).width = 0
  simp [Pole.width_smul]

def small (p : Pole) : S.Small :=
  ⟨(p - D.offset) ⊓ (S.high : Pole), show _ ≤ (S.high : Pole) from inf_le_right⟩


lemma small_inf (p q : Pole) : D.small (p ⊓ q) = D.small p ⊓ D.small q := by
  apply Subtype.ext
  simp only [small, inf_sub, Set.Iic.coe_inf]
  rw [inf_inf_inf_comm, inf_idem]

lemma small_mono : Monotone D.small :=
  Monotone.of_map_inf D.small_inf

lemma small_val (hp : p ≤ D.cap) : (D.small p).val = p - D.offset :=
  inf_eq_left.mpr (by rw [offset, sub_le_iff_le_add, add_sub_cancel]; exact hp)

lemma small_cap : D.small D.cap = S.high :=
  Subtype.ext (by rw [D.small_val le_rfl, offset, sub_sub_cancel])

lemma small_width (h : p ≤ D.cap) : (D.small p).val.width = p.width := by
  rw [D.small_val h, Pole.width_sub, D.offset_width, sub_zero]

lemma small_down (h : p ≤ D.cap) {d : Pole} (hd : 0 < d) (x : ℝ) :
    D.small (p - x⁺ • d) = down (D.small p) hd x := by
  apply Subtype.ext
  rw [D.small_val ((Wire.depth_index_le p hd.le x).trans h)]
  exact (sub_right_comm ..).trans (congrArg (· - x⁺ • d) (D.small_val h).symm)

def piece (p) := D.fit.W (D.small p)

lemma piece_inf (p q) : D.piece p ⊓ D.piece q = D.piece (p ⊓ q) := by
  simp only [piece, D.fit.W_inf, D.small_inf]

lemma piece_mono : Monotone D.piece :=
  D.fit.W_mono.comp D.small_mono

lemma piece_cap : D.piece D.cap = ⊤ := by
  rw [piece, D.small_cap, D.fit.W_high]


def W : Wire C :=
  Sheet.ofIncl (fun p => D.piece p) (fun h => Subobject.ofLE _ _ (D.piece_mono h))
    (by simp) (by simp) (fun _ => inferInstance) (by
      intro p q k hp hq
      apply Subobject.push_injective (D.piece k).arrow
      simp only [Subobject.push_inf, ← Subobject.image_comp, Subobject.ofLE_arrow,
        Subobject.image_arrow, D.piece_inf])

lemma lengths : D.W.HasLengthsBelow 1 D.cap := by
  intro p hp
  change size (D.fit.W _) = _
  rw [D.fit.size_W, size_top, D.length, wireMass, D.small_width hp, one_mul]
  exact mul_div_cancel₀ _ S.pos.ne'

def emb (p) : D.W.obj p ⟶ X := (D.piece p).arrow

instance (p) : Mono (D.emb p) := inferInstanceAs (Mono (D.piece p).arrow)

lemma emb_incl (h : p ≤ q) : D.W.incl h ≫ D.emb q = D.emb p :=
  Subobject.ofLE_arrow _

lemma image_emb (p) : imageSubobject (D.emb p) = D.piece p :=
  Subobject.image_arrow _

lemma emb_top (p) : push (D.emb p) ⊤ = D.piece p :=
  Subobject.push_arrow_top _

lemma emb_cut (h : p ≤ q) : push (D.emb q) (D.W.cut h) = D.piece p := by
  rw [Sheet.cut_eq_image, ← Subobject.image_comp, D.emb_incl, D.image_emb]

instance : IsIso (D.emb D.cap) :=
  isIso_of_mono_of_len_le _ (by
    rw [D.length, D.lengths _ le_rfl, D.width]
    simp [S.pos.le])


def target (p e x) := pull (D.emb p) (D.fit.L (D.small p) e x)

lemma push_target (p e x) :
    push (D.emb p) (D.target p e x) = D.fit.L (D.small p) e x := by
  rw [target, Subobject.push_pull, D.image_emb]
  exact inf_eq_right.mpr (D.fit.L_le ..)

lemma size_target (p e x) : size (D.target p e x) = S.law (D.small p) e x := by
  rw [← size_push_of_mono (D.emb p), push_target, D.fit.size_L, levelMass, size_top, D.length]
  exact mul_div_cancel₀ _ S.pos.ne'

lemma target_full (p j) : D.target p (askExpr j) 0 = ⊤ := by
  apply Subobject.push_injective (D.emb p)
  rw [push_target, D.fit.L_jet_zero, emb_top]; rfl

lemma target_bot (p) (j : S.Jet) {x} (h : (S.a j.1 : ℝ) < x) :
    D.target p (askExpr j) x = ⊥ := by
  apply Subobject.push_injective (D.emb p)
  rw [push_target, D.fit.L_jet_bot _ j h, Subobject.push_bot]


variable [Length.Complete C]

lemma target_const (p c x) :
    (Score.const c).level x = D.target p (.const c) x := by
  apply Subobject.push_injective (D.emb p)
  rw [Score.level_const, push_target, D.fit.L_const]
  split
  · exact D.emb_top _
  · exact Subobject.push_bot _

section
open Ops Grid

variable [DecidableEq (Coord Unit K)] (p : Pole) (G : S.Scene Unit)

private def ratio (_D : Decoder S X) (G : S.Scene Unit) :=
  S.t / rsize (G.grid.W S.sheet)

omit [Length.Complete C] in
private lemma single (e : S.Expr) (x) :
    size (D.target p e x) =
      D.ratio G * size ((G.flag (G.solo ()) (D.small p) e).level x) := by
  rw [size_target, G.length_L, ratio, ← mul_assoc, div_mul_cancel₀ _ G.length_pos.ne',
    levelMass, mul_div_cancel₀ _ S.pos.ne']

private lemma pair (e f : S.Expr) :
    Recognition.Pair (D.ratio G)
      (D.target p e) (G.flag (G.solo ()) (D.small p) e)
      (D.target p f) (G.flag (G.solo ()) (D.small p) f) := by
  intro x y
  have l : D.target p e x ⊓ D.target p f y =
      D.target p (both e x f y) 0 := by
    apply Subobject.push_injective (D.emb p)
    rw [Subobject.push_inf, push_target, push_target, push_target,
      (D.fit.L_square ..).1]
  rw [l, D.single p G]
  simp [both, Scene.flag]

private lemma tests (e : S.Expr) :
    Recognition.Tests (D.ratio G) (D.target p e)
      (e.eval (G.J.leaf (G.solo ()) (D.small p))) where
  nn := (div_pos S.pos G.length_pos).le
  self := D.pair p G e e
  total := by
    simpa [← target_const, Scene.flag] using D.single p G (.const 0) 0
  bound := e.bounded_eval fun _ => G.J.bounded_leaf ..

end

lemma valid (p e) : Score.Valid (D.target p e) := by
  classical
  exact (D.tests p Classical.ofNonempty e).valid

def jet (p) (j : S.Jet) := Score.ofValid _ (D.valid p (askExpr j))

lemma jet_level (p j x) : (D.jet p j).level x = D.target p (askExpr j) x := rfl

lemma jet_nonneg (p j) : 0 ≤ D.jet p j := by
  rw [Score.zero_eq, Score.const_le_iff, jet_level, target_full]

lemma jet_le (p j) : D.jet p j ≤ Score.const (S.a j.1) := by
  intro x
  rw [Score.level_const]
  split
  · exact le_top
  · rw [jet_level, D.target_bot _ j (lt_of_not_ge ‹_›)]

lemma restricts : D.W.Restricts D.jet where
  bounded p j := ⟨_, _, D.jet_nonneg p j, D.jet_le p j⟩
  pull {p q} h j t := by
    rw [jet_level, jet_level, target, ← Subobject.pull_comp, D.emb_incl]
    apply Subobject.push_injective (D.emb p)
    rw [Subobject.push_pull, push_target, D.image_emb, inf_comm]
    exact D.fit.L_jet_inf (D.small_mono h) ..

lemma push_depth (hp : p ≤ D.cap) {d} (hd : 0 < d) (x) :
    push (D.emb p) ((D.W.depth p d).level x) = D.fit.W (down (D.small p) hd x) := by
  rw [(D.lengths.mono hp).depth_level hd, D.emb_cut, piece, D.small_down hp hd]


lemma target_eval (hp : p ≤ D.cap)
    (j : ∀ k, (S.pens k).Point → Score (Subobject (D.W.obj p)))
    (hj : ∀ z : S.Jet, j z.1 z.2 = D.jet p z)
    (e : S.Expr) (x) :
    (e.eval (D.W.mark S.pens p j)).level x = D.target p e x := by
  classical
  let G : S.Scene Unit := Classical.ofNonempty
  suffices leaf : ∀ m, (D.W.mark S.pens p j m).level = D.target p (.atom m) by
    rw [Recognition.read (D.tests p G) (D.pair p G) leaf]
    rfl
  · intro m
    funext x
    cases m
    · rename_i d
      by_cases hd : d.IsPin ∧ 0 < d
      · apply Subobject.push_injective (D.emb p)
        rw [D.W.mark_pin _ _ _ hd.1, D.push_depth hp hd.2, D.push_target]
        exact D.fit.eq fun _ _ _ G _ => (G.L_pin _ _ hd).symm
      · rw [D.W.mark_pin_of_neg _ _ _ hd, Score.zero_eq, target_const, target, target]
        exact congrArg _ (D.fit.eq fun _ _ _ G _ => (G.L_invalid _ _ hd).symm)
    · rename_i k z
      let a : S.Jet := ⟨k,z⟩
      exact (congrArg (fun v => Score.level v x) (hj a)).trans (D.jet_level p a x)


/-- Reference output at each pole under the cap. -/
lemma display (hp : p ≤ D.cap)
    (j : ∀ k, (S.pens k).Point → Score (Subobject (D.W.obj p)))
    (hj : ∀ z : S.Jet, j z.1 z.2 = D.jet p z)
    (e : Term (Marker S.pens)) (x) :
    size ((e.eval (D.W.mark S.pens p j)).level x) =
      reference S.u S.pens S.a p.width e x := by
  rw [D.target_eval hp j hj, D.size_target, law, D.small_width hp]


/-- The scores to which purification applies. -/
def basic : S.Basic → Score (Subobject (D.W.obj D.cap))
  | .inl d => D.W.depth D.cap d
  | .inr z => D.jet D.cap z

lemma push_basic (b x) :
    push (D.emb D.cap) ((D.basic b).level x) = D.v (S.level b x) := by
  cases b with
  | inl d =>
    rw [basic, D.push_depth le_rfl d.prop, D.small_cap]; rfl
  | inr =>
    rw [basic, D.jet_level, D.push_target, D.small_cap]; rfl


lemma readout :
    D.W.readout D.cap (D.jet D.cap) =
      D.basic ∘ Sum.map (fun c => ⟨c.pole,c.pole_pos⟩) id := by
  funext s; cases s <;> rfl

end Decoder
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Lift.Stage
