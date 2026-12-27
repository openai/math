module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Window
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Here
public import OAI.NumberTheory.BirchSwinnertonDyer.Unary


@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2

open _root_.OAI.NumberTheory.BirchSwinnertonDyer
open _root_.CategoryTheory CategoryTheory Limits Log SharedCat

class LatticeApart (P : Type*) [Lattice P] [Zero P] [Apart P] : Prop where
  iff_inf : ∀ {p q : P}, 0 ≤ p → 0 ≤ q → (apart p q ↔ p ⊓ q = 0)

variable {ι : Type} {u : ι → ℝ}

instance (P : Type*) [AddCommGroup P] [Lattice P] [Apart P] [LatticeApart P]
    [Controls P] [ControlsLattice P] : LatticeApart (Ctrl u P) where
  iff_inf hp hq :=
    ⟨fun h => Ctrl.ext (funext fun i => (LatticeApart.iff_inf (hp i) (hq i)).mp (h i)),
      fun h i => (LatticeApart.iff_inf (hp i) (hq i)).mpr (congrArg (fun x => x.val i) h)⟩

variable {I P S : Type*}
variable [AddCommGroup P] [PartialOrder P]
variable [AddCommGroup S] [PartialOrder S] [SeamFlip S] [Nulls S]

section

variable {T : Type*} [AddCommGroup T] [PartialOrder T] [Mass P T] [Mass S T]

namespace Twist

structure Green (D : Twist I P S) : Prop where
  null : D.Null
  nn : 0 ≤ D.width

namespace Green

variable {D E : Twist I P S}

@[simp] lemma zero : Green (0 : Twist I P S) := ⟨Null.zero, by simp⟩

lemma inflate {A : Type*} (k : I ↪ A) {r : P} (hr : 0 ≤ mass r) (h : D.Green) :
    (D.inflate r k).Green := by
  refine ⟨h.null.inflate _ _, fun a => ?_⟩
  by_cases ha : a ∈ Set.range k
  · rcases ha with ⟨i,rfl⟩; simpa using h.nn i
  · simpa [ha] using hr

variable [IsOrderedAddMonoid T]

lemma wide [Apart S] [IsOrderedAddMonoid S] (h : D.Green) : D.Wide :=
  h.null.wide_iff.mpr h.nn

lemma of_nonneg (h : D.Null) (h' : 0 ≤ D) : D.Green :=
  ⟨h, width_nonneg h'⟩

variable [Finite I]

lemma mono (h : D.Green) (n : E.Null) (hle : D ≤ E) : E.Green :=
  ⟨n, h.nn.trans (width_mono hle)⟩

lemma add (h : D.Green) (k : E.Green) : (D+E).Green :=
  ⟨h.null.add k.null, by rw [width_add]; exact add_nonneg h.nn k.nn⟩

lemma sub_unary (h : D.Green) (i : I) (p : P) (hp : mass p ≤ D.width i) :
    (D - unary i p).Green := by
  refine ⟨h.null.sub (Null.unary _ _), fun j => ?_⟩
  rw [width_sub, Pi.sub_apply, Pi.zero_apply, sub_nonneg]
  by_cases e : j = i
  · simpa [e] using hp
  · simpa [e] using h.nn j

end Green
end Twist

variable (I P S) in
abbrev GreenTwist := {D : Twist I P S // D.Green}

variable (I P S) in
abbrev GreenDiagram (C : Type*) [Category* C] := GreenTwist I P S ⥤ C

namespace GreenDiagram

variable {C : Type*} [Category* C] (V : GreenDiagram I P S C)
variable {D E F : Twist I P S}

@[instance_reducible]
def sec (d : D.Green) : C := V.obj ⟨_, d⟩

def inc (d : D.Green) (e : E.Green) (h : D ≤ E) :
    V.sec d ⟶ V.sec e :=
  V.go h

@[reassoc (attr := simp)]
lemma inc_self (d : D.Green) (h : D ≤ D := le_rfl) :
    V.inc d d h = 𝟙 _ :=
  V.go_refl _

@[reassoc (attr := simp)]
lemma inc_inc (d : D.Green) (e : E.Green) (f : F.Green) (h : D ≤ E) (k : E ≤ F) :
    V.inc d e h ≫ V.inc e f k = V.inc d f (h.trans k) :=
  V.go_go _ _

@[reassoc]
lemma via (e : E.Green) {d : D.Green} {f : F.Green} (h : D ≤ E) (k : E ≤ F) :
    V.inc d f (h.trans k) = V.inc d e h ≫ V.inc e f k :=
  (V.inc_inc ..).symm

lemma inc_eq (d : D.Green) (e : E.Green) (h : D = E) :
    V.inc d e h.le = eqToHom (by subst h; rfl) := by subst h; simp

variable [IsOrderedAddMonoid P] [IsOrderedAddMonoid S]

/-- Inclusion from a decrease by a cut. -/
abbrev lower (d : D.Green) (a : Cut (Twist I P S)) (da : (D - a.val).Green) :
    V.sec da ⟶ V.sec d :=
  V.inc da d (sub_le_self _ a.2)

/-- The critical binary splitting sentence. -/
def Binary [Preadditive C] [Apart P] : Prop :=
  ∀ {D : Twist I P S} (d : D.Green) (i : I) (p q : Cut P), apart p.val q.val →
    mass p.val + mass q.val = D.width i →
    ∀ dp dq, Rect.Duo (V.lower d (unaryCut i p) dp) (V.lower d (unaryCut i q) dq)

end GreenDiagram
end

variable [Mass P ℝ] [Mass S ℝ] [Controls P] [Controls S]
variable {r : P} {hr : 0 ≤ mass r} {A : Type*} [Finite I]

namespace Twist.Green

lemma on (k : I ↪ A) (hr : 0 ≤ mass r) {D : Twist I P S} (h : D.Green) :
    (WideNullLayout A S hr).On (Set.range k) (D.inflate r k) := by
  have t := Twist.live_inflate_subset r k D
  have g := h.inflate k hr
  exact ⟨⟨(Set.finite_range k).subset t, g.null, g.nn⟩, t⟩

variable [ControlsFlip S] [ControlsMass P] [ControlsMass S]

lemma iff_eval {D : Twist I (Ctrl u P) (Ctrl u S)} :
    D.Green ↔ ∀ i, (D.eval i).Green := by
  refine ⟨fun h i => ⟨h.null.eval i, fun j => by simpa using h.nn j i⟩,
    fun h => ⟨null_iff_eval.mpr (fun i => (h i).null), ?_⟩⟩
  exact fun j i => by simpa using (h i).nn j

lemma eval {D : Twist I (Ctrl u P) (Ctrl u S)} (h : D.Green) (i) :
    (D.eval i).Green := iff_eval.mp h i

lemma const {D : Twist I P S} (h : D.Green) (u : ι → ℝ) : (D.const u).Green :=
  iff_eval.mpr (fun _ => h)

lemma reindex {D : Twist I (Ctrl u P) (Ctrl u S)} (h : D.Green)
    {κ : Type} {v : κ → ℝ} (f : κ → ι) (hf : Bound.Lin v (u ∘ f)) :
    (D.reindex f hf).Green :=
  iff_eval.mpr (fun _ => h.eval _)

lemma fits {b : Budget ι} (k : ι → I ↪ A) (hr : 0 ≤ mass r)
    {D : Twist I (Ctrl b.u P) (Ctrl b.u S)} (h : D.Green) :
    (WideNullLayout A S hr).Fits b (fun i => Set.range (k i))
      (fun i => (D.eval i).inflate r (k i)) :=
  h.null.fits_wideNull k hr h.nn

end Twist.Green

namespace ScalarCore
variable {R : Type*} [Ring R] {L : Plot R} {M : Support A R}
variable (W : ScalarCore (WideNullLayout A S hr) L M)

@[instance_reducible]
def rawGreen (k : I ↪ A) : GreenDiagram I P S (Raw R) :=
  Monotone.functor (f := fun d => ⟨_,(d.property.on k hr).good⟩)
    (fun _ _ h => Twist.inflate_mono r k h) ⋙ W.rawDiagram

@[instance_reducible]
def hereGreen (k : I ↪ A) :
    GreenDiagram I P S (RawOver (M (Set.range k))) :=
  Monotone.functor (f := fun d => ⟨_,d.property.on k hr⟩)
    (fun _ _ h => Twist.inflate_mono r k h) ⋙ W.localDiagram _

instance (k : I ↪ A) {D E : Twist I P S} (d : D.Green) (e : E.Green) (h : D ≤ E) :
    IsSplitMono ((W.rawGreen k).inc d e h) :=
  inferInstanceAs (IsSplitMono (W.rawMap _ _ (Twist.inflate_mono r k h)))

instance (k : I ↪ A) {D E : Twist I P S} (d : D.Green) (e : E.Green) (h : D ≤ E) :
    IsSplitMono ((W.hereGreen k).inc d e h) :=
  inferInstanceAs (IsSplitMono (W.hereMap _ _ (Twist.inflate_mono r k h)))

variable [ControlsFlip S] [ControlsMass P] [ControlsMass S]

@[instance_reducible]
def vpGreen (b : Budget ι) (k : ι → I ↪ A) :
    GreenDiagram I (Ctrl b.u P) (Ctrl b.u S) (VP L b (fun i => M (Set.range (k i)))) :=
  Monotone.functor (Y := (WideNullLayout A S hr).Window b (fun i => Set.range (k i)))
    (f := fun d => ⟨_, d.property.fits k hr⟩)
    (fun _ _ h i => Twist.inflate_mono _ _ (Twist.le_iff_eval.mp h i)) ⋙ W.diagram _ _

variable {b : Budget ι} (k : ι → I ↪ A)
variable {D E : Twist I (Ctrl b.u P) (Ctrl b.u S)}

instance (d : D.Green) (e : E.Green) (h : D ≤ E) :
    IsSplitMono ((W.vpGreen b k).inc d e h) :=
  inferInstanceAs (IsSplitMono (W.map (d.fits k hr) (e.fits k hr) fun i =>
    Twist.inflate_mono _ _ (Twist.le_iff_eval.mp h i)))

lemma vpGreen_sec_raw (d : D.Green) (i) :
    ((W.vpGreen b k).sec d).raw i = (W.rawGreen (k i)).sec (d.eval i) := rfl

lemma vpGreen_inc_raw (d : D.Green) (e : E.Green) (h : D ≤ E) (i) :
    ((W.vpGreen b k).inc d e h).raw i =
      (W.rawGreen (k i)).inc (d.eval i) (e.eval i) (Twist.le_iff_eval.mp h i) := rfl

end ScalarCore
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2
