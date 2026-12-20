module
public import OAI.NumberTheory.HeckeWeil.G.Subweb
public import OAI.NumberTheory.HeckeWeil.G.Recode

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.HeckeWeil.G

open OAI.NumberTheory.HeckeWeil.AR Web

/-! # Embeddings of webs -/

variable {F : Frame}

/-- Isometric embedding preserving operations on a fixed frame.
For recodings use in conjunction with `Web.pull`. -/
structure Emb (W V : Web F) where
  map : ∀ {A}, W A → V A
  zero (A) : map (0 : W A) = 0
  dist {A} (x y : W A) : dist (map x) (map y) = dist x y
  ten {A B} (x : W A) (y : W B) : map (x ⊗ᵍ y) = map x ⊗ᵍ map y
  act {A B} (g : A ⟶ᵍ B) (x : W A) : map (g ▷ᵍ x) = g ▷ᵍ map x

attribute [simp] Emb.zero Emb.dist

namespace Emb

variable {W V U : Web F} {A B : F} (e : Emb W V)

instance : CoeFun (Emb W V) (fun _ => ∀ {A}, W A → V A) := ⟨fun e => @e.map⟩

lemma isometry : Isometry (fun x : W A => e x) :=
  Isometry.of_dist_eq e.dist

@[fun_prop] lemma continuous : Continuous (fun x : W A => e x) := e.isometry.continuous

@[simp] lemma eq_iff (x y : W A) : e x = e y ↔ x = y := e.isometry.injective.eq_iff

@[simp] lemma size_map (x : W A) : size (e x) = size x := by
  rw [size, ← e.zero A, e.dist]; rfl

@[simp] lemma pair_map (x y : W A) : pair (e x) (e y) = pair x y := by simp [pair]

@[simp] lemma center (x : W A) : Center (e x) ↔ Center x := by
  simp [Center, ← e.ten]

lemma chord [CompleteCat W] [CompleteCat V] (x y : W A) (t) :
    e (chord x y t) = chord (e x) (e y) t :=
  e.isometry.map_chord x y t

lemma dil [Lat W] [Lat V] [Conic W] [Conic V] (t : ℝ) (x : W A) :
    e (dil t x) = dil t (e x) := by
  refine radial_extends AR.dil (fun _ h _ => by simp [dil_nonpos h])
    (fun _ h => inv_dil_dil h) (fun x => e x) ?_ t x
  intro t z
  rw [← chord_zero_left, e.chord, e.zero, chord_zero_left]

lemma cadd [Lat W] [Lat V] [Conic W] [Conic V] (x y : W A) :
    e (cadd x y) = cadd (e x) (e y) := by simp [cadd_eq, e.dil, e.chord]

abbrev refl (W : Web F) : Emb W W where
  map x := x
  zero _ := rfl
  dist _ _ := rfl
  ten _ _ := rfl
  act _ _ := rfl

abbrev trans (e : Emb W V) (j : Emb V U) : Emb W U where
  map x := j (e x)
  zero _ := by simp
  dist _ _ := by simp
  ten _ _ := by rw [e.ten, j.ten]
  act _ _ := by rw [e.act, j.act]

/-- Pulling back an embedding. -/
abbrev pull {G : Frame} (e : Emb W V) (r : Recode G F) :
    Emb (W.pull r) (V.pull r) where
  map x := e x
  zero _ := e.zero _
  dist := e.dist
  ten := by
    intro A B x y
    exact (e.act (r.zip A B) (W.ten x y)).trans (congrArg _ (e.ten x y))
  act g := e.act (r.map g)

section
variable {G : Frame} {Y : Web G} {r : Recode F G} (j : Emb W (Y.pull r))

/-- Notation-friendly evaluation of an embedding into a pullback. -/
abbrev run (x : W A) : Y (r A) := j x

@[simp] lemma run_zero : j.run (0 : W A) = 0 := j.zero _

@[simp] lemma dist_run (x y : W A) : Dist.dist (j.run x) (j.run y) = Dist.dist x y := j.dist ..

@[simp] lemma size_run (x : W A) : size (j.run x) = size x := j.size_map x

@[simp] lemma center_run (x : W A) : Center (j.run x) ↔ Center x :=
  (center_pull Y r (j x)).symm.trans (j.center x)

lemma run_act (g : A ⟶ᵍ B) (x : W A) :
    j.run (g ▷ᵍ x) = r.map g ▷ᵍ j.run x := j.act ..

lemma run_ten (x : W A) (y : W B) :
    j.run (x ⊗ᵍ y) = r.zip A B ▷ᵍ (j.run x ⊗ᵍ j.run y) := j.ten ..

/-- Composition through a pullback. -/
abbrev through {H : Frame} {s : Recode G H} {Z : Web H}
    (k : Emb Y (Z.pull s)) : Emb W (Z.pull (r.trans s)) where
  map x := k.run (j.run x)
  zero _ := by
    change k.run (j.run 0) = (0 : Z _)
    simp
  dist _ _ := (k.dist ..).trans (j.dist ..)
  ten := by
    intro A B x y
    change k.run (j.run (x ⊗ᵍ y)) =
      (s.zip _ _ ≫ᵍ s.map (r.zip A B)) ▷ᵍ (k.run (j.run x) ⊗ᵍ k.run (j.run y))
    rw [j.run_ten, k.run_act, k.run_ten, act_seq]
  act := by
    intro A B g x
    change k.run (j.run (g ▷ᵍ x)) = s.map (r.map g) ▷ᵍ k.run (j.run x)
    rw [j.run_act, k.run_act]

end

/-- Canonical embedding of a subweb. -/
abbrev sub (W : Web F) (s : ∀ A, Set (W A)) [∀ A, Region.Pointed (s A)] [Subweb s] :
    Emb (W.sub s) W where
  map x := x.val
  zero _ := rfl
  dist _ _ := rfl
  ten _ _ := rfl
  act _ _ := rfl

/-- Lattice compatibility. -/
structure Law [Lat W] [Lat V] (e : Emb W V) : Prop where
  inf {A : F} (x y : W A) : e (x ⊓ y) = e x ⊓ e y
  sup {A : F} (x y : W A) : e (x ⊔ y) = e x ⊔ e y
  shift {A : F} (x : W A) (t) : e (shift x t) = shift (e x) t

namespace Law

variable [Lat W] [Lat V] {e : Emb W V} (h : Law e)
include h

lemma anchor (t) : e (anchor t : W A) = anchor t := by simp [AR.anchor, h.shift]

lemma len (x : W A) : len (e x) = len x := by
  simpa [h.anchor] using e.pair_map x (AR.anchor 1)

lemma gap (x y : W A) : gap (e x) (e y) = gap x y := by
  rw [gap_eq, ← h.inf, h.len, h.len, gap_eq]

lemma call (x y : W A) (t) : call (e x) (e y) t = call x y t := by
  rw [AR.call, ← h.shift, h.gap]; rfl

lemma clip (x : W A) (a b : ℝ) : e (clip x a b) = clip (e x) a b := by
  simp [AR.clip, h.inf, h.sup, h.anchor]

lemma tight (x : W A) : Tight (e x) ↔ Tight x := by
  constructor
  · intro hx
    have hh := hx.tendsto_clip
    simp only [← h.clip] at hh
    exact isClosed_tight.mem_of_tendsto (e.isometry.tendsto_nhds_iff.mpr hh)
      (.of_forall fun _ => (capped_clip ..).tight)
  · intro hx
    exact isClosed_tight.mem_of_tendsto ((e.continuous.tendsto _).comp hx.tendsto_clip)
      (.of_forall fun t => by
        change Tight (e _)
        rw [h.clip]
        exact (capped_clip ..).tight)

lemma trans [Lat U] {j : Emb V U} (k : Law j) : Law (e.trans j) where
  inf x y := (congrArg _ (h.inf x y)).trans (k.inf ..)
  sup x y := (congrArg _ (h.sup x y)).trans (k.sup ..)
  shift x t := (congrArg _ (h.shift x t)).trans (k.shift ..)

end OAI.NumberTheory.HeckeWeil.G.Emb.Law
