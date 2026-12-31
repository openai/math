module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters.Haze

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters.Cuts.ReelCurve
public import OAI.NumberTheory.Langlands.LabelFinite

/-!
# Asymptotic curves of clips

A curve relates a lower and upper sequence of clips by a real paired energy, seen
at every fixed positive temperature. A tame sequence is guarded eventually,
self-curves to zero and curves with the blank sequence. We use two normalizations
in this and later files: unit (for a single repeated letter) and row (for the entire
alphabet at raw scale).
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters

open Measurements Filter
open scoped Topology

/-- Sequence of raw samples at a prime. -/
structure Epoch (p : ℕ) [Fact p.Prime] (N : Type) where
  c : ℕ → LocalScene p N
  ap : Apt N

variable {p : ℕ} [Fact p.Prime] {N : Type}

namespace Epoch
open Cuts

variable (r : Epoch p N)

/-- A clip sequence. -/
abbrev Clip (X : ℕ → Type) [∀ s, Finite (X s)] :=
  ∀ s, State (r.c s).D.data (X s)

def guard (s : ℕ) : State (r.c s).D.data Bool :=
  let v : Plane := reach s
  (r.c s).D.record (0,0) id ⊔ (r.c s).D.record (r.ap.atTime 0 v) id ⊔
    (r.c s).D.record (r.ap.atTime 0 (-v)) id

variable {X Y : ℕ → Type} [∀ s, Finite (X s)] [∀ s, Finite (Y s)]

def blank : r.Clip X := fun s => (r.c s).D.record (0,0) id

def height (J : ℝ) (s : ℕ) := scale s * J

variable {rawFog : UFrame ℕ} [RawFree rawFog]

structure Curve (m : ℕ → ℝ) (x y : r.Clip X) (v : ℝ) : Prop where
  link (s : ℕ) (H : ℝ) (hH : 0 < H) : Link (r.c s) H (x s) (y s)
  tends (J : ℝ) (hJ : 0 < J) :
    Tendsto (fun s => bill (r.c s) (height J s) (x s) (y s) / m s) haze.f (𝓝 v)

structure Tame (m : ℕ → ℝ) (x : r.Clip X) : Prop where
  mosaic : ∀ᶠ s in haze.f, Patchwork.Mosaic (r.guard s) (x s)
  self : r.Curve m x x 0
  origin : ∃ v, r.Curve m r.blank x v ∧ r.Curve m x r.blank v

variable {r} {m : ℕ → ℝ} {v : ℝ}

lemma Curve.left {x y : r.Clip X} (h : r.Curve m x y v) (s) :
    Clear (r.c s) (x s) :=
  (h.link _ _ one_pos).left

lemma Tame.clear {x : r.Clip X} (h : r.Tame m x) (s) :
    Clear (r.c s) (x s) :=
  h.self.left s

def pull (e : ∀ s, Y s ≃ X s) (x : r.Clip X) : r.Clip Y :=
  fun s => (x s).pull (e s)

lemma pull_blank (r : Epoch p N) (e : ∀ s, Y s ≃ X s) :
    pull e r.blank = r.blank := by
  funext s
  unfold pull blank
  rw [Scene.pull_record]
  exact (r.c s).D.record_eq _ (fun _ _ => (e s).injective.eq_iff)


lemma Curve.pull {x y : r.Clip X} (h : r.Curve m x y v) (e : ∀ s, Y s ≃ X s) :
    r.Curve m (pull e x) (pull e y) v where
  link _ _ hH := (h.link _ _ hH).pull _
  tends J hJ := by simpa only [Epoch.pull, bill_pull] using h.tends J hJ

lemma Tame.pull {x : r.Clip X} (h : r.Tame m x) (e : ∀ s, Y s ≃ X s) :
    r.Tame m (pull e x) where
  mosaic := h.mosaic.mono fun _ hi => hi.pull _
  self := h.self.pull e
  origin := by
    obtain ⟨b,hx,hy⟩ := h.origin
    exact ⟨b, by rw [← pull_blank r e]; exact hx.pull _, by rw [← pull_blank r e]; exact hy.pull _⟩

def bothClip (x : r.Clip X) (y : r.Clip Y) :
    r.Clip (fun s => X s × Y s) :=
  fun s => twin (x s) (y s)

lemma blank_prod (r : Epoch p N) :
    (r.blank : r.Clip (fun s => X s × Y s)) = bothClip r.blank r.blank := by
  funext s
  unfold bothClip blank twin
  rw [Scene.pull_record, Scene.pull_record]
  exact (r.c s).D.record_prod _ _ _

section
variable [∀ s, Nonempty (X s)] [∀ s, Nonempty (Y s)]

lemma Curve.pair {x y : r.Clip X} {x' y' : r.Clip Y} {v'}
    (h : r.Curve m x y v) (h' : r.Curve m x' y' v') :
    r.Curve m (bothClip x x') (bothClip y y') (v+v') where
  link s H hH := (h.link s H hH).twin (h'.link s H hH)
  tends J hJ := ((h.tends J hJ).add (h'.tends J hJ)).congr fun s => by
    have ht : 0 < height J s := mul_pos (scale_pos s) hJ
    rw [bothClip, bothClip, (h.link s _ ht).bill_twin (h'.link s _ ht), add_div]

lemma Tame.pair {x : r.Clip X} {x' : r.Clip Y}
    (h : r.Tame m x) (h' : r.Tame m x') :
    r.Tame m (bothClip x x') where
  mosaic := by
    filter_upwards [h.mosaic,h'.mosaic] with s hs hs'
    exact (hs.pull Prod.fst).sup (hs'.pull Prod.snd)
  self := by simpa only [zero_add] using h.self.pair h'.self
  origin := by
    obtain ⟨_,h₁,h₂⟩ := h.origin
    obtain ⟨_,h₁',h₂'⟩ := h'.origin
    rw [blank_prod]
    exact ⟨_, h₁.pair h₁', h₂.pair h₂'⟩

end

variable {I : Type} {Z : I → ℕ → Type} [∀ i s, Finite (Z i s)]

def family [Finite I] (x : ∀ i, r.Clip (Z i)) :
    r.Clip (fun s => ∀ i, Z i s) :=
  fun s => crowd (fun i => x i s)

lemma blank_family [Finite I] (r : Epoch p N) :
    (r.blank : r.Clip (fun s => ∀ i, Z i s)) = family (fun _ => r.blank) := by
  funext s
  simp only [blank, family, crowd, Scene.pull_record, id_eq]
  exact (r.c s).D.record_pi_id _ _

variable [∀ i s, Nonempty (Z i s)]

lemma Curve.pi [Fintype I] {x y : ∀ i, r.Clip (Z i)} {w : I → ℝ}
    (h : ∀ i, r.Curve m (x i) (y i) (w i)) :
    r.Curve m (family x) (family y) (∑ i, w i) where
  link s H hH := .crowd (fun i => (h i).link s H hH)
  tends J hJ := (tendsto_finsetSum _ (fun i _ => (h i).tends J hJ)).congr fun s => by
    have ht : 0 < height J s := mul_pos (scale_pos s) hJ
    rw [family, family, Link.bill_crowd (fun i => (h i).link s _ ht), Finset.sum_div]

lemma Tame.pi [Finite I] {x : ∀ i, r.Clip (Z i)}
    (h : ∀ i, r.Tame m (x i)) :
    r.Tame m (family x) where
  mosaic := by
    filter_upwards [eventually_all.mpr (fun i => (h i).mosaic)] with s hs
    exact Patchwork.Mosaic.iSup (fun i => (hs i).pull _)
  self := by
    let := Fintype.ofFinite I
    simpa using Curve.pi (fun i => (h i).self)
  origin := by
    let := Fintype.ofFinite I
    choose w h₁ h₂ using fun i => (h i).origin
    rw [blank_family]
    exact ⟨_, Curve.pi h₁, Curve.pi h₂⟩

/-- Row normalization divisor. -/
def norming (s : ℕ) := 2 * scale s ^ 2

lemma norming_pos (s : ℕ) : 0 < norming s := by
  have := scale_pos s
  unfold norming; positivity

end Epoch
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters
