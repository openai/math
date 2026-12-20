module

public import OAI.NumberTheory.BSD.Prob.Degree.Basic

/-! Recording the profiles along one grading.

`BuiltFrom D ws` means there is a chain (common to degrees `D i`) where
the profiles of successive intervals are given by `ws`.
-/

set_option autoImplicit false

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.Degree
open HeckeWeil.AR

variable {L L' : Type*} [RankLat L] [RankLat L']

/-- Strict degree embed as an interval, in unbundled form. -/
structure AsStep (D : Degree L) (D' : Degree L') (f : L → L') : Prop where
  le_iff {x y} : f x ≤ f y ↔ x ≤ y
  convex {x y z} : f x ≤ z → z ≤ f y → ∃ t, f t = z
  rank (x) : len (f x) = len (f ⊥) + len x
  reg {x} : D'.reg (f x) ↔ D.reg x
  d {x} : D.reg x → D'.d (f x) = D'.d (f ⊥) + D.d x

namespace AsStep

variable {D : Degree L} {D' : Degree L'} {f : L → L'} (h : AsStep D D' f)
include h

lemma callBetween {a b : L} (ha : D.reg a) (hab : a ≤ b) :
    D'.callBetween (f a) (f b) = D.callBetween a b := by
  funext t
  have e {x} (hx : D.reg x) : D'.d (f x) - D'.d (f a) - t * (len (f x) - len (f a)) =
      D.d x - D.d a - t * (len x - len a) := by
    rw [h.d hx, h.d ha, h.rank x, h.rank a, add_sub_add_left_eq_sub, add_sub_add_left_eq_sub]
  apply le_antisymm
  · refine D'.callBetween_le (h.reg.mpr ha) (h.le_iff.mpr hab) fun z hz hlo hhi => ?_
    obtain ⟨x,rfl⟩ := h.convex hlo hhi
    rw [e (h.reg.mp hz)]
    exact D.le_callBetween (h.reg.mp hz) (h.le_iff.mp hlo) (h.le_iff.mp hhi) _
  · refine D.callBetween_le ha hab fun x hx hlo hhi => ?_
    rw [← e hx]
    exact D'.le_callBetween (h.reg.mpr hx) (h.le_iff.mpr hlo) (h.le_iff.mpr hhi) _

lemma comp {L'' : Type*} [RankLat L''] {D'' : Degree L''} {g : L' → L''}
    (hg : AsStep D' D'' g) : AsStep D D'' (g ∘ f) where
  le_iff := hg.le_iff.trans h.le_iff
  convex lo hi := by
    obtain ⟨z,rfl⟩ := hg.convex lo hi
    obtain ⟨t,rfl⟩ := h.convex (hg.le_iff.mp lo) (hg.le_iff.mp hi)
    exact ⟨t,rfl⟩
  rank x := by rw [Function.comp_apply, Function.comp_apply, hg.rank (f x), h.rank x,
      hg.rank (f ⊥), add_assoc]
  reg := hg.reg.trans h.reg
  d hx := by rw [Function.comp_apply, Function.comp_apply, hg.d (h.reg.mpr hx), h.d hx,
      hg.d (h.reg.mpr D.reg_bot), add_assoc]

end AsStep

lemma AsStep.refl (D : Degree L) : AsStep D D id where
  le_iff := .rfl
  convex _ _ := ⟨_,rfl⟩
  rank x := by simp
  reg := .rfl
  d _ := by simp

lemma asStep_interval (D : Degree L) {a b : L} [Fact (a ≤ b)] (ha : D.reg a) (hb : D.reg b) :
    AsStep (D.interval ha hb) D Subtype.val where
  le_iff := .rfl
  convex {x y z} hlo hhi := ⟨⟨z,x.2.1.trans hlo,hhi.trans y.2.2⟩,rfl⟩
  rank x := (add_sub_cancel (len a) (len x.val)).symm
  reg := .rfl
  d {x} hx := by
    rw [d_interval _ hx]
    exact (add_sub_cancel (D.d a) (D.d x.val)).symm

variable {ι : Type*}

/-- Lattice with a family of degrees. -/
structure Profile (ι : Type*) where
  L : Type*
  [rankLat : RankLat L]
  d : ι → Degree L

attribute [instance] Profile.rankLat

abbrev profile (D : ι → Degree L) : Profile ι := ⟨L,D⟩

/-- The profile describes the interval, up to a common isometry for
all the degree tests. Used with a nonempty index set. -/
def Profile.Sits (w : Profile ι) (D : ι → Degree L) (a b : L) : Prop :=
  ∃ f : w.L → L, f ⊥ = a ∧ f ⊤ = b ∧ ∀ i, AsStep (w.d i) (D i) f

/-- There is a common chain with the specified step profiles. -/
inductive BuiltBetween (D : ι → Degree L) : L → L → List (Profile ι) → Prop
  | nil {a} (ha : ∀ i, (D i).reg a) : BuiltBetween D a a []
  | cons {a b c} {w ws}
      (ha : ∀ i, (D i).reg a) (hab : a ≤ b) (h : Profile.Sits w D a b)
      (tail : BuiltBetween D b c ws) :
      BuiltBetween D a c (w :: ws)

/-- There is a common exhaustive chain with the specified step profiles. -/
def BuiltFrom (D : ι → Degree L) (ws : List (Profile ι)) : Prop :=
  BuiltBetween D ⊥ ⊤ ws

variable {D : ι → Degree L} {D' : ι → Degree L'} {a b c : L} {ws us : List (Profile ι)}

namespace BuiltBetween

lemma reg (h : BuiltBetween D a b ws) : ∀ i, (D i).reg a := by
  cases h <;> assumption

lemma le (h : BuiltBetween D a b ws) : a ≤ b := by
  induction h with
  | nil => exact le_rfl
  | cons _ hab _ _ ih => exact hab.trans ih

lemma append (h : BuiltBetween D a b ws) (h' : BuiltBetween D b c us) :
    BuiltBetween D a c (ws ++ us) := by
  induction h with
  | nil => exact h'
  | cons ha hab e _ ih => exact .cons ha hab e (ih h')

lemma map (h : BuiltBetween D a b ws) {f : L → L'} (hm : Monotone f)
    (hf : ∀ i, AsStep (D i) (D' i) f) : BuiltBetween D' (f a) (f b) ws := by
  induction h with
  | nil ha => exact .nil fun i => (hf i).reg.mpr (ha i)
  | cons ha hab e t ih =>
    refine .cons (fun i => (hf i).reg.mpr (ha i)) (hm hab) ?_ ih
    obtain ⟨g, hg, hg', hw⟩ := e
    exact ⟨_, congrArg f hg, congrArg f hg', fun i => (hw i).comp (hf i)⟩

end BuiltBetween

namespace BuiltFrom

lemma nil (D : ι → Degree L) (hz : (⊥ : L) = ⊤) : BuiltFrom D [] := by
  rw [BuiltFrom, hz]
  exact .nil fun i => (D i).reg_top

lemma single (D : ι → Degree L) : BuiltFrom D [profile D] :=
  BuiltBetween.cons (fun i => (D i).reg_bot) bot_le ⟨id, rfl, rfl, fun _ => .refl _⟩
    (.nil fun i => (D i).reg_top)

lemma between (h : BuiltFrom D ws) : BuiltBetween D ⊥ ⊤ ws := h

lemma map (h : BuiltFrom D ws) {f : L → L'} (hm : Monotone f)
    (hf : ∀ i, AsStep (D i) (D' i) f) (hb : f ⊥ = ⊥) (ht : f ⊤ = ⊤) :
    BuiltFrom D' ws := by
  rw [BuiltFrom, ← hb, ← ht]
  exact h.between.map hm hf

end BuiltFrom
end OAI.NumberTheory.BSD.Degree
