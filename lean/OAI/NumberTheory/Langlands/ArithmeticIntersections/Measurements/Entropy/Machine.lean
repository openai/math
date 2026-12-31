module

public import OAI.NumberTheory.Langlands.Direction
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy.Film.Frame.Box
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy.Film.Test
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy.Film.Build

/-!
# The side planner

Plans use full-aperture pads, allocated freshly during
planning, with one batch of sides. Thus there is no need for repeatedly promoting
during R.

In use: plan; enrich desk by pads in the plan (all other pads interpreted by default);
place all sides; use the payload guarantees in every subsequent desk.

-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy
namespace Plan

open Film
open Real (log exp)

variable {O : Type} [CommRing O]

/-- A side position. -/
structure Cut where
  chart : Chart
  /-- Points to excluded side. -/
  dir : Pole
  /-- In units of M. -/
  r : ℝ

def Cut.rev (c : Cut) : Cut := ⟨c.chart,c.dir.rev,c.r⟩

def Cut.edge (c : Cut) (M : ℝ) : Edge := ⟨c.dir,M*c.r⟩

def Cut.facet (c : Cut) {D : Kaleid.Tube} : Subring (Kaleid.Air D) :=
  match c.dir with
  | .plus => below c.chart c.r
  | .minus => above c.chart c.r

def points (b : Frame O) (n : ℕ) : ℝ :=
  Fintype.card b.Index * log (2*n+1)

lemma log_tile (b : Frame O) (n : ℕ) :
    log (Fintype.card (b.Letter (2*n+1))) = points b n := by
  rw [b.log_card_letter, points]; push_cast; rfl

variable {P : Params O} {A : Type}

/-- Fresh pad names. -/
abbrev Key := ℕ × ℕ

abbrev Pad (P : Params O) (k : Key) := P.box.Letter (2*k.1+1)

abbrev Base (P : Params O) (A : Type) := A × ((k : Key) → Pad P k)

def pad (k : Key) : Base P A → O :=
  fun w => (w.2 k).val - P.box.repeatDigit k.1

lemma pad_bound (k : Key) : P.box.Bound (pad (P := P) (A := A) k) k.1 :=
  fun w => (Frame.small_translate _).mpr (w.2 k).property

lemma fresh (s : Finset Key) (n : ℕ) : ∃ i, (n,i) ∉ s := by
  obtain ⟨i,hi⟩ := Infinite.exists_notMem_finset (s.image Prod.snd)
  exact ⟨i,fun h => hi (Finset.mem_image.mpr ⟨_,h,rfl⟩)⟩

structure Side (P : Params O) (A : Type) where
  cut : Cut
  radius : ℕ
  x : Base P A → O
  bound : P.box.Bound x radius

def Side.fee (M : ℝ) (s : Side P A) : ℝ :=
  (s.cut.edge M).mass * points P.box s.radius

def Side.Check (s : Side P A) (t : Test P (Base P A)) : Prop :=
  t.ev s.x ∈ s.cut.facet

/-! ## Plans -/

def credit (P : Params O) (s : Finset Key) : ℝ :=
  ∑ k ∈ s, points P.box k.1

variable {M : ℝ}

/-- Plan of cost at most c. -/
def Move (hm : 1 ≤ M) (s s' : Finset Key) (c : ℝ)
    (post : Test P (Base P A) → Prop → Prop) : Prop :=
  s ⊆ s' ∧ ∃ l : Multiset (Side P A),
    (l.map (Side.fee M)).sum + credit P s ≤ credit P s' + c * (Cone.broad hm).arch ∧
    ∀ t, (∀ i ∈ l, i.Check t) →
      ∃ Q, post t Q ∧ (Q → ∀ k ∈ s' \ s, t.Quiet (pad k))


def machine (P : Params O) (A : Type) (hm : 1 ≤ M) : Machine (Test P (Base P A)) where
  State := Finset Key
  Move := Move hm
  nil s := ⟨le_rfl,0,by simp,fun _ _ => ⟨True,trivial,by simp⟩⟩
  mono := by
    rintro s s' c c' p p' ⟨h,l,f,k⟩ hc hp
    refine ⟨h,l,f.trans (by gcongr; exact (Cone.arch_pos _).le),fun t ht => ?_⟩
    obtain ⟨Q,q,a⟩ := k t ht
    obtain ⟨R,r,b⟩ := hp t Q q
    exact ⟨R,r,fun h => a (b h)⟩
  seq := by
    rintro s m s' c c' p p' ⟨h,l,f,a⟩ ⟨h',l',f',a'⟩
    refine ⟨h.trans h',l+l',?_,fun t ht => ?_⟩
    · rw [Multiset.map_add, Multiset.sum_add]; linarith
    obtain ⟨Q,q,b⟩ := a t (fun i hi => ht i (Multiset.mem_add.mpr (Or.inl hi)))
    obtain ⟨R,r,b'⟩ := a' t (fun i hi => ht i (Multiset.mem_add.mpr (Or.inr hi)))
    refine ⟨Q ∧ R,⟨_,_,q,r,rfl⟩,fun h k hk => ?_⟩
    rw [Finset.mem_sdiff] at hk
    by_cases hm : k ∈ m
    · exact b h.1 _ (by simp [hm,hk])
    · exact b' h.2 _ (by simp [hm,hk])

set_option backward.isDefEq.respectTransparency.types false in
lemma build {hm : 1 ≤ M} {X : Type} {c : ℝ} {ok : X → Prop}
    {post : X → Test P (Base P A) → Prop → Prop}
    (h : Build (machine P A hm) c ok post) :
    ∃ x, ok x ∧ ∃ (s : Finset Key) (l : Multiset (Side P A)),
      (l.map (Side.fee M)).sum ≤ credit P s + c * (Cone.broad hm).arch ∧
      ∀ t, (∀ i ∈ l, i.Check t) →
        ∃ Q, post x t Q ∧ (Q → ∀ k ∈ s, t.Quiet (pad k)) := by
  obtain ⟨x,hx,s,-,l,f,k⟩ := h (∅ : Finset Key)
  exact ⟨x,hx,s,l,by simpa [credit] using f,by simpa using k⟩

end Plan

namespace Film
open Plan
variable {O : Type} [CommRing O]

/-- Specifies a planner, abstracting its ambient label space. -/
inductive Rig (P : Params O) : Type → Type 1
  | make (A : Type) {M : ℝ} (big : 1 ≤ M) : Rig P (Base P A)

def Rig.machine {P : Params O} {Ω} : Rig P Ω → Machine (Test P Ω)
  | .make A big => Plan.machine P A big

end Film

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy
