module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Stars.Rename
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.ProfileDefs

/-!
Star edges in the ribbon construction.

A spoke points from a leaf to the root. As in `Stars.Geometry`, window
thickness is in leaf units, relative label `leaf / root`. We use physical
(rather than doubled or displayed) pole, thickness and time units.

This file interfaces colour geometry to arithmetic profiles. `Spoke` is
a family of windows indexed by absolute colours. A valid spoke is one
at finite level. For ordinary `Aster ι Unit`, use `A.uniform`.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD

open P2 P3.Stars

namespace P4

/-- Window on a spoke by relative Galois colour leaf/origin. -/
abbrev Spoke := GQ → Window

namespace Spoke

def AtLevel (w : Spoke) (F : Level) : Prop := Function.FactorsThrough w F.res

def Valid (w : Spoke) : Prop := ∃ F, AtLevel w F

variable {w : Spoke} {F : Level}


def down (w : Spoke) (F : Level) (g : F.G) : Window := w (F.surjective_res g).choose

lemma AtLevel.down_res (h : w.AtLevel F) (g) : w.down F (F.res g) = w g :=
  h (F.surjective_res _).choose_spec

lemma AtLevel.valid (h : w.AtLevel F) : w.Valid := ⟨_, h⟩

lemma AtLevel.mono (h : w.AtLevel F) {K} (l : F ≤ K) : w.AtLevel K := by
  intro g g' e
  apply h
  simpa using congrArg (Level.restr l) e

lemma Valid.finite (h : w.Valid) : (Set.range w).Finite := by
  obtain ⟨F, h⟩ := h
  refine (Set.finite_range (w.down F)).subset ?_
  rintro _ ⟨g, rfl⟩
  exact ⟨_, h.down_res g⟩

lemma AtLevel.const (F : Level) (x : Window) : AtLevel (fun _ => x) F :=
  fun _ _ _ => rfl

lemma Valid.const (x : Window) : Valid (fun _ => x) :=
  (AtLevel.const Classical.ofNonempty x).valid

lemma AtLevel.zip {w' : Spoke} (h : w.AtLevel F) (h' : w'.AtLevel F)
    (f : Window → Window → Window) : AtLevel (fun g => f (w g) (w' g)) F :=
  fun _ _ e => congrArg₂ f (h e) (h' e)

lemma Valid.zip {w' : Spoke} (h : w.Valid) (h' : w'.Valid)
    (f : Window → Window → Window) : Valid (fun g => f (w g) (w' g)) := by
  obtain ⟨F, h⟩ := h
  obtain ⟨K, h'⟩ := h'
  exact ⟨F ⊔ K, (h.mono le_sup_left).zip (h'.mono le_sup_right) f⟩

/-- Palette of all spokes at some finite level. -/
def palette : Palette GQ where
  good := Valid
  const := Valid.const
  zip := Valid.zip
  finite := Valid.finite

/-- Time support (strict; use `closure` for closed support). -/
def times (w : Spoke) : Set ℝ := {t | ∃ g, 0 < w g t}

def lo (w : Spoke) : ℝ := sInf w.times

def hi (w : Spoke) : ℝ := sSup w.times

def span (w : Spoke) : ℝ := hi w - lo w

lemma times_nonempty : w.times.Nonempty ↔ w ≠ 0 := by
  constructor
  · rintro ⟨t, g, h⟩ rfl
    exact (lt_irrefl _) h
  · contrapose!
    intro h
    ext g t
    apply le_antisymm _ ((w g).nonneg t)
    by_contra! hp
    have : t ∈ w.times := ⟨g, hp⟩
    simp [h] at this

@[simp]
lemma times_zero : times 0 = ∅ :=
  Set.not_nonempty_iff_eq_empty.mp (fun h => times_nonempty.mp h rfl)

@[simp]
lemma lo_zero : lo 0 = 0 := by simp [lo]

@[simp]
lemma hi_zero : hi 0 = 0 := by simp [hi]

lemma Valid.seg (h : w.Valid) :
    ∃ K : Set ℝ, IsCompact K ∧ w.times ⊆ K := by
  refine ⟨⋃ u ∈ Set.range w, tsupport u, h.finite.isCompact_biUnion (fun u _ ↦ u.compact), ?_⟩
  rintro t ⟨g, p⟩
  exact Set.mem_iUnion₂_of_mem (Set.mem_range_self g) (subset_closure p.ne')

lemma Valid.bddBelow (h : w.Valid) : BddBelow w.times := by
  obtain ⟨_, hk, hsub⟩ := h.seg
  exact hk.bddBelow.mono hsub

lemma Valid.bddAbove (h : w.Valid) : BddAbove w.times := by
  obtain ⟨_, hk, hsub⟩ := h.seg
  exact hk.bddAbove.mono hsub

lemma Valid.times_subset (h : w.Valid) : w.times ⊆ Set.Icc w.lo w.hi := by
  intro t ht
  exact ⟨csInf_le h.bddBelow ht, le_csSup h.bddAbove ht⟩

lemma Valid.lo_le_hi (h : w.Valid) : w.lo ≤ w.hi := by
  by_cases hz : w = 0
  · simp [hz]
  obtain ⟨_, p⟩ := times_nonempty.mpr hz
  obtain ⟨a, b⟩ := h.times_subset p
  exact a.trans b

lemma Valid.span_nonneg (h : w.Valid) : 0 ≤ w.span := sub_nonneg.mpr h.lo_le_hi

lemma Valid.span_lt_iff (h : w.Valid) (l : ℝ) (hl : 0 < l) :
    w.span < l ↔ ShortWind l w := by
  refine ⟨fun hs => ⟨w.lo, w.hi, hs, fun g _ p => h.times_subset ⟨g,p⟩⟩, ?_⟩
  rintro ⟨a, b, hs, hw⟩
  by_cases hz : w = 0
  · simpa [hz, span]
  exact lt_of_le_of_lt (sub_le_sub
    (csSup_le (times_nonempty.mpr hz) (by rintro t ⟨g,p⟩; exact (hw g t p).2))
    (le_csInf (times_nonempty.mpr hz) (by rintro t ⟨g,p⟩; exact (hw g t p).1))) hs


lemma Valid.tBound (h : w.Valid) :
    ∃ L, ∀ z : TimeAxis, w z.g z.t ≠ 0 → |z.t| ≤ L := by
  refine ⟨max (-w.lo) w.hi, fun z hz => abs_le.mpr ?_⟩
  obtain ⟨a, b⟩ := h.times_subset ⟨z.g, ((w z.g).nonneg z.t).lt_of_ne' hz⟩
  exact ⟨(neg_le.mp (le_max_left _ _)).trans a, le_max_of_le_right b⟩

lemma Valid.bound (h : w.Valid) : ∃ C, ∀ g t, |w g t| ≤ C := by
  choose B hB using fun x : Window => x.compact.exists_bound_of_continuous x.smooth.continuous
  obtain ⟨C, hC⟩ := (h.finite.image B).bddAbove
  exact ⟨C, fun g t => (hB (w g) t).trans (hC (Set.mem_image_of_mem B (Set.mem_range_self _)))⟩

lemma AtLevel.factors (h : w.AtLevel F) :
    Function.FactorsThrough (fun z : TimeAxis => w z.g z.t) F.resTime := by
  intro z z' e
  dsimp only
  rw [h (show F.res z.g = F.res z'.g from congrArg TimeType.g e),
    show z.t = z'.t by simpa using congrArg TimeType.t e]

open Classical in
def profile (w : Spoke) : Profile :=
  if h : w.Valid then
    { toFun z := w z.g z.t
      level' := h.imp (fun _ hh => hh.factors)
      meas := fun g => (w g).smooth.continuous.measurable
      tail := Profile.Tail.of_compact h.tBound (h.bound.imp (fun _ b z => b z.g z.t)) }
  else 0

lemma Valid.apply (h : w.Valid) (z) : w.profile z = w z.g z.t := by
  rw [profile, _root_.dite_eq_left h]


lemma AtLevel.profile (h : w.AtLevel F) : w.profile.AtLevel F := by
  intro z z' e
  rw [h.valid.apply, h.valid.apply]
  exact h.factors e

lemma Valid.compact (h : w.Valid) : w.profile.Compact := by
  simpa only [Profile.Compact, h.apply] using h.tBound

lemma Valid.profile_le {w' : Spoke} (h : w.Valid) (h' : w'.Valid) :
    w.profile ≤ w'.profile ↔ w ≤ w' := by
  simp only [Profile.le_def, h.apply, h'.apply]
  exact ⟨fun e g t => e ⟨t,g⟩, fun e z => e z.g z.t⟩

@[simp] lemma valid_zero : Valid 0 := Valid.const 0

@[simp] lemma profile_zero : profile 0 = 0 := Profile.ext valid_zero.apply

@[simp] lemma profile_nonneg (w : Spoke) : 0 ≤ w.profile := by
  by_cases h : w.Valid
  · intro z
    rw [h.apply]
    exact (w z.g).nonneg z.t
  · simp [profile,h]

/-- Leaf mass. -/
def mass (w : Spoke) : ℝ := w.profile.mu

lemma mass_nonneg (w : Spoke) : 0 ≤ w.mass :=
  MeasureTheory.integral_nonneg (w.profile_nonneg)

@[simp] lemma mass_zero : mass 0 = 0 := by simp [mass, Profile.mu]
end Spoke

abbrev AStar := Aster ℝ GQ

end P4

namespace P3.Stars.Aster

variable {ι G H : Type}

/-- Pullback under a map of colour groups. -/
@[instance_reducible]
def pullColor (A : Aster ι H) (φ : G → H) : Aster ι G where
  face := A.face
  root := A.root
  root_mem := A.root_mem
  wind i g := A.wind i (φ g)



@[simp]
lemma pullColor_face (A : Aster ι H) (φ : G → H) : (A.pullColor φ).face = A.face := rfl

@[simp]
lemma pullColor_root (A : Aster ι H) (φ : G → H) : (A.pullColor φ).root = A.root := rfl

@[simp]
lemma pullColor_leaf (A : Aster ι H) (φ : G → H) (i) :
    (A.pullColor φ).Leaf i ↔ A.Leaf i := Iff.rfl

@[simp]
lemma pullColor_wind (A : Aster ι H) (φ : G → H) (i) :
    (A.pullColor φ).wind i = (fun g => A.wind i (φ g)) := rfl

section
variable [Group G] [Group H]

lemma mask_pullColor (φ : G →* H) (A : Aster ι H) (x : Box ι G) :
    x ∈ (A.pullColor φ).mask ↔ ⟨x.t, x.a, φ ∘ x.g⟩ ∈ A.mask := by
  simp [mask]

lemma pullColor_mono (φ : G →* H) : Monotone (fun A : Aster ι H => A.pullColor φ) :=
  fun _ _ h => ⟨h.1, fun _ hx => (mask_pullColor ..).mpr (h.2 ((mask_pullColor ..).mp hx))⟩

lemma images_mask_pullColor {φ : G →* H} (hφ : Function.Surjective φ)
    (A : Aster ι H) :
    (fun x : Box ι G => (⟨x.t, x.a, φ ∘ x.g⟩ : Box ι H)) '' (A.pullColor φ).mask = A.mask := by
  refine Set.Subset.antisymm (Set.image_subset_iff.mpr (fun _ hx => (mask_pullColor ..).mp hx)) ?_
  rintro ⟨t,a,g⟩ h
  obtain ⟨f,rfl⟩ := hφ.comp_left g
  exact ⟨⟨t,a,f⟩, (mask_pullColor ..).mpr h,rfl⟩

lemma pullColor_le {φ : G →* H} (hφ : Function.Surjective φ) (A B : Aster ι H) :
    A.pullColor φ ≤ B.pullColor φ ↔ A ≤ B := by
  refine ⟨fun h => ⟨h.1, ?_⟩, fun h => pullColor_mono φ h⟩
  rw [← images_mask_pullColor hφ A, ← images_mask_pullColor hφ B]
  exact Set.image_mono h.2

lemma mask_pullColor_nonempty {φ : G →* H} (hφ : Function.Surjective φ)
    (A : Aster ι H) : (A.pullColor φ).mask.Nonempty ↔ A.mask.Nonempty := by
  rw [← images_mask_pullColor hφ, Set.image_nonempty]

end

/-- Uncoloured star as one with uniform Galois windows. -/
@[instance_reducible]
def uniform (A : Aster ι Unit) : Aster ι GQ :=
  A.pullColor fun _ => ()

@[simp] lemma uniform_face (A : Aster ι Unit) : A.uniform.face = A.face := rfl

@[simp] lemma uniform_root (A : Aster ι Unit) : A.uniform.root = A.root := rfl

@[simp] lemma uniform_leaf (A : Aster ι Unit) (i) : A.uniform.Leaf i ↔ A.Leaf i := Iff.rfl

@[simp] lemma uniform_wind (A : Aster ι Unit) (i) :
    A.uniform.wind i = (fun _ => A.wind i ()) := rfl

@[simp] lemma uniform_le (A B : Aster ι Unit) : A.uniform ≤ B.uniform ↔ A ≤ B :=
  pullColor_le (φ := (1 : GQ →* Unit)) (fun _ => ⟨1,rfl⟩) A B


@[simp]
lemma mask_uniform_nonempty (A : Aster ι Unit) :
    A.uniform.mask.Nonempty ↔ A.mask.Nonempty :=
  mask_pullColor_nonempty (φ := (1 : GQ →* Unit)) (fun _ => ⟨1,rfl⟩) A

lemma uniform_valid (A : Aster ι Unit) (i) : P4.Spoke.Valid (A.uniform.wind i) :=
  .const _

/-- Typed accessor for spokes. -/
abbrev spoke (A : Aster ι GQ) (i : ι) : P4.Spoke := A.wind i

/-- Valid arithmetic spokes at all leaves. -/
def Arithmetic (A : Aster ι GQ) : Prop :=
  ∀ i, A.Leaf i → (A.spoke i).Valid

lemma arithmetic_uniform (A : Aster ι Unit) : A.uniform.Arithmetic :=
  fun i _ => A.uniform_valid i

lemma Arithmetic.of_palette {A : Aster ι GQ} {S : Set ι}
    (h : (Base.mk S P4.Spoke.palette).Valid A) : A.Arithmetic :=
  fun i _ => h.2 i

end P3.Stars.Aster
end OAI.NumberTheory.BirchSwinnertonDyer.BSD
