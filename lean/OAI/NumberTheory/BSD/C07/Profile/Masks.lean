module

public import OAI.NumberTheory.BSD.C04.RF.Defs
public import OAI.NumberTheory.BSD.C07.Profile.Law
public import OAI.NumberTheory.BSD.Prob.Label.StageDefs

@[expose] public section
noncomputable section

open MeasureTheory OAI.NumberTheory.ShaFiniteness Stage Obj OAI.NumberTheory.HeckeWeil.AR

namespace OAI.NumberTheory.BSD
open AC

variable {A : AC} {pr : Set Nat.Primes}

/-- Mask data — a joint law and labels. -/
@[ext]
structure Masks (x : RDiag A pr) (G : PhaseGroup) where
  law : LayerLaw G
  label (B : Box) (w : ℝ) : Label (x.slot B w).Cut (Z G)

namespace Masks

variable {G : PhaseGroup} {x y : RDiag A pr}
variable (M : Masks x G)

/-- Cut corresponding to the labels in `F`. -/
abbrev part (B : Box) (w : ℝ) (F : Set (Z G)) : (x.slot B w).Cut :=
  (M.label B w).ev F

/-- Kernel for requiring vanishing on the labels in `F`. -/
abbrev mask (B : Box) (w : ℝ) (F : Set (Z G)) : (x.slot B w).Cut :=
  ((M.label B w).cell F).no

/-- Changing the angle labeling. -/
def map {H : PhaseGroup} (f : G → H) (hf : Measurable f) : Masks x H where
  law := M.law.map f hf
  label B w := (M.label B w).map (Z.remap f)

/-- Intertwining the masks. -/
def Respects (N : Masks y G) (f : x ⟶ᴰ y) : Prop :=
  ∀ B w, (M.label B w).Intertwines (f.slot B w).fiber (N.label B w)

section
variable [A.Tensor]

/-- Basic mask axioms: underlying pre-full restriction family,
coherence and mass. -/
structure Base (V : PlaceEnv A pr) : Prop where
  pre : x.Pre V
  res {B C : Box} (h : C ≤ B) (w : ℝ) :
    (M.label B w).Intertwines (x.res h w).fiber (M.label C w)
  srad (B : Box) (p : pr) {a b : ℝ} (h : a ≤ b) :
    (M.label B a).Intertwines (x.srad B p h).fiber (M.label B b)
  len_part (B : Box) (w : ℝ) (F : Set (Z G)) (hF : MeasurableSet F) :
    len (M.part B w F) = x.rho * (M.law.project (B.profile G)).real F

/-- Mask axioms including good-prime specialization. -/
structure Special (V : PlaceEnv A pr) : Prop extends M.Base V where
  split_spec (p : pr) (B : Box) (w d : ℝ) (F : Set (Z G)) (hF : MeasurableSet F) :
    (V.place p).spec d (x.slot B w) (M.part B w F) ⊓
      (V.place p).spec d (x.slot B w) (M.mask B w F) = ⊥

end

/-- Labels in the band's zone where the profile exceeds the box height. -/
def testSet (C : Box) (P : Profile G) : Set (Z G) :=
  C.band.zone G ∩ {z | C.h < P z}

/-- Profile kernel in a slot. We impose strict tests at subboxes of
strictly smaller height. -/
def slotKer (B : Box) (w : ℝ) (P : Profile G) : (x.slot B w).Cut :=
  ⨅ (C : Box) (h : C ≤ B) (_ : C.h < B.h),
    (x.res h w).fiber.comap (M.mask C w (testSet C P))

/-- Tape kernel: impose the profile via generic evaluations. -/
def tapeKer (w : ℝ) (P : Profile G) : (x.tape w).Cut :=
  ⨅ B : Box, (x.eval B w).fiber.comap (M.slotKer B w P)

/-- Slot cost: quotient degree (before normalizing by multiplier).
Use when the kernel is rational. -/
def slotCost (B : Box) (w : ℝ) (P : Profile G) : ℝ :=
  (x.slot B w).mass - (x.slot B w).price (M.slotKer B w P)

/-- The profile cut is rational in the slot. -/
def SlotGood (B : Box) (P : Profile G) : Prop :=
  ∀ w, (x.slot B w).Good (M.slotKer B w P)

/-- Separator condition. For each fixed log-band length and each pair of
nested angular sets, we can insert a low-cost lsc profile between the two
cutoffs in any box of that length, with rational kernel. -/
def Sep : Prop :=
  ∀ (F U : Set G), IsCompact F → IsOpen U → F ⊆ U →
    ∀ I : Band, ∃ C : ℝ, ∀ B : Box, B.band.ell = I.ell →
      ∃ P : Profile G, (B.profile G).cut (Z.g ⁻¹' F) ≤ P ∧
        P ≤ (B.profile G).cut (Z.g ⁻¹' U) ∧
        P.Lsc ∧ M.SlotGood B P ∧
        M.slotCost B B.m P ≤ x.rho * (C * B.band.lower * B.h^2)

section
variable [A.Tensor]

/-- Local tape kernel condition: every actual evaluation lands in the
specialization of the profile kernel of that slot. -/
def IsActual (v : A.Place) (d w : ℝ) (P : Profile G)
    (X : (v.R d (x.tape w)).Cut) : Prop :=
  ∀ B : Box, X ≤ ((x.eval B w).red v d).comap
    (v.spec d (x.slot B w) (M.slotKer B w P))

/-- Actual local tape kernel (we only use when a greatest such cut exists). -/
def actualKer (v : A.Place) (d w : ℝ) (P : Profile G) : (v.R d (x.tape w)).Cut :=
  Classical.epsilon fun X => IsGreatest {Y | M.IsActual v d w P Y} X

end

/-! ## Unconditional lemmas -/

theorem measurableSet_testSet (C : Box) (P : Profile G) : MeasurableSet (testSet C P) :=
  (C.band.measurableSet_zone G).inter (measurableSet_lt measurable_const P.measurable)

theorem le_slotKer (B : Box) (w : ℝ) (P : Profile G) {X : (x.slot B w).Cut} :
    X ≤ M.slotKer B w P ↔
      ∀ (C : Box) (h : C ≤ B), C.h < B.h →
        X ≤ (x.res h w).fiber.comap (M.mask C w (testSet C P)) := by
  simp only [slotKer, le_iInf_iff]

theorem slotKer_clip (B : Box) (w : ℝ) (P : Profile G) :
    M.slotKer B w (P ⊓ B.profile G) = M.slotKer B w P := by
  unfold slotKer
  refine iInf_congr fun C => iInf_congr fun h => iInf_congr fun hh => ?_
  have eq : testSet C (P ⊓ B.profile G) = testSet C P := by
    ext z
    simp only [testSet, Set.mem_inter_iff, Set.mem_ofPred_eq]
    refine and_congr_right fun hz => ?_
    rw [Profile.inf_apply, B.profile_of_mem (Band.zone_mono h.1 hz),
      lt_min_iff, and_iff_left hh]
  rw [eq]

theorem le_tapeKer (w : ℝ) (P : Profile G) {X : (x.tape w).Cut} :
    X ≤ M.tapeKer w P ↔ ∀ B, X ≤ (x.eval B w).fiber.comap (M.slotKer B w P) :=
  le_iInf_iff

theorem tapeKer_le (w : ℝ) (P : Profile G) (B : Box) :
    M.tapeKer w P ≤ (x.eval B w).fiber.comap (M.slotKer B w P) :=
  (M.le_tapeKer _ _).mp le_rfl B

theorem isActual_spec [A.Tensor] (v : A.Place) (d w : ℝ) (P : Profile G) :
    M.IsActual v d w P (v.spec d (x.tape w) (M.tapeKer w P)) := by
  intro B
  rw [← Hom.gc]
  exact v.map_spec_le d (x.eval B w)
    ((Hom.gc _ _ _).mpr (M.tapeKer_le w P B))

end Masks
end OAI.NumberTheory.BSD
