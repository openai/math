module

public import OAI.NumberTheory.Langlands.DepthCuts

/-!
# Shortening an object by depth

Maps on depth images `D` and on quotients by annihilators (denoted `DK`).
Both preserve monos and epis.
-/

public section

noncomputable section

namespace OAI.NumberTheory.Langlands.Depths

open scoped Ac

variable {C : Ac} [Abel C] [Depths C] {X Y Z : C}

/-- Map on depth images. -/
def Dmap (t : ℝ) (f : Mor X Y) : Mor (D t X).obj (D t Y).obj :=
  (sends_D t f).restrict

@[simp] theorem Dmap_incl (t : ℝ) (f : Mor X Y) :
    Dmap t f ≫ₐ (D t Y).incl = (D t X).incl ≫ₐ f :=
  Mor.Sends.restrict_incl _

@[simp] theorem Dmap_incl_apply (t : ℝ) (f : Mor X Y) (x) :
    (D t Y).incl (Dmap t f x) = f ((D t X).incl x) :=
  Mor.Sends.restrict_incl_apply _ _

@[simp] theorem Dmap_aid (t : ℝ) (X : C) : Dmap t (aid X) = aid _ :=
  Mor.Sends.restrict_aid _

@[simp] theorem Dmap_seq (t : ℝ) (f : Mor X Y) (g : Mor Y Z) :
    Dmap t (f ≫ₐ g) = Dmap t f ≫ₐ Dmap t g :=
  Mor.Sends.restrict_seq _ _

@[simp] theorem Dmap_add (t : ℝ) (f g : Mor X Y) :
    Dmap t (f + g) = Dmap t f + Dmap t g := by
  apply (D t Y).incl_monic.cancel.mp
  rw [Mor.add_seq, Dmap_incl, Dmap_incl, Dmap_incl, Mor.seq_add]

theorem Dmap_monic (t : ℝ) {f : Mor X Y} (hf : f.Monic) : (Dmap t f).Monic :=
  Mor.Monic.of_seq (g := (D t Y).incl) (by rw [Dmap_incl]; exact (D t X).incl_monic.seq hf)

theorem Dmap_epic_iff (t : ℝ) (f : Mor X Y) :
    (Dmap t f).Epic ↔ f.push (D t X) = D t Y := by
  rw [Mor.epic_iff_range, ← (D t Y).incl_monic.push_injective.eq_iff]
  rw [← Mor.range_seq, Dmap_incl, Mor.range_seq, Mor.push_top, Sb.range_incl, Sb.range_incl]

theorem Dmap_epic (t : ℝ) {f : Mor X Y} (hf : f.Epic) : (Dmap t f).Epic :=
  (Dmap_epic_iff _ _).mpr (push_D t hf)

/-- Depth image functor. -/
@[expose] def Dfun (t : ℝ) : AF C C where
  obj X := (D t X).obj
  map := Dmap t
  map_aid := Dmap_aid t
  map_seq := Dmap_seq t
  map_add := Dmap_add t

/-- Shorten by taking quotient by depth annihilator. -/
abbrev DK (t : ℝ) (X : C) : C := (K t X).quot

/-- Map induced on quotients by depth annihilators. -/
def DKmap (t : ℝ) (f : Mor X Y) : Mor (DK t X) (DK t Y) :=
  (sends_K t f).onQuot

@[simp] theorem proj_DKmap (t : ℝ) (f : Mor X Y) :
    (K t X).proj ≫ₐ DKmap t f = f ≫ₐ (K t Y).proj :=
  Mor.Sends.proj_onQuot _

@[simp] theorem proj_DKmap_apply (t : ℝ) (f : Mor X Y) (x) :
    DKmap t f ((K t X).proj x) = (K t Y).proj (f x) :=
  Mor.Sends.proj_onQuot_apply _ _

@[simp] theorem DKmap_aid (t : ℝ) (X : C) : DKmap t (aid X) = aid _ :=
  Mor.Sends.onQuot_aid _

@[simp] theorem DKmap_seq (t : ℝ) (f : Mor X Y) (g : Mor Y Z) :
    DKmap t (f ≫ₐ g) = DKmap t f ≫ₐ DKmap t g :=
  Mor.Sends.onQuot_seq _ _

@[simp] theorem DKmap_add (t : ℝ) (f g : Mor X Y) :
    DKmap t (f + g) = DKmap t f + DKmap t g := by
  apply (K t X).proj_epic.cancel.mp
  rw [Mor.seq_add, proj_DKmap, proj_DKmap, proj_DKmap, Mor.add_seq]

theorem DKmap_epic (t : ℝ) {f : Mor X Y} (hf : f.Epic) : (DKmap t f).Epic :=
  Mor.Epic.of_seq (f := (K t X).proj) (by rw [proj_DKmap]; exact hf.seq (K t Y).proj_epic)

theorem DKmap_monic_iff (t : ℝ) (f : Mor X Y) :
    (DKmap t f).Monic ↔ f.pull (K t Y) = K t X := by
  rw [Mor.monic_iff_ker, ← (K t X).proj_epic.pull_injective.eq_iff]
  rw [← Mor.ker_seq, proj_DKmap, Mor.ker_seq, Mor.pull_bot, Sb.ker_proj, Sb.ker_proj]

theorem DKmap_monic (t : ℝ) {f : Mor X Y} (hf : f.Monic) : (DKmap t f).Monic :=
  (DKmap_monic_iff _ _).mpr (pull_K t hf)

/-- Quotient by annihilator functor. -/
@[expose] def DKfun (t : ℝ) : AF C C where
  obj X := DK t X
  map := DKmap t
  map_aid := DKmap_aid t
  map_seq := DKmap_seq t
  map_add := DKmap_add t

end OAI.NumberTheory.Langlands.Depths
