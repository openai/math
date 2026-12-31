module

public import OAI.NumberTheory.Langlands.DepthCuts

/-!
# The two truncations at depth `t`

Largest subobject killed, and largest quotient killed.
-/

public section

noncomputable section

namespace OAI.NumberTheory.Langlands.Depths

open scoped Ac

variable {C : Ac} [Abel C] [Depths C] {X Y Z : C}

/-- Map on depth annihilators. -/
def Kmap (t : ℝ) (f : Mor X Y) : Mor (K t X).obj (K t Y).obj :=
  (sends_K t f).restrict

@[simp] theorem Kmap_incl (t : ℝ) (f : Mor X Y) :
    Kmap t f ≫ₐ (K t Y).incl = (K t X).incl ≫ₐ f :=
  Mor.Sends.restrict_incl _

@[simp] theorem Kmap_incl_apply (t : ℝ) (f : Mor X Y) (x) :
    (K t Y).incl (Kmap t f x) = f ((K t X).incl x) :=
  Mor.Sends.restrict_incl_apply _ _

@[simp] theorem Kmap_aid (t : ℝ) (X : C) : Kmap t (aid X) = aid _ :=
  Mor.Sends.restrict_aid _

@[simp] theorem Kmap_seq (t : ℝ) (f : Mor X Y) (g : Mor Y Z) :
    Kmap t (f ≫ₐ g) = Kmap t f ≫ₐ Kmap t g :=
  Mor.Sends.restrict_seq _ _

@[simp] theorem Kmap_add (t : ℝ) (f g : Mor X Y) :
    Kmap t (f + g) = Kmap t f + Kmap t g := by
  apply (K t Y).incl_monic.cancel.mp
  rw [Mor.add_seq, Kmap_incl, Kmap_incl, Kmap_incl, Mor.seq_add]

theorem Kmap_monic (t : ℝ) {f : Mor X Y} (hf : f.Monic) : (Kmap t f).Monic :=
  Mor.Monic.of_seq (g := (K t Y).incl) (by rw [Kmap_incl]; exact (K t X).incl_monic.seq hf)

theorem Kmap_epic_iff (t : ℝ) (f : Mor X Y) :
    (Kmap t f).Epic ↔ f.push (K t X) = K t Y := by
  rw [Mor.epic_iff_range, ← (K t Y).incl_monic.push_injective.eq_iff]
  rw [← Mor.range_seq, Kmap_incl, Mor.range_seq, Mor.push_top, Sb.range_incl, Sb.range_incl]

theorem Kmap_exact (t : ℝ) {f : Mor X Y} {g : Mor Y Z}
    (h : ExactA f g) (hf : f.Monic) : ExactA (Kmap t f) (Kmap t g) := by
  rw [ExactA.iff_range, ← (K t Y).incl_monic.push_injective.eq_iff]
  rw [← Mor.range_seq, Kmap_incl, Mor.range_seq, Sb.range_incl]
  rw [← (K t Z).incl_monic.ker_seq, Kmap_incl, Mor.ker_seq, Mor.push_pull, Sb.range_incl]
  rw [← pull_K t hf, Mor.push_pull, h.range, inf_comm]

/-- Annihilator as additive functor. -/
@[expose] def Kfun (t : ℝ) : AF C C where
  obj X := (K t X).obj
  map := Kmap t
  map_aid := Kmap_aid t
  map_seq := Kmap_seq t
  map_add := Kmap_add t

theorem K_leftExact (t : ℝ) : (Kfun (C := C) t).LeftExact := by
  intro _ _ _ _ _ h hf
  exact ⟨Kmap_exact t h hf, Kmap_monic t hf⟩

/-- Map on depth quotients. -/
def Tmap (t : ℝ) (f : Mor X Y) : Mor (T t X) (T t Y) :=
  (sends_D t f).onQuot

@[simp] theorem proj_Tmap (t : ℝ) (f : Mor X Y) :
    (D t X).proj ≫ₐ Tmap t f = f ≫ₐ (D t Y).proj :=
  Mor.Sends.proj_onQuot _

@[simp] theorem proj_Tmap_apply (t : ℝ) (f : Mor X Y) (x) :
    Tmap t f ((D t X).proj x) = (D t Y).proj (f x) :=
  Mor.Sends.proj_onQuot_apply _ _

@[simp] theorem Tmap_aid (t : ℝ) (X : C) : Tmap t (aid X) = aid _ :=
  Mor.Sends.onQuot_aid _

@[simp] theorem Tmap_seq (t : ℝ) (f : Mor X Y) (g : Mor Y Z) :
    Tmap t (f ≫ₐ g) = Tmap t f ≫ₐ Tmap t g :=
  Mor.Sends.onQuot_seq _ _

@[simp] theorem Tmap_add (t : ℝ) (f g : Mor X Y) :
    Tmap t (f + g) = Tmap t f + Tmap t g := by
  apply (D t X).proj_epic.cancel.mp
  rw [Mor.seq_add, proj_Tmap, proj_Tmap, proj_Tmap, Mor.add_seq]

theorem Tmap_epic (t : ℝ) {f : Mor X Y} (hf : f.Epic) : (Tmap t f).Epic :=
  Mor.Epic.of_seq (f := (D t X).proj) (by rw [proj_Tmap]; exact hf.seq (D t Y).proj_epic)

theorem Tmap_monic_iff (t : ℝ) (f : Mor X Y) :
    (Tmap t f).Monic ↔ f.pull (D t Y) = D t X := by
  rw [Mor.monic_iff_ker, ← (D t X).proj_epic.pull_injective.eq_iff]
  rw [← Mor.ker_seq, proj_Tmap, Mor.ker_seq, Mor.pull_bot, Sb.ker_proj, Sb.ker_proj]

theorem Tmap_exact (t : ℝ) {f : Mor X Y} {g : Mor Y Z}
    (h : ExactA f g) (hg : g.Epic) : ExactA (Tmap t f) (Tmap t g) := by
  rw [ExactA.iff_range, ← (D t Y).proj_epic.pull_injective.eq_iff]
  rw [← Mor.ker_seq, proj_Tmap, Mor.ker_seq, Sb.ker_proj]
  rw [← (D t X).proj_epic.range_seq, proj_Tmap, Mor.range_seq, Mor.pull_push, Sb.ker_proj]
  rw [← push_D t hg, Mor.pull_push, h.range, sup_comm]

/-- Quotient as additive functor. -/
@[expose] def Tfun (t : ℝ) : AF C C where
  obj X := T t X
  map := Tmap t
  map_aid := Tmap_aid t
  map_seq := Tmap_seq t
  map_add := Tmap_add t

theorem T_rightExact (t : ℝ) : (Tfun (C := C) t).RightExact := by
  intro _ _ _ _ _ h hg
  exact ⟨Tmap_exact t h hg, Tmap_epic t hg⟩

end OAI.NumberTheory.Langlands.Depths
