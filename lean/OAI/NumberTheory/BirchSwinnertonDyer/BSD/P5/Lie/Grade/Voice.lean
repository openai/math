module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.SampleFrames.Cut.Interstice

/-!
# Fully arithmetic frames

A frame is tuned if one rational fixture realizes it. For the mixed
external tensor product, tuning persists (disjoint supports).

-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Lie.Grade
open _root_.CategoryTheory CategoryTheory Module Common P4 Log Lambda Graph P6.SampleFrames Cut
open scoped _root_.Matrix ComplexConjugate

variable {R : P2.Realization}
variable {X Y : Raw R.A}
variable {ι κ : Type} [Fintype ι] [Fintype κ]
local notation "U" => Raw.unit R.A

structure Voice (f : Frame X ι) where
  tuning : Fixture ι (U).rational X.rational
  col (v i) : (BC v).map (tuning.col i) = (fixture f v).col i

def Tuned (f : Frame X ι) : Prop := Nonempty (Voice f)

namespace Voice

variable {f : Frame X ι} (t : Voice f)

lemma reads (v) : t.tuning.image (BC v) = fixture f v :=
  Fixture.col_unique (t.col v)

lemma arch (i) : (t.tuning.col i).toReal = f.arch.col i :=
  t.col none i

lemma fin (p i) : (t.tuning.col i).toFinite p = (f.fin p).col i :=
  t.col (some p) i

def mono (t : Voice f) [Subsingleton ι] (i : ι) : (U).rational ≅ X.rational where
  hom := t.tuning.col i
  inv := t.tuning.row i
  hom_inv_id := t.tuning.col_row_self i
  inv_hom_id := by
    let _ : Unique ι := ⟨⟨i⟩, fun _ => Subsingleton.elim ..⟩
    exact (Fintype.sum_unique (fun j => t.tuning.row j ≫ t.tuning.col j)).symm.trans
      t.tuning.total

end Voice

namespace Tuned

def rename {𝓐 : Type*} [Category* 𝓐] [Preadditive 𝓐] {V W : 𝓐}
    (e : κ ≃ ι) (f : Fixture ι V W) : Fixture κ V W where
  col j := f.col (e j)
  row j := f.row (e j)
  col_row_self _ := f.col_row_self _
  col_row_ne h := f.col_row_ne (e.injective.ne h)
  total := (e.sum_comp _).trans f.total

lemma along {f : Frame X ι} {g : Frame Y κ} {e : ι ≃ κ}
    (tf : Tuned f) (b : Bridge f g e) : Tuned g := by
  obtain ⟨t⟩ := tf
  refine ⟨⟨(rename e.symm t.tuning).post b.iso, fun v j => ?_⟩⟩
  change (BC v).map (t.tuning.col (e.symm j) ≫ b.iso.hom) = _
  rw [Functor.map_comp, t.col, b.col, Equiv.apply_symm_apply]

end Tuned

section Tensor

variable [R.World] {s t : Set ℝ}
local notation "M" => R.paletteAQ.live

lemma Voice.col_over (f : Canvas X ι s) (u : Voice f.frame) (i) :
    (u.tuning.col i).over (M s) := by
  have h : (u.tuning.col i).toReal.over (R.paletteReal.live s) := by
    rw [u.arch]
    exact f.supp.acol i
  exact fun x y => R.mem_aqSupport.mpr (h x y)

lemma Voice.row_over (f : Canvas X ι s) (u : Voice f.frame) (i) :
    (u.tuning.row i).over (M s) := by
  have h : ((u.tuning.image (BC none)).row i).over (R.paletteReal.live s) := by
    rw [u.reads]
    exact f.supp.arow i
  exact fun x y => R.mem_aqSupport.mpr (h x y)

lemma Tuned.tensor (f : Canvas X ι s) (g : Canvas Y κ t) (h : Disjoint s t)
    (tf : Tuned f.frame) (tg : Tuned g.frame) : Tuned (f.tensor g h) := by
  obtain ⟨u⟩ := tf
  obtain ⟨v⟩ := tg
  have k q : ∀ x ∈ R.palette.live q, R.W.aAQ x ∈ M q := fun _ => R.aAQ_mem_aqSupport.mpr
  refine ⟨⟨((Joint.unit _ _).push _ (k s) (k t)).fixture
    ((f.joint g h).push _ (k s) (k t)) (Canvas.cross M h)
    u.tuning v.tuning (u.col_over f) (v.col_over g) (u.row_over f) (v.row_over g), ?_⟩⟩
  rintro w ⟨i,j⟩
  apply Proj.Hom.ext_matrix
  funext ⟨x,y⟩ z
  refine (map_mul (enter R w) ((u.tuning.col i).matrix x z) ((v.tuning.col j).matrix y z)).trans ?_
  change ((BC w).map (u.tuning.col i)).matrix x z * ((BC w).map (v.tuning.col j)).matrix y z = _
  rw [u.col, v.col]
  cases w <;> rfl

end Tensor

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Lie.Grade
