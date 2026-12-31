module

public import OAI.NumberTheory.Langlands.ED.BoxBasic
public import OAI.NumberTheory.Langlands.ED.Comparison
import OAI.NumberTheory.Langlands.ED.Width.WidthCone

/-! # Comparing products -/

public section

namespace OAI.NumberTheory.Langlands.ED

open CategoryTheory.Langlands

open Matrix

universe u

variable {d e d' e' : Type} [Fintype d] [Fintype e] [Fintype d'] [Fintype e']
variable {D : Set (Width d)} {E : Set (Width e)} {D' : Set (Width d')} {E' : Set (Width e')}

/-- Mapping a completion into an upper target. -/
theorem completed_pull {L : Matrix d e GaussRat}
    (he : Upper E) (h : ∀ W ∈ D, W.pull L ∈ E) :
    ∀ W ∈ completed D, W.pull L ∈ E := by
  rintro W (hw | ⟨V,hv,p⟩)
  · exact h W hw
  · have eq : W.pull L = (W-V).pull L + V.pull L := by rw [← Width.add_pull, sub_add_cancel]
    rw [eq, add_comm]
    exact he.add (h V hv) (p.nonneg.pull L)

theorem joint_completed_left (he : Upper E) :
    joint (completed D) E = joint D E := by
  refine Set.Subset.antisymm ?_ (joint_mono subset_completed (fun _ => id))
  change completed _ ⊆ completed _
  conv_rhs => rw [← completed_completed]
  apply completed_mono
  rintro _ ⟨W,(h | ⟨W',h,p⟩),V,k,rfl⟩
  · exact sum_mem_joint h k
  · obtain ⟨V',k',q⟩ := he.down k
    right
    exact ⟨_,sum_mem_split h k',by rw [← Width.sum_sub]; exact p.sum q⟩

theorem joint_pull
    {L : Matrix d d' GaussRat} {M : Matrix e e' GaussRat}
    (hd' : Upper D') (he' : Upper E')
    (hl : ∀ W ∈ D, W.pull L ∈ D') (hm : ∀ V ∈ E, V.pull M ∈ E') :
    ∀ W ∈ joint D E, W.pull (fromBlocks L 0 0 M) ∈ joint D' E' := by
  apply completed_pull (hd'.joint he')
  rintro _ ⟨W,hw,V,hv,rfl⟩
  rw [Width.sum_pull_fromBlocks]
  exact sum_mem_joint (hl _ hw) (hm _ hv)

variable [Division] [Division.Laws] [PencilExtension.{u}]
variable {C C' : Ac} {F : Ac.{u}} {R : Target F}

theorem IsBox.subst {A : Diagram d' C} {B : Diagram e' C'}
    {P : BiAF C C' F} {Y : Diagram (d' ⊕ e') F}
    (hy : IsBox R P D' E' A B Y)
    (hr : R.Effective) (hd : IsDomain D) (he : IsDomain E)
    (hd' : Upper D') (he' : Upper E')
    {L : Matrix d d' GaussRat} {M : Matrix e e' GaussRat}
    (hl : ∀ W ∈ D, W.pull L ∈ D') (hm : ∀ V ∈ E, V.pull M ∈ E') :
    IsBox R P D E (A.subst L) (B.subst M) (Y.subst (fromBlocks L 0 0 M)) where
  pencil := PencilExtension.subst hr hy.pencil (hd.joint he) (joint_pull hd' he' hl hm)
  splits := by
    apply Splitting.build (fun W hw V hv =>
      hy.splitting.isoAt (hl W hw) (hm V hv) (Width.sum_pull_fromBlocks W V L M))
    intro W W' V V' hw hw' hv hv' f g
    exact hy.splitting.fitsAt (hl W hw) (hl W' hw') (hm V hv) (hm V' hv')
      (Width.sum_pull_fromBlocks W V L M) (Width.sum_pull_fromBlocks W' V' L M)
      _ _ (Division.box_pull L M f g)

theorem Compares.box {A : Diagram d C} {A' : Diagram d' C}
    {B : Diagram e C'} {B' : Diagram e' C'}
    {P : BiAF C C' F} {X : Diagram (d ⊕ e) F} {Y : Diagram (d' ⊕ e') F}
    {L : Matrix d d' GaussRat} {M : Matrix e e' GaussRat}
    (h : Compares D A D' A' L) (k : Compares E B E' B' M)
    (hx : IsBox R P D E A B X) (hy : IsBox R P D' E' A' B' Y)
    (hr : R.Effective) (hd : IsDomain D) (he : IsDomain E)
    (hd' : Upper D') (he' : Upper E') :
    Compares (joint D E) X (joint D' E') Y (fromBlocks L 0 0 M) where
  mem := joint_pull hd' he' h.mem k.mem
  iso := (hx.congr h.iso k.iso).unique (hy.subst hr hd he hd' he' h.mem k.mem) hr hd he

theorem IsBox.swap [SemTensor F]
    {A : Diagram d F} {B : Diagram e F}
    {X : Diagram (d ⊕ e) F} {Y : Diagram (e ⊕ d) F}
    (hx : IsBox R (tensorBi F) D E A B X)
    (hy : IsBox R (tensorBi F) E D B A Y)
    (hr : R.Effective) (hd : Upper D) (he : Upper E) :
    Compares (joint D E) X (joint E D) Y (markMatrix Sum.swap) := by
  have m : ∀ U ∈ joint D E, U.pull (markMatrix Sum.swap) ∈ joint E D := by
    apply completed_pull (he.joint hd)
    rintro _ ⟨_,hw,_,hv,rfl⟩
    rw [sum_swap]
    exact sum_mem_joint hv hw
  refine ⟨m, ?_⟩
  apply isoOn_joint hr hd.domain he.domain hx.pencil
    (PencilExtension.subst hr hy.pencil (hd.joint he).domain m)
    (fun W hw V hv => ((hx.splitting.iso hw hv).trans (tBraid _ _)).trans
      (hy.splitting.isoAt hv hw (sum_swap W V)).symm)
  intro W W' V V' hw hw' hv hv' f g
  exact Fits.trans
    ((hx.splitting.fits hw hw' hv hv' f g).trans (tBraid_nat _ _))
    (hy.splitting.fitsAt hv hv' hw hw' (sum_swap W V) (sum_swap W' V') g f
      (Division.box_swap f g)).symm

end OAI.NumberTheory.Langlands.ED
