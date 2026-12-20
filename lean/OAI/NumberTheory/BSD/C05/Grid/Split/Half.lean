module

public import OAI.NumberTheory.BSD.C05.Grid.Diag.Freeze
public import OAI.NumberTheory.BSD.C05.Grid.Split.Swap
public import OAI.NumberTheory.BSD.C05.Grid.Split.Good

/-!
# Looking at sections on half a split

`d.splitLeft s g V`: the diagram obtained by taking sections on faces
joined with a fixed right face, widths joined with a fixed right width.
Only the left axes are active in the result. Similarly `splitRight` (with
the same orientation in the joins).

Later, these turn out to be grids whenever the fixed face is tiny
(and the splitting is orthogonal, with fullness on orthogonal faces).

We also introduce synonyms `sres` and `sop` to avoid subtype bookkeeping
on sections.
-/

@[expose] public noncomputable section

open OAI.NumberTheory.ShaFiniteness OAI.NumberTheory.ShaFiniteness.Stage

namespace OAI.NumberTheory.BSD.C05

variable {M : MarkAlg}
variable {ι κ σ : Bool → Type} [∀ b, Finite (ι b)] [∀ b, Finite (κ b)] [∀ b, Finite (σ b)]
variable {C : Stage}

namespace Rep

variable (d : GDiag M ι C)
variable {f g j : DFace ι}

/-- Restriction on sections (without subtype). -/
def sres (h : f ≤ g) (W) : d.sect f W ⟶ₒ d.sect g W :=
  d.sections.res (f := ⟨f,trivial⟩) (g := ⟨g,trivial⟩) h W

/-- Label action on sections (without subtype). -/
def sop (f : DFace ι) (a : FLbl M ι) : GOp (d.sect f) (d.sect f) :=
  d.sections.op ⟨f,trivial⟩ a

@[simp] theorem sres_refl (f) (W) :
    d.sres (f := f) le_rfl W = (d.sect f W).id :=
  d.sections.res_refl ⟨f,trivial⟩ W

theorem sres_trans (h : f ≤ g) (k : g ≤ j) (W) :
    d.sres (h.trans k) W = d.sres k W ∘ₒ d.sres h W :=
  d.sections.res_trans (f := ⟨f,trivial⟩) (g := ⟨g,trivial⟩) (j := ⟨j,trivial⟩) h k W

theorem sres_sres (h : f ≤ g) (k : g ≤ j) (W) (x) :
    d.sres k W (d.sres h W x) = d.sres (h.trans k) W x :=
  DFunLike.congr_fun (d.sres_trans h k W).symm x

@[simp] theorem deg_sop (f) (a) : (d.sop f a).deg = a.deg := rfl

@[simp] theorem sop_one (f) : d.sop f 1 = 1 :=
  d.sections.op_one ⟨f,trivial⟩

theorem sop_mul (f) (a b) : d.sop f (a * b) = d.sop f a * d.sop f b :=
  d.sections.op_mul ⟨f,trivial⟩ a b

theorem sop_mul' (f) (a b) : d.sop f (a * b) = d.sop f b * d.sop f a :=
  d.sections.op_mul' ⟨f,trivial⟩ a b

theorem sop_commute (f) (a b) : Commute (d.sop f a) (d.sop f b) :=
  d.sections.op_commute ⟨f,trivial⟩ a b

theorem sres_sop (h : f ≤ g) (a) (U V) :
    d.sres h V ∘ₒ (d.sop f a).run U V = (d.sop g a).run U V ∘ₒ d.sres h U :=
  d.sections.res_op (f := ⟨f,trivial⟩) (g := ⟨g,trivial⟩) h a U V

theorem sres_sop_apply (h : f ≤ g) (a) (U V) (x) :
    d.sres h V ((d.sop f a).run U V x) = (d.sop g a).run U V (d.sres h U x) :=
  DFunLike.congr_fun (d.sres_sop h a U V) x

theorem eval_sres (h : f ≤ g) (p : PCFace ι) (k : g ≤ p.val) (W) :
    d.seval p k W ∘ₒ d.sres h W = d.seval p (h.trans k) W :=
  d.eval_res (f := ⟨f,trivial⟩) (g := ⟨g,trivial⟩) h p k W

theorem eval_sres_apply (h : f ≤ g) (p : PCFace ι) (k : g ≤ p.val) (W) (x) :
    d.seval p k W (d.sres h W x) = d.seval p (h.trans k) W x :=
  DFunLike.congr_fun (d.eval_sres h p k W) x

theorem eval_sop (a) (p : PCFace ι) (h : f ≤ p.val) (U V) :
    d.seval p h V ∘ₒ (d.sop f a).run U V =
      (d.op p a).run U V ∘ₒ d.seval p h U :=
  d.eval_op ⟨f,trivial⟩ a p h U V

theorem eval_sop_apply (a) (p : PCFace ι) (h : f ≤ p.val) (U V) (x) :
    d.seval p h V ((d.sop f a).run U V x) =
      (d.op p a).run U V (d.seval p h U x) :=
  DFunLike.congr_fun (d.eval_sop a p h U V) x

end Rep

namespace DIso

variable (s : DSplit ι κ σ)

@[implicit_reducible] def frameLeft (g : DFace κ) (V : DWidth κ) :
    Reframe (DFace.Tiny (ι := ι)) (fun _ : DFace σ => True) :=
  s.frame g V (fun _ _ => trivial)

@[implicit_reducible] def frameRight (f : DFace ι) (U : DWidth ι) :
    Reframe (DFace.Tiny (ι := κ)) (fun _ : DFace σ => True) where
  emb := s.right
  face g := ⟨s.joinFace f g.val, trivial⟩
  width := s.joinWidth U
  width_add := s.joinWidth_add_right U
  mono := fun _ _ h => s.joinFace_mono le_rfl h

theorem swap_frameLeft (f : DFace ι) (U : DWidth ι) :
    s.swap.frameLeft f U = s.frameRight f U := by
  refine Reframe.ext s.swap_left ?_ ?_
  · funext g
    exact Subtype.ext (s.swap_joinFace _ _)
  · funext V
    exact s.swap_joinWidth _ _

end DIso

namespace Rep

variable (d : GDiag M σ C) (s : DSplit ι κ σ)

/-- Section diagram frozen on right, restricted to tiny faces on left. -/
@[implicit_reducible] def splitLeft (g : DFace κ) (V : DWidth κ) : GDiag M ι C :=
  d.sections.reframe (s.frameLeft g V)

/-- Section diagram frozen on left, restricted to tiny faces on right. -/
@[implicit_reducible] def splitRight (f : DFace ι) (U : DWidth ι) : GDiag M κ C :=
  d.sections.reframe (s.frameRight f U)

theorem splitLeft_swap (f : DFace ι) (U : DWidth ι) :
    d.splitLeft s.swap f U = d.splitRight s f U := by
  rw [splitLeft, s.swap_frameLeft, splitRight]

theorem splitRight_swap (g : DFace κ) (V : DWidth κ) :
    d.splitRight s.swap g V = d.splitLeft s g V := by
  rw [← splitLeft_swap, s.swap_swap]

section
variable (g : DFace κ) (V : DWidth κ)

theorem cell_splitLeft (f : PCFace ι) (U) :
    (d.splitLeft s g V).cell f U = d.sect (s.joinFace f.val g) (s.joinWidth U V) := rfl

theorem res_splitLeft {f f' : PCFace ι} (h : f ≤ f') (U) :
    (d.splitLeft s g V).res h U =
      d.sres (s.joinFace_mono (show f.val ≤ f'.val from h) (le_refl g)) (s.joinWidth U V) :=
  d.sections.res_reframe (s.frameLeft g V) h U

theorem op_run_splitLeft (f : PCFace ι) (a) (U U') :
    ((d.splitLeft s g V).op f a).run U U' =
      (d.sop (s.joinFace f.val g) (a.lift s.left)).run (s.joinWidth U V) (s.joinWidth U' V) :=
  d.sections.op_run_reframe (s.frameLeft g V) f a U U'

end

section
variable (f : DFace ι) (U : DWidth ι)

theorem cell_splitRight (g : PCFace κ) (V) :
    (d.splitRight s f U).cell g V = d.sect (s.joinFace f g.val) (s.joinWidth U V) := rfl

theorem res_splitRight {g g' : PCFace κ} (h : g ≤ g') (V) :
    (d.splitRight s f U).res h V =
      d.sres (s.joinFace_mono (le_refl f) (show g.val ≤ g'.val from h)) (s.joinWidth U V) :=
  d.sections.res_reframe (s.frameRight f U) h V

theorem op_run_splitRight (g : PCFace κ) (a) (V V') :
    ((d.splitRight s f U).op g a).run V V' =
      (d.sop (s.joinFace f g.val) (a.lift s.right)).run (s.joinWidth U V) (s.joinWidth U V') :=
  d.sections.op_run_reframe (s.frameRight f U) g a V V'

end

theorem splitLeft_eq_freeze {p : DFace κ} (hp : p.Point) (V : DWidth κ) :
    d.splitLeft s p V = d.sections.tiny.freeze s hp V := rfl

/-- Comparison with freezing, for a point on the right. -/
def HasSections.splitLeftIso {d : GDiag M σ C} (hd : d.HasSections)
    (s : DSplit ι κ σ) {p : DFace κ} (hp : p.Point) (V : DWidth κ) :
    d.splitLeft s p V ≅ᵣ d.freeze s hp V :=
  hd.pcIso.pre ((s.freeze hp V).shape M)

end Rep
end OAI.NumberTheory.BSD.C05
