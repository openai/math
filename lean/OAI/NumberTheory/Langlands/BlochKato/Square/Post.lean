module

public import OAI.Analysis.Langlands.Age.Profile
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Slots.Triangle
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Cylinder
public import OAI.NumberTheory.Langlands.BlochKato.Section.DivSys

/-!
# Packet pair notation
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.Square

open Section ArithmeticIntersections.Packet

variable {G ι : Type} [TopologicalSpace G] [MeasurableSpace G]

variable (G ι) in
/-- Charts for the two axes, on distinct wires.
`false` = horizontal, `true` = vertical. -/
@[ext]
structure Post where
  get : Bool → Chart G ι
  ne : (get false).wire ≠ (get true).wire

namespace Post

open Analysis.Langlands

variable (P : Post G ι) (i : Bool) (X : Bool → MP G ι) (g : Sym)

/-- Horizonal chart. -/
abbrev h := P.get false
/-- Vertical chart. -/
abbrev v := P.get true

theorem wire_ne : (P.get i).wire ≠ (P.get (!i)).wire := by
  cases i
  · exact P.ne
  · exact P.ne.symm

def wires : Set Wire := Set.range fun i => (P.get i).wire

def pair (L R : Chart G ι) (hLR : L.wire ≠ R.wire) : Post G ι where
  get i := if i then R else L
  ne := hLR

def cut : Post G ι := ⟨fun i => (P.get i).cut (X i), P.ne⟩
def swap : Post G ι := ⟨fun i => P.get (!i), P.ne.symm⟩

def reindex {κ : Type} (σ : ι → κ) : Post G κ :=
  ⟨fun i => (P.get i).reindex σ, P.ne⟩

instance : MulAction Sym (Post G ι) where
  smul g p := ⟨fun i => g • p.get i, fun e => p.ne (MulAction.injective g e)⟩
  one_smul _ := rfl
  mul_smul _ _ _ := rfl

@[simp] theorem get_false_pair (L R : Chart G ι) (hLR) : (pair L R hLR).get false = L := rfl
@[simp] theorem get_true_pair (L R : Chart G ι) (hLR) : (pair L R hLR).get true = R := rfl
@[simp] theorem pair_eta : pair P.h P.v P.ne = P := by
  exact Post.ext (funext (by rintro (_|_) <;> rfl))

@[simp] theorem get_cut : (P.cut X).get i = (P.get i).cut (X i) := rfl
@[simp] theorem get_swap : P.swap.get i = P.get (!i) := rfl
@[simp] theorem get_smul : (g • P).get i = g • P.get i := rfl
@[simp] theorem get_reindex {κ : Type} (σ : ι → κ) :
    (P.reindex σ).get i = (P.get i).reindex σ := rfl

@[simp] theorem cut_zero : P.cut 0 = P := Post.ext (funext fun _ => Chart.cut_zero _)

theorem cut_cut (X Y) : (P.cut X).cut Y = P.cut (X + Y) :=
  Post.ext (funext fun _ => Chart.cut_cut ..)

@[simp] theorem swap_swap : P.swap.swap = P := by
  exact Post.ext (funext (by simp))

theorem smul_cut : g • P.cut X = (g • P).cut X := rfl
theorem smul_swap : g • P.swap = (g • P).swap := rfl
theorem smul_reindex {κ : Type} (σ : ι → κ) : g • P.reindex σ = (g • P).reindex σ := rfl

@[simp] theorem wires_cut : (P.cut X).wires = P.wires := rfl

theorem wire_mem : (P.get i).wire ∈ P.wires := ⟨i, rfl⟩

theorem supports : Supports P.wires P := by
  intro g hg
  refine Post.ext (funext fun i => ?_)
  exact (P.get i).supports g (by rintro _ rfl; exact hg _ (P.wire_mem i))

section

variable {S : PP Mat} (A : Slots G ι S)

/-- Packet-pair object as an interval. -/
def box := A.box P.h P.v

/-- Cylinder from one side. -/
def cyl (i : Bool) (x : Cut S) : Cut S :=
  (A.obj (P.get i)).cyl (A.obj (P.get (!i))) x

def slot (i : Bool) (Y : MP G ι) : Cut S :=
  P.cyl A i (A.slot (P.get i) Y)

/-- Denominator of a simultaneous cut on the two axes. -/
def kernel (X : Bool → MP G ι) : Cut S :=
  ((P.cut X).box A).lo

end

variable [Group G] [IsTopologicalGroup G] [CompactSpace G] [BorelSpace G]

def w : Width := fun i => (P.get i).width

@[simp] theorem w_smul : (g • P).w = P.w := rfl
@[simp] theorem w_swap : P.swap.w i = P.w (!i) := rfl

/-- Both widths positive. -/
def Pos : Prop := ∀ i, 0 < P.w i

variable {S : PP Mat} (A : Slots G ι S)

/-- Triangle. P9 orientation, `f` takes relative time = horizontal × vertical⁻¹;
thus arguments to P1's `tri` are **vertical cut first**. -/
def tri (f : Profile G) : Cut S := A.tri P.v P.h f

/-- Triangle for an age (possibly not compact), by truncation.
As with `toProfile`, treats negative parts as zero. -/
def triAge (f : Age G) : Cut S :=
  Cut.span fun n : ℕ => P.tri A (f.trunc n).toProfile

end Post

end OAI.NumberTheory.Langlands.BlochKato.Square
