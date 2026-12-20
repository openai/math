module

public import OAI.NumberTheory.BSD.C06.Lex.Round
public import OAI.NumberTheory.BSD.AG.Widths.Restrict

/-!
# Affine substitutions of widths

`c : WidthAffine I J` has a matrix `c.A` for substituting J marks into
I, and an offset `c.T` in J widths. On valid widths, the operation is

    c.wt W = pullW c.A W + c.T

On arbitrary width matrices it has some flexibility for the sake of
definitional equalities. (Any such choice will work for functor
precomposition if it respects rounding.)

Constructors:

* `id`, `trans`, `shift`.
* `linear` with `wt := pullW A` (requires `RoundSubst A`, e.g.
  `ha.roundSubst di hs.1` when I has only divided axes).
* `ofSubst` for an arbitrary `GoodSubst`.
* `plus`, `affine`, `rename`, `incl`, `proj`.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD

/-- Affine change of widths with specified action on arbitrary matrices. -/
structure WidthAffine (I J : Scope) where
  A : Width
  T : Width
  subst : GoodSubst A
  shape : A.On I J
  valid : GoodWidthIn J T
  wt : Width → Width
  wt_eq : ∀ {W}, GoodWidthIn I W → wt W = pullW A W + T
  round : ∀ W, roundWidth J (wt W) = pullW A (roundWidth I W) + T

namespace WidthAffine

variable {I J K : Scope} {A T W : Width}

theorem pull_valid (c : WidthAffine I J) (h : GoodWidthIn I W) :
    GoodWidthIn J (pullW c.A W) :=
  h.pullW c.subst c.shape.2

theorem wt_valid (c : WidthAffine I J) (h : GoodWidthIn I W) :
    GoodWidthIn J (c.wt W) := by
  rw [c.wt_eq h]
  exact (c.pull_valid h).add c.valid

theorem wt_zero (c : WidthAffine I J) : c.wt 0 = c.T := by
  rw [c.wt_eq .zero, pullW_zero, zero_add]

theorem wt_round (c : WidthAffine I J) (W : Width) :
    c.wt (roundWidth I W) = roundWidth J (c.wt W) := by
  rw [c.wt_eq (good_roundWidth _ _), c.round]

theorem wt_add (c : WidthAffine I J) {V : Width} (h : GoodWidthIn I W) (g : GoodWidthIn I V) :
    c.wt (W + V) = c.wt W + pullW c.A V := by
  rw [c.wt_eq (h.add g), pullW_add, c.wt_eq h, add_right_comm]

theorem wt_sub (c : WidthAffine I J) {V : Width} (h : GoodWidthIn I W) (g : GoodWidthIn I V) :
    c.wt W - c.wt V = pullW c.A (W - V) := by
  rw [c.wt_eq h, c.wt_eq g, pullW_sub, add_sub_add_right_eq_sub]

@[ext] theorem ext {c d : WidthAffine I J} (h : c.A = d.A) (g : ∀ W, c.wt W = d.wt W) :
    c = d := by
  have : c.T = d.T := by rw [← wt_zero, ← wt_zero, g]
  cases c; cases d; cases h; cases this; cases funext g; rfl

@[implicit_reducible] def id (I : Scope) : WidthAffine I I where
  A := projW I
  T := 0
  subst := .proj
  shape := FMat.In.proj
  valid := .zero
  wt W := W
  wt_eq h := by rw [h.2.pullW_proj, add_zero]
  round W := by rw [(good_roundWidth I W).2.pullW_proj, add_zero]

@[simp] theorem id_A (I : Scope) : (id I).A = projW I := rfl

@[simp] theorem id_T (I : Scope) : (id I).T = 0 := rfl

@[simp] theorem id_wt (I : Scope) (W : Width) : (id I).wt W = W := rfl

@[implicit_reducible] def trans (c : WidthAffine I J) (d : WidthAffine J K) : WidthAffine I K where
  A := c.A * d.A
  T := pullW d.A c.T + d.T
  subst := c.subst.mul d.subst
  shape := c.shape.mul d.shape
  valid := (d.pull_valid c.valid).add d.valid
  wt W := d.wt (c.wt W)
  wt_eq h := by rw [d.wt_eq (c.wt_valid h), c.wt_eq h, pullW_add, pullW_pullW, add_assoc]
  round W := by rw [d.round, c.round, pullW_add, pullW_pullW, add_assoc]

@[simp] theorem trans_A (c : WidthAffine I J) (d : WidthAffine J K) :
    (c.trans d).A = c.A * d.A := rfl

@[simp] theorem trans_T (c : WidthAffine I J) (d : WidthAffine J K) :
    (c.trans d).T = pullW d.A c.T + d.T := rfl

@[simp] theorem trans_wt (c : WidthAffine I J) (d : WidthAffine J K) (W : Width) :
    (c.trans d).wt W = d.wt (c.wt W) := rfl

@[simp] theorem id_trans (c : WidthAffine I J) : (id I).trans c = c :=
  ext c.shape.1.proj_mul (fun _ => rfl)

@[simp] theorem trans_id (c : WidthAffine I J) : c.trans (id J) = c :=
  ext c.shape.2.mul_proj (fun _ => rfl)

theorem trans_assoc {L : Scope} (c : WidthAffine I J) (d : WidthAffine J K) (e : WidthAffine K L) :
    (c.trans d).trans e = c.trans (d.trans e) :=
  ext (mul_assoc ..) (fun _ => rfl)

@[implicit_reducible] def plus (c : WidthAffine I J) (ht : GoodWidthIn J T) : WidthAffine I J where
  A := c.A
  T := c.T + T
  subst := c.subst
  shape := c.shape
  valid := c.valid.add ht
  wt W := c.wt W + T
  wt_eq h := by rw [c.wt_eq h, add_assoc]
  round W := by rw [roundWidth_add _ ht, c.round, add_assoc]

@[simp] theorem plus_A (c : WidthAffine I J) (ht : GoodWidthIn J T) :
    (c.plus ht).A = c.A := rfl

@[simp] theorem plus_T (c : WidthAffine I J) (ht : GoodWidthIn J T) :
    (c.plus ht).T = c.T + T := rfl

@[simp] theorem plus_wt (c : WidthAffine I J) (ht : GoodWidthIn J T) (W : Width) :
    (c.plus ht).wt W = c.wt W + T := rfl

@[implicit_reducible] def shift (ht : GoodWidthIn I T) : WidthAffine I I where
  A := projW I
  T := T
  subst := .proj
  shape := FMat.In.proj
  valid := ht
  wt W := W + T
  wt_eq h := by rw [h.2.pullW_proj]
  round W := by rw [roundWidth_add _ ht, (good_roundWidth I W).2.pullW_proj]

@[simp] theorem shift_A (ht : GoodWidthIn I T) :
    (shift ht).A = projW I := rfl

@[simp] theorem shift_T (ht : GoodWidthIn I T) :
    (shift ht).T = T := rfl

@[simp] theorem shift_wt (ht : GoodWidthIn I T) (W : Width) :
    (shift ht).wt W = W + T := rfl

theorem trans_shift (c : WidthAffine I J) (ht : GoodWidthIn J T) :
    c.trans (shift ht) = c.plus ht :=
  ext c.shape.2.mul_proj (fun _ => rfl)

theorem shift_trans_shift {U : Width} (ht : GoodWidthIn I T) (hu : GoodWidthIn I U) :
    (shift ht).trans (shift hu) = shift (ht.add hu) :=
  ext (FMat.proj_mul_self _) (fun _ => add_assoc ..)

theorem shift_zero : shift (GoodWidthIn.zero (J := I)) = id I :=
  ext rfl add_zero

@[implicit_reducible] def linear (ha : RoundSubst A) (hs : A.On I J) : WidthAffine I J where
  A := A
  T := 0
  subst := ha.toGoodSubst
  shape := hs
  valid := .zero
  wt := pullW A
  wt_eq _ := (add_zero _).symm
  round _ := by rw [roundWidth_pullW ha hs, add_zero]

@[simp] theorem linear_A (ha : RoundSubst A) (hs : A.On I J) :
    (linear ha hs).A = A := rfl

@[simp] theorem linear_T (ha : RoundSubst A) (hs : A.On I J) :
    (linear ha hs).T = 0 := rfl

@[simp] theorem linear_wt (ha : RoundSubst A) (hs : A.On I J)
    (W : Width) :
    (linear ha hs).wt W = pullW A W := rfl

@[implicit_reducible] def affine (ha : RoundSubst A) (hs : A.On I J) (ht : GoodWidthIn J T) :
    WidthAffine I J where
  A := A
  T := T
  subst := ha.toGoodSubst
  shape := hs
  valid := ht
  wt W := pullW A W + T
  wt_eq _ := rfl
  round _ := by rw [roundWidth_add _ ht, roundWidth_pullW ha hs]

@[simp] theorem affine_A (ha : RoundSubst A) (hs : A.On I J) (ht : GoodWidthIn J T) :
    (affine ha hs ht).A = A := rfl

@[simp] theorem affine_T (ha : RoundSubst A) (hs : A.On I J) (ht : GoodWidthIn J T) :
    (affine ha hs ht).T = T := rfl

@[simp] theorem affine_wt (ha : RoundSubst A) (hs : A.On I J) (ht : GoodWidthIn J T)
    (W : Width) :
    (affine ha hs ht).wt W = pullW A W + T := rfl

@[implicit_reducible] def ofSubst (ha : GoodSubst A) (hs : A.On I J) : WidthAffine I J where
  A := A
  T := 0
  subst := ha
  shape := hs
  valid := .zero
  wt W := pullW A (roundWidth I W)
  wt_eq h := by rw [h.roundWidth_eq, add_zero]
  round W := by rw [((good_roundWidth I W).pullW ha hs.2).roundWidth_eq, add_zero]

@[simp] theorem ofSubst_A (ha : GoodSubst A) (hs : A.On I J) :
    (ofSubst ha hs).A = A := rfl

@[simp] theorem ofSubst_T (ha : GoodSubst A) (hs : A.On I J) :
    (ofSubst ha hs).T = 0 := rfl

@[simp] theorem ofSubst_wt (ha : GoodSubst A) (hs : A.On I J)
    (W : Width) :
    (ofSubst ha hs).wt W = pullW A (roundWidth I W) := rfl

@[implicit_reducible] def ofAffine (ha : GoodSubst A) (hs : A.On I J) (ht : GoodWidthIn J T) :
    WidthAffine I J where
  A := A
  T := T
  subst := ha
  shape := hs
  valid := ht
  wt W := pullW A (roundWidth I W) + T
  wt_eq h := by rw [h.roundWidth_eq]
  round W := by rw [roundWidth_add _ ht, ((good_roundWidth I W).pullW ha hs.2).roundWidth_eq]

@[simp] theorem ofAffine_A (ha : GoodSubst A) (hs : A.On I J) (ht : GoodWidthIn J T) :
    (ofAffine ha hs ht).A = A := rfl

@[simp] theorem ofAffine_T (ha : GoodSubst A) (hs : A.On I J) (ht : GoodWidthIn J T) :
    (ofAffine ha hs ht).T = T := rfl

@[simp] theorem ofAffine_wt (ha : GoodSubst A) (hs : A.On I J) (ht : GoodWidthIn J T)
    (W : Width) :
    (ofAffine ha hs ht).wt W = pullW A (roundWidth I W) + T := rfl

variable {f : Axis → Axis}

@[implicit_reducible] def rename (h : Renames I f) : WidthAffine I (I.image f) :=
  linear h.roundSubst ⟨.graph, graphW_cols ..⟩

@[simp] theorem rename_A (h : Renames I f) :
    (rename h).A = graphW I f := rfl

@[simp] theorem rename_T (h : Renames I f) :
    (rename h).T = 0 := rfl

@[simp] theorem rename_wt (h : Renames I f)
    (W : Width) :
    (rename h).wt W = pullW (graphW I f) W := rfl

@[implicit_reducible] def incl (h : I ⊆ J) : WidthAffine I J :=
  linear (.proj (I := I)) ⟨FMat.In.proj.1, FMat.In.proj.2.mono h⟩

@[simp] theorem incl_A (h : I ⊆ J) :
    (incl h).A = projW I := rfl

@[simp] theorem incl_T (h : I ⊆ J) :
    (incl h).T = 0 := rfl

@[simp] theorem incl_wt (h : I ⊆ J)
    (W : Width) :
    (incl h).wt W = pullW (projW I) W := rfl

@[implicit_reducible] def proj (h : I ⊆ J) : WidthAffine J I :=
  linear (.proj (I := I)) ⟨FMat.In.proj.1.mono h, FMat.In.proj.2⟩

@[simp] theorem proj_A (h : I ⊆ J) :
    (proj h).A = projW I := rfl

@[simp] theorem proj_T (h : I ⊆ J) :
    (proj h).T = 0 := rfl

@[simp] theorem proj_wt (h : I ⊆ J)
    (W : Width) :
    (proj h).wt W = pullW (projW I) W := rfl

end WidthAffine
end OAI.NumberTheory.BSD
