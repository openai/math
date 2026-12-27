module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Patch.Space.Transfer
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Patch.Tensor

/-!
# Unary lattice modification

We show that any such modification inherits the window structure.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open BSD.SharedCat Function
open scoped BSD.SharedCat.Cut

namespace BSD.P3.Patch

universe u v w z
variable {C : Type} [Preorder C]
variable {T : Type} [AddCommGroup T] [Preorder T] [IsOrderedAddMonoid T]
variable {I : Type}

namespace Space

variable {X : Space.{u} C T} {Y : Space.{v} C T} {Z : Space.{w} C T}
variable {N : Net I T}

variable {ι : Type*} {V : ι → Space C T} {a : Cut T}

/-- Product of completions back to completion of product. -/
def uncompPi (V : ι → Space C T) (a) :
    Map (pi (fun i => (V i).compAt a)) ((pi V).compAt a) :=
  (compPi V a).inverse (bijective_compPi ..)

@[simp] theorem compPi_uncompPi (x) : compPi V a (uncompPi V a x) = x :=
  Map.apply_inverse ..
@[simp] theorem uncompPi_compPi (x) : uncompPi V a (compPi V a x) = x :=
  Map.inverse_apply ..

theorem bijective_uncompPi (V : ι → Space C T) (a) : Bijective (uncompPi V a) :=
  Map.bijective_inverse ..

theorem degree_uncompPi (V : ι → Space C T) (a) : (uncompPi V a).Degree 0 :=
  (degree_compPi V a).inverse_zero _

theorem stable_uncompPi (V : ι → Space C T) (a) : (uncompPi V a).Stable :=
  .of_bijective (degree_uncompPi ..) (bijective_uncompPi ..)

theorem compPi_op (g x) :
    compPi V a ((stable_uncompPi V a).op g x) = g (compPi V a x) := by
  obtain ⟨x, rfl⟩ := (bijective_uncompPi V a).2 x
  rw [Map.Stable.op_apply, compPi_uncompPi, compPi_uncompPi]

namespace WAct

variable {R : Type*} [Semiring R] (w : WAct X a R)

def arr (ι : Type*) : WAct (X.arr ι) a R where
  act := (stable_uncompPi _ a).op.comp (((X.compAt a).arrEnd ι).comp w.act)
  degree r := (stable_uncompPi _ a).degree_op ((w.degree r).arr _)

theorem respects_proj (p : ι) : (w.arr ι).Respects w (proj p) :=
  fun r x => congrArg (proj p) (compPi_op ((w.act r).arr ι) x)

theorem Duration.arr {r b} (h : w.Duration r b) (ι : Type*) :
    (w.arr ι).Duration r b :=
  (Map.HasDuration.arr h ι).op (stable_uncompPi _ a)

end WAct

namespace Win

variable (u : Win N X) (v : Win N Y)

def arr (ι : Type*) : Win N (X.arr ι) where
  w i := (u.w i).arr ι
  dur i := (u.dur i).arr (u.w i) ι
  joint i j := by
    apply (u.joint i j).reflect_many ((u.w i).respects_proj) ((u.w j).respects_proj)
    intro n m x y h
    apply (bijective_slotPi ..).1
    exact pi_ext fun p => by simpa using h p
  box := u.box.arr ι

theorem respects_proj (p : ι) : (u.arr ι).Respects u (proj p) :=
  fun i => (u.w i).respects_proj p

theorem respects_arr (f : Map X (Y.arr ι)) :
    u.Respects (v.arr ι) f ↔ u.RespectsArr v f := by
  refine ⟨fun h p => (v.respects_proj p).comp h, ?_⟩
  intro h i r x
  apply (bijective_compPi ..).1; apply pi_ext; intro p
  rw [proj_compPi, proj_compPi, v.respects_proj p i r]
  simpa only [Map.compAt_comp, Map.comp_apply] using h p i r x

theorem respects_single (p : ι) : u.Respects (u.arr ι) (single (fun _ => X) p) := by
  rw [respects_arr]
  intro q
  by_cases h : q = p
  · subst q
    convert u.respects_id using 1
    exact Map.ext (proj_single (V := fun _ => X) p)
  · convert u.respects_zero u using 1
    exact Map.ext (proj_single_of_ne (V := fun _ => X) h)

variable {q : N.P.L} {k : ℕ}

theorem link_comm (i j : I) (k r) : WComm ((u.desk i).link k) ((u.w j).act r) := by
  by_cases h : i = j
  · subst j
    exact .same (Map.ext ((u.desk i).respects_link k r))
  · apply WComm.of_shift (n := k) (u.box.pair h)
    have he : (X.compAt (N.c i)).shift (k • N.c i) * (u.desk i).link k =
        (u.w i).act (N.P.z ^ k) := Map.ext ((u.desk i).shift_link k)
    rw [he]
    exact u.joint i j _ _

theorem scalar_comm (i j : I) (h : N.P.Fits q k) (r) :
    WComm ((u.desk i).scalar h) ((u.w j).act r) :=
  ((u.link_comm i j k r).inverse _).mul (u.joint i j _ _)

variable {s : Type} [Fintype s] {A : Matrix s s N.P.L}

/-- Cleared lattice operator on completion of array. -/
def matrix (i) (h : N.P.Clears A k) : (X.arr s).WOp (N.c i) :=
  (stable_uncompPi _ _).op ((u.desk i).cleared h)

theorem compPi_matrix (i) (h : N.P.Clears A k) (x) :
    compPi _ _ (u.matrix i h x) = (u.desk i).cleared h (compPi _ _ x) :=
  compPi_op ..

end Win

theorem sum_single_compAt [Fintype ι] (x : (pi V).compAt a) :
    ∑ p, (single V p).compAt a ((proj p).compAt a x) = x := by
  have he : ∑ p, (single V p).comp (proj p) = Map.id _ :=
    Map.ext fun _ => by simp [Map.sum_apply, sum_single]
  have hh := Map.congr_fun (congrArg (compAdd a) he) x
  simpa [Map.sum_apply, Map.compAt_comp] using hh

namespace Win

variable (u : Win N X)

theorem cross_arr [Fintype ι] (j : I) (r) {f : WMap Y (X.arr ι) a} {g : Y.WOp (N.c j)}
    (hf : ∀ p, WCross (((proj p).compAt a).comp f) g ((u.w j).act r)) :
    WCross f g (((u.arr ι).w j).act r) := by
  have he : f = ∑ p : ι, ((single _ p).compAt a).comp (((proj p).compAt a).comp f) :=
    Map.ext fun x => by rw [Map.sum_apply]; exact (sum_single_compAt (f x)).symm
  rw [he]
  exact WCross.sum fun p _ =>
    (WCross.compAt (u.respects_single p j r) a).comp (hf p)

variable {s : Type} [Fintype s] {A : Matrix s s N.P.L} {k : ℕ}

theorem matrix_comm (i j) (h : N.P.Clears A k) (r) :
    WComm (u.matrix i h) (((u.arr s).w j).act r) := by
  apply WCross.comm
  apply u.cross_arr
  intro p
  have he : ((proj p).compAt _).comp (u.matrix i h) =
      ∑ q, ((u.desk i).scalar (h p q)).comp ((proj q).compAt _) := by
    ext x
    rw [Map.comp_apply, ← proj_compPi, compPi_matrix, Desk.proj_cleared, Map.sum_apply]
    rfl
  rw [he]
  exact WCross.sum fun q _ =>
    (u.scalar_comm i j _ r).cross.comp (WCross.compAt (u.respects_proj q j r) _)

end Win

namespace IsPatch

variable [Finite I] {u : Win N X} {v : Win N Y}
variable {s : Type} [Fintype s] [DecidableEq s] {B : Grid I N.P s}
variable {k : I → ℕ} {η : Map Y (X.arr s)} (p : IsPatch u B k η)

def sigma (i) : WMap Y (X.arr s) (N.c i) :=
  (uncompPi _ _).comp (p.norm i)

theorem compPi_sigma (i y) : compPi _ _ (p.sigma i y) = p.norm i y := compPi_uncompPi _

variable {i : I} (hi : B.Unary i) (hk : ∀ j, j ≠ i → k j = 0)
include hi hk

theorem transfer : Transfer (u.arr s) i η (N.cost k)
    (p.sigma i) (u.matrix i (p.clears i)) where
  degree := p.degree
  bijective := (bijective_uncompPi ..).comp (p.bijective_norm hi hk)
  factor y := by
    apply (bijective_compPi ..).1
    rw [Win.compPi_matrix, compPi_sigma, cleared_norm]
  back := by
    classical
    obtain ⟨l, hl⟩ := hi.inv.clear
    have hoff : N.off {i} k = 0 := N.off_eq_zero (by simpa)
    refine ⟨k i + l, p.back hl, ?_⟩
    have he : N.cost (k + Pi.single i l) = (k i + l) • N.c i := by
      rw [Net.cost_add, Net.cost_single, ← N.one_add_off i, hoff, add_zero, add_nsmul]
    rw [← he]
    exact ⟨Map.ext (p.apply_back hl), Map.ext (p.back_apply hl)⟩
  comm _ _ := u.matrix_comm i _ (p.clears i) _

theorem transfer_respects :
    (p.transfer hi hk).win.RespectsArr u η :=
  (Win.respects_arr ..).mp (p.transfer hi hk).respects

include p in
theorem unary_win : ∃ v : Win N Y, v.RespectsArr u η :=
  ⟨_, p.transfer_respects hi hk⟩

theorem cross_sigma (h : v.RespectsArr u η) (j r) :
    WCross (p.sigma i) ((v.w j).act r) (((u.arr s).w j).act r) := by
  rw [p.unique_win h (p.transfer_respects hi hk)]
  exact (p.transfer hi hk).cross ((p.transfer hi hk).comm j r)

theorem cross_norm (h : v.RespectsArr u η) (q j r) :
    WCross ((proj (V := fun _ : s => X.compAt (N.c i)) q).comp (p.norm i))
      ((v.w j).act r) ((u.w j).act r) := by
  have he : (proj q).comp (p.norm i) =
      ((proj q).compAt (N.c i)).comp (p.sigma i) :=
    by ext y; rw [Map.comp_apply, Map.comp_apply, ← proj_compPi, compPi_sigma]
  rw [he]
  exact (WCross.compAt (u.respects_proj q j r) _).comp (p.cross_sigma hi hk h j r)

omit hi hk in
theorem one_win (p : IsPatch u 1 0 η) : ∃ v : Win N Y, v.RespectsArr u η := by
  cases isEmpty_or_nonempty I with
  | inl hi => exact ⟨⟨isEmptyElim, isEmptyElim, isEmptyElim, isEmptyElim⟩, fun _ => isEmptyElim⟩
  | inr h =>
    obtain ⟨i⟩ := h
    exact p.unary_win (i := i) .one (fun _ _ => rfl)

end IsPatch
end Space
end BSD.P3.Patch

end OAI.NumberTheory.BirchSwinnertonDyer
