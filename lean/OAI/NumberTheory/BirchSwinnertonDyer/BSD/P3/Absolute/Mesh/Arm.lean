module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Absolute.Paint
import Mathlib.Data.Rat.Encodable

/-!
# Corners and spectators

Some interpolation laws on unbounded strips / quadrant corners, by
orthant exhaustion. The kernels commute with spectator cuts.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits

namespace BSD.P3.Absolute
open Radial SharedCat
open scoped Classical ENNReal
universe v u
variable {I : Type}

namespace Mesh
open Shape
variable [Fintype I]
variable {C : Type u} [Category.{v} C] [Abelian C]
variable [SubobjectComplete C] [LengthInf C] {L : C}
variable [HasFilteredColimitsOfSize.{0,0} C] [AB5OfSize.{0,0} C]

variable (M : Mesh I L) {q r : Shape I} {Z Z' : Zone I} {x y : I → ℝ}
variable {e f : Edge I} {i j : I} {a b s t u δ : ℝ}
variable {A B : Band}

open FM

lemma paint_unite {Z'' : Zone I} {U : Subobject L}
    (cover : Z ≤ Z' ⊔ Z'') (h : M.paint Z' ≤ U) (k : M.paint Z'' ≤ U) : M.paint Z ≤ U :=
  (M.paint_mono cover).trans (M.paint_sup.le.trans (sup_le h k))

lemma paint_orthants {U : Subobject L} (x : I → ℝ)
    (h : ∀ y ≤ x, M.paint (Z ⊓ (rays y).zone) ≤ U) : M.paint Z ≤ U :=
  M.orthants_below x fun y l => by rw [← paint_zone, ← paint_inf]; exact h y l

lemma front_paint (hi : i ∈ q.active) (l : q.lo i = A.lo) :
    M.box (q.front i A.pos) = M.box q ⊓ M.paint (A.cut (ax i)) := by
  rw [← paint_zone, ← paint_zone, zone_front hi, l, paint_inf]
  rfl

/-- On a corner the kernel starts high (marked triangle). -/
theorem corner_high (he : q.Lit e)
    (hs : s ≤ q.lo e.i + q.lo e.j + a) :
    M.box q ⊓ M.K e a ≤ M.paint (high e.pair s) := by
  let D := {r : ℚ // 0 < (r : ℝ) ∧ (r : ℝ) < a}
  let Z (r : D) :=
    (q.back e.i r.1).zone ⊔ (q.back e.j (a-r.1)).zone
  refine M.paint_test (Option.elim · q.zone Z) ?_ ?_
  · rintro (_|r)
    · exact inf_le_left.trans M.paint_zone.ge
    · have m := M.mark he r.2.1 (sub_pos.mpr r.2.2)
      rw [add_sub_cancel] at m
      change _ ≤ M.paint (_ ⊔ _)
      rwa [paint_sup,paint_zone,paint_zone]
  · intro x h
    change s ≤ x e.i + x e.j
    by_contra! g
    have lo := Shape.lo_le (show x ∈ q.zone from h none)
    obtain ⟨r,l,k⟩ := exists_rat_btwn (show
      x e.i - q.lo e.i < q.lo e.j + a - x e.j by linarith)
    have d : 0 < (r : ℝ) ∧ (r : ℝ) < a := by constructor <;> linarith [lo e.i,lo e.j]
    have h : x ∈ Z ⟨r,d⟩ := h (some ⟨r,d⟩)
    rcases h with h|h
    · have : q.lo e.i + r ≤ x e.i := (mem_zone_set.mp h).1
      linarith
    · have : q.lo e.j + (a-r) ≤ x e.j := (mem_zone_set.mp h).1
      linarith

/-- Arm cut out by the pair-total lower bound and two lower bounds on endpoints. -/
def arm (e : Edge I) (A : Band) (s t : ℝ) :=
  high e.pair s ⊓ (high (ax e.i) A.lo ⊓ high (ax e.j) t)

omit [Fintype I] in
lemma mem_arm :
    x ∈ arm e A s t ↔ s ≤ x e.i + x e.j ∧ A.lo ≤ x e.i ∧ t ≤ x e.j :=
  Iff.rfl

/-- Target for interpolation with pair-total lower bound s. -/
def landing (e : Edge I) (A : Band) (s : ℝ) :=
  M.K e A.width ⊔ M.paint (A.cut (ax e.i) ⊓ high e.pair s)

/-- Interpolation on an arm whenever the kernel in the corner starts high. -/
theorem arm_corner (hs : s ≤ A.lo + t + A.width) :
    M.paint (arm e A s t) ≤
      M.K e A.width ⊔ M.paint (A.cut (ax e.i) ⊓ arm e A s t) := by
  refine M.paint_orthants 0 ?_
  intro y _
  let q := rays fun i => if i = e.i then A.lo else if i = e.j then t else y i
  have hi : q.lo e.i = A.lo := _root_.ite_eq_left rfl
  have hj : q.lo e.j = t := by simp [q,e.ne.symm]
  have sub : arm e A s t ⊓ (rays y).zone ≤ q.zone := by
    rintro x ⟨⟨_,xi,xj⟩,xy⟩
    apply mem_rays.mpr
    intro i
    dsimp only
    split
    · subst i; exact xi
    split
    · subst i; exact xj
    exact xy i
  have k : M.box q ⊓ M.K e A.width ≤ M.paint (arm e A s t) := by
    rw [arm,paint_inf]
    refine le_inf (M.corner_high lit_rays (by rwa [hi,hj]))
      (inf_le_left.trans (M.box_paint fun x hx => ?_))
    exact ⟨hi ▸ Shape.lo_le hx e.i,hj ▸ Shape.lo_le hx e.j⟩
  refine (le_inf (((M.paint_mono sub).trans M.paint_zone.le).trans
    (M.interp lit_rays A.pos (e := e)).symm.cover)
    (M.paint_mono inf_le_left)).trans ?_
  rw [sup_inf_assoc_of_le _ k, M.front_paint (by trivial) hi, M.paint_inf]
  exact sup_le_sup inf_le_right (inf_le_inf inf_le_right le_rfl)

omit [Fintype I] in
private def setStart (x : I → ℝ) (i : I) (a : ℝ) := rays (Function.update x i a)

private lemma le_setStart {x : I → ℝ} (h : Z ≤ high (ax i) a) :
    Z ⊓ (rays x).zone ≤ (setStart x i a).zone :=
  fun y hy => mem_rays.mpr fun j => by
    rw [Function.update_apply]
    split
    · subst j; exact h hy.1
    · exact hy.2 j

/-- Interpolation with no pair-total constraint on the leaf ray. -/
lemma interp_ray (e : Edge I) (A : Band) :
    M.paint (high (ax e.i) A.lo) ≤ M.K e A.width ⊔ M.paint (A.cut (ax e.i)) := by
  refine M.paint_orthants 0 fun y _ => ?_
  let q := setStart y e.i A.lo
  refine (((M.paint_mono (le_setStart le_rfl)).trans M.paint_zone.le).trans
    (M.interp (q := q) (e := e) lit_rays A.pos).symm.cover).trans
      (sup_le_sup inf_le_right ?_)
  rw [M.front_paint (A := A) (by trivial) (by simp [q,setStart])]
  exact inf_le_right

/-- Kernel is disjoint from a leaf strip. -/
theorem strip_disjoint (e : Edge I) (A : Band) :
    Disjoint (M.paint (A.cut (ax e.i))) (M.K e A.width) := by
  refine disjoint_iff_inf_le.mpr (M.orthants fun y => ?_)
  let q := setStart y e.i A.lo
  rw [inf_right_comm,← paint_zone,← paint_inf]
  have sq := ((M.paint_mono (le_setStart (show A.cut (ax e.i) ≤ high (ax e.i) A.lo
    from fun _ h => h.1) (x := y))).trans M.paint_zone.le)
  refine le_trans (le_inf ?_ (le_inf (inf_le_left.trans sq) inf_le_right))
    (M.interp (q := q) (e := e) lit_rays A.pos).disjoint.le_bot
  rw [M.front_paint (A := A) (by trivial) (by simp [q,setStart])]
  exact inf_le_left.trans (le_inf sq (M.paint_mono inf_le_left))

/-- Kernels are stable under spectator cutoffs. -/
theorem K_cut (h : e.Away i) (hb : 0 < b) (a) :
    (M.K e b).push (M.cuts.P (high (ax i) a)) ≤ M.K e b := by
  let Z := high (ax i) a
  let P := (M.K e b).pull (M.cuts.P Z)
  rw [Subobject.push_le_iff_le_pull]
  refine M.orthants_below (fun _ => a-1) fun x hx => ?_
  let q := rays x
  let A : Band := ⟨x e.i,b,hb⟩
  let T := M.paint (A.cut (ax e.i))
  suffices g : M.box q ≤ M.K e b ⊓ P ⊔ T by
    refine ((inf_comm ..).le.trans (inf_le_inf g le_rfl)).trans ?_
    rw [sup_inf_assoc_of_le _ inf_le_left,
      (show Disjoint T (M.K e b) from M.strip_disjoint e A).eq_bot,sup_bot_eq]
    exact inf_le_right
  have small {r : Shape I} (l : r.Lit e) (lo : r.lo e.i = A.lo)
      (k : M.paint r.zone ⊓ M.K e b ≤ P) :
      M.box r ≤ M.K e b ⊓ P ⊔ T := by
    rw [paint_zone] at k
    refine (M.interp l A.pos).symm.cover.trans
      (sup_le_sup (le_inf inf_le_right k) ?_)
    rw [M.front_paint l.1 lo]
    exact inf_le_right
  have d : 0 < a - q.lo i := sub_pos.mpr ((hx i).trans_lt (sub_lt_self _ zero_lt_one))
  refine (M.split (i := i) (q := q) trivial d).cover.trans (sup_le ?_ ?_)
  · refine small (lit_rays.front h _) (by rw [lo_front]; rfl) ?_
    rw [zone_front (by trivial), add_sub_cancel]
    apply FM.le_iff.mpr
    intro u hu
    apply (mem_pull ..).mpr
    have z : u ∈ M.paint Zᶜ :=
      mem_of_le (M.paint_mono (by exact fun _ k => k.2.2)) (mem_inf.mp hu).1
    rw [M.cut_zero.mpr z]
    exact (M.K e b).zero_mem
  · refine small (by rw [Lit, active_back (by trivial)]; exact lit_rays)
      (by rw [lo,back_ne h.1.symm]; rfl) ?_
    rw [zone_back (by trivial) d.le, add_sub_cancel]
    apply FM.le_iff.mpr
    intro u hu
    apply (mem_pull ..).mpr
    have z : u ∈ M.paint Z :=
      mem_of_le (M.paint_mono inf_le_right) (mem_inf.mp hu).1
    rw [M.cut_fixed.mpr z]
    exact (mem_inf.mp hu).2

/-- Spectator wing. Retain only the spectator spans. -/
def wing (e : Edge I) (q : Shape I) :=
  (Finset.univ.filter e.Away).inf fun i => (q i).cut (ax i)

lemma mem_wing : x ∈ wing e q ↔ ∀ i, e.Away i → x i ∈ q i := by simp [wing]

lemma wing_contains : q.zone ≤ wing e q :=
  fun _ h => mem_wing.mpr fun i _ => h i

theorem K_wing (e : Edge I) (hb : 0 < b) (q) :
    (M.K e b).push (M.cuts.P (wing e q)) ≤ M.K e b := by
  let S Z := (M.K e b).push (M.cuts.P Z) ≤ M.K e b
  have meet {Z Z'} (h : S Z) (k : S Z') : S (Z ⊓ Z') := by
    unfold S
    rw [← M.cuts.comp, Subobject.push_comp]
    exact (Subobject.push_mono _ h).trans k
  have neg {Z} (h : S Z) : S Zᶜ := by
    unfold S; rw [M.cuts.compl]
    apply FM.le_iff.mpr
    intro u hu
    obtain ⟨x,hx,rfl⟩ := (mem_push ..).mp hu
    rw [ap_sub,ap_id]
    exact (M.K e b).sub_mem hx (mem_of_le h ((mem_push ..).mpr ⟨_,hx,rfl⟩))
  suffices h : ∀ s : Finset I, (∀ i ∈ s, e.Away i) →
      S (s.inf fun i => (q i).cut (ax i)) from
    h _ (fun _ hi => (Finset.mem_filter.mp hi).2)
  intro s
  induction s using Finset.induction with
  | empty => simp [S,M.cuts.top,Subobject.push_id]
  | @insert i s _ ih =>
    intro h
    rw [Finset.inf_insert]
    refine meet ?_ (ih fun j hj => h j (Finset.mem_insert_of_mem hj))
    have hs : ∀ t, S (high (ax i) t) := M.K_cut (h i (Finset.mem_insert_self ..)) hb
    cases q i with
    | ray _ => exact hs _
    | seg A => exact meet (hs _) (neg (hs _))

/-- Detect support by spectator cutdowns. -/
lemma wing_test {U : Subobject L} (e : Edge I)
    (h : ∀ q : Shape I, q.Short → U.push (M.cuts.P (wing e q)) ≤ M.paint Z) :
    U ≤ M.paint Z := by
  apply M.le_paint.mpr
  intro q k d
  apply FM.le_iff.mpr
  intro u hu
  have pos : ap (M.cuts.P (wing e q)) u ∈ M.off q :=
    mem_of_le ((h q k).trans (M.paint_le k d)) ((mem_push ..).mpr ⟨u,hu,rfl⟩)
  have neg : u - ap (M.cuts.P (wing e q)) u ∈ M.off q :=
    mem_of_le ((M.paint_mono (compl_le_compl wing_contains)).trans M.paint_zone_compl.le)
      (split_diff (M.paint_compl _) u)
  simpa using (M.off q).add_mem neg pos

end Mesh
end BSD.P3.Absolute

end OAI.NumberTheory.BirchSwinnertonDyer
