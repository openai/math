module
public import OAI.NumberTheory.BSD.RADCOM.C07.C.Cable.Hom
public import OAI.NumberTheory.BSD.RADCOM.C07.C.Variation.Net
public import OAI.NumberTheory.BSD.RADCOM.Cat.Stack.Canon
import OAI.NumberTheory.BSD.RADCOM.Pencil.Stack.Basic
import OAI.NumberTheory.BSD.RADCOM.Pencil.Values
import OAI.NumberTheory.BSD.RADCOM.Cat.Stack.Mat
import OAI.NumberTheory.BSD.RADCOM.C07.C.Variation.Anchor
import OAI.NumberTheory.BSD.RADCOM.C07.C.Variation.Residual

/-!
# Variation for cable networks

All separation equations and kernel inclusions only need to
be checked at the starting width. Tolerates maps which themselves
have multiple components.
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Braid

open Sheet RankVar

variable {T : Tower} {C : Sheet} [C.Linear KB]

namespace Cable

/-- A chosen representation on the hull. -/
def pen (X : Cable T C) (S : Finset ℕ) (b : ℚ) : Pen T C :=
  (Classical.epsilon (X.Rep S b)).over (hull S b)

lemma pen_dom (X : Cable T C) (S b) : (X.pen S b).dom = hull S b := rfl

variable {X : Cable T C} {P : C.Ob → Prop} {S : Finset ℕ} {b : ℚ}

lemma Sound.rep_pen (h : X.Sound P S b) : X.Rep S b (X.pen S b) :=
  (Classical.epsilon_spec h.rep).over_hull

lemma Sound.imp {Q} (h : X.Sound P S b) (hp : ∀ ⦃A⦄, P A → Q A) : X.Sound Q S b :=
  ⟨h.rep, fun hc => hp (h.all hc)⟩

def charge [C.Tensor] (X : Cable T C) (ℓ : C.LocLen) (Y : Tests T C) (S : Finset ℕ) (b : ℚ) (c : Widths)
    (row : QRow ℕ) : ℝ :=
  ((X.pen S b).gram Y ℓ.obj (diag S c)).quad row.adj

end Cable

structure Circuit (T : Tower) (C : Sheet) (I E J : Type) where
  src : Cable T C
  tgt : J → Cable T C
  node : E → Cable T C
  aux : Cable T C
  f : I → J → Widths → C.Arr
  q : E → Widths → C.Arr
  r : Widths → C.Arr
  sep : I → Widths → C.Arr

namespace Circuit

variable {I E J : Type} (N : Circuit T C I E J)

structure Frame (P : C.Ob → Prop) (S : Finset ℕ) (b : ℚ) : Prop where
  color {i} : i ∈ S → color i = .E
  src : N.src.Sound P S b
  tgt (j) : (N.tgt j).Sound P S b
  node (e) : (N.node e).Sound P S b
  aux : N.aux.Sound P S b
  f (i j) : N.src.Hom (N.tgt j) b (N.f i j)
  q (e) : N.src.Epic (N.node e) b (N.q e)
  r : N.aux.Epic N.src b N.r
  sep (i) : N.aux.Hom N.src b (N.sep i)

structure Anchor (σ : I → Finset E) (c : Widths) : Prop where
  on_diag (i j) : N.f i j c ⊚ N.sep i c = N.f i j c ⊚ N.r c
  off_diag {i k} : i ≠ k → ∀ j,
    N.f i j c ⊚ N.sep k c = (N.aux.obj c).zero ((N.tgt j).obj c)
  factor {i e} : e ∈ σ i → ∀ j, (N.q e c).ker ≤ (N.f i j c).ker

def joint [Finite J] (i : I) (c : Widths) : C.Arr :=
  (stack fun j => (N.tgt j).obj c).lift (N.src.obj c) (fun j => N.f i j c)

end Circuit

section

variable {P Q : C.Ob → Prop} {X : Cable T C} {S : Finset ℕ} {b : ℚ} {F : Pen T C}
variable [T.Laws] [Pen.Laws]

theorem Cable.Sound.pen_sound (h : X.Sound P S b) (hr : X.Rep S b F) (hq : Pen.KClosed Q)
    (hp : ∀ ⦃A⦄, P A → Q A) : F.Sound Q := by
  refine hr.toFine.sound (hr.lex.all_of_cofinal hq hr.grid_subset
    (by rw [hr.supp]; exact grid_cofinal _ _) ?_)
  rintro _ ⟨_,hc,rfl⟩; rw [hr.obj hc]; exact hp (h.all hc)

variable {ℓ : C.LocLen} (hk : Pen.KClosed (fun A => ℓ.Local A.full))
  (hp : ∀ ⦃A⦄, P A → ℓ.Local A.full)
include hk hp

private theorem pen_good (h : X.Sound P S b) :
    Good ℓ S (hull S b) (X.pen S b) where
  toSound := h.pen_sound h.rep_pen hk hp
  supp := h.rep_pen.supp
  dom := rfl

private theorem stack_good {J : Type} [Finite J] {X : J → Cable T C}
    (h : ∀ j, (X j).Sound P S b) :
    Good ℓ S (hull S b) (Pen.stackPen S (hull S b) (fun j => (X j).pen S b)) where
  toEx := (Pen.stacked_stackPen ..).ex (fun j => (h j).rep_pen.ex) (hull_domain ..)
    (fun j => (h j).rep_pen.supp.symm) (fun _ => le_rfl)
  toLinear := (Pen.stacked_stackPen ..).linear (fun j => (h j).rep_pen.linear) (fun _ => le_rfl)
  nonempty := hull_nonempty ..
  all := fun {d} hd => hk.total (stack fun j => ((X j).pen S b).obj d) (fun j => (pen_good hk hp (h j)).all hd)
  supp := rfl
  dom := rfl

end

private lemma Cable.Hom.extend_pen [T.Laws] [Pen.Laws]
    {X Y : Cable T C} {b : ℚ} {f} (h : X.Hom Y b f)
    {P : C.Ob → Prop} {S} (hx : X.Sound P S b) (hy : Y.Sound P S b)
    {c} (hc : Above b c) :
    ∃ a, (X.pen S b).HomOn (Y.pen S b) a (hull S b) ∧
      ∀ A ∈ grid S b, a A = f (Braid.diagLift S c A) := by
  obtain ⟨a,h,e⟩ := h.extend hx.rep_pen hy.rep_pen hc
  rw [Pen.Hom, Cable.pen_dom, Cable.pen_dom, Set.inter_self] at h
  exact ⟨a,h,e⟩

namespace Circuit

variable {P : C.Ob → Prop} {S : Finset ℕ} {b : ℚ} {c : Widths}
  {I E J : Type} [Finite J] {N : Circuit T C I E J}

private lemma joint_factor (h : N.Frame P S b) (hc : Above b c)
    {σ} (ha : N.Anchor σ c) {i e} (he : e ∈ σ i) :
    (N.q e c).ker ≤ (N.joint i c).ker := by
  intro x hx
  obtain ⟨hx',-⟩ := Arr.mem_ker.mp hx
  refine Arr.mem_ker.mpr ⟨?_,?_⟩
  · rwa [joint, Stack.src_lift, ← ((h.q e).on hc).src]
  unfold joint
  apply (stack fun j => (N.tgt j).obj c).el_ext
  · exact (Stack.lift_on ..).apply_mem _
  · exact Cut.zero_mem _
  · intro j
    rw [map_zero, Stack.pr_lift_apply _ (fun j => (h.f i j).on hc)]
    exact (Arr.mem_ker.mp (ha.factor he j hx)).2

variable [T.Laws] [Pen.Laws] {ℓ : C.LocLen}
    (hk : Pen.KClosed (fun A => ℓ.Local A.full))
    (hp : ∀ ⦃A⦄, P A → ℓ.Local A.full)
    (h : N.Frame P S b) (hc : Above b c)
    {σ : I → Finset E} (ha : N.Anchor σ c)
include hk hp h hc ha

private lemma net :
    ∃ M : Net T C I E,
      M.S = S ∧ M.D = hull S b ∧ M.src = N.src.pen S b ∧
      (∀ e, M.node e = (N.node e).pen S b) ∧
      (∀ A ∈ grid S b, ∀ i, M.f i A = N.joint i (diagLift S c A)) ∧
      M.Valid ℓ σ := by
  choose f hf ef using fun i j => (h.f i j).extend_pen h.src (h.tgt j) hc
  choose q hq eq using fun e => (h.q e).toHom.extend_pen h.src (h.node e) hc
  obtain ⟨r,hr,er⟩ := h.r.toHom.extend_pen h.aux h.src hc
  choose sep hs es using fun i => (h.sep i).extend_pen h.aux h.src hc
  let M : Net T C I E := {
    S := S
    D := hull S b
    src := N.src.pen S b
    tgt := Pen.stackPen S (hull S b) (fun j => (N.tgt j).pen S b)
    node e := (N.node e).pen S b
    aux := N.aux.pen S b
    f i A := (stack fun j => ((N.tgt j).pen S b).obj A).lift
      ((N.src.pen S b).obj A) (fun j => f i j A)
    q := q
    r := r
    sep := sep
  }
  have hM : M.Frame ℓ := {
    color := h.color
    src := pen_good hk hp h.src
    tgt := stack_good hk hp h.tgt
    node e := pen_good hk hp (h.node e)
    aux := pen_good hk hp h.aux
    f i := (Pen.stacked_stackPen ..).homOn_lift (hf i)
    q := hq
    r := hr
    sep := hs
  }
  have tgt (A) (hA : A ∈ grid S b) (j) :
      ((N.tgt j).pen S b).obj A = (N.tgt j).obj (diagLift S c A) := by
    simpa only [diag_diagLift hA] using (h.tgt j).rep_pen.obj (hc.diagLift hA)
  have m (A) (hA : A ∈ grid S b) (i) :
      M.f i A = N.joint i (diagLift S c A) := by
    have src := h.src.rep_pen.obj (hc.diagLift hA)
    rw [diag_diagLift hA] at src
    simp only [M, src, ef _ _ A hA, tgt A hA, joint]
  refine ⟨M,rfl,rfl,rfl,fun _ => rfl,m,hM.valid ?_ (hc.mem_hull S) ?_⟩
  · change ∀ A ∈ hull S b, ∃ u ∈ hull S b, _
    rintro _ ⟨-,u,hu,hle⟩
    refine ⟨u,grid_subset_hull hu,hle,⟨?_,?_⟩⟩
    · intro e
      change (q e u).Epi
      rw [eq e _ hu]
      exact (h.q e).epi (hc.diagLift hu)
    · change (r u).Epi
      rw [er _ hu]
      exact h.r.epi (hc.diagLift hu)
  · have hA := hc.mem_grid S
    specialize m _ hA
    rw [diagLift_self] at m
    specialize er _ hA
    rw [diagLift_self] at er
    have s (i) : M.sep i (diag S c) = N.sep i c := by
      simpa only [diagLift_self] using es i _ hA
    constructor
    · intro i
      change M.f i _ ⊚ M.sep i _ = M.f i _ ⊚ r _
      rw [m, s, er, joint, Stack.lift_comp _ ((h.sep i).on hc), Stack.lift_comp _ (h.r.on hc)]
      simp only [ha.on_diag]
    · intro i k ne
      rw [m, s, joint, Stack.lift_comp _ ((h.sep k).on hc)]
      simp only [ha.off_diag ne, M, Pen.stackPen_obj, (h.tgt _).rep_pen.obj hc, h.aux.rep_pen.obj hc]
      exact Stack.lift_zero ..
    · intro i e he
      change (q e _).ker ≤ _
      rw [eq e _ hA, diagLift_self, m]
      exact joint_factor h hc ha he

theorem variation [C.Tensor] [Fintype I] [Fintype E] {Y : Tests T C}
    (v : HasVariation.{0,0} ℓ Y)
    {x} (hx : x ∈ S) {d : ℚ} (hd : 0 < d) {row : E → QRow ℕ}
    (hr : ∀ e, Label S (row e))
    (pay : ∀ i, QPays (QMat.unitRow x) row (σ i) d)
    {t : ℚ} (ht : 0 < t) :
    (∑ i, ℓ.arr (N.joint i (step c x t))) - ℓ.obj (N.src.obj c) ≤
      t * (d*4:ℝ) * ∑ e, (N.node e).charge ℓ Y S b c (row e) := by
  obtain ⟨M, hs, hD, src, node, f, hM⟩ := net hk hp h hc ha
  have hm : diag S c ∈ M.D := by rw [hD]; exact hc.mem_hull S
  have lo := hM.rankSum_le hm
  rw [src, h.src.rep_pen.obj hc] at lo
  have hi : ∀ i, M.f i (diag S c + t • HMat.diagId {x}) = N.joint i (step c x t) := by
    intro i
    rw [← diag_step hx, f _ ((hc.step x ht.le).mem_grid S), diag_step hx,
      diagLift_step (hc.mem_grid S) hx, diagLift_self]
  apply le_trans (sub_le_sub_left lo _)
  simpa only [Net.rankSum, hi, Rat.cast_mul, Rat.cast_ofNat, node, Cable.charge] using
    v.bound hM (by rwa [hs]) hd (by rwa [hs]) pay _ hm t ht

end Circuit
end OAI.NumberTheory.BSD.RADCOM.Braid
