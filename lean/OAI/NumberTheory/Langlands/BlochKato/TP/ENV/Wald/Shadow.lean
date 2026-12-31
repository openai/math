module

public import OAI.NumberTheory.Langlands.BlochKato.TP.ENV.Prints
public import OAI.NumberTheory.Langlands.BlochKato.TP.CMP.ExamTower

/-!
# Determining the upper wing equation by Laurent coordinates
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.ENV.Wald

/-!
## Coordinates of Laurent digits
-/

section

open CMP

variable {R : Type} [Ring R] {W : Nominal R}

def locMap (B : Album W) (h : B.Basic) (X : Test) (v) (M N : Coef) :
    (M →+ N) →+ ((B.curve M X).L v →ₗ[R] (B.curve N X).L v) where
  toFun f := (B.map f X).loc v
  map_add' f g := LinearMap.ext (h.map_add f g X v)
  map_zero' := LinearMap.ext ((h.ll_exact v X).zero)

variable (B : Album W) (p m : ℕ) [Fact p.Prime] (X : Test) (v : VPlace)
variable {I J : Type} [Fintype I] [Fintype J]

abbrev stream := (B.curve (digit p m) X).L v
abbrev brookVec (I) [Finite I] := (B.curve (digits p m I) X).L v

abbrev coord (i : I) : digits p m I →+ digit p m := ⟨⟨fun x => x i,rfl⟩,fun _ _ => rfl⟩
abbrev branch (i : I) : brookVec B p m X v I →ₗ[R] stream B p m X v :=
  (B.map (coord p m i) X).loc v

open Classical
abbrev brookOne (i : I) : digit p m →+ digits p m I := AddMonoidHom.single (fun _ => digit p m) i
abbrev creek (i : I) : stream B p m X v →ₗ[R] brookVec B p m X v I :=
  (B.map (brookOne p m i) X).loc v
def collect : (I → stream B p m X v) →ₗ[R] brookVec B p m X v I :=
  ∑ i, creek B p m X v i ∘ₗ LinearMap.proj i


lemma collect_apply (u : I → stream B p m X v) :
    collect B p m X v u = ∑ i, creek B p m X v i (u i) := by
  rw [collect,LinearMap.sum_apply]; rfl

lemma compose (i j : I) :
    (coord p m i).comp (brookOne p m j) =
      if i = j then AddMonoidHom.id _ else 0 := by
  ext x
  change (Pi.single j x : I → digit p m) i = _
  split
  · subst j; simp
  · rw [Pi.single_eq_of_ne (by assumption)]
    rfl

lemma sum_compose :
    ∑ i : I, (brookOne p m i).comp (coord p m i) = AddMonoidHom.id _ := by
  refine AddMonoidHom.ext fun x => ?_
  rw [AddMonoidHom.finsetSum_apply]
  exact Finset.univ_sum_single x

variable {B} (h : B.Basic)
include h

lemma collect_branch (u : brookVec B p m X v I) :
    collect B p m X v (fun i => branch B p m X v i u) = u := by
  rw [collect_apply]
  simp_rw [branch,creek,← h.loc_comp]
  change (∑ i : I, locMap B h X v _ _ ((brookOne p m i).comp (coord p m i)) u) = _
  rw [← LinearMap.sum_apply, ← map_sum, sum_compose]
  exact h.loc_id X v u

lemma branch_creek (i j : I) (u) :
    branch B p m X v i (creek B p m X v j u) =
      if i = j then u else 0 := by
  rw [branch,creek,← h.loc_comp,compose]
  split
  · exact h.loc_id X v u
  · exact (h.ll_exact v X).zero u

lemma branch_collect (i : I) (u) :
    branch B p m X v i (collect B p m X v u) = u i := by
  rw [collect_apply,map_sum]
  simp_rw [branch_creek p m X v h]
  simp

variable {p m X v}

lemma branch_ext {x y : brookVec B p m X v I}
    (e : ∀ i, branch B p m X v i x = branch B p m X v i y) : x = y := by
  rw [← collect_branch _ _ _ _ h x, ← collect_branch _ _ _ _ h y]
  exact congrArg _ (funext e)

lemma branch_at {g} {x y : brookVec B p m X v I}
    (e : ∀ i, B.At g (branch B p m X v i x) (branch B p m X v i y)) :
    B.At g x y := by
  rw [← collect_branch _ _ _ _ h x, ← collect_branch _ _ _ _ h y,Album.At,← map_sub,
      collect_apply]
  exact Submodule.sum_mem _ (fun i _ => h.shade_map _ _ _ _ (e i))

lemma branch_down (i : I) {n} (le : n ≤ m) (x) :
    branch B p n X v i ((B.map (digits.down p I le) X).loc v x) =
      (B.map (digit.down p le) X).loc v (branch B p m X v i x) := by
  simp only [branch,← h.loc_comp]
  rfl

lemma branch_plain (i : I) {Y} (le : X ≤ Y) (x) :
    branch B p m X v i ((B.plain _ le).loc v x) =
      (B.plain _ le).loc v (branch B p m Y v i x) :=
  (h.loc_cross _ le v x).symm

lemma branch_nom (i : I) (x) :
    branch B p m X v i (B.nomL _ X v x) =
      B.nomL _ X v (W.map (coord p m i) x) :=
  h.map_nomL _ _ _ _

variable {A : Matrix I J ℤ_[p]} {Z : Matrix I J ℤ}

omit h in
lemma coord_mat (s : Prints m Z A) (i : I) :
    (coord p m i).comp (digits.mat m A) = ∑ j, Z i j • coord p m j := by
  refine AddMonoidHom.ext fun x => ?_
  rw [AddMonoidHom.finsetSum_apply]
  exact Finset.sum_congr rfl fun j _ => by
    change digit.trunc p m (A i j) * x j = Z i j • (x j)
    rw [s i j,zsmul_eq_mul]

lemma branch_mat (s : Prints m Z A) (i : I) (x) :
    branch B p m X v i ((B.map (digits.mat m A) X).loc v x) =
      ∑ j, Z i j • branch B p m X v j x := by
  rw [branch,← h.loc_comp,coord_mat s]
  change locMap B h X v _ _ (∑ j, Z i j • coord p m j) x = _
  rw [map_sum,LinearMap.sum_apply]
  simp_rw [map_zsmul]
  rfl

end

/-!
## Determining the upper wing equation by Laurent coordinates
-/

section

open CMP

variable {R : Type} [Ring R] {W : Nominal R} {B : Album W} (o : B.Operates)
variable {I J : Type} [Fintype I] [Fintype J] {p : ℕ} [Fact p.Prime]
  (ink : Ink p I J)

abbrev glow (gx gy : AbsGal ℚ) := ink.ρ gx * ink.lens gx gy
abbrev air (gx gy : AbsGal ℚ) := ink.ρ (gx * gy⁻¹)

variable {m : ℕ} {v : VPlace}

structure Gleaming (ink : Ink p I J) (m : ℕ) (v : VPlace) : Prop where
  a : (ink.a m).Action
  l : (ink.l m).Good (ink.a m) v

variable (h : Gleaming ink m v)
include h o

lemma flash_at (X : Test) (g : Labels) {i j : ℕ} (e : i = X.root) (hj : j ∈ X.face)
    (t : W.val (digits p m J)) :
    B.At g (B.flash (ink.a m) v (ink.l m) X i j t)
      ((B.map (digits.mat m (glow ink (g i) (g j))) X).loc v
        (B.nomL _ X v t)) := by
  subst i
  have eq : digits.mat m (glow ink (g X.root) (g j)) =
      (ink.a m (g X.root)).comp (ink.l m (g X.root) (g j)) :=
    AddMonoidHom.ext fun z => digits.mat_mul _ _ z
  rw [eq,o.map_nomL]
  exact o.flash_ok h.a h.l X _ _ X.rooted hj g t

lemma gleam_eq {X Y : Test} (k : X ≤ Y) (hy : Y.root ∈ X.face)
    (x z : brookVec B p m X v I) (y : brookVec B p m Y v I)
    (t : W.val (digits p m J))
    (check : ∀ g ∈ X.labels, ∀ A Z,
      Prints m A (air ink (g X.root) (g Y.root)) →
      Prints m Z (glow ink (g X.root) (g Y.root)) →
      ∀ i, B.At g
        (branch B p m X v i z + branch B p m X v i x)
        ((∑ j, A i j • (B.plain _ k).loc v (branch B p m Y v j y)) +
         (∑ j, Z i j • B.nomL _ X v (W.map (coord p m j) t)))) :
    z = (B.switch (ink.a m) k).loc v y - x + B.flash (ink.a m) v (ink.l m) X X.root Y.root t := by
  rw [sub_add_eq_add_sub, eq_sub_iff_add_eq]
  apply o.at_ext
  intro g
  by_cases hg : g ∈ X.labels
  · refine Album.At.trans ?_ ((o.switch_at h.a k g v y).add (flash_at o ink h X g rfl hy t)).symm
    apply branch_at o.toBasic
    intro i
    rw [map_add,map_add,Ink.a]
    have ha := prints_shot m (air ink (g X.root) (g Y.root))
    have hz := prints_shot m (glow ink (g X.root) (g Y.root))
    rw [branch_mat o.toBasic ha,branch_mat o.toBasic hz]
    simp_rw [branch_plain o.toBasic,branch_nom o.toBasic]
    exact check g hg _ _ ha hz i
  · exact o.at_off hg

end

end OAI.NumberTheory.Langlands.BlochKato.TP.ENV.Wald
