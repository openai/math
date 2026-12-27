module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Primary.Stencil
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Primary.Mask
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Count.BoundOps

/-!
# Tensor matrices
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits Subobject Filter
open scoped Classical

namespace BSD.P2.Primary

open _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Count SharedCat

variable {σ : Scale} {F : Level}
variable {ι : Type} [Fintype ι] {c : Coords σ}
open Finset

namespace Reel

variable {r : Reel}

lemma Pick.one {n} (u : r.A n) : r.Pick σ 1 u := Or.inl le_rfl

lemma Pick.mono (ha : 0 ≤ r.a) {x y : ℝ} {n} {u : r.A n}
    (h : r.Pick σ x u) (hle : x ≤ y) : r.Pick σ y u :=
  h.imp (·.trans hle) fun hu ↦ hu.trans_le (Nat.floor_mono (by gcongr))

lemma Good.moderate (hr : r.Good σ F) (x) : Moderate σ F (r.J x) :=
  let ⟨_,_,h⟩ := hr.allow x; h.moderate

lemma Good.head_subrow (r : Reel) (σ : Scale) (x y) : Subrow σ (r.head σ x y) (r.J x) := by
  refine .of_forall fun _ i ↦ ?_
  by_cases h : r.Pick σ y i
  · exact Or.inr ⟨i, funext fun _ ↦ _root_.ite_eq_left h⟩
  · exact Or.inl (funext fun _ ↦ _root_.ite_eq_right h)

lemma Good.hm (hr : r.Good σ F) (x y) : Moderate σ F (r.head σ x y) :=
  (hr.moderate x).subrow (head_subrow ..)

end Reel

namespace Loom

variable (l : Loom ι c)


lemma tensor_apply (M : l.Mats) (n u v) :
    l.tensor M n u v = ∏ i, M i n (l.e n u i) (l.e n v i) := rfl

lemma tensor_congr {M N : l.Mats} {n} (h : ∀ i, M i n = N i n) :
    l.tensor M n = l.tensor N n := by
  ext; simp [tensor_apply,h]

lemma tensor_one : l.tensor 1 = 1 := by
  ext
  simp only [tensor_apply,Pi.one_apply,Matrix.one_apply,prod_boole,
    mem_univ,forall_const,← funext_iff,Equiv.apply_eq_iff_eq]

lemma tensor_mul (M N : l.Mats) : l.tensor (M * N) = l.tensor M * l.tensor N := by
  ext n u v
  simp only [tensor_apply,Pi.mul_apply,Matrix.mul_apply,Fintype.prod_sum,← prod_mul_distrib]
  exact ((l.e n).sum_comp _).symm

lemma tensor_inj {M : l.Mats} (h : ∀ i, ∀ᶠ n in σ.f, (M i n).det ≠ 0) :
    Inj σ (l.tensor M) := by
  filter_upwards [eventually_all.mpr h] with n hn
  have e := l.tensor_congr (M := M⁻¹ * M) (N := 1) (n := n)
    (fun i ↦ Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr (hn i)))
  rw [tensor_mul,tensor_one,Pi.mul_apply,Pi.one_apply] at e
  refine Function.LeftInverse.injective (g := (l.tensor M⁻¹ n).mulVec) (fun x ↦ ?_)
  rw [Matrix.mulVec_mulVec,e,Matrix.one_mulVec]


lemma tensor_allowed {M : l.Mats} {s : ι → ℝ} (h : ∀ i, Allowed σ F (s i) (M i)) :
    Allowed σ F (∑ i, s i) (l.tensor M) := by
  constructor
  · suffices ∀ t : Finset ι, Bound σ F ((∑ i ∈ t, s i) • Pole.H)
        (fun n (u : c n × c n) ↦ ∏ i ∈ t, M i n (l.e n u.1 i) (l.e n u.2 i)) by
      exact this univ
    intro t
    induction t using Finset.induction_on with
    | empty =>
      simp only [sum_empty,zero_smul,prod_empty]
      exact Bound.one
    | insert i t hi ih =>
      simp only [sum_insert hi,add_smul,prod_insert hi]
      exact (Bound.reindex (h i).bound
        (fun n (u : c n × c n) ↦ (l.e n u.1 i, l.e n u.2 i))).mul ih
  · filter_upwards [eventually_all.mpr fun i ↦ (h i).entire] with n hn u v
    rw [tensor_apply]
    exact IsIntegral.prod _ fun _ _ ↦ hn ..

lemma tensor_mod {M : l.Mats} (h : ∀ i, Moderate σ F (M i)) :
    Moderate σ F (l.tensor M) := by
  choose _ hs using h
  exact (l.tensor_allowed hs).moderate


lemma solo_allowed (i) {M : (l.reel i).EndMat} {s} (h : Allowed σ F s M) :
    Allowed σ F s (l.solo i M) := by
  let t (j : ι) := if i=j then s else 0
  rw [show s = ∑ j, t j by simp [t]]
  apply tensor_allowed
  intro j
  by_cases e : j = i
  · subst j; simpa [t]
  · simpa [t,e,Ne.symm e] using (Allowed.one (σ := σ) (F := F)
      (A := (l.reel j).A) le_rfl)

lemma solo_apply (i M n u v) :
    l.solo i M n u v = if (∀ j, j ≠ i → l.e n v j = l.e n u j)
      then M n (l.e n u i) (l.e n v i) else 0 := by
  rw [solo,tensor_apply]
  split
  next h =>
    rw [prod_eq_single i,Function.update_self]
    · intro j _ hj; simp [hj, h j hj]
    · simp
  next h =>
    push Not at h
    obtain ⟨j,hj,hne⟩ := h
    apply prod_eq_zero (mem_univ j)
    simp [hj,Ne.symm hne]


omit [Fintype ι] in
def insert (i : ι) {n} (u : c n) (v : (l.reel i).A n) : c n :=
  (l.e n).symm (Function.update (l.e n u) i v)

section
omit [Fintype ι]

@[simp] lemma get_insert (i : ι) {n} (u : c n) (v) : l.e n (l.insert i u v) i = v := by
  simp [insert]

@[simp] lemma insert_get (i : ι) {n} (u : c n) : l.insert i u (l.e n u i) = u := by
  simp [insert]

@[simp] lemma insert_insert (i : ι) {n} (u : c n) (v z) :
    l.insert i (l.insert i u v) z = l.insert i u z := by simp [insert]

end

lemma solo_mulVec (i M n) (x : c n → Qbar) (u : c n) :
    (l.solo i M n).mulVec x u =
      (M n).mulVec (fun v ↦ x (l.insert i u v)) (l.e n u i) := by
  symm
  apply Fintype.sum_of_injective (l.insert i u)
    (Function.LeftInverse.injective (g := fun t ↦ l.e n t i) (l.get_insert i u))
  · intro t ht
    dsimp only
    rw [solo_apply,_root_.ite_eq_right,zero_mul]
    intro h
    refine ht ⟨l.e n t i,(l.e n).injective (funext fun j ↦ ?_)⟩
    by_cases e : j = i
    · subst j; simp
    · simp [insert,e,h j e]
  · intro v
    dsimp only
    rw [solo_apply,_root_.ite_eq_left,get_insert]
    intro j e; simp [insert,e]


abbrev Labels (l : Loom ι c) := ∀ i, (l.reel i).Label

def basis (p : l.Labels) : Mat c c :=
  l.tensor fun i ↦ (l.reel i).J (p i)

def pick (y : ι → ℝ) : Mask c :=
  fun n ↦ {u | ∀ i, (l.reel i).Pick σ (y i) (l.e n u i)}

def strip (y : ι → ℝ) (J : l.Mats) : l.Mats :=
  fun i n ↦ .of fun u v ↦ if (l.reel i).Pick σ (y i) u then J i n u v else 0

lemma keep_tensor (y) (J : l.Mats) :
    (l.pick y).keep (l.tensor J) = l.tensor (l.strip y J) := by
  ext n u v
  simp [Mask.keep,pick,tensor_apply,strip,prod_ite_zero]

lemma keep_basis (y) (p : l.Labels) :
    (l.pick y).keep (l.basis p) = l.tensor (fun i ↦ (l.reel i).head σ (p i) (y i)) :=
  l.keep_tensor ..

lemma allowed_take (p : l.Labels) (y s : ι → ℝ)
    (h : ∀ i, (l.reel i).Costs σ F (p i) (y i) (s i)) :
    Allowed σ F (∑ i, s i) ((l.pick y).take (l.basis p)) := by
  apply Allowed.subrow _ ((l.pick y).take_keep _)
  rw [keep_basis]
  exact l.tensor_allowed h

omit [Fintype ι] in
lemma pick_one : l.pick 1 = ⊤ :=
  top_unique fun _ _ _ _ ↦ .one _


namespace Good

variable {l} (hl : l.Good F)
include hl

omit [Fintype ι] in
lemma pick_mono : Monotone l.pick :=
  fun _ _ h _ _ hu i ↦ (hu i).mono (hl i).pos.le (h i)

lemma inj (p : l.Labels) : Inj σ (l.basis p) :=
  l.tensor_inj fun i ↦ (hl i).unit _

lemma moderate (p : l.Labels) : Moderate σ F (l.basis p) :=
  l.tensor_mod fun i ↦ (hl i).moderate _

/-- Dropping full bases outside the axis set. -/
lemma drop (w : World σ F) [w.Good] {W} (hw : 0 ≤ W)
    (p : l.Labels) {y : ι → ℝ} (s : Set ι) (hy : ∀ i ∉ s, y i = 1) (B t) :
    w.probe W (l.basis p) (l.pick y) B t =
      w.send W (l.tensor fun i ↦ if i ∈ s then (l.reel i).head σ (p i) (y i) else 1) B t := by
  let A : l.Mats := fun i ↦ if i ∈ s then 1 else (l.reel i).J (p i)
  let D : l.Mats := fun i ↦ if i ∈ s then (l.reel i).head σ (p i) (y i) else 1
  have hh : A * D = (fun i ↦ (l.reel i).head σ (p i) (y i) : l.Mats) := by
    funext i
    by_cases h : i ∈ s
    · simp [A,D,h]
    · ext; simp [A,D,h,hy i h,Reel.head,Reel.Pick.one]

  rw [w.probe_keep hw (hl.moderate _),keep_basis,← hh,tensor_mul]
  apply w.send_mul hw (l.tensor_mod _) (l.tensor_mod _) (l.tensor_inj _)
  · intro i; dsimp [D]; split
    · exact (hl i).hm ..
    · exact ⟨0,.one le_rfl⟩
  · intro i; dsimp [A]; split
    · exact ⟨0,.one le_rfl⟩
    · exact (hl i).moderate _
  · intro i
    by_cases h : i ∈ s
    · simp [A,h]
    · simpa [A,h] using (hl i).unit (p i)


lemma one_axis (w : World σ F) [w.Good] {W} (hw : 0 ≤ W)
    (p : l.Labels) (i : ι) {y} (hy : ∀ j, j ≠ i → y j = 1) (B t) :
    w.probe W (l.basis p) (l.pick y) B t =
      w.send W (l.solo i ((l.reel i).head σ (p i) (y i))) B t := by
  rw [hl.drop w hw p {i} hy]
  unfold solo
  congr 2
  funext j
  by_cases e : j=i
  · subst j; simp
  · simp [e]

lemma change_label (w : World σ F) [w.Good] {W} (hw : 0 ≤ W)
    {p q : l.Labels} (y : ι → ℝ) (hy : y ≤ 1) (hp : ∀ i, y i < 1 → p i = q i) (B t) :
    w.probe W (l.basis p) (l.pick y) B t = w.probe W (l.basis q) (l.pick y) B t := by
  let s := {i | y i < 1}
  have hs (i) (hi : i ∉ s) : y i = 1 := (hy i).antisymm (not_lt.mp hi)
  rw [hl.drop w hw p s hs, hl.drop w hw q s hs]
  congr 2
  funext i; split
  · rw [hp i ‹_›]
  · rfl


end Good

lemma keep_solo (i) (x : (l.reel i).Label) {y} (hy : ∀ j, j ≠ i → y j = 1) :
    (l.pick y).keep (l.solo i ((l.reel i).J x)) = l.solo i ((l.reel i).head σ x (y i)) := by
  unfold solo
  rw [keep_tensor]
  congr 1
  ext j n u v
  by_cases e : j = i
  · subst j; simp [strip,Reel.head]
  · simp [strip,e,hy j e,Reel.Pick.one]

namespace Good
variable {l} (hl : l.Good F)
include hl

lemma solo_mod (i) (x : (l.reel i).Label) : Moderate σ F (l.solo i ((l.reel i).J x)) :=
  let ⟨_,h⟩ := (hl i).moderate x
  (l.solo_allowed i h).moderate

lemma stack_surj (i) {K : Type} [Fintype K]
    (p : K → (l.reel i).Label) (y : K → ι → ℝ) (hp : Function.Injective p)
    (hy : ∀ j, 0 ≤ y j i) (hs : ∑ j, y j i < 1) :
    Surj σ (stack (fun j ↦ (l.pick (y j)).take (l.solo i ((l.reel i).J (p j))))) := by
  filter_upwards [(hl i).free p _ hp hy hs] with n hn z
  choose g hg using hn

  let b j (u : c n) := if h : u ∈ l.pick (y j) n then z ⟨j,⟨u,h⟩⟩ else 0
  let r (u : c n) j v := b j (l.insert i u v)
  let a (u : c n) := g (r u) (l.e n u i)
  refine ⟨a,funext ?_⟩
  rintro ⟨j,⟨u,hu⟩⟩
  change (l.solo i ((l.reel i).J (p j)) n).mulVec a u = _
  have e : (fun v ↦ a (l.insert i u v)) = g (r u) := by
    funext v
    have hr : r (l.insert i u v) = r u := by funext; simp [r]
    simp [a,hr]
  rw [solo_mulVec,e,hg _ _ _ (hu i)]
  simp [r,b,hu]


lemma free (w : World σ F) [w.Good] {W} {B : FreqBox} (hB : B.μ ≤ W) (t)
    (i) {K : Type} [Fintype K] (p : K → l.Labels) (y : K → ι → ℝ)
    (hp : Function.Injective (fun j ↦ p j i)) (hy : ∀ j, 0 ≤ y j i)
    (hf : ∀ j i', i' ≠ i → y j i' = 1) (hs : ∑ j, y j i < 1) :
    size (⨆ j, w.probe W (l.basis (p j)) (l.pick (y j)) B t) =
      ∑ j, size (w.probe W (l.basis (p j)) (l.pick (y j)) B t) := by
  simp only [w.size_probe (hl.moderate _) (hl.inj _) _ hB t]
  let M j := (l.pick (y j)).take (l.solo i ((l.reel i).J (p j i)))
  have hm j : Moderate σ F (M j) := (hl.solo_mod i _).take _
  have he j :
      w.probe W (l.basis (p j)) (l.pick (y j)) B t = w.send W (M j) B t := by
    change _ = w.probe W _ _ B t
    have hw := B.μ_pos.le.trans hB
    rw [hl.one_axis w hw _ i (hf j), w.probe_keep hw (hl.solo_mod i _),
      l.keep_solo i _ (hf j)]
  simp only [he]
  exact w.size_joint_send M hm (hl.stack_surj i _ y hp hy hs) hB t

end Good
end Loom
end BSD.P2.Primary

end OAI.NumberTheory.BirchSwinnertonDyer
