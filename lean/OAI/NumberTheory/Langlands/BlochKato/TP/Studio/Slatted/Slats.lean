module

public import Mathlib.Algebra.Module.Submodule.Lattice
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Abel
import Mathlib.LinearAlgebra.Span.Defs

/-!
# Finite slats

Elementary rectangular CRT. Used pointwise for cuts in a two-axis grid
before passage to transfer.
-/

@[expose] public section
namespace OAI.NumberTheory.Langlands.BlochKato.TP.Studio

variable {P D R M : Type} [AddCommGroup P] [Lattice P] [AddCommGroup D]
    [Ring R] [AddCommGroup M] [Module R M]

/-- One axis has CRT in the good region. -/
structure Slatted (W : D → Submodule R M) (Good : D → Prop) (x : P →+ D) : Prop where
  rises {d a} : Good d → 0 ≤ a → Good (d+x a)
  mono {d a} : Good d → 0 ≤ a → W d ≤ W (d+x a)
  meet {d a b} : Good d → a ⊓ b = 0 → W (d+x a) ⊓ W (d+x b) ≤ W d
  split {d a b} : Good d → a ⊓ b = 0 → W (d+x a+x b) ≤ W (d+x a) ⊔ W (d+x b)

namespace Slatted

variable [IsOrderedAddMonoid P]

private theorem inf_sum_zero {I : Type} (s : Finset I) {v : I → P} {a : P}
    (ha : 0 ≤ a) (h : ∀ i ∈ s, a ⊓ v i = 0) :
    a ⊓ (∑ i ∈ s, v i) = 0 := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using ha
  | @insert i s hi ih =>

    have hx := h i (Finset.mem_insert_self ..)
    specialize ih (fun j hj => h j (Finset.mem_insert_of_mem hj))
    have hvi := hx.ge.trans inf_le_right
    rw [Finset.sum_insert hi]
    refine le_antisymm ((le_inf inf_le_left ?_).trans hx.le)
      (le_inf ha (add_nonneg hvi (ih.ge.trans inf_le_right)))
    rw [← sub_nonpos]
    exact (le_inf ((sub_le_self _ hvi).trans inf_le_left)
      (sub_le_iff_le_add.mpr (inf_le_right.trans (add_comm ..).le))).trans ih.le

private structure Slices (U : Submodule R M) (K : P → Submodule R M) (A : P) : Prop where
  zero : K 0 = U
  anti {a b} : 0 ≤ a → a ≤ b → b ≤ A → K b ≤ K a
  meet {a b} : a ⊓ b = 0 → a+b ≤ A → K a ⊓ K b ≤ K (a+b)
  split {a b} : a ⊓ b = 0 → a+b ≤ A → U ≤ K a ⊔ K b

variable {U : Submodule R M} {K : P → Submodule R M} {A : P}

private theorem Slices.laws {I : Type} (h : Slices U K A) {p : I → P}
    (hp : ∀ i, 0 ≤ p i) (hdis : Pairwise (fun i j => p i ⊓ p j = 0))
    (s : Finset I) (hs : ∑ i ∈ s, p i ≤ A) :
    (∀ z ∈ U, (∀ i ∈ s, z ∈ K (p i)) → z ∈ K (∑ i ∈ s, p i)) ∧
    (∀ z : I → M, (∀ i, z i ∈ U) → ∃ w ∈ U, ∀ i ∈ s, w-z i ∈ K (p i)) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    exact ⟨fun z hz _ => by simpa [h.zero] using hz, fun _ _ => ⟨0, U.zero_mem, by simp⟩⟩
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi] at hs ⊢
    let t := ∑ j ∈ s, p j
    have ta : t ≤ A := (le_add_of_nonneg_left (hp i)).trans hs
    have d : p i ⊓ t = 0 := inf_sum_zero _ (hp i) fun j hj =>
      hdis (by rintro rfl; contradiction)
    obtain ⟨ih₁,ih₂⟩ := ih ta
    refine ⟨fun z hz k => h.meet d hs ⟨k i (Finset.mem_insert_self ..),
      ih₁ z hz (fun j hj => k j (Finset.mem_insert_of_mem hj))⟩, fun z hz => ?_⟩
    obtain ⟨w,hw,ok⟩ := ih₂ z hz
    obtain ⟨x,hx,y,hy,e⟩ := Submodule.mem_sup.mp (h.split d hs (U.sub_mem (hz i) hw))
    have tu : K t ≤ U := (h.anti le_rfl (d.ge.trans inf_le_right) ta).trans h.zero.le
    refine ⟨w+y, U.add_mem hw (tu hy), fun j hj => ?_⟩
    rcases Finset.mem_insert.mp hj with rfl|hj
    · rw [show w+y-z j = -x by rw [← sub_add_cancel (z j) w, ← e]; abel]
      exact neg_mem hx
    · rw [add_sub_right_comm]
      exact add_mem (ok j hj)
        (h.anti (hp j) (Finset.single_le_sum (fun k _ => hp k) hj) ta hy)

variable {W : D → Submodule R M} {Good : D → Prop} {x y : P →+ D} {d : D} {a b : P}

theorem rises_sub (h : Slatted W Good x) (hd : Good (d-x b)) (hab : a ≤ b) :
    Good (d-x a) := by
  convert h.rises hd (sub_nonneg.mpr hab) using 1
  rw [map_sub]
  abel

theorem anti (h : Slatted W Good x) (hd : Good (d-x b)) (hab : a ≤ b) :
    W (d-x b) ≤ W (d-x a) := by
  convert h.mono hd (sub_nonneg.mpr hab) using 2
  rw [map_sub]
  abel

omit [IsOrderedAddMonoid P] in
theorem drop (h : Slatted W Good x) (hd : Good (d-x b)) (hb : 0 ≤ b) :
    Good d := by simpa using h.rises hd hb

private theorem slices (h : Slatted W Good x) (hd : Good (d-x A)) :
    Slices (W d) (fun p => W (d-x p)) A where
  zero := by simp
  anti _ lab lb := h.anti (h.rises_sub hd lb) lab
  meet {a b} e l := by
    convert h.meet (h.rises_sub hd l) ((inf_comm b a).trans e) using 1
    rw [map_add]
    congr 2 <;> abel
  split {a b} e l := by
    have t := h.split (h.rises_sub hd l) ((inf_comm b a).trans e)
    rw [map_add] at t
    convert t using 1
    · congr 1; abel
    · congr 2 <;> abel


private theorem fold_aux {X Y Z T : Submodule R M} (m : X ⊓ Y ≤ T)
    (s : Z ≤ X ⊓ Z ⊔ Y ⊓ Z) :
    (X ⊔ Z) ⊓ (Y ⊔ Z) ≤ T ⊔ Z := by
  rintro t ⟨h,h'⟩
  obtain ⟨x,hx,u,hu,e⟩ := Submodule.mem_sup.mp h
  obtain ⟨y,hy,v,hv,e'⟩ := Submodule.mem_sup.mp h'
  obtain ⟨a,⟨ax,az⟩,b,⟨by',-⟩,f⟩ := Submodule.mem_sup.mp (s (Z.sub_mem hu hv))
  have g : x+a = y-b := by
    rw [eq_sub_iff_add_eq, add_assoc, f, ← add_sub_assoc, e, ← e', add_sub_cancel_right]
  refine Submodule.mem_sup.mpr ⟨x+a,m ⟨X.add_mem hx ax, by rw [g]; exact Y.sub_mem hy by'⟩,
    u-a,Z.sub_mem hu az,?_⟩
  rw [← e]; abel

private theorem slices_pair (h : Slatted W Good x) (k : Slatted W Good y)
    (hA : 0 ≤ A) (hb : 0 ≤ b) (hd : Good (d-x A-y b)) :
    Slices (W d) (fun p => W (d-x p) ⊔ W (d-y b)) A := by
  have hd' : Good (d-y b-x A) := sub_right_comm d _ _ ▸ hd
  have g := h.slices (k.drop hd hb)
  have xy (p : P) (hp : 0 ≤ p) (hp' : p ≤ A) :
      W (d-y b-x p) ≤ W (d-x p) ⊓ W (d-y b) := by
    have hd'' := h.rises_sub hd' hp'
    refine le_inf ?_ (by simpa using h.anti hd'' hp)
    rw [sub_right_comm] at hd'' ⊢
    simpa using k.anti hd'' hb
  refine {
    zero := by simpa using k.anti (h.drop hd' hA) hb
    anti := fun ha l m => sup_le_sup (g.anti ha l m) le_rfl
    split := fun e l => (g.split e l).trans (sup_le_sup le_sup_left le_sup_left)
    meet := ?_
  }
  intro i j e l
  refine fold_aux (g.meet e l) (((h.slices hd').split e l).trans (sup_le_sup
    (xy i ?_ ?_) (xy j ?_ ?_)))
  · exact e.ge.trans inf_le_left
  · exact (le_add_of_nonneg_right (e.ge.trans inf_le_right)).trans l
  · exact e.ge.trans inf_le_right
  · exact (le_add_of_nonneg_left (e.ge.trans inf_le_left)).trans l

variable {I J : Type} [Fintype I] [Fintype J]

/-- Unary interpolation. -/
theorem interpolate (h : Slatted W Good x) {p : I → P}
    (hp : ∀ i, 0 ≤ p i) (dp : Pairwise (fun i j => p i ⊓ p j = 0))
    (hd : Good (d-x (∑ i, p i))) {z : I → M} (hz : ∀ i, z i ∈ W d) :
    ∃ w ∈ W d, ∀ i, w-z i ∈ W (d-x (p i)) := by
  simpa using ((h.slices hd).laws hp dp _ le_rfl).2 _ hz

/-- Pair separation. -/
theorem detect_pair (h : Slatted W Good x) (k : Slatted W Good y)
    {p : I → P} {q : J → P}
    (hp : ∀ i, 0 ≤ p i) (dp : Pairwise (fun i j => p i ⊓ p j = 0))
    (hq : ∀ j, 0 ≤ q j) (dq : Pairwise (fun i j => q i ⊓ q j = 0))
    (hd : Good (d-x (∑ i, p i)-y (∑ j, q j))) {z : M} (hz : z ∈ W d)
    (read : ∀ i j, z ∈ W (d-x (p i)) ⊔ W (d-y (q j))) :
    z ∈ W (d-x (∑ i, p i)) ⊔ W (d-y (∑ j, q j)) := by
  have px : 0 ≤ ∑ i, p i := Finset.sum_nonneg (fun i _ => hp i)
  have qy : 0 ≤ ∑ j, q j := Finset.sum_nonneg (fun j _ => hq j)
  rw [sup_comm]
  have hd' := hd
  rw [sub_right_comm] at hd'
  apply ((k.slices_pair h qy px hd').laws hq dq _ le_rfl).1 _ hz
  intro j hj
  rw [sup_comm]
  have gd := k.rises_sub hd (Finset.single_le_sum (fun j _ => hq j) hj)
  exact ((h.slices_pair k px (hq j) gd).laws hp dp _ le_rfl).1 _ hz (fun i _ => read i j)

/-- Pair interpolation. -/
theorem interpolate_pair (h : Slatted W Good x) (k : Slatted W Good y)
    {p : I → P} {q : J → P}
    (hp : ∀ i, 0 ≤ p i) (dp : Pairwise (fun i j => p i ⊓ p j = 0))
    (hq : ∀ j, 0 ≤ q j) (dq : Pairwise (fun i j => q i ⊓ q j = 0))
    (hd : Good (d-x (∑ i, p i)-y (∑ j, q j))) {z : I → J → M}
    (hz : ∀ i j, z i j ∈ W d) :
    ∃ w ∈ W d, ∀ i j, w-z i j ∈ W (d-x (p i)) ⊔ W (d-y (q j)) := by
  have dx := k.drop hd (Finset.sum_nonneg (fun j _ => hq j))
  rw [sub_right_comm] at hd
  have dy := h.drop hd (Finset.sum_nonneg (fun i _ => hp i))
  choose v hv ok using fun i => k.interpolate hq dq dy (hz i)
  obtain ⟨w,hw,g⟩ := h.interpolate hp dp dx hv
  refine ⟨w,hw,fun i j => ?_⟩
  simpa only [sub_add_sub_cancel] using Submodule.add_mem_sup (g i) (ok i j)

end Slatted
end OAI.NumberTheory.Langlands.BlochKato.TP.Studio
