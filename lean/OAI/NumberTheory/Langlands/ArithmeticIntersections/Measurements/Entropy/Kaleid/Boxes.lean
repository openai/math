module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy.Kaleid.Tableau
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy.Kaleid.Grid

/-!
# Box kernels by finite differences

At a box index 0..H use upper-at-left minus upper-at-right,
with upper at 0 meaning drop this slot; upper at 1 the zero operation.
Weave independently across the slots.

-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy

namespace Kaleid

open Zoom Film Filter
open scoped Topology RealInnerProductSpace

set_option autoImplicit false

open Air

namespace Boxes

open Function (update)

variable {H : ℕ}

inductive End (H : ℕ)
| left
| atCut (p : Fin H)
| right

def tip (H : ℕ) : ℕ → End H
| 0 => .left
| i+1 => if k : i < H then .atCut ⟨_,k⟩ else .right

def bumper {D : Tube} (x : Air D) : End H → Combo (Fin H) D
| .left => ⟨_,.single (.drop x)⟩
| .atCut p => Combo.keep p x
| .right => ⟨0,.zero⟩

def diff : Shuttle (Fin (H+1)) (Fin H) :=
  fun j _ _ _ x => ⟨_,.sub (bumper x (tip H j)).formed
    (bumper x (tip H (j.val+1))).formed⟩

variable (F : Table (Fin H))

/-- The box system. -/
def box := F.top.weave diff

def partialBox (s t : Finset ℕ) := F.top.part diff s t

/-- Like partial box, except take this slot i at an endpoint. -/
def upper (s t : Finset ℕ) (p : ℕ → Fin H) (b : ℕ → Fin (H+1)) (i : ℕ) :
    End H → Loom
| .left => drop i (partialBox F (s.erase i) t p b)
| .atCut j => partialBox F s t (update p i j) b
| .right => 0

variable {s t : Finset ℕ} {i : ℕ}

lemma start (s p b) : partialBox F s ∅ p b = F.rows s p plus := by
  rw [partialBox,Tile.start,Tile.top_see]

lemma finish (s p b) : partialBox F s s p b = (box F).see s b :=
  Tile.finish ..

lemma step (hi : i ∈ s) (ht : i ∉ t) (p b) :
    partialBox F s (insert i t) p b =
      upper F s t p b i (tip H (b i)) - upper F s t p b i (tip H ((b i).val+1)) := by
  funext D k w x z
  rw [partialBox,Tile.pass _ _ hi ht,diff]
  simp only [Pi.sub_apply]
  congr 1
  · cases tip H (b i) with
    | atCut => simp [bumper,Combo.keep,Combo.call,upper,partialBox]
    | _ => rfl
  · cases tip H ((b i).val+1) with
    | atCut => simp [bumper,Combo.keep,Combo.call,upper,partialBox]
    | _ => rfl

lemma upper_update (ht : i ∉ t) (s p b j) :
    upper F s t p (update b i j) i = upper F s t p b i := by
  have same (s p) : partialBox F s t p (update b i j) = partialBox F s t p b :=
    Tile.part_congr _ _ (fun _ _ _ => rfl)
      (fun _ _ hm => Function.update_of_ne (ne_of_mem_of_not_mem hm ht) ..)
  funext e
  cases e <;> simp [upper,same]

lemma slide (hi : i ∈ s) (ht : i ∉ t) (p b) :
    (∑ j : Fin (H+1), partialBox F s (insert i t) p (update b i j)) =
      drop i (partialBox F (s.erase i) t p b) := by
  let u := upper F s t p b i ∘ tip H
  calc
    _ = ∑ j : Fin (H+1), (u j - u (j.val+1)) := Finset.sum_congr rfl fun j _ => by
      rw [step F hi ht,upper_update F ht,Function.update_self]
      rfl
    _ = _ := by
      rw [Fin.sum_univ_eq_sum_range (fun j => u j - u (j+1)),Finset.sum_range_sub']
      simp [u,tip,upper]

lemma step_box (h : 0 < H) (hi : i ∈ s) (b) :
    (∑ j : Fin (H+1), (box F).see s (update b i j)) =
      drop i ((box F).see (s.erase i) b) := by
  have v := slide F hi (Finset.notMem_erase i s) (fun _ => ⟨0,h⟩) b
  simp only [Finset.insert_erase hi,finish] at v
  exact v

variable {F} {N d : ℕ} {f : Fine N H} (stage : f.layout.Stage N d F)
include stage

lemma ready (l : s.card ≤ N) (sub : t ⊆ s) (p b) :
    Solid s (partialBox F s t p b) ∧
    Perform f.layout.μ s (d+t.card*2) (partialBox F s t p b) := by
  induction t using Finset.induction generalizing s p with
  | empty => rw [start,Finset.card_empty,zero_mul,add_zero]; exact
      ⟨stage.solid l p plus, stage.display l p plus⟩
  | insert i t ht ih =>
    obtain ⟨hi,sub⟩ := Finset.insert_subset_iff.mp sub
    have e (u) : Solid s (upper F s t p b i u) ∧
        Perform f.layout.μ s (d+t.card*2+1) (upper F s t p b i u) := by
      cases u with
      | left =>
        obtain ⟨sol,show'⟩ := ih ((Layout.Arena.less hi).le.trans l)
          (Finset.subset_erase.mpr ⟨sub,ht⟩) p
        exact ⟨sol.drop hi,show'.drop hi⟩
      | atCut j => exact ⟨(ih l sub _).1,(ih l sub _).2.mono (by omega)⟩
      | right => exact ⟨.zero,Display.zero⟩
    rw [step F hi ht, Finset.card_insert_of_notMem ht]
    exact ⟨(e _).1.sub (e _).1, ((e _).2.sub (e _).2).mono (by omega)⟩

variable {c : Pixel} {x : ℕ → Air c.D} {z : Air c.D}
    {a : ℕ → ℝ} {e : ℝ} (row : Row c.v s a e x z)
include row

lemma at_tip (l : s.card ≤ N) (hi : i ∈ s) (p b) {k} (hk : k ≤ H+1)
    {r} (le : f.layout.w N < sg r * (a i - endpt N H k)) :
    c.eval (upper F s ∅ p b i (tip H k)) x z =
      if plus i = r then c.eval (F.rows (s.erase i) p plus) x (x i*z) else 0 := by
  have nn := f.layout.w_nn N
  cases k with
  | zero =>
    cases r
    · simp only [sg_neg,endpt_zero] at le
      linarith [row.nn i hi]
    rw [tip,upper,start,ite_eq_left (by rfl)]; rfl
  | succ k =>
    by_cases lt : k < H
    swap
    · have : k = H := by omega
      subst k
      cases r
      · rw [tip,dite_eq_right lt,upper,ite_eq_right (by simp [plus])]; rfl
      simp only [sg_pos,endpt_one] at le
      linarith [row.bound hi]
    let j : Fin H := ⟨k,lt⟩
    rw [tip,dite_eq_left lt,upper,start]
    have d : Must (f.layout.w N) (f.layout.cut ∘ update p i j) a i r := by
      rw [Must,Function.comp_apply,Function.update_self,show f.layout.cut j = endpt N H (k+1) from (endpt_cut N j).symm]
      exact le
    have sh := stage.sharp l (update p i j) row
    have res := sh.taut (stage.edge l _) plus hi d
    dsimp only at res
    rw [F.rows_congr (p := update p i j) (s := s.erase i) (p' := p)
      (fun _ hj => Function.update_of_ne (Finset.mem_erase.mp hj).1 ..)] at res
    exact res

lemma far (l : s.card ≤ N) (hi : i ∈ s) (ht : i ∉ t) (sub : t ⊆ s)
    (p b) {r}
    (lo : f.layout.w N < sg r * (a i - endpt N H (b i)))
    (up : f.layout.w N < sg r * (a i - endpt N H ((b i).val+1))) :
    c.eval (partialBox F s (insert i t) p b) x z = 0 := by
  induction t using Finset.induction generalizing p s z e with
  | empty =>
    rw [step F hi ht]
    apply sub_eq_zero.mpr
    exact (at_tip stage row l hi p b (b i).isLt.le lo).trans
      (at_tip stage row l hi p b (b i).isLt up).symm
  | insert j t jt ih =>
    obtain ⟨js,sub⟩ := Finset.insert_subset_iff.mp sub
    simp only [Finset.mem_insert,not_or] at ht
    have g (u) : c.eval (upper F s (insert i t) p b j u) x z = 0 := by
      cases u with
      | right => rfl
      | atCut => exact ih row l hi ht.2 sub _
      | left =>
        exact ih (row.erase js) ((Layout.Arena.less js).le.trans l)
          (Finset.mem_erase.mpr ⟨ht.1,hi⟩) ht.2
          (Finset.subset_erase.mpr ⟨sub,jt⟩) p
    rw [Finset.insert_comm,step F js (by simp [Ne.symm ht.1,jt])]
    exact sub_eq_zero.mpr ((g _).trans (g _).symm)

lemma near (l : s.card ≤ N) (hi : i ∈ s) {b}
    (ne : c.eval ((box F).see s b) x z ≠ 0) :
    a i ∈ Set.Icc (endpt N H (b i) - f.layout.w N)
      (endpt N H ((b i).val+1) + f.layout.w N) := by
  have g (r) :
      f.layout.w N < sg r * (a i-endpt N H (b i)) →
      f.layout.w N < sg r * (a i-endpt N H ((b i).val+1)) → False := by
    intro lo up
    have zero := far stage row l hi (Finset.notMem_erase i s) (Finset.erase_subset ..)
      (fun _ => ⟨0,f.pos⟩) b lo up
    rw [Finset.insert_erase hi, finish] at zero
    exact ne zero
  have inc := f.increasing (b i)
  constructor
  · apply le_of_not_gt; intro lt; apply g false <;> rw [sg_neg] <;> linarith
  · apply le_of_not_gt; intro lt; apply g true <;> rw [sg_pos] <;> linarith

omit row

lemma result (l : s.card ≤ N) (b) :
    Solid s ((box F).see s b) ∧
    Perform f.layout.μ s (d+N*2) ((box F).see s b) := by
  have h := ready stage l le_rfl (fun _ => ⟨0,f.pos⟩) b
  rw [finish] at h
  exact ⟨h.1,h.2.mono (by omega)⟩

lemma empty (b) : (box F).see ∅ b = echo := by
  rw [← finish F _ (fun _ => ⟨0,f.pos⟩), start,stage.empty]

end Boxes

end Kaleid

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy
