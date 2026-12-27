module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Prominence.Furnace.Furnace
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Eclipse
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Prune
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Epoch.Resolve
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Epoch.Petal.Headroom


@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Epoch

open P4 P3.Stars P3.Telescope Prominence Real _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound _root_.Real.Bound

variable {I : Type}

/-- Furnace budget. -/
@[instance_reducible]
def oven {d : I → ℝ} (hd : ∀ i, 0 ≤ d i) : Bgt I where
  u := d
  rate i := exp (Furnace.exponent * d i)
  roof i := 1 + d i
  one_le_rate i := one_le_exp_iff.mpr (mul_nonneg Furnace.nonneg (hd i))
  one_le_roof i := le_add_of_nonneg_right (hd i)
  rate_bound := ((Lin.refl d).const_mul _).exp
  roof_bound := (Lin.const d 1).add (Lin.refl d)

namespace Oven

variable {s J : Finset ℝ} {c : ℝ} {d : I → ℝ} (e : Epoch) (hd : ∀ i, 0 ≤ d i) (q : ℝ)

/-- Family control, abbreviated. -/
abbrev Ready (c : ℝ) (d : I → ℝ) (A : I → Short s) : Prop :=
  ∀ i, Aster.Ctrl c (d i) (A i).val

variable {A B : I → Short s}

lemma pays (hA : Ready c d A) :
    ∃ C, 0 < C ∧ ∀ i x, (A i).val.Leaf x →
      ∀ v ∈ opens e.S, Furnace.Pays (C * (oven hd).rate i)
        (Docking.spoke none (A i) x) (d i + c) e.R.b v := by
  obtain ⟨C,hC,p⟩ := Furnace.pays c e.R.b (opens e.S)
  exact ⟨C,hC,fun i x hx v hv => p _ (hd i) v hv _ (fun _ _ => rfl)
    (fun _ => (hA i x hx ()).recipe)⟩

lemma good (hA : Ready c d A) :
    e.Good (oven hd) (fun _ => none) (fun _ => q) A where
  layout := ((oven hd).orb_const none).on s
  cut := (oven hd).cut_const q
  edges := by
    refine Furnace.recipe_ctrl (((Lin.refl d).add (Lin.const d c)).comp Prod.fst) ?_ ?_
    · rintro ⟨i,x⟩ g g'
      rw [Ribbon.edge]; split <;> rfl
    · rintro ⟨i,x⟩ g
      rw [Ribbon.edge]; split
      next hx => exact (hA i x ((Ribbon.mem_leaves _).mp hx) ()).recipe
      next => exact Window.Recipe.zero _
  charge := by
    obtain ⟨C,hC,p⟩ := pays e hd hA
    let K := max C (max c 1)
    have Kc : C ≤ K := le_max_left ..
    refine ⟨K,hC.trans_le Kc,fun i x hx => ?_⟩
    have loc := (hA i x hx ()).recipe.supp
    have at3 := p i x hx _ e.hs.three_mem_opens
    have time : d i + c ≤ K * (1 + d i) := by
      rw [mul_add,mul_one,add_comm]
      exact add_le_add (le_max_of_le_right (le_max_left ..)) (le_mul_of_one_le_left (hd i)
        (le_max_of_le_right (le_max_right ..)))
    apply Bill.mono _ (mul_le_mul_of_nonneg_right Kc ((oven hd).rate_pos i).le) time
    refine ⟨loc, fun t pt =>
        (exp_le_exp.mpr ((le_abs_self t).trans (loc t pt))).trans at3.step, ?_, ?_, ?_⟩
    · exact at3.high
    · intro v hv; simpa using (p i x hx v hv).overhead
    · simpa using at3.cash

section

variable {E : I → Insertion (short s) J}
    (gap : ∀ i, Excess (fun _ => e.R.b) c (d i) (E i))

include gap

lemma ripe : e.Ripe (oven hd) (fun _ => none) (fun _ => q) E where
  good t := good e hd q (fun i => (gap i).ctrl t)
  full {x r t} f := by
    have sweet i : e.Sweet (E i) :=
      fun y m => sub_pos.mp ((exp_pos _).trans_le ((gap i).mass y m).1)
    have burst (i : I) := (sweet i).burst f
    have bounds (i) :
        let m := e.gap (bud (E i) t) x
        exp (-(d i + c)) ≤ m ∧ m ≤ exp (d i + c) := by
      rw [bud_gap _ _ f.mem]
      exact (gap i).mass x f.mem_base
    refine ⟨burst, ?_, ?_⟩
    · refine ((Lin.refl d).add (Lin.const d c)).exp.of_le' (fun i => ?_)
      rw [abs_of_pos (inv_pos.mpr (burst i).pos),
        inv_le_comm₀ (burst i).pos (exp_pos _), ← exp_neg]
      exact (bounds i).1
    · obtain ⟨C,hC,p⟩ := pays e hd (A := fun i => bud (E i) t) (fun i => (gap i).ctrl t)
      refine ⟨C,hC,fun i => ?_⟩
      rw [key_none]
      simpa only [abs_of_pos e.R.b_pos] using
        ((p i x (burst i).leaf .three e.hs.three_mem_opens).gap _ (bounds i).1 (bounds i).2).1

end

abbrev petal {D} (k : Cut (short s) c D) : Petal s :=
  ⟨k.toBinaryCut,k.within⟩

lemma calix (k : ∀ i, Cut (short s) c (d i)) :
    e.Calix (oven hd) (fun _ => none) (fun _ => q) (fun i => petal (k i)) where
  top := good e hd q (fun i => (k i).ctrl.parent)
  lhs := good e hd q (fun i => (k i).ctrl.left)
  rhs := good e hd q (fun i => (k i).ctrl.right)
  low := good e hd q (fun i => (k i).ctrl.meet)
  clear := by
    obtain ⟨C,hC,p⟩ := pays e hd (A := fun i => (petal (k i)).top)
      (fun i => (k i).ctrl.parent)
    exact ⟨C,hC,fun i => (petal (k i)).headroom _ _
      ((k i).ctrl.parent _ (k i).leaf ()).recipe
      ((k i).ctrl.left _ (k i).leaf ()).recipe
      ((k i).ctrl.right _ (k i).leaf ()).recipe
      (p i _ (k i).leaf _ e.hs.three_mem_opens).wall⟩

open _root_.CategoryTheory CategoryTheory SharedCat

private lemma factor {C : Type*} [Category* C] {X Y X' Y' : C}
    (f : X ⟶ Y) (g : X' ⟶ Y') (a : X' ⟶ X) (b : Y' ⟶ Y) (c : Y ⟶ Y')
    (e : a ≫ f = g ≫ b) (t : c ≫ b = 𝟙 _)
    (h : IsSplitEpi g) :
    IsSplitEpi f :=
  .mk' ⟨c ≫ section_ g ≫ a, by simp [e,t]⟩

/-- Subwindows with specified leaf set. -/
structure Sub (J : Finset ℝ) (X Y : Short s) : Prop extends Subwindows X.val Y.val where
  leaves : X.val.face.erase X.val.root = J

namespace Sub

variable {X Y : Short s} (h : Sub J X Y)

include h

lemma here {i} : i ∈ J ↔ X.val.Leaf i := by
  rw [← h.leaves, Finset.mem_erase, and_comm]; rfl

lemma there {i} : i ∈ J ↔ Y.val.Leaf i := by
  rw [h.here, Aster.Leaf, h.face,h.root]; rfl

def pruning : Shrinking (short s) J where
  base := X
  w i := if i ∈ J then Y.val.wind i else X.val.wind i
  leaf _ hi := h.here.mp hi
  le i := by
    dsimp only
    split
    next hi => exact h.le i (h.here.mp hi)
    next => exact le_rfl
  good t ht := by
    refine ⟨⟨X.property.1.1,fun _ => ⟨_,funext fun () => rfl⟩⟩, fun i hi => ?_⟩
    rw [Aster.shrink_wind]
    split
    next m => rw [ite_eq_left (ht m)]; exact Y.property.2 i (h.there.mp (ht m))
    next => exact X.property.2 i hi

lemma wind (t : Subsets J) (i) :
    (h.pruning.stars.obj t).val.wind i =
      if i ∈ t.val then Y.val.wind i else X.val.wind i := by
  dsimp only [pruning,Shrinking.stars]
  rw [Aster.shrink_wind]
  split
  next m => exact ite_eq_left (t.property m)
  next => rfl

lemma first : h.pruning.stars.obj ⟨∅,Finset.empty_subset _⟩ ≤ X :=
  Aster.le_root (Finset.Subset.refl X.val.face) rfl fun i _ => by simp [h.wind]

lemma last : h.pruning.stars.obj ⟨J,le_rfl⟩ ≤ Y :=
  Aster.le_root h.face.le h.root fun _ hi =>
    (show _ = _ from (h.wind _ _).trans (ite_eq_left (h.here.mpr hi))).ge

lemma back : Y ≤ h.pruning.stars.obj ⟨J,le_rfl⟩ :=
  Aster.le_root h.face.ge h.root.symm fun _ hi =>
    ((h.wind _ _).trans (ite_eq_left (h.there.mpr hi))).le

lemma ctrl {D} (hx : Aster.Ctrl c D X.val) (hy : Aster.Ctrl c D Y.val)
    (t : Subsets J) :
    Aster.Ctrl c D (h.pruning.stars.obj t).val := by
  intro i hi
  rw [h.wind]
  split
  next m => exact hy i (h.there.mp (t.property m))
  next => exact hx i hi

end Sub

theorem split (hs : e.Zone s)
    (hA : Ready c d A) (hB : Ready c d B) (h : ∀ i, Sub J (A i) (B i)) (le : A ≤ B) :
    IsSplitEpi ((good e hd q hA).frost (good e hd q hB) hs
      le (fun i => (h i).root) le_rfl) := by
  have p : e.Prune (oven hd) (fun _ => none) (fun _ => q) (fun i => (h i).pruning) :=
    ⟨fun t => good e hd q (fun i => (h i).ctrl (hA i) (hB i) t)⟩
  let start : Subsets J := ⟨∅,Finset.empty_subset _⟩
  let stop : Subsets J := ⟨J,le_rfl⟩
  let f : start ⟶ stop := homOfLE (Finset.empty_subset J)
  refine factor _ ((p.cube hs).map f)
    ((p.good start).frost (good e hd q hA) hs (fun i => (h i).first) (fun _ => rfl) le_rfl)
    ((p.good stop).frost (good e hd q hB) hs
      (fun i => (h i).last) (fun i => (h i).root) le_rfl)
    ((good e hd q hB).frost (p.good stop) hs
      (fun i => (h i).back) (fun i => (h i).root.symm) le_rfl)
    ?_ ?_ (p.split hs f)
  · rw [p.cube_map,Good.frost_comp,Good.frost_comp]
  · rw [Good.frost_comp,Good.frost_id]


lemma activate (hs : e.Zone s)
    {E : I → Insertion (short s) J}
    (gap : ∀ i, Deficit (fun _ => e.R.b) c (d i) (E i))
    {r t : Subsets J} (f : r ⟶ t) :
    IsSplitEpi ((good e hd q (fun i => (gap i).ctrl r)).frost
      (good e hd q (fun i => (gap i).ctrl t)) hs (fun i => bud_mono (E i) (leOfHom f))
      (fun _ => rfl) le_rfl) := by
  have h i x (hx : x ∈ J) :
      e.R.b - ((E i).w x ()).mass ∈ Set.Icc (exp (-(d i+c))) (exp (d i+c)) := by
    rw [← neg_sub]
    exact (gap i).mass x hx
  obtain ⟨C,-,p⟩ := pays e hd (fun i => (gap i).ctrl (Ribbon.finish J))
  exact e.activate _ q hs (E := E) (fun r => good e hd q (fun i => (gap i).ctrl r))
    (C := C) (fun i x hx => (h i x hx).1)
    (fun i x hx => ((p i x (Mild.petalLeaf _ hx) _ e.hs.three_mem_opens).gap _
      (h i x hx).1 (h i x hx).2).2) f

end Oven
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Epoch
