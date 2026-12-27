module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.SimpleScore.Push
public import OAI.NumberTheory.BirchSwinnertonDyer.CategoryTheory.Subobject.Binary

/-!
External product of simple scores on subobjects, via rectangles rather than cylinder addition; works assuming only right exactness.
-/

public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.SimpleScore

open _root_.OAI.NumberTheory.BirchSwinnertonDyer
open Set Filter Topology _root_.CategoryTheory CategoryTheory CategoryTheory.Limits BSD.SharedCat MeasureTheory CategoryTheory.MonoidalCategory

variable {C : Type*} [Category* C] [Abelian C] [MonoidalCategory C] [TensorRightExact C]
variable {X X' Y Y' Z : C}
variable {f f' : SimpleScore (Subobject X)} {g g' : SimpleScore (Subobject Y)}
variable {a b t : ℝ} {s r : Finset ℝ} {x : Subobject (X ⊗ Y)}

open scoped Pointwise

theorem Grid.captureBox (hf : f.Grid s) (hg : g.Grid r) (a b) :
    (f.level a).tensor (g.level b) = ⊥ ∨
    ∃ p ∈ s ×ˢ r, a + b ≤ p.1 + p.2 ∧ (f.level a).tensor (g.level b) = (f.level p.1).tensor (g.level p.2) := by
  rcases hf.capture a with ha | ⟨c,hc,hac,ha⟩
  · simp [ha]
  rcases hg.capture b with hb | ⟨d,hd,hbd,hb⟩
  · simp [hb]
  exact Or.inr ⟨(c,d),Finset.mem_product.mpr ⟨hc,hd⟩,add_le_add hac hbd, by rw [ha,hb]⟩

def boxAtoms (hf : f.Grid s) (hg : g.Grid r) : SimpleScore (Subobject (X ⊗ Y)) :=
  atoms (s ×ˢ r) (fun p => p.1+p.2) (fun p => (f.level p.1).tensor (g.level p.2)) (by
    obtain ⟨a,ha⟩ := f.exhaustive
    obtain ⟨b,hb⟩ := g.exhaustive
    apply top_unique
    have hab : (f.level a).tensor (g.level b) = ⊤ := by rw [ha,hb,Subobject.tensor_top_top]
    apply hab.ge.trans
    rcases hf.captureBox hg a b with h | ⟨p,hp,_,h⟩
    · exact h.le.trans bot_le
    · refine h.le.trans ?_
      exact Finset.le_sup (s := s ×ˢ r) (b := p)
        (f := fun p : ℝ × ℝ => (f.level p.1).tensor (g.level p.2)) hp)

theorem level_boxAtoms_le_iff (hf : f.Grid s) (hg : g.Grid r) :
    (boxAtoms hf hg).level t ≤ x ↔ ∀ a b, t ≤ a+b → (f.level a).tensor (g.level b) ≤ x := by
  rw [boxAtoms, level_atoms_le_iff]
  refine ⟨fun h a b hab => ?_,fun h _ _ => h _ _⟩
  rcases hf.captureBox hg a b with he | ⟨p,hp,hp',he⟩
  · exact he.le.trans bot_le
  · exact he.le.trans (h p hp (hab.trans hp'))

def boxInt (f : SimpleScore (Subobject X)) (g : SimpleScore (Subobject Y)) :
    SimpleScore (Subobject (X ⊗ Y)) := boxAtoms f.grid_grid g.grid_grid

scoped infixr:70 " ⊠ᵢ " => SimpleScore.boxInt

theorem level_boxInt_le_iff :
    (f ⊠ᵢ g).level t ≤ x ↔ ∀ a b, t ≤ a+b → (f.level a).tensor (g.level b) ≤ x :=
  level_boxAtoms_le_iff ..

theorem le_level_boxInt (hs : t ≤ a+b) :
    (f.level a).tensor (g.level b) ≤ (f ⊠ᵢ g).level t := level_boxInt_le_iff.mp le_rfl _ _ hs

theorem boxInt_eq_boxAtoms (hf : f.Grid s) (hg : g.Grid r) : f ⊠ᵢ g = boxAtoms hf hg :=
  ext fun _ => eq_of_forall_ge_iff fun _ => level_boxInt_le_iff.trans (level_boxAtoms_le_iff ..).symm

theorem Grid.boxInt (hf : f.Grid s) (hg : g.Grid r) : (f ⊠ᵢ g).Grid (s+r) := by
  rw [boxInt_eq_boxAtoms hf hg, boxAtoms]
  apply (grid_atoms ..).mono
  intro a ha
  obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp ha
  obtain ⟨h₁,h₂⟩ := Finset.mem_product.mp hp
  exact Finset.add_mem_add h₁ h₂

theorem boxInt_le_iff {h} :
    f ⊠ᵢ g ≤ h ↔ ∀ a b, (f.level a).tensor (g.level b) ≤ h.level (a+b) :=
  ⟨fun he _ _ => (le_level_boxInt le_rfl).trans (he _),
    fun he _ => level_boxInt_le_iff.mpr fun _ _ hab => (he _ _).trans (h.antitone hab)⟩

@[gcongr] theorem boxInt_mono (hf : f ≤ f') (hg : g ≤ g') : f ⊠ᵢ g ≤ f' ⊠ᵢ g' :=
  boxInt_le_iff.mpr fun _ _ => (Subobject.tensor_mono (hf _) (hg _)).trans (le_level_boxInt le_rfl)

theorem level_boxInt_induction (p : Subobject (X ⊗ Y) → Prop) (hb : p ⊥)
    (hs : ∀ A B, p A → p B → p (A ⊔ B))
    (h : ∀ a b, t ≤ a+b → p ((f.level a).tensor (g.level b))) : p ((f ⊠ᵢ g).level t) := by
  rw [boxInt,boxAtoms,level_atoms]
  exact Finset.sup_induction hb (fun _ h _ => hs _ _ h)
    fun _ hi => h _ _ (Finset.mem_filter.mp hi).2

theorem strict_boxInt_le_iff :
    (f ⊠ᵢ g).strict t ≤ x ↔ ∀ a b, t < a+b → (f.level a).tensor (g.level b) ≤ x := by
  rw [strict_le_iff]
  exact ⟨fun h _ _ hab => (le_level_boxInt le_rfl).trans (h _ hab),
    fun h _ ht => level_boxInt_le_iff.mpr fun _ _ hab => h _ _ (ht.trans_le hab)⟩

section
variable (f f' g g')

theorem sup_boxInt : (f ⊔ f') ⊠ᵢ g = f ⊠ᵢ g ⊔ f' ⊠ᵢ g := by
  refine le_antisymm (boxInt_le_iff.mpr ?_) (sup_le
    (boxInt_mono le_sup_left le_rfl) (boxInt_mono le_sup_right le_rfl))
  intro a b
  rw [level_sup,level_sup,Subobject.sup_tensor]
  exact sup_le_sup (le_level_boxInt le_rfl) (le_level_boxInt le_rfl)

theorem boxInt_sup : f ⊠ᵢ (g ⊔ g') = f ⊠ᵢ g ⊔ f ⊠ᵢ g' := by
  refine le_antisymm (boxInt_le_iff.mpr ?_) (sup_le
    (boxInt_mono le_rfl le_sup_left) (boxInt_mono le_rfl le_sup_right))
  intro a b
  rw [level_sup,level_sup,Subobject.tensor_sup]
  exact sup_le_sup (le_level_boxInt le_rfl) (le_level_boxInt le_rfl)

theorem boxInt_shift_shift (s r) :
    f.shift s ⊠ᵢ g.shift r = (f ⊠ᵢ g).shift (s+r) := by
  refine ext fun t => ?_
  rw [level_shift]
  refine le_antisymm (level_boxInt_le_iff.mpr fun a b hab => ?_)
    (level_boxInt_le_iff.mpr fun a b hab => ?_)
  · rw [level_shift,level_shift]
    exact le_level_boxInt (by linarith)
  · have e := le_level_boxInt (f := f.shift s) (g := g.shift r)
      (show t ≤ a+s + (b+r) by linarith)
    simpa using e

theorem boxInt_shift (r) : f ⊠ᵢ g.shift r = (f ⊠ᵢ g).shift r := by
  simpa using boxInt_shift_shift f g 0 r

theorem shift_boxInt (r) : f.shift r ⊠ᵢ g = (f ⊠ᵢ g).shift r := by
  simpa using boxInt_shift_shift f g r 0

@[simp] theorem level_boxInt_zero :
    (f ⊠ᵢ (0 : SimpleScore (Subobject Y))).level t = (f.level t).tensor ⊤ := by
  refine le_antisymm (level_boxInt_le_iff.mpr fun a b hab => ?_) ?_
  · rw [level_zero]
    split
    · exact Subobject.tensor_mono (f.antitone (by linarith)) le_rfl
    · simp
  · simpa using le_level_boxInt (f := f) (g := (0 : SimpleScore (Subobject Y))) (add_zero t).ge

@[simp] theorem level_zero_boxInt :
    ((0 : SimpleScore (Subobject X)) ⊠ᵢ g).level t = (⊤ : Subobject X).tensor (g.level t) := by
  refine le_antisymm (level_boxInt_le_iff.mpr fun a b hab => ?_) ?_
  · rw [level_zero]
    split
    · exact Subobject.tensor_mono le_rfl (g.antitone (by linarith))
    · simp
  · simpa using le_level_boxInt (f := (0 : SimpleScore (Subobject X))) (g := g) (zero_add t).ge

@[simp] theorem boxInt_zero_zero :
    (0 : SimpleScore (Subobject X)) ⊠ᵢ (0 : SimpleScore (Subobject Y)) = 0 := by
  refine ext fun t => ?_
  rw [level_zero_boxInt,level_zero,level_zero]
  split <;> simp

@[simp] theorem boxInt_const_const (r s) :
    (const r : SimpleScore (Subobject X)) ⊠ᵢ (const s : SimpleScore (Subobject Y)) =
      const (r+s) := by
  simpa using boxInt_shift_shift (0 : SimpleScore (Subobject X)) (0 : SimpleScore (Subobject Y)) r s

theorem scale_boxInt (r) : (f ⊠ᵢ g).scale r = f.scale r ⊠ᵢ g.scale r := by
  by_cases hr : 0 < r
  · refine ext fun t => ?_
    rw [level_scale _ hr]
    refine le_antisymm (level_boxInt_le_iff.mpr fun a b hab => ?_)
      (level_boxInt_le_iff.mpr fun a b hab => ?_)
    · rw [div_le_iff₀ hr,add_mul] at hab
      have h := le_level_boxInt (f := f.scale r) (g := g.scale r) hab
      rwa [level_scale _ hr,level_scale _ hr,
        mul_div_cancel_right₀ _ hr.ne',mul_div_cancel_right₀ _ hr.ne'] at h
    · rw [level_scale _ hr,level_scale _ hr]
      exact le_level_boxInt (by rw [← add_div]; gcongr)
  · simp [scale,hr]

end

theorem Maps.boxInt {k : SimpleScore (Subobject X')} {l : SimpleScore (Subobject Y')}
    {p : X ⟶ X'} {q : Y ⟶ Y'} (hp : f.Maps p k) (hq : g.Maps q l) :
    (f ⊠ᵢ g).Maps (p ⊗ₘ q) (k ⊠ᵢ l) := by
  refine maps_iff.mpr fun t => level_boxInt_le_iff.mpr fun a b hab => ?_
  rw [← Subobject.push_le_iff_le_pull,Subobject.push_tensor]
  exact (Subobject.tensor_mono (hp _) (hq _)).trans (le_level_boxInt hab)

theorem push_level_boxInt_le_iff {p : X ⊗ Y ⟶ Z} {z} :
    ((f ⊠ᵢ g).level t).push p ≤ z ↔
      ∀ a b, t ≤ a+b → ((f.level a).tensor (g.level b)).push p ≤ z := by
  simp only [Subobject.push_le_iff_le_pull,level_boxInt_le_iff]

theorem tensor_level_boxInt_le_iff {z : Subobject Z} {w} :
    ((f ⊠ᵢ g).level t).tensor z ≤ w ↔
      ∀ a b, t ≤ a+b → ((f.level a).tensor (g.level b)).tensor z ≤ w :=
  ⟨fun h _ _ hab => (Subobject.tensor_mono (le_level_boxInt hab) le_rfl).trans h,
    level_boxInt_induction (fun y => y.tensor z ≤ w) (by simp)
      (fun _ _ ha hb => by rw [Subobject.sup_tensor]; exact sup_le ha hb)⟩

theorem tensor_level_boxInt_le_iff' {z : Subobject Z} {w} :
    z.tensor ((f ⊠ᵢ g).level t) ≤ w ↔
      ∀ a b, t ≤ a+b → z.tensor ((f.level a).tensor (g.level b)) ≤ w :=
  ⟨fun h _ _ hab => (Subobject.tensor_mono le_rfl (le_level_boxInt hab)).trans h,
    level_boxInt_induction (fun y => z.tensor y ≤ w) (by simp)
      (fun _ _ ha hb => by rw [Subobject.tensor_sup]; exact sup_le ha hb)⟩

section
variable (f g)

theorem push_boxInt (p : X ⟶ X') (q : Y ⟶ Y') [Epi p] [Epi q] :
    (f ⊠ᵢ g).push (p ⊗ₘ q) = f.push p ⊠ᵢ g.push q := by
  refine ext fun t => eq_of_forall_ge_iff fun w => ?_
  rw [level_push,push_level_boxInt_le_iff,level_boxInt_le_iff]
  simp only [Subobject.push_tensor,level_push]

theorem move_boxInt (e : X ≅ X') (d : Y ≅ Y') :
    (f ⊠ᵢ g).move (e ⊗ᵢ d) = f.move e ⊠ᵢ g.move d := push_boxInt f g e.hom d.hom

theorem boxInt_comm [BraidedCategory C] : (f ⊠ᵢ g).move (β_ X Y) = g ⊠ᵢ f := by
  refine ext fun t => eq_of_forall_ge_iff fun w => ?_
  rw [level_move,push_level_boxInt_le_iff,level_boxInt_le_iff]
  rw [forall_comm]
  simp only [Subobject.push_tensor_braiding,add_comm]

theorem boxInt_assoc (k : SimpleScore (Subobject Z)) :
    ((f ⊠ᵢ g) ⊠ᵢ k).move (α_ X Y Z) = f ⊠ᵢ g ⊠ᵢ k := by
  refine ext fun t => eq_of_forall_ge_iff fun w => ?_
  rw [level_move,Subobject.push_le_iff_le_pull]
  simp only [level_boxInt_le_iff,tensor_level_boxInt_le_iff,tensor_level_boxInt_le_iff']
  simp only [← Subobject.push_le_iff_le_pull,Subobject.push_tensor_associator]
  exact ⟨fun h a s ht b c hs => h (a+b) c (by linarith) a b le_rfl,
    fun h s c ht a b hs => h a (b+c) (by linarith) b c le_rfl⟩

theorem boxInt_unit_left : (0 ⊠ᵢ f).move (λ_ X) = f := by
  refine ext fun t => ?_
  rw [level_move,level_zero_boxInt,Subobject.push_top_tensor_leftUnitor]

theorem boxInt_unit_right : (f ⊠ᵢ 0).move (ρ_ X) = f := by
  refine ext fun t => ?_
  rw [level_move,level_boxInt_zero,Subobject.push_tensor_top_rightUnitor]

theorem boxInt_add_add_le (f' : SimpleScore (Subobject X)) (g' : SimpleScore (Subobject Y)) :
    (f + f') ⊠ᵢ (g + g') ≤ f ⊠ᵢ g + f' ⊠ᵢ g' := by
  refine boxInt_le_iff.mpr fun s t => ?_
  let w := (f ⊠ᵢ g + f' ⊠ᵢ g').level (s+t)
  refine level_add_induction (fun U : Subobject X => U.tensor ((g + g').level t) ≤ w)
    (by simp) (fun _ _ ha hb => by rw [Subobject.sup_tensor]; exact sup_le ha hb)
    (fun a a' ha => ?_)
  refine level_add_induction (fun V => (f.level a ⊓ f'.level a').tensor V ≤ w)
    (by simp) (fun _ _ ha hb => by rw [Subobject.tensor_sup]; exact sup_le ha hb)
    (fun b b' hb => ?_)
  exact le_trans (le_inf
    ((Subobject.tensor_mono inf_le_left inf_le_left).trans (le_level_boxInt le_rfl))
    ((Subobject.tensor_mono inf_le_right inf_le_right).trans (le_level_boxInt le_rfl)))
    (inf_le_level_add (by linarith))

end
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.SimpleScore
