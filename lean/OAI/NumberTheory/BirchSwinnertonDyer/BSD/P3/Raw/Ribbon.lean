module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Sheet
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Ribbon.Valid

/-!
# Scalar ribbons
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Raw
open Common P4

variable {C : Context} {a : Spokes}


/-- For an LC observable it suffices to compare at one finite level. -/
lemma finite_compare {X Z I : Type*} [TopologicalSpace X] [CompactSpace X]
    [Nonempty I] {f : X → Z} (hf : IsLocallyConstant f)
    (S : I → Set (X × X)) (hs : ∀ i, IsClosed (S i))
    (hd : Directed (· ⊇ ·) S)
    (h : ∀ x y, (∀ i, (x,y) ∈ S i) → f x = f y) :
    ∃ i, ∀ x y, (x,y) ∈ S i → f x = f y := by
  have hc : IsCompact {p : X × X | f p.1 ≠ f p.2} :=
    IsClosed.isCompact
      (((hf.comp_continuous continuous_fst).prodMk
         (hf.comp_continuous continuous_snd)) (Set.diagonal Z)).isClosed_compl
  obtain ⟨i,hi⟩ := hc.elim_directed_cover (fun i => (S i)ᶜ)
    (fun i => (hs i).isOpen_compl)
    (by
      rintro ⟨x,y⟩ e
      obtain ⟨i,hi⟩ := not_forall.mp (mt (h x y) e)
      exact Set.mem_iUnion.mpr ⟨i,hi⟩)
    (by
      intro i j
      obtain ⟨k,u,v⟩ := hd i j
      exact ⟨k,Set.compl_subset_compl.mpr u,Set.compl_subset_compl.mpr v⟩)
  exact ⟨i,fun x y he => by_contradiction fun e => hi (a := (x,y)) e he⟩

open P2

lemma eq_of_res (x y : G) (h : ∀ F : Level, F.res x = F.res y) : x = y := by
  ext t
  obtain ⟨F, ht⟩ := Level.exists_mem t
  exact (Level.coe_res (F := F) x ⟨t,ht⟩).symm.trans
    (by rw [h, Level.coe_res])

lemma lc_level {Z : Type*} {f : G → Z} (h : IsLocallyConstant f) :
    ∃ F : Level, Function.FactorsThrough f F.res := by
  obtain ⟨F, hF⟩ := finite_compare h (fun F : Level => {p | F.res p.1 = F.res p.2})
    (fun F => isClosed_eq (F.continuous_res.comp continuous_fst)
      (F.continuous_res.comp continuous_snd))
    (by
      have mono (F K : Level) (h : F ≤ K) (x y : G) (e : K.res x = K.res y) :
          F.res x = F.res y := by simpa using congrArg (Level.restr h) e
      intro F K
      exact ⟨F ⊔ K, fun _ => mono _ _ le_sup_left _ _, fun _ => mono _ _ le_sup_right _ _⟩)
    (fun x y e => congrArg f (eq_of_res x y e))
  exact ⟨F, fun _ _ e => hF _ _ e⟩

lemma Valid.spoke (h : Valid C a) (i : ℝ) : (a.spoke i).Valid := lc_level (h.lc i)

lemma Valid.arithmetic (h : Valid C a) : a.Arithmetic :=
  fun i _ => h.spoke i

namespace Sheet

variable (D : Sheet C)

/-- Scalar star, as a ribbon at physical scale. -/
@[instance_reducible]
def ribbon (a : Spokes) : Ribbon :=
  ⟨a, D, 1, 1⟩

@[simp] lemma ribbon_star (a) : (D.ribbon a).star = a := rfl
@[simp] lemma ribbon_base (a) : (D.ribbon a).base = D := rfl
@[simp] lemma ribbon_coeff (a) : (D.ribbon a).coeff = 1 := rfl
@[simp] lemma ribbon_width (a) : (D.ribbon a).width = D.width := rfl

lemma ribbon_axes (a) : (D.ribbon a).axes C = ↑a.face ∪ D.box.live := rfl

lemma valid (h : Valid C a) : (D.ribbon a).Valid C where
  finite := a.face.finite_toSet.union D.box.finite_live
  subset := Set.union_subset h.live D.live
  arithmetic := h.arithmetic
  spectator i _ := (D.width_pos i).le
  pos := zero_lt_one

lemma passive (a) : (D.ribbon a).Passive :=
  fun i _ => (D.width_pos i).le

@[simp] lemma ribbon_margin (a) : (D.ribbon a).margin C = 0 := by simp [Ribbon.margin]

end Sheet

lemma cash_le (w : Spoke) (z) {b B : ℝ} (h : |b| ≤ B) :
    w.cash z b ≤ w.cash z (-B) := by
  have h₁ : w.pull z b ≤ w.pull z (-B) := by
    simp [Spoke.pull]
    exact h.trans (le_abs_self _)
  have h₂ : |b - w.mass| ≤ |-B - w.mass| := by
    rw [show -B - w.mass = -(B + w.mass) by ring, abs_neg]
    exact (abs_sub _ _).trans
      ((add_le_add h (abs_of_nonneg w.mass_nonneg).le).trans (le_abs_self _))
  unfold Spoke.cash Spoke.core
  gcongr
  · exact w.price_mono le_rfl h₁
  · exact w.toll_mono le_rfl h₂

/-- Uniform concentration threshold at a bound on the leaf widths. -/
def clearance (a : Spokes) (B : ℝ) :=
  ∑ i ∈ a.face.erase a.root, (a.spoke i).cash 1 (-B)

lemma Sheet.ceil_le (D : Sheet C) {B : ℝ} (h : ∀ i, a.Leaf i → D.width i ≤ B) :
    (D.ribbon a).ceil C + D.width a.root ≤ clearance a B := by
  rw [Ribbon.ceil, D.ribbon_margin, zero_add, D.ribbon_width, D.ribbon_star, sub_add_cancel]
  apply Finset.sum_le_sum
  intro i hi
  have hi' : a.Leaf i := ((D.ribbon a).mem_leaves).mp hi
  exact cash_le _ _ (by rw [D.ribbon_width, abs_of_pos (D.width_pos i)]; exact h i hi')

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Raw
