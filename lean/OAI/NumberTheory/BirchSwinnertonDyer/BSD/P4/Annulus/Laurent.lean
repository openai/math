module
public import Mathlib.Data.Int.Interval
public import OAI.NumberTheory.BirchSwinnertonDyer.CategoryTheory.ExactPair
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.InfRank
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.TowerDefs
public import Mathlib.CategoryTheory.Abelian.GrothendieckAxioms.Basic
public import OAI.NumberTheory.BirchSwinnertonDyer.CategoryTheory.Directed


@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Annulus

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits



open Preadditive

variable {C : Type*} [Category* C] [HasCoproductsOfShape ℤ C]

/-- Laurent polynomials in one variable with coefficients in an object. -/
def Pols : C ⥤ C :=
  Functor.const (Discrete ℤ) ⋙ colim

namespace Pols

variable {X Y : C}

def mon (X : C) (i : ℤ) : X ⟶ Pols.obj X :=
  colimit.ι ((Functor.const (Discrete ℤ)).obj X) ⟨i⟩

@[reassoc]
lemma mon_map (f : X ⟶ Y) (i : ℤ) :
    mon X i ≫ Pols.map f = f ≫ mon Y i :=
  ι_colimMap ((Functor.const (Discrete ℤ)).map f) ⟨i⟩

def fold (f : ℤ → (X ⟶ Y)) : Pols.obj X ⟶ Y :=
  colimit.desc ((Functor.const (Discrete ℤ)).obj X)
    { pt := Y, ι := Discrete.natTrans (fun i => f i.as) }

@[reassoc]
lemma mon_fold (f : ℤ → (X ⟶ Y)) (i : ℤ) : mon X i ≫ fold f = f i :=
  colimit.ι_desc (F := (Functor.const (Discrete ℤ)).obj X)
    { pt := Y, ι := Discrete.natTrans (fun i => f i.as) } ⟨i⟩

lemma ext {f g : Pols.obj X ⟶ Y} (h : ∀ i, mon X i ≫ f = mon X i ≫ g) : f = g :=
  colimit.hom_ext (fun i => h i.as)

/-- The indeterminate. -/
def z : (Pols : C ⥤ C) ⟶ Pols where
  app X := fold (fun i => mon X (i+1))
  naturality X Y f := by
    apply ext
    intro i
    rw [mon_map_assoc, mon_fold, mon_fold_assoc, mon_map]

@[reassoc]
lemma mon_z (X : C) (i : ℤ) : mon X i ≫ z.app X = mon X (i+1) :=
  mon_fold (fun i => mon X (i+1)) i

variable [Abelian C]

instance : PreservesFiniteColimits (Pols : C ⥤ C) := by unfold Pols; infer_instance

instance [HasExactColimitsOfShape (Discrete ℤ) C] :
    PreservesFiniteLimits (Pols : C ⥤ C) := by unfold Pols; infer_instance

instance : (Pols : C ⥤ C).Additive where
  map_add {X Y f g} := ext fun i => by rw [comp_add, mon_map, mon_map, mon_map, add_comp]


instance (X : C) : IsIso (z.app X) :=
  ⟨fold (fun i => mon X (i-1)), ext fun i => by rw [mon_z_assoc, mon_fold, add_sub_cancel_right,
      Category.comp_id],
    ext fun i => by rw [mon_fold_assoc, mon_z, sub_add_cancel, Category.comp_id]⟩

/-! ## Division -/

variable (s : 𝟭 C ⟶ 𝟭 C)

def r (X : C) : Pols.obj X ⟶ Pols.obj X :=
  z.app X - (show Pols.obj X ⟶ Pols.obj X from s.app (Pols.obj X))

omit [HasCoproductsOfShape ℤ C] [Abelian C] in
@[reassoc]
lemma scalar_comm (f : X ⟶ Y) : f ≫ s.app Y = s.app X ≫ f :=
  s.naturality f

@[reassoc]
lemma mon_r (X : C) (i : ℤ) :
    mon X i ≫ r s X = mon X (i+1) - (show X ⟶ X from s.app X) ≫ mon X i := by
  rw [r, comp_sub, mon_z, scalar_comm]

section
variable [IsIso (s.app X)]

/-- Prescribe composites after z−s and the constant inclusion independently. -/
lemma solve (a : Pols.obj X ⟶ Y) (b : X ⟶ Y) :
    ∃ f : Pols.obj X ⟶ Y, r s X ≫ f = a ∧ mon X 0 ≫ f = b := by
  let g (i : ℤ) : X ⟶ Y := Int.inductionOn' (motive:=fun _ => X ⟶ Y) i 0 b
    (fun j _ h => mon X j ≫ a + (show X ⟶ X from s.app X) ≫ h)
    (fun j _ h => inv (s.app X) ≫ (h - mon X (j-1) ≫ a))
  refine ⟨fold g, ext fun i => ?_, ?_⟩
  · rw [mon_r_assoc, sub_comp, Category.assoc, mon_fold, mon_fold]
    unfold g
    by_cases h : 0 ≤ i
    · rw [Int.inductionOn'_add_one h, add_sub_cancel_right]
    · obtain ⟨j,rfl⟩ : ∃ j, i = j-1 := ⟨i+1, by omega⟩
      rw [sub_add_cancel, Int.inductionOn'_sub_one (show j ≤ 0 by omega),
        IsIso.hom_inv_id_assoc, sub_sub_cancel]
  · rw [mon_fold]; exact Int.inductionOn'_self

/-- Joint uniqueness on a (possibly unbounded) interval containing zero.
We formulate the bounds via edge propagation out from zero. -/
lemma unique_on (T : ℤ → Prop)
    (pos : ∀ j ≥ 0, T (j+1) → T j) (neg : ∀ j ≤ 0, T (j-1) → T j)
    {f g : Pols.obj X ⟶ Y}
    (h : ∀ j, T j → T (j+1) → mon X j ≫ r s X ≫ f = mon X j ≫ r s X ≫ g)
    (k : mon X 0 ≫ f = mon X 0 ≫ g) (i : ℤ) :
    T i → mon X i ≫ f = mon X i ≫ g := by
  have step (j : ℤ) (a : T j) (b : T (j+1)) :
      (mon X j ≫ f = mon X j ≫ g) ↔ (mon X (j+1) ≫ f = mon X (j+1) ≫ g) := by
    have e := h j a b
    simp only [mon_r_assoc, sub_comp, Category.assoc] at e
    constructor
    · intro he; rwa [he, sub_left_inj] at e
    · intro he; rwa [he, sub_right_inj, cancel_epi] at e
  induction i using Int.inductionOn' with
  | b => exact 0
  | zero => exact fun _ => k
  | succ j hj ih =>
    intro z
    have t := pos j hj z
    exact (step j t z).mp (ih t)
  | pred j hj ih =>
    intro z
    have t := neg j hj z
    have := step _ z
    rw [sub_add_cancel] at this
    exact (this t).mpr (ih t)

lemma unique {f g : Pols.obj X ⟶ Y} (h : r s X ≫ f = r s X ≫ g)
    (k : mon X 0 ≫ f = mon X 0 ≫ g) : f = g :=
  ext fun i => unique_on s (fun _ => True) (by simp) (by simp)
    (fun _ _ _ => by rw [h]) k i trivial

variable (X)

def div : Pols.obj X ⟶ Pols.obj X := (solve s (𝟙 _) 0).choose

def eval : Pols.obj X ⟶ X := (solve s 0 (𝟙 _)).choose

@[reassoc]
lemma r_div : r s X ≫ div X s = 𝟙 _ := (solve s (𝟙 _) 0).choose_spec.1

@[reassoc]
lemma mon_div : mon X 0 ≫ div X s = 0 := (solve s (𝟙 _) 0).choose_spec.2

@[reassoc]
lemma r_eval : r s X ≫ eval X s = 0 := (solve s 0 (𝟙 _)).choose_spec.1

@[reassoc]
lemma mon_eval : mon X 0 ≫ eval X s = 𝟙 _ := (solve s 0 (𝟙 _)).choose_spec.2

def splitting : (ShortComplex.mk _ _ (r_eval X s)).Splitting :=
  .mk (div X s) (mon X 0) (r_div X s) (mon_eval X s) (unique s
    (by change _ ≫ (_ ≫ r s X + eval X s ≫ _) = _
        rw [comp_add, r_div_assoc, r_eval_assoc, zero_comp, add_zero, Category.comp_id])
    (by change _ ≫ (_ ≫ r s X + eval X s ≫ _) = _
        rw [comp_add, mon_div_assoc, mon_eval_assoc, zero_comp, zero_add, Category.comp_id]))

instance : Mono (r s X) := (splitting X s).shortExact.mono_f

@[reassoc]
lemma z_eval : z.app X ≫ eval X s = eval X s ≫ s.app X := by
  rw [scalar_comm, ← sub_eq_zero, ← sub_comp]
  exact r_eval X s

variable {X}

@[reassoc]
lemma map_eval [IsIso (s.app Y)] (f : X ⟶ Y) :
    Pols.map f ≫ eval Y s = eval X s ≫ f := by
  have h : r s X ≫ Pols.map f = Pols.map f ≫ r s Y := by
    rw [r, r, sub_comp, comp_sub, z.naturality, scalar_comm]
  refine unique s ?_ ?_
  · rw [reassoc_of% h, r_eval, r_eval_assoc, comp_zero, zero_comp]
  · rw [mon_map_assoc, mon_eval, mon_eval_assoc, Category.comp_id]

end

/-! ## Support -/

open Subobject SharedCat


/-- Supported on [a,b]. -/
def slim (X : C) (a b : ℤ) : Subobject (Pols.obj X) :=
  (Finset.Icc a b).sup (fun i => imageSubobject (mon X i))

lemma slim_le {a b : ℤ} {T : Subobject (Pols.obj X)}
    (h : ∀ i, a ≤ i ∧ i ≤ b → imageSubobject (mon X i) ≤ T) :
    slim X a b ≤ T :=
  Finset.sup_le fun i hi => h i (Finset.mem_Icc.mp hi)

lemma mon_le {a b i : ℤ} (h : a ≤ i ∧ i ≤ b) :
    imageSubobject (mon X i) ≤ slim X a b :=
  Finset.le_sup (f:=fun j => imageSubobject (mon X j)) (Finset.mem_Icc.mpr h)

lemma slim_mono {a b a' b' : ℤ} (ha : a' ≤ a) (hb : b ≤ b') :
    slim X a b ≤ slim X a' b' :=
  slim_le fun _ h => mon_le ⟨ha.trans h.1, h.2.trans hb⟩

lemma slim_pull {a b : ℤ} {f : Pols.obj X ⟶ Y} {T : Subobject Y}
    (h : ∀ i, a ≤ i ∧ i ≤ b → mon X i ≫ f ≫ T.proj = 0) :
    slim X a b ≤ T.pull f := by
  refine slim_le fun i hi => ?_
  rw [← pull_proj_bot T, ← pull_comp, pull_bot, image_le_kernel_iff]
  exact h i hi


lemma mon_proj {a b i : ℤ} (h : a ≤ i ∧ i ≤ b) :
    mon X i ≫ (slim X a b).proj = 0 := by
  rw [← image_le_kernel_iff, ← pull_bot, pull_proj_bot]
  exact mon_le h

/-- z−s expands support on the right only, exactly: multiplying has preimage
of [a,b] precisely [a,b−1] for a ≤ 0 ≤ b. -/
lemma expand [IsIso (s.app X)] {a b : ℤ} (ha : a ≤ 0) (hb : 0 ≤ b) :
    (slim X a b).pull (r s X) = slim X a (b-1) := by
  apply le_antisymm
  · have h : slim X a b ≤ (slim X a (b-1)).pull (div X s) := by
      refine slim_pull fun i hi => ?_
      rw [← comp_zero (f:=mon X i)]
      refine unique_on s (fun j => a ≤ j ∧ j ≤ b) (by omega) (by omega) ?_ ?_ i hi
      · intro j hj hj'
        rw [r_div_assoc, mon_proj (by omega), comp_zero, comp_zero]
      · rw [mon_div_assoc, zero_comp, comp_zero]
    exact (pull_mono (r s X) h).trans (by rw [← pull_comp, r_div, pull_id])
  · refine slim_pull fun i hi => ?_
    rw [mon_r_assoc, sub_comp, mon_proj (by omega), Category.assoc, mon_proj (by omega),
      comp_zero, sub_zero]

lemma slim_union [SubobjectComplete C] (X : C) :
    ⨆ n : ℕ, slim X (-n) n = ⊤ := by
  have h : (⨆ i : Discrete ℤ, imageSubobject (mon X i.as)) = ⊤ :=
    (colimit.isColimit ((Functor.const (Discrete ℤ)).obj X)).iSup_image_eq_top
  exact top_unique (h.ge.trans (iSup_le fun i => le_iSup_of_le i.as.natAbs (mon_le (by omega))))

variable [LengthInf C]

lemma slim_finite (h : elen X ≠ ⊤) (a b : ℤ) :
    esize (slim X a b) ≠ ⊤ := by
  refine ne_top_of_le_ne_top ?_ (esize_finset_sup_le ..)
  generalize Finset.Icc a b = s
  induction s using Finset.induction_on with
  | empty => simp
  | insert i _ hi ih =>
    rw [Finset.sum_insert hi, esize_imageSubobject]
    exact ENNReal.add_ne_top.mpr ⟨ne_top_of_le_ne_top h (erk_le_elen_source _), ih⟩

lemma step_slim (X : C) (a b : ℤ) : edefect (slim X a b) (slim X a (b-1)) ≤ elen X := by
  have h : slim X a b ≤ imageSubobject (mon X b) ⊔ slim X a (b-1) := by
    refine slim_le fun i hi => ?_
    rcases eq_or_ne i b with rfl|hne
    · exact le_sup_left
    · exact le_sup_of_le_right (mon_le (by omega))
  refine (edefect_mono_left h _).trans ?_
  rw [edefect_sup_of_le _ le_rfl]
  exact (edefect_le_esize ..).trans (by rw [esize_imageSubobject]; exact erk_le_elen_source _)

end Pols
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Annulus
