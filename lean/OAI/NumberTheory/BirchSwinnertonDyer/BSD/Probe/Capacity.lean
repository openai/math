module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Probe.PartProd


@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory
open scoped ENNReal

namespace BSD.Probe

open RAb RAb.Part

universe u v

variable {P : Probe.{u}} {X Y : P.RAb} {U V : P.C} {A B C : X.Part} {x : X U} {r : ℝ≥0∞}

theorem h_le (g : ∀ ⦃U⦄ ⦃x : X U⦄, A x → B.cost x ≤ r) : h A B ≤ r :=
  iSup_le fun _ => iSup_le fun _ => iSup_le fun hx => g hx

theorem cost_le_h (B : X.Part) (hx : A x) : B.cost x ≤ h A B :=
  le_iSup_of_le U (le_iSup_of_le x (le_iSup_of_le hx le_rfl))

theorem h_le_iff : h A B ≤ r ↔ ∀ ⦃U⦄ ⦃x : X U⦄, A x → B.cost x ≤ r :=
  ⟨fun g _ _ hx => (cost_le_h _ hx).trans g,h_le⟩

namespace RAb.Part

@[gcongr] theorem cost_anti (x : X U) (g : A ≤ B) : B.cost x ≤ A.cost x :=
  cost_mono fun _ hx => g hx

theorem cost_le_res (B : X.Part) (x : X U) (f : V ⟶ U) :
    B.cost x ≤ P.loss f + B.cost (X.res f x) := by
  simpa [cost] using cost_le_restrict (fun f => B (X.res f x)) f

theorem cost_eq_zero (a : A x) : A.cost x = 0 :=
  nonpos_iff_eq_zero.mp <|
    (cost_le (𝟙 _) (A.res _ a)).trans (P.loss_id _).le

@[simp] theorem cost_zero (A : X.Part) : A.cost (0 : X U) = 0 :=
  cost_eq_zero A.zero

theorem cost_le_loc (g : Loc (fun f => A.cost (X.res f x) ≤ r)) :
    A.cost x ≤ r := by
  rw [← zero_add r]
  rw [← g.cost_zero]
  exact cost_bind _ fun f hf => by simpa [cost] using hf

theorem mem_iff_cost : A x ↔ ∀ {V} (f : V ⟶ U), A.cost (X.res f x) = 0 := by
  refine ⟨fun a _ f => cost_eq_zero (A.res f a), fun g => ?_⟩
  apply of_loc
  constructor
  · intro V f hf
    rw [X.res_silent f hf]
    exact A.zero
  · intro V f
    rw [← nonpos_iff_eq_zero, ←g f]
    exact cost_mono fun {_} b hb {_} c => by simpa using A.res c hb

theorem cost_triangle (x : X U) (A B : X.Part) :
    B.cost x ≤ A.cost x + h A B :=
  cost_bind _ fun f hf => by simpa [cost] using cost_le_h B hf

theorem cost_inf (a : A x) (B : X.Part) :
    (A ⊓ B).cost x = B.cost x :=
  le_antisymm (cost_mono fun f b => ⟨A.res f a,b⟩) (cost_anti _ inf_le_right)

theorem cost_preimage (B : Y.Part) (f : X ⟶ Y) (x : X U) :
    (B.preimage f).cost x = B.cost (f x) := by simp [cost]

@[simp] theorem cost_neg (A : X.Part) (x : X U) :
    (-A).cost (-x) = A.cost x := by simp [cost]

end RAb.Part

@[gcongr] theorem h_mono {A' B' : X.Part} (a : A ≤ A') (b : B' ≤ B) :
    h A B ≤ h A' B' :=
  h_le fun _ _ hx => (cost_anti _ b).trans (cost_le_h _ (a hx))

theorem h_mono_left (a : A ≤ B) (C : X.Part) :
    h A C ≤ h B C := h_mono a le_rfl

theorem h_anti_right (A : X.Part) (b : B ≤ C) :
    h A C ≤ h A B := h_mono le_rfl b

@[simp] theorem h_eq_zero : h A B = 0 ↔ A ≤ B := by
  rw [← nonpos_iff_eq_zero, h_le_iff]
  simp only [nonpos_iff_eq_zero]
  exact ⟨fun g _ _ a => mem_iff_cost.mpr fun f => g (A.res f a),
    fun g _ _ a => cost_eq_zero (g a)⟩

@[simp] theorem h_self (A : X.Part) : h A A = 0 := h_eq_zero.mpr le_rfl
@[simp] theorem h_top (A : X.Part) : h A ⊤ = 0 := h_eq_zero.mpr le_top
@[simp] theorem h_bot_left (A : X.Part) : h ⊥ A = 0 := h_eq_zero.mpr bot_le
@[simp] theorem h_zero_left (A : X.Part) : h 0 A = 0 := h_eq_zero.mpr bot_le


theorem h_triangle (A B C : X.Part) :
    h A C ≤ h A B + h B C :=
  h_le fun _ _ hx => (cost_triangle ..).trans (add_le_add (cost_le_h _ hx) le_rfl)

theorem h_inf_of_le (g : A ≤ B) (C : X.Part) :
    h A (B ⊓ C) = h A C :=
  le_antisymm
    (h_le fun _ _ hx => (cost_inf (g hx) _).le.trans (cost_le_h _ hx))
    (h_anti_right _ inf_le_right)

@[simp] theorem h_inf_self (A B : X.Part) : h A (A ⊓ B) = h A B :=
  h_inf_of_le le_rfl B

@[simp] theorem h_inf_self' (A B : X.Part) : h A (B ⊓ A) = h A B := by
  rw [inf_comm, h_inf_self]

theorem h_triangle_inf (A B C : X.Part) :
    h A C ≤ h A B + h (A ⊓ B) C := by
  simpa using h_triangle A (A ⊓ B) C

theorem h_inf_le (A B C : X.Part) :
    h A (B ⊓ C) ≤ h A B + h A C := by
  refine (h_triangle_inf _ B _).trans (add_le_add le_rfl ?_)
  rw [h_inf_of_le inf_le_right]
  exact h_mono_left inf_le_left _

theorem h_image (A : X.Part) (f : X ⟶ Y) (B : Y.Part) :
    h (A.image f) B = h A (B.preimage f) := by
  apply le_antisymm <;> apply h_le
  · intro U y hy
    apply cost_le_loc
    apply ((image_apply ..).mp hy).mono
    rintro V a ⟨x,hx,e⟩
    rw [← e, ← cost_preimage]
    exact cost_le_h _ hx
  · intro U x hx
    rw [cost_preimage]
    exact cost_le_h _ (mem_image f hx)


theorem h_image_le (A B : X.Part) (f : X ⟶ Y) :
    h (A.image f) (B.image f) ≤ h A B := by
  rw [h_image]
  exact h_anti_right _ ((gc f).le_u_l _)

theorem h_preimage_le (A B : Y.Part) (f : X ⟶ Y) :
    h (A.preimage f) (B.preimage f) ≤ h A B := by
  rw [← h_image]
  exact h_mono_left ((gc f).l_u_le _) _

@[simp] theorem h_neg (A B : X.Part) : h (-A) (-B) = h A B := by
  simpa using h_image A (-(𝟙 X)) (-B)

theorem h_iSup {ι : Sort*} (A : ι → X.Part) (B : X.Part) :
    h (⨆ i, A i) B = ⨆ i, h (A i) B := by
  cases isEmpty_or_nonempty ι
  · simp
  refine le_antisymm (h_le ?_) (iSup_le fun i => h_mono_left (le_iSup _ i) _)
  intro U x hx
  apply cost_le_loc
  apply ((Part.iSup_apply ..).mp hx).mono
  rintro V a ⟨i,h⟩
  exact le_iSup_of_le i (cost_le_h _ h)

theorem h_sup (A B C : X.Part) :
    h (A ⊔ B) C = h A C ⊔ h B C := by
  simpa [iSup_bool_eq] using h_iSup (fun b : Bool => bif b then A else B) C

theorem h_le_entropy (A B : X.Part) : h A B ≤ X.entropy :=
  h_mono le_top bot_le

theorem h_eq_iSup (A B : X.Part) :
    h A B = ⨆ z : Σ U : P.C, {x : X U // A x}, B.cost z.2.val :=
  le_antisymm
    (h_le fun U x hx => le_iSup_of_le ⟨U,x,hx⟩ le_rfl)
    (iSup_le fun z => cost_le_h _ z.2.property)

theorem h_add_le {s : ℝ≥0∞} (g : ∀ ⦃U⦄ ⦃x : X U⦄, A x → B.cost x + s ≤ r) :
    h A B + s ≤ r := by
  have : Nonempty (Σ U : P.C, {x : X U // A x}) := ⟨P.k.term,0,A.zero⟩
  rw [h_eq_iSup, ENNReal.iSup_add]
  exact iSup_le fun z => g z.2.property

theorem add_h_le {s : ℝ≥0∞} (g : ∀ ⦃U⦄ ⦃x : X U⦄, A x → s + B.cost x ≤ r) :
    s + h A B ≤ r := by
  rw [add_comm]; apply h_add_le; intros U x hx; rw [add_comm]; exact g hx


theorem cost_lower (x : X U) (y : Y V) (C : (X.prod Y).Part) :
    (C.image (fst _ _)).cost x + (C.preimage (pair 0 (𝟙 Y))).cost y ≤
      C.cost (U := P.k.prod U V) (X.res P.k.fst x, Y.res P.k.snd y) := by
  apply le_cost
  intro W a ha
  let f := a ≫ P.k.fst
  let g := a ≫ P.k.snd
  have hfg : C (X.res f x, Y.res g y) := by simpa [f,g] using ha
  have eq : P.k.pair f g = a := P.k.prod_ext (P.k.pair_fst ..) (P.k.pair_snd ..)
  rw [← eq, P.loss_pair]
  apply add_le_add
  · exact cost_le f (mem_image (fst X Y) hfg)
  · apply cost_le
    have := C.res (P.k.ι f) hfg
    rw [prod_res_mk, ← X.res_comp, ← Y.res_comp, X.res_silent _ (P.k.silent_fiber _)] at this
    exact this

theorem h_lower (A : X.Part) (B : Y.Part) (C : (X.prod Y).Part) :
    h A (C.image (fst _ _)) + h B (C.preimage (pair 0 (𝟙 Y))) ≤ h (A.prod B) C :=
  h_add_le fun _ _ hx => add_h_le fun _ _ hy =>
    (cost_lower ..).trans (cost_le_h _ ⟨A.res _ hx,B.res _ hy⟩)


theorem h_prod (A A' : X.Part) (B B' : Y.Part) :
    h (A.prod B) (A'.prod B') = h A A' + h B B' := by
  apply le_antisymm
  · refine (h_inf_le _ (A'.preimage (fst _ _)) (B'.preimage (snd _ _))).trans ?_
    rw [←h_image, ←h_image, image_fst, image_snd]
  · have e : (A'.prod B').preimage (pair 0 (𝟙 Y)) = B' := by ext; simp
    simpa [e] using h_lower A B (A'.prod B')

theorem RAb.entropy_prod (X Y : P.RAb) :
    (X.prod Y).entropy = X.entropy + Y.entropy := by
  simpa [entropy] using h_prod (X := X) (Y := Y) ⊤ ⊥ ⊤ ⊥

theorem h_shear (A B C : X.Part) :
    h A (C-B) + h B C ≤ h (A+B) C := by
  let p := fst X X + snd X X
  let D := A.prod B ⊓ C.preimage p
  have h1 : D.image (fst X X) ≤ C - B := by
    rw [image_le_iff]
    intro U z hz
    have := mem_sub (show C (z.1 + z.2) from hz.2) hz.1.2
    simpa using this
  have h2 : D.preimage (pair 0 (𝟙 X)) ≤ C := by
    intro U x hx
    simpa using (show C (0+x) from hx.2)
  rw [← image_add_prod, h_image, ← h_inf_self (A.prod B)]
  exact (add_le_add (h_anti_right _ h1) (h_anti_right _ h2)).trans (h_lower ..)

theorem h_add_add_le (A B C D : X.Part) :
    h (A+B) (C+D) ≤ h A C + h B D := by
  simpa [image_add_prod,h_prod] using
    h_image_le (A.prod B) (C.prod D) (fst X X + snd X X)

theorem h_sub_sub_le (A B C D : X.Part) :
    h (A-B) (C-D) ≤ h A C + h B D := by
  simpa [sub_eq_add_neg] using h_add_add_le A (-B) C (-D)

theorem h_sum_sum_le {ι : Type*} (s : Finset ι) (A B : ι → X.Part) :
    h (∑ i ∈ s, A i) (∑ i ∈ s, B i) ≤ ∑ i ∈ s, h (A i) (B i) := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h_add_add_le ..).trans (add_le_add le_rfl ih)

theorem h_add_le_sub (A B : X.Part) : h A B + h B 0 ≤ h (A-B) 0 := by
  have eq : h (-B) 0 = h B 0 := by simpa using h_neg B 0
  simpa [sub_eq_add_neg,eq] using h_shear A (-B) 0

theorem h_add_top (B : X.Part) : h ⊤ B + h B 0 = X.entropy :=
  le_antisymm (by simpa [entropy,sub_eq_add_neg,Part.bot_eq_zero] using h_add_le_sub ⊤ B) (h_triangle ..)

end BSD.Probe

end OAI.NumberTheory.BirchSwinnertonDyer
