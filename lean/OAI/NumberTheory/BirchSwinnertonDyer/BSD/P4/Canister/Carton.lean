module
public import OAI.NumberTheory.BirchSwinnertonDyer.CategoryTheory.Subobject.PushPull
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Hull
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Kernel
public import OAI.NumberTheory.BirchSwinnertonDyer.Sandwich

/-!
# Full disks, shelves, coefficient projections
-/

set_option autoImplicit false

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Canister

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits Category Preadditive Subobject
open SharedCat Adic
universe v u

variable {C : Type u} [Category.{v} C] [Abelian C]

lemma from_image {X Y Z : C} {f : X ⟶ Z} {g : Y ⟶ Z} [Mono g]
    (h : imageSubobject f ≤ imageSubobject g) : ∃ b, b ≫ g = f := by
  rwa [imageSubobject_mono g, image_le_iff, mk_factors_iff] at h

section
variable {p : ℕ} {X : C}

/-- Integral powers of scalar p. -/
def pn (h : IsIso (p • 𝟙 X)) (n : ℤ) : X ⟶ X :=
  ((show Aut X from asIso (p • 𝟙 X)) ^ n).hom

variable (h : IsIso (p • 𝟙 X))

instance (n : ℤ) : IsIso (pn h n) := by unfold pn; infer_instance

@[simp] lemma pn_zero : pn h 0 = 𝟙 _ := by unfold pn; rw [zpow_zero]; rfl
lemma pn_one : pn h 1 = p • 𝟙 X := by unfold pn; rw [zpow_one]; rfl

lemma pn_add (a b : ℤ) : pn h (a + b) = pn h a ≫ pn h b := by
  unfold pn; rw [add_comm, zpow_add]; rfl

lemma pn_nat (n : ℕ) : pn h n = p ^ n • 𝟙 X := by
  induction n with
  | zero => simp
  | succ n ih => rw [Nat.cast_succ, pn_add, ih, pn_one, nsmul_comp, id_comp, pow_succ, mul_smul]

@[reassoc (attr := simp)] lemma pn_neg_pn (n : ℤ) : pn h (-n) ≫ pn h n = 𝟙 _ := by
  rw [← pn_add, neg_add_cancel, pn_zero]

@[reassoc (attr := simp)] lemma pn_pn_neg (n : ℤ) : pn h n ≫ pn h (-n) = 𝟙 _ := by
  rw [← pn_add, add_neg_cancel, pn_zero]

lemma pn_comm {Y : C} (k : IsIso (p • 𝟙 Y)) (n : ℤ) (f : X ⟶ Y) :
    pn h n ≫ f = f ≫ pn k n := by
  suffices ∀ m : ℕ, pn h m ≫ f = f ≫ pn k m by
    rcases n with (n | n)
    · apply this
    change pn h (-(n + 1 : ℕ)) ≫ _ = _ ≫ pn k (-(n + 1 : ℕ))
    rw [← cancel_epi (pn h (n + 1 : ℕ))]
    rw [pn_pn_neg_assoc, ← assoc, this, assoc, pn_pn_neg, comp_id]
  simp [pn_nat]

lemma push_pn (n : ℤ) (S : Subobject X) :
    S.push (pn h n) = scale p n S := by
  have m (k : ℕ) (T : Subobject X) : T.push (pn h k) = scale p k T := by rw [pn_nat, scale_nat]
  rcases n with (n | n)
  · apply m
  change S.push (pn h (-(n + 1 : ℕ))) = scale p (-(n + 1 : ℕ)) S
  apply push_injective (pn h (n + 1 : ℕ))
  rw [← push_comp, pn_neg_pn, push_id, m, scale_scale h, add_neg_cancel, scale_zero]

lemma image_pn {Z : C} (f : Z ⟶ X) (n : ℤ) :
    imageSubobject (f ≫ pn h n) = scale p n (imageSubobject f) := by
  rw [image_comp, push_pn]

end

-- Uniform hypotheses across the disk calculation.
variable [HasLimitsOfShape ℕᵒᵖ C]
  [HasLimitsOfShape (Discrete ℕ) C] [HasExactLimitsOfShape (Discrete ℕ) C]
  [HasColimitsOfShape ℕ C] [HasExactColimitsOfShape ℕ C] [SubobjectComplete C]

/-- Coefficients indexed by I, unweighted product U with coordinate
projections, and full disk Y. Zip loads each coefficient at its
maximum allowed denominator. -/
structure Carton (p : ℕ) (I : Type) (U : C) where
  K : I → C
  tf (i) : TF p (K i)
  complete (i) : Adic.Complete p (K i)
  π (i) : U ⟶ K i
  isLimit : IsLimit (Fan.mk U π)
  cap : I → ℤ
  nonneg : 0 ≤ cap
  Y : C
  zip : U ⟶ Y
  hull : Frac.Hull (some p) zip

namespace Carton

variable {p : ℕ} {I J : Type} {U V X Z : C}
variable (B : Carton p I U)

lemma π_ext {C : Type u} [Category.{v} C] [Abelian C]
    [HasLimitsOfShape ℕᵒᵖ C]
    [HasLimitsOfShape (Discrete ℕ) C] [HasExactLimitsOfShape (Discrete ℕ) C]
    [HasColimitsOfShape ℕ C] [HasExactColimitsOfShape ℕ C] [SubobjectComplete C]
    {p : ℕ} {I : Type} {U X : C} (B : Carton p I U)
    {f g : X ⟶ U} (h : ∀ i, f ≫ B.π i = g ≫ B.π i) : f = g :=
  Fan.IsLimit.hom_ext B.isLimit _ _ h

def load (f : ∀ i, X ⟶ B.K i) : X ⟶ U := Fan.IsLimit.lift B.isLimit f

@[reassoc (attr := simp)] lemma load_π {C : Type u} [Category.{v} C] [Abelian C]
    [HasLimitsOfShape ℕᵒᵖ C]
    [HasLimitsOfShape (Discrete ℕ) C] [HasExactLimitsOfShape (Discrete ℕ) C]
    [HasColimitsOfShape ℕ C] [HasExactColimitsOfShape ℕ C] [SubobjectComplete C]
    {p : ℕ} {I : Type} {U X : C} (B : Carton p I U)
    (f : ∀ i, X ⟶ B.K i) (i) :
    B.load f ≫ B.π i = f i := Fan.IsLimit.fac B.isLimit f i

abbrev Q (i) := Frac.obj (some p) (B.K i)

def up (i) : B.K i ⟶ B.Q i := Frac.ι _ _

instance (i) : Mono (B.up i) := Frac.mono_ι (fun _ => B.tf i)

lemma loc {C : Type u} [Category.{v} C] [Abelian C]
    [HasLimitsOfShape ℕᵒᵖ C]
    [HasLimitsOfShape (Discrete ℕ) C] [HasExactLimitsOfShape (Discrete ℕ) C]
    [HasColimitsOfShape ℕ C] [HasExactColimitsOfShape ℕ C] [SubobjectComplete C]
    {p : ℕ} {I : Type} {U : C} (B : Carton p I U) : Frac.IsLocal (some p) B.Y := B.hull.loc

lemma invp : IsIso (p • 𝟙 B.Y) := B.loc 0

lemma invq {C : Type u} [Category.{v} C] [Abelian C]
    [HasLimitsOfShape ℕᵒᵖ C]
    [HasLimitsOfShape (Discrete ℕ) C] [HasExactLimitsOfShape (Discrete ℕ) C]
    [HasColimitsOfShape ℕ C] [HasExactColimitsOfShape ℕ C] [SubobjectComplete C]
    {p : ℕ} {I : Type} {U : C} (B : Carton p I U) (i) : IsIso (p • 𝟙 (B.Q i)) := Frac.isLocal_obj (some p) (B.K i) 0

lemma tfY : TF p B.Y := have := B.invp; inferInstanceAs (Mono _)

lemma epiY : Epi (p • 𝟙 B.Y) := have := B.invp; inferInstance

lemma tfQ (i) : TF p (B.Q i) := have := B.invq i; inferInstanceAs (Mono _)

/-- The true (unweighted) coefficient. -/
def ρ (i) : B.Y ⟶ B.Q i :=
  B.hull.iso.inv ≫ (Frac.functor _).map (B.π i) ≫ pn (B.invq i) (- B.cap i)

lemma ρ_ext {f g : X ⟶ B.Y} (h : ∀ i, f ≫ B.ρ i = g ≫ B.ρ i) : f = g := by
  rw [← cancel_mono B.hull.iso.inv]
  apply Frac.joint_mono B.π (fun _ _ => B.π_ext) (fun i => inferInstanceAs (Mono (B.up i)))
  intro i
  rw [← cancel_mono (pn (B.invq i) (-B.cap i))]
  simp only [assoc]
  exact h i

/-- One coefficient lattice at denominator w. -/
def parceled (i) (w : ℤ) : B.K i ⟶ B.Q i := B.up i ≫ pn (B.invq i) (-w)

instance (i w) : Mono (B.parceled i w) := by unfold parceled; infer_instance

def parcel (i) (w) := imageSubobject (B.parceled i w)

lemma parcel_eq (i w) : B.parcel i w = scale p (-w) (imageSubobject (B.up i)) := image_pn ..

lemma parcel_mono (i) : Monotone (B.parcel i) := by
  intro a b h; rw [parcel_eq, parcel_eq]; exact scale_anti _ (neg_le_neg h) _

lemma scale_parcel (i w t) :
    scale p t (B.parcel i w) = B.parcel i (w - t) := by
  rw [parcel_eq, parcel_eq, scale_scale (B.invq i), show t + -w = -(w - t) by omega]

@[reassoc (attr := simp)] lemma zip_ρ (i) :
    B.zip ≫ B.ρ i = B.π i ≫ B.parceled i (B.cap i) := by
  rw [ρ, B.hull.iso_inv_assoc, Frac.ι_map_assoc]
  rfl

/-- Upper-bounded excess suffices to realize all coefficients simultaneously. -/
def Fits (w : I → ℤ) : Prop := ∃ t : ℤ, ∀ i, w i ≤ B.cap i + t

variable {w w' : I → ℤ} {s t : Set I}

lemma fits_cap {C : Type u} [Category.{v} C] [Abelian C]
    [HasLimitsOfShape ℕᵒᵖ C]
    [HasLimitsOfShape (Discrete ℕ) C] [HasExactLimitsOfShape (Discrete ℕ) C]
    [HasColimitsOfShape ℕ C] [HasExactColimitsOfShape ℕ C] [SubobjectComplete C]
    {p : ℕ} {I : Type} {U : C} (B : Carton p I U) : B.Fits B.cap := ⟨0, by simp⟩

lemma fits_zero {C : Type u} [Category.{v} C] [Abelian C]
    [HasLimitsOfShape ℕᵒᵖ C]
    [HasLimitsOfShape (Discrete ℕ) C] [HasExactLimitsOfShape (Discrete ℕ) C]
    [HasColimitsOfShape ℕ C] [HasExactColimitsOfShape ℕ C] [SubobjectComplete C]
    {p : ℕ} {I : Type} {U : C} (B : Carton p I U) : B.Fits 0 := ⟨0, fun i => by simpa using B.nonneg i⟩

lemma realize (hw : B.Fits w) (f : ∀ i, X ⟶ B.Q i)
    (hf : ∀ i, imageSubobject (f i) ≤ B.parcel i (w i)) :
    ∃ g, ∀ i, g ≫ B.ρ i = f i := by
  obtain ⟨t, cap⟩ := hw
  have h i : imageSubobject (f i ≫ pn (B.invq i) t) ≤ B.parcel i (B.cap i) := by
    rw [image_pn]
    apply (scale_mono _ _ (hf i)).trans
    rw [scale_parcel]
    exact B.parcel_mono _ (by linarith [cap i])
  choose g hg using fun i => from_image (h i)
  refine ⟨B.load g ≫ B.zip ≫ pn B.invp (-t), fun i => ?_⟩
  rw [assoc, assoc, pn_comm B.invp (B.invq i), zip_ρ_assoc, load_π_assoc,
    ← assoc, hg, assoc, pn_pn_neg, comp_id]

/-- Load at weights w (positive means p in denominator). -/
def pack (hw : B.Fits w) : U ⟶ B.Y :=
  (B.realize hw (fun i => B.π i ≫ B.parceled i (w i))
    (fun _ => imageSubobject_comp_le ..)).choose

@[reassoc (attr := simp)] lemma pack_ρ (hw : B.Fits w) (i) :
    B.pack hw ≫ B.ρ i = B.π i ≫ B.parceled i (w i) :=
  (B.realize hw _ (fun _ => imageSubobject_comp_le ..)).choose_spec i

instance (hw : B.Fits w) : Mono (B.pack hw) where
  right_cancellation f g h := B.π_ext fun i => by
    rw [← cancel_mono (B.parceled i (w i)), assoc, assoc, ← pack_ρ B hw, ← assoc, ← assoc, h]

lemma pack_cap : B.pack B.fits_cap = B.zip := B.ρ_ext fun i => by simp

instance : Mono B.zip := by rw [← B.pack_cap]; infer_instance

/-- Embed original, unweighted product. -/
def lay : U ⟶ B.Y := B.pack B.fits_zero

@[reassoc (attr := simp)]
lemma lay_ρ (i) : B.lay ≫ B.ρ i = B.π i ≫ B.up i := by simp [lay, parceled]

instance : Mono B.lay := by unfold lay; infer_instance

/-- Coordinate bounds, on actual objects (products before inverting p). -/
def shelf (w : I → ℤ) : Subobject B.Y :=
  ⨅ i, (B.parcel i (w i)).pull (B.ρ i)

lemma le_shelf {S : Subobject B.Y} :
    S ≤ B.shelf w ↔ ∀ i, S.push (B.ρ i) ≤ B.parcel i (w i) := by
  simp only [shelf, le_iInf_iff, push_le_iff_le_pull]

lemma image_le_shelf {f : X ⟶ B.Y} :
    imageSubobject f ≤ B.shelf w ↔
    ∀ i, imageSubobject (f ≫ B.ρ i) ≤ B.parcel i (w i) := by simp only [le_shelf, image_comp]

lemma shelf_ρ (w i) : MapsTo (B.ρ i) (B.shelf w) (B.parcel i (w i)) :=
  B.le_shelf.mp le_rfl i

@[gcongr] lemma shelf_mono (h : w ≤ w') : B.shelf w ≤ B.shelf w' :=
  B.le_shelf.mpr fun i =>
    (B.le_shelf.mp le_rfl i).trans (B.parcel_mono i (h i))

lemma scale_shelf (w a) :
    scale p a (B.shelf w) = B.shelf (fun i => w i - a) := by
  change scaleOrderIso B.invp a (⨅ _, _) = _
  rw [OrderIso.map_iInf, shelf]
  simp only [scaleOrderIso_apply, scale_pull B.epiY (B.tfQ _), scale_parcel]

lemma range_pack (hw : B.Fits w) : imageSubobject (B.pack hw) = B.shelf w := by
  apply le_antisymm
  · rw [image_le_shelf]
    intro i
    rw [pack_ρ]; exact imageSubobject_comp_le ..
  · let S := B.shelf w
    have im : imageSubobject S.arrow = S := by rw [imageSubobject_mono, mk_arrow]
    choose g hg using fun i => from_image (B.image_le_shelf.mp im.le i)
    have e : B.load g ≫ B.pack hw = S.arrow :=
      B.ρ_ext fun i => by rw [assoc, pack_ρ, load_π_assoc, hg]
    change S ≤ _
    rw [← im, ← e]
    exact imageSubobject_comp_le ..

lemma range_zip : imageSubobject B.zip = B.shelf B.cap := by rw [← pack_cap, range_pack]

lemma range_lay : imageSubobject B.lay = B.shelf 0 := B.range_pack _

lemma spans_cap : Frac.Spans (some p) (B.shelf B.cap) := by
  rw [← B.range_zip]
  exact B.hull.image _

/-- Supported on s at arbitrary cleared weights. -/
def span (s : Set I) : Subobject B.Y :=
  ⨅ i ∈ sᶜ, (⊥ : Subobject (B.Q i)).pull (B.ρ i)

lemma le_span {S : Subobject B.Y} :
    S ≤ B.span s ↔ ∀ i ∉ s, S.push (B.ρ i) ≤ ⊥ := by
  simp only [span, le_iInf_iff, Set.mem_compl_iff, push_le_iff_le_pull]

lemma image_le_span {f : X ⟶ B.Y} :
    imageSubobject f ≤ B.span s ↔ ∀ i ∉ s, f ≫ B.ρ i = 0 := by
  simp only [span, le_iInf_iff, pull_bot, image_le_kernel_iff, Set.mem_compl_iff]

@[gcongr] lemma span_mono (h : s ⊆ t) : B.span s ≤ B.span t :=
  B.le_span.mpr fun i hi => B.le_span.mp le_rfl i (mt (@h _) hi)

@[simp] lemma span_univ : B.span Set.univ = ⊤ := by simp [span]

@[simp] lemma span_empty : B.span ∅ = ⊥ := by
  have e : (B.span ∅).arrow = 0 := B.ρ_ext fun i => by
    rw [zero_comp]
    exact B.image_le_span.mp (by rw [imageSubobject_mono, mk_arrow]) i (by simp)
  exact le_bot_iff.mp (le_of_comm 0 (by rw [zero_comp, e]))

lemma scale_span (s a) : scale p a (B.span s) = B.span s := by
  change scaleOrderIso B.invp a (⨅ _, _) = _
  simp only [OrderIso.map_iInf, span]
  have h i : scale p a (⊥ : Subobject (B.Q i)) = ⊥ := map_bot (scaleOrderIso (B.invq i) a)
  simp only [scaleOrderIso_apply, scale_pull B.epiY (B.tfQ _), h]

lemma span_inter (s t) : B.span (s ∩ t) = B.span s ⊓ B.span t := by
  apply le_antisymm
  · exact le_inf (B.span_mono Set.inter_subset_left) (B.span_mono Set.inter_subset_right)
  · refine B.le_span.mpr fun i hi => ?_
    by_cases h : i ∈ s
    · exact B.le_span.mp inf_le_right i (fun g => hi ⟨h, g⟩)
    · exact B.le_span.mp inf_le_left i h

/-- Shelf on a subset of coefficients. -/
def piece (w : I → ℤ) (s : Set I) := B.shelf w ⊓ B.span s

@[simp] lemma piece_univ (w) : B.piece w Set.univ = B.shelf w := by simp [piece]

@[simp] lemma piece_empty (w) : B.piece w ∅ = ⊥ := by simp [piece]

lemma piece_le_span (w s) : B.piece w s ≤ B.span s := inf_le_right

lemma piece_le_shelf (w s) : B.piece w s ≤ B.shelf w := inf_le_left

lemma piece_mono (h : s ⊆ t) (g : ∀ i ∈ s, w i ≤ w' i) :
    B.piece w s ≤ B.piece w' t := by
  refine le_inf (B.le_shelf.mpr fun i => ?_) ((B.piece_le_span ..).trans (B.span_mono h))
  by_cases hi : i ∈ s
  · exact (B.le_shelf.mp (B.piece_le_shelf ..) i).trans (B.parcel_mono _ (g i hi))
  · exact (B.le_span.mp (B.piece_le_span ..) i hi).trans bot_le

lemma piece_set (w) (h : s ⊆ t) : B.piece w s ≤ B.piece w t :=
  B.piece_mono h (fun _ _ => le_rfl)

lemma scale_piece (w s a) :
    scale p a (B.piece w s) = B.piece (fun i => w i - a) s := by
  rw [piece, B.tfY.scale_inf, scale_shelf, scale_span]
  rfl

/-- Mask on the original product. -/
def blade (s : Set I) : U ⟶ U := by
  classical
  exact B.load fun i => if i ∈ s then B.π i else 0

@[reassoc] lemma blade_in {i} (h : i ∈ s) : B.blade s ≫ B.π i = B.π i := by simp [blade, h]
@[reassoc] lemma blade_out {i} (h : i ∉ s) : B.blade s ≫ B.π i = 0 := by simp [blade, h]

/-- Mask, preserving all weights. -/
def mask (s : Set I) : B.Y ⟶ B.Y := B.hull.desc B.loc (B.blade s ≫ B.zip)

@[reassoc (attr := simp)] lemma zip_mask (s) : B.zip ≫ B.mask s = B.blade s ≫ B.zip :=
  B.hull.comp_desc ..

@[reassoc] lemma mask_in {i} (h : i ∈ s) : B.mask s ≫ B.ρ i = B.ρ i :=
  B.hull.ext (Frac.isLocal_obj _ _) (by simp [B.blade_in_assoc h])

@[reassoc] lemma mask_out {i} (h : i ∉ s) : B.mask s ≫ B.ρ i = 0 :=
  B.hull.ext (Frac.isLocal_obj _ _) (by simp [B.blade_out_assoc h])

@[reassoc] lemma pack_mask (hw : B.Fits w) (s) :
    B.pack hw ≫ B.mask s = B.blade s ≫ B.pack hw :=
  B.ρ_ext fun i => by
    by_cases h : i ∈ s
    · simp [B.mask_in h, B.blade_in_assoc h]
    · simp [B.mask_out h, B.blade_out_assoc h]

@[reassoc] lemma lay_mask (s) : B.lay ≫ B.mask s = B.blade s ≫ B.lay := B.pack_mask ..

lemma mask_add_compl (s) : B.mask s + B.mask sᶜ = 𝟙 _ :=
  B.ρ_ext fun i => by
    rw [add_comp, id_comp]
    by_cases h : i ∈ s
    · rw [B.mask_in h, B.mask_out (by simpa), add_zero]
    · rw [B.mask_out h, B.mask_in h, zero_add]

lemma mask_fixed {f : X ⟶ B.Y} (hf : imageSubobject f ≤ B.span s) :
    f ≫ B.mask s = f :=
  B.ρ_ext fun i => by
    by_cases h : i ∈ s
    · rw [assoc, B.mask_in h]
    · rw [assoc, B.mask_out h, comp_zero, B.image_le_span.mp hf i h]

lemma mask_span (s t) : MapsTo (B.mask s) (B.span t) (B.span (s ∩ t)) := by
  refine B.le_span.mpr fun i hi => ?_
  rw [← push_comp]
  by_cases h : i ∈ s
  · rw [B.mask_in h]
    exact B.le_span.mp le_rfl i (fun g => hi ⟨h, g⟩)
  · simp [B.mask_out h]

lemma mask_shelf (s w) : MapsTo (B.mask s) (B.shelf w) (B.shelf w) := by
  refine B.le_shelf.mpr fun i => ?_
  rw [← push_comp]
  by_cases h : i ∈ s
  · rw [B.mask_in h]
    exact B.le_shelf.mp le_rfl i
  · simp [B.mask_out h]

lemma mask_piece (s w t) : MapsTo (B.mask s) (B.piece w t) (B.piece w (s ∩ t)) :=
  (B.mask_shelf ..).inf (B.mask_span ..)

lemma span_union (s t) : B.span (s ∪ t) = B.span s ⊔ B.span t := by
  apply le_antisymm
  · have e := push_add_le (B.mask s) (B.mask sᶜ) (B.span (s ∪ t))
    rw [mask_add_compl, push_id] at e
    exact e.trans (sup_le_sup
      ((B.mask_span ..).mono_right (B.span_mono (by grind)))
      ((B.mask_span ..).mono_right (B.span_mono (by grind))))
  · exact sup_le (B.span_mono Set.subset_union_left) (B.span_mono Set.subset_union_right)

lemma piece_union (w s t) : B.piece w (s ∪ t) = B.piece w s ⊔ B.piece w t := by
  apply le_antisymm
  · have e := push_add_le (B.mask s) (B.mask sᶜ) (B.piece w (s ∪ t))
    rw [mask_add_compl, push_id] at e
    exact e.trans (sup_le_sup
      ((B.mask_piece ..).mono_right (B.piece_set _ (by grind)))
      ((B.mask_piece ..).mono_right (B.piece_set _ (by grind))))
  · exact sup_le (B.piece_set _ Set.subset_union_left) (B.piece_set _ Set.subset_union_right)

lemma shelf_split (w s) : B.shelf w = B.piece w s ⊔ B.piece w sᶜ := by
  rw [← piece_union, Set.union_compl_self, piece_univ]

lemma shelf_max (w w') : B.shelf (fun i => max (w i) (w' i)) = B.shelf w ⊔ B.shelf w' := by
  apply le_antisymm
  · rw [B.shelf_split _ {i | w' i ≤ w i}, ← B.piece_univ w, ← B.piece_univ w']
    refine sup_le_sup (B.piece_mono (by simp) ?_) (B.piece_mono (by simp) ?_) <;> simp
    exact fun i => le_of_lt
  · exact sup_le (B.shelf_mono le_sup_left) (B.shelf_mono le_sup_right)

lemma complete_U {C : Type u} [Category.{v} C] [Abelian C]
    [HasLimitsOfShape ℕᵒᵖ C]
    [HasLimitsOfShape (Discrete ℕ) C] [HasExactLimitsOfShape (Discrete ℕ) C]
    [HasColimitsOfShape ℕ C] [HasExactColimitsOfShape ℕ C] [SubobjectComplete C]
    {p : ℕ} {I : Type} {U : C} (B : Carton p I U) : Adic.Complete p U :=
  Complete.of_isLimit B.isLimit fun i => B.complete i.as

lemma complete_shelf (hw : B.Fits w) : Adic.Complete p (B.shelf w : C) :=
  B.complete_U.transport (isoOfEqMk _ (B.pack hw)
    (by rw [← imageSubobject_mono, range_pack])).symm

lemma mask_shelf_piece (s w) : MapsTo (B.mask s) (B.shelf w) (B.piece w s) := by
  simpa using B.mask_piece s w Set.univ

lemma split_piece (w s) :
    ofLE _ _ (B.piece_le_shelf w s) ≫ (B.mask_shelf_piece s w).restrict = 𝟙 _ := by
  rw [← cancel_mono (B.piece w s).arrow, assoc, id_comp, MapsTo.restrict_arrow,
    ofLE_arrow_assoc]
  apply B.mask_fixed
  rw [imageSubobject_mono, mk_arrow]
  exact B.piece_le_span ..

lemma complete_piece (hw : B.Fits w) (s) : Adic.Complete p (B.piece w s : C) := by
  have := epi_of_epi_fac (B.split_piece w s)
  exact (B.complete_shelf hw).of_epi
    ((B.complete_shelf hw).separated.of_mono (ofLE _ _ (B.piece_le_shelf w s)))
    (B.mask_shelf_piece s w).restrict

/-- Supported coefficients, subobject of the original product. -/
def rest (s : Set I) := (B.span s).pull B.lay

lemma rest_mono (h : s ⊆ t) : B.rest s ≤ B.rest t :=
  pull_mono _ (B.span_mono h)

@[simp] lemma rest_univ : B.rest Set.univ = ⊤ := by simp [rest]

lemma rest_lay (s) : (B.rest s).push B.lay = B.piece 0 s := by
  rw [rest, push_pull, range_lay]
  rfl

lemma rest_union (s t) : B.rest (s ∪ t) = B.rest s ⊔ B.rest t := by
  apply push_injective B.lay
  simp only [rest_lay, piece_union, push_sup]

lemma image_le_rest {f : X ⟶ U} :
    imageSubobject f ≤ B.rest s ↔ ∀ i ∉ s, f ≫ B.π i = 0 := by
  rw [rest, ← push_le_iff_le_pull, ← image_comp, image_le_span]
  refine forall_congr' fun i => forall_congr' fun _ => ?_
  rw [assoc, lay_ρ, ← assoc]
  rw [← cancel_mono (B.up i), zero_comp]

lemma range_blade (s) : imageSubobject (B.blade s) = B.rest s := by
  apply le_antisymm
  · exact B.image_le_rest.mpr fun i h => B.blade_out h
  · have g := (B.mask_fixed (s := s) (f := (B.rest s).arrow ≫ B.lay))
    rw [image_comp, imageSubobject_mono, mk_arrow, rest_lay, assoc, lay_mask, ← assoc,
      cancel_mono] at g
    rw [← mk_arrow (B.rest s), ← imageSubobject_mono]
    simpa only [g (B.piece_le_span ..)] using imageSubobject_comp_le (B.rest s).arrow (B.blade s)

lemma blade_add_compl (s) : B.blade s + B.blade sᶜ = 𝟙 _ := B.π_ext fun i => by
  rw [add_comp, id_comp]
  by_cases h : i ∈ s
  · rw [B.blade_in h, B.blade_out (by simpa), add_zero]
  · rw [B.blade_out h, B.blade_in h, zero_add]

lemma rest_pack (hw : B.Fits w) (s) :
    (B.rest s).push (B.pack hw) = B.piece w s := by
  rw [← range_blade, ← image_comp, ← pack_mask, image_comp, range_pack]
  apply le_antisymm (B.mask_shelf_piece ..)
  exact (show B.piece w s ≤ ((B.piece w s).push (B.mask s)) from by
    change _ ≤ imageSubobject ((B.piece w s).arrow ≫ B.mask s)
    rw [B.mask_fixed (by rw [imageSubobject_mono, mk_arrow]; exact B.piece_le_span ..),
      imageSubobject_mono, mk_arrow]).trans (push_mono _ (B.piece_le_shelf ..))

end Carton
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Canister
