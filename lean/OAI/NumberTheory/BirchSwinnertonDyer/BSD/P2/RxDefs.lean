module
public import Mathlib.Algebra.Order.Monoid.Prod
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.ProfileDefs
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.PolesDefs


@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2

@[ext]
structure Rx where
  seam : Profile
  x : Pole
  y : Pole

namespace Rx
variable (P Q : Rx)

def pins : Pole × Pole := (P.x, P.y)
def toProd : Profile × (Pole × Pole) := (P.seam, P.pins)
def ofProd (t : Profile × (Pole × Pole)) : Rx := ⟨t.1, t.2.1, t.2.2⟩

lemma toProd_injective : Function.Injective toProd :=
  Function.LeftInverse.injective (g := ofProd) (fun _ => rfl)

instance : Zero Rx := ⟨⟨0,0,0⟩⟩
instance : Add Rx := ⟨fun P Q => ofProd (P.toProd + Q.toProd)⟩
instance : Neg Rx := ⟨fun P => ofProd (-P.toProd)⟩
instance : Sub Rx := ⟨fun P Q => ofProd (P.toProd - Q.toProd)⟩
instance : SMul ℝ Rx := ⟨fun c P => ofProd (c • P.toProd)⟩
instance : SMul ℕ Rx := ⟨fun n P => ofProd (n • P.toProd)⟩
instance : SMul ℤ Rx := ⟨fun n P => ofProd (n • P.toProd)⟩

instance : AddCommGroup Rx :=
  toProd_injective.addCommGroup toProd rfl (fun _ _ => rfl) (fun _ => rfl)
    (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)

instance : Module ℝ Rx :=
  Function.Injective.module ℝ ⟨⟨toProd, rfl⟩, fun _ _ => rfl⟩ toProd_injective
    (fun _ _ => rfl)

instance : Min Rx := ⟨fun P Q => ofProd (P.toProd ⊓ Q.toProd)⟩
instance : Max Rx := ⟨fun P Q => ofProd (P.toProd ⊔ Q.toProd)⟩

instance : PartialOrder Rx := PartialOrder.lift toProd toProd_injective

instance : DistribLattice Rx :=
  toProd_injective.distribLattice toProd Iff.rfl Iff.rfl (fun _ _ => rfl) (fun _ _ => rfl)

instance : IsOrderedAddMonoid Rx where
  add_le_add_left P Q h R := add_le_add_left (show P.toProd ≤ Q.toProd from h) R.toProd

instance : IsOrderedModule ℝ Rx where
  smul_le_smul_of_nonneg_left _ ha P Q h :=
    show _ • P.toProd ≤ _ • Q.toProd from
      smul_le_smul_of_nonneg_left (show P.toProd ≤ Q.toProd from h) ha
  smul_le_smul_of_nonneg_right P hp _ _ h :=
    show _ • P.toProd ≤ _ • P.toProd from
      smul_le_smul_of_nonneg_right h (show 0 ≤ P.toProd from hp)

lemma le_iff : P ≤ Q ↔ P.seam ≤ Q.seam ∧ P.x ≤ Q.x ∧ P.y ≤ Q.y := Iff.rfl

lemma nonneg_iff : 0 ≤ P ↔ 0 ≤ P.seam ∧ 0 ≤ P.x ∧ 0 ≤ P.y := Iff.rfl

def mu : ℝ := P.seam.mu + P.x.width
def nu : ℝ := P.seam.nu + P.y.width
def transpose : Rx := ⟨P.seam.transpose, P.y, P.x⟩

structure Pinned : Prop where
  x : P.x.IsPin
  y : P.y.IsPin

structure AtLevel (F : Level) : Prop where
  seam : P.seam.AtLevel F
  x : P.x.AtLevel F
  y : P.y.AtLevel F

def seamLinear : Rx →ₗ[ℝ] (Profile) := ⟨⟨seam, fun _ _ => rfl⟩, fun _ _ => rfl⟩

@[simp] lemma seamLinear_apply : seamLinear P = P.seam := rfl

@[simp] lemma seam_zero : (0 : Rx).seam = 0 := rfl
@[simp] lemma seam_add : (P + Q).seam = P.seam + Q.seam := rfl
@[simp] lemma seam_neg : (-P).seam = -P.seam := rfl
@[simp] lemma seam_sub : (P - Q).seam = P.seam - Q.seam := rfl
@[simp] lemma seam_smul (r : ℝ) : (r • P).seam = r • P.seam := rfl
@[simp] lemma seam_nsmul (n : ℕ) : (n • P).seam = n • P.seam := rfl
@[simp] lemma seam_zsmul (n : ℤ) : (n • P).seam = n • P.seam := rfl
@[simp] lemma seam_inf : (P ⊓ Q).seam = P.seam ⊓ Q.seam := rfl
@[simp] lemma seam_sup : (P ⊔ Q).seam = P.seam ⊔ Q.seam := rfl
@[simp] lemma seam_abs : (|P|).seam = |P.seam| := rfl
@[simp] lemma seam_posPart : (P⁺).seam = P.seam⁺ := rfl
@[simp] lemma seam_negPart : (P⁻).seam = P.seam⁻ := rfl

@[simp] lemma seam_sum {ι : Type*} (s : Finset ι) (f : ι → Rx) :
    (∑ i ∈ s, f i).seam = ∑ i ∈ s, (f i).seam := map_sum seamLinear _ _

def xLinear : Rx →ₗ[ℝ] (Pole) := ⟨⟨x, fun _ _ => rfl⟩, fun _ _ => rfl⟩

@[simp] lemma xLinear_apply : xLinear P = P.x := rfl

@[simp] lemma x_zero : (0 : Rx).x = 0 := rfl
@[simp] lemma x_add : (P + Q).x = P.x + Q.x := rfl
@[simp] lemma x_neg : (-P).x = -P.x := rfl
@[simp] lemma x_sub : (P - Q).x = P.x - Q.x := rfl
@[simp] lemma x_smul (r : ℝ) : (r • P).x = r • P.x := rfl
@[simp] lemma x_nsmul (n : ℕ) : (n • P).x = n • P.x := rfl
@[simp] lemma x_zsmul (n : ℤ) : (n • P).x = n • P.x := rfl
@[simp] lemma x_inf : (P ⊓ Q).x = P.x ⊓ Q.x := rfl
@[simp] lemma x_sup : (P ⊔ Q).x = P.x ⊔ Q.x := rfl
@[simp] lemma x_abs : (|P|).x = |P.x| := rfl
@[simp] lemma x_posPart : (P⁺).x = P.x⁺ := rfl
@[simp] lemma x_negPart : (P⁻).x = P.x⁻ := rfl

@[simp] lemma x_sum {ι : Type*} (s : Finset ι) (f : ι → Rx) :
    (∑ i ∈ s, f i).x = ∑ i ∈ s, (f i).x := map_sum xLinear _ _

def yLinear : Rx →ₗ[ℝ] (Pole) := ⟨⟨y, fun _ _ => rfl⟩, fun _ _ => rfl⟩

@[simp] lemma yLinear_apply : yLinear P = P.y := rfl

@[simp] lemma y_zero : (0 : Rx).y = 0 := rfl
@[simp] lemma y_add : (P + Q).y = P.y + Q.y := rfl
@[simp] lemma y_neg : (-P).y = -P.y := rfl
@[simp] lemma y_sub : (P - Q).y = P.y - Q.y := rfl
@[simp] lemma y_smul (r : ℝ) : (r • P).y = r • P.y := rfl
@[simp] lemma y_nsmul (n : ℕ) : (n • P).y = n • P.y := rfl
@[simp] lemma y_zsmul (n : ℤ) : (n • P).y = n • P.y := rfl
@[simp] lemma y_inf : (P ⊓ Q).y = P.y ⊓ Q.y := rfl
@[simp] lemma y_sup : (P ⊔ Q).y = P.y ⊔ Q.y := rfl
@[simp] lemma y_abs : (|P|).y = |P.y| := rfl
@[simp] lemma y_posPart : (P⁺).y = P.y⁺ := rfl
@[simp] lemma y_negPart : (P⁻).y = P.y⁻ := rfl

@[simp] lemma y_sum {ι : Type*} (s : Finset ι) (f : ι → Rx) :
    (∑ i ∈ s, f i).y = ∑ i ∈ s, (f i).y := map_sum yLinear _ _

def pinsLinear : Rx →ₗ[ℝ] (Pole × Pole) := ⟨⟨pins, fun _ _ => rfl⟩, fun _ _ => rfl⟩

@[simp] lemma pinsLinear_apply : pinsLinear P = P.pins := rfl

@[simp] lemma pins_zero : (0 : Rx).pins = 0 := rfl
@[simp] lemma pins_add : (P + Q).pins = P.pins + Q.pins := rfl
@[simp] lemma pins_neg : (-P).pins = -P.pins := rfl
@[simp] lemma pins_sub : (P - Q).pins = P.pins - Q.pins := rfl
@[simp] lemma pins_smul (r : ℝ) : (r • P).pins = r • P.pins := rfl
@[simp] lemma pins_nsmul (n : ℕ) : (n • P).pins = n • P.pins := rfl
@[simp] lemma pins_zsmul (n : ℤ) : (n • P).pins = n • P.pins := rfl
@[simp] lemma pins_inf : (P ⊓ Q).pins = P.pins ⊓ Q.pins := rfl
@[simp] lemma pins_sup : (P ⊔ Q).pins = P.pins ⊔ Q.pins := rfl
@[simp] lemma pins_abs : (|P|).pins = |P.pins| := rfl
@[simp] lemma pins_posPart : (P⁺).pins = P.pins⁺ := rfl
@[simp] lemma pins_negPart : (P⁻).pins = P.pins⁻ := rfl

@[simp] lemma pins_sum {ι : Type*} (s : Finset ι) (f : ι → Rx) :
    (∑ i ∈ s, f i).pins = ∑ i ∈ s, (f i).pins := map_sum pinsLinear _ _

@[simp] lemma pins_mk (p x y) : (mk p x y).pins = (x,y) := rfl
@[simp] lemma fst_pins : P.pins.1 = P.x := rfl
@[simp] lemma snd_pins : P.pins.2 = P.y := rfl

lemma pins_mono : Monotone pins := fun _ _ h => h.2

@[simp] lemma seam_transpose : P.transpose.seam = P.seam.transpose := rfl
@[simp] lemma x_transpose : P.transpose.x = P.y := rfl
@[simp] lemma y_transpose : P.transpose.y = P.x := rfl
@[simp] lemma pins_transpose : P.transpose.pins = P.pins.swap := rfl

@[simp] lemma transpose_transpose : P.transpose.transpose = P := by
  rw [transpose, transpose, Profile.transpose_transpose]

def ofSeam (p : Profile) : Rx := ⟨p, 0, 0⟩
def ofX (x : Pole) : Rx := ⟨0, x, 0⟩
def ofY (y : Pole) : Rx := ⟨0, 0, y⟩
def ofPins (xy : Pole × Pole) : Rx := ⟨0, xy.1, xy.2⟩

@[simp] lemma pinned_mk (p x y) : (mk p x y).Pinned ↔ x.IsPin ∧ y.IsPin :=
  ⟨fun h => ⟨h.x,h.y⟩, fun ⟨hx,hy⟩ => ⟨hx,hy⟩⟩

@[simp] lemma atLevel_mk (p x y F) :
    (mk p x y).AtLevel F ↔ p.AtLevel F ∧ x.AtLevel F ∧ y.AtLevel F :=
  ⟨fun h => ⟨h.seam,h.x,h.y⟩, fun ⟨hp,hx,hy⟩ => ⟨hp,hx,hy⟩⟩

@[simp] lemma seam_ofSeam (z) : (ofSeam z).seam = z := rfl
@[simp] lemma x_ofSeam (z) : (ofSeam z).x = 0 := rfl
@[simp] lemma y_ofSeam (z) : (ofSeam z).y = 0 := rfl
@[simp] lemma pins_ofSeam (z) : (ofSeam z).pins = 0 := rfl
@[simp] lemma ofSeam_zero : ofSeam 0 = 0 := rfl

@[simp] lemma ofSeam_le_ofSeam (z w) : ofSeam z ≤ ofSeam w ↔ z ≤ w := by
  simp [le_iff]

@[simp] lemma ofSeam_nonneg (z) : 0 ≤ ofSeam z ↔ 0 ≤ z :=
  ofSeam_le_ofSeam ..

@[simp] lemma seam_ofX (z) : (ofX z).seam = 0 := rfl
@[simp] lemma x_ofX (z) : (ofX z).x = z := rfl
@[simp] lemma y_ofX (z) : (ofX z).y = 0 := rfl
@[simp] lemma pins_ofX (z) : (ofX z).pins = (z,0) := rfl
@[simp] lemma ofX_zero : ofX 0 = 0 := rfl

@[simp] lemma ofX_le_ofX (z w) : ofX z ≤ ofX w ↔ z ≤ w := by
  simp [le_iff]

@[simp] lemma ofX_nonneg (z) : 0 ≤ ofX z ↔ 0 ≤ z :=
  ofX_le_ofX ..

@[simp] lemma seam_ofY (z) : (ofY z).seam = 0 := rfl
@[simp] lemma x_ofY (z) : (ofY z).x = 0 := rfl
@[simp] lemma y_ofY (z) : (ofY z).y = z := rfl
@[simp] lemma pins_ofY (z) : (ofY z).pins = (0,z) := rfl
@[simp] lemma ofY_zero : ofY 0 = 0 := rfl

@[simp] lemma ofY_le_ofY (z w) : ofY z ≤ ofY w ↔ z ≤ w := by
  simp [le_iff]

@[simp] lemma ofY_nonneg (z) : 0 ≤ ofY z ↔ 0 ≤ z :=
  ofY_le_ofY ..

@[simp] lemma seam_ofPins (z) : (ofPins z).seam = 0 := rfl
@[simp] lemma x_ofPins (z) : (ofPins z).x = z.1 := rfl
@[simp] lemma y_ofPins (z) : (ofPins z).y = z.2 := rfl
@[simp] lemma pins_ofPins (z) : (ofPins z).pins = z := rfl
@[simp] lemma ofPins_zero : ofPins 0 = 0 := rfl

@[simp] lemma ofPins_le_ofPins (z w) : ofPins z ≤ ofPins w ↔ z ≤ w := by
  simp [le_iff, Prod.le_def]

@[simp] lemma ofPins_nonneg (z) : 0 ≤ ofPins z ↔ 0 ≤ z :=
  ofPins_le_ofPins 0 z


lemma decomp : ofSeam P.seam + ofPins P.pins = P := by
  apply Rx.ext <;> simp

lemma ofX_add_ofY (x y) : ofX x + ofY y = ofPins (x,y) := by
  apply Rx.ext <;> simp

end Rx
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2
