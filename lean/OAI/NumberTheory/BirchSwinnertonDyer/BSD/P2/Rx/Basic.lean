module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.RxDefs
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Profile.Mass
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Pole.Pins

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Rx

open Filter

variable {ι : Type*}

section Laws

variable {P Q : Rx} {F K : Level}

lemma AtLevel.mono (h : P.AtLevel F) (le : F ≤ K) : P.AtLevel K :=
  ⟨h.seam.mono le, h.x.mono le, h.y.mono le⟩

lemma eventually_atLevel (P : Rx) : ∀ᶠ F in atTop, P.AtLevel F := by
  filter_upwards [P.seam.eventually_atLevel, P.x.eventually_atLevel,
    P.y.eventually_atLevel] with _ h hx hy
  exact ⟨h,hx,hy⟩

lemma level (P : Rx) : ∃ F, P.AtLevel F := P.eventually_atLevel.exists


namespace Pinned

@[simp] lemma zero : (0 : Rx).Pinned := by constructor <;> simp

lemma transpose (hp : P.Pinned) : P.transpose.Pinned :=
  ⟨hp.y, hp.x⟩

lemma add (hp : P.Pinned) (hq : Q.Pinned) :
    (P + Q).Pinned :=
  ⟨hp.x.add hq.x, hp.y.add hq.y⟩

lemma neg (hp : P.Pinned) :
    (-P).Pinned :=
  ⟨hp.x.neg, hp.y.neg⟩

lemma sub (hp : P.Pinned) (hq : Q.Pinned) :
    (P - Q).Pinned :=
  ⟨hp.x.sub hq.x, hp.y.sub hq.y⟩

lemma smul (hp : P.Pinned) (r : ℝ) :
    (r • P).Pinned :=
  ⟨hp.x.smul r, hp.y.smul r⟩

lemma inf (hp : P.Pinned) (hq : Q.Pinned) :
    (P ⊓ Q).Pinned :=
  ⟨hp.x.inf hq.x, hp.y.inf hq.y⟩

lemma sup (hp : P.Pinned) (hq : Q.Pinned) :
    (P ⊔ Q).Pinned :=
  ⟨hp.x.sup hq.x, hp.y.sup hq.y⟩

lemma sum {s : Finset ι} {f : ι → Rx} (h : ∀ i ∈ s, (f i).Pinned) :
    (∑ i ∈ s, f i).Pinned :=
  Finset.sum_induction _ (fun P : Rx => P.Pinned) (fun _ _ => add) zero h

end Pinned

@[simp] lemma pinned_transpose :
    P.transpose.Pinned ↔ P.Pinned :=
  ⟨fun h => by simpa only [transpose_transpose] using h.transpose, Pinned.transpose⟩

namespace AtLevel

@[simp] lemma zero : (0 : Rx).AtLevel F := by constructor <;> simp

lemma transpose (hp : P.AtLevel F) : P.transpose.AtLevel F :=
  ⟨hp.seam.transpose, hp.y, hp.x⟩

lemma add (hp : P.AtLevel F) (hq : Q.AtLevel F) :
    (P + Q).AtLevel F :=
  ⟨hp.seam.add hq.seam, hp.x.add hq.x, hp.y.add hq.y⟩

lemma neg (hp : P.AtLevel F) :
    (-P).AtLevel F :=
  ⟨hp.seam.neg, hp.x.neg, hp.y.neg⟩

lemma sub (hp : P.AtLevel F) (hq : Q.AtLevel F) :
    (P - Q).AtLevel F :=
  ⟨hp.seam.sub hq.seam, hp.x.sub hq.x, hp.y.sub hq.y⟩

lemma smul (hp : P.AtLevel F) (r : ℝ) :
    (r • P).AtLevel F :=
  ⟨hp.seam.smul r, hp.x.smul r, hp.y.smul r⟩

lemma inf (hp : P.AtLevel F) (hq : Q.AtLevel F) :
    (P ⊓ Q).AtLevel F :=
  ⟨hp.seam.inf hq.seam, hp.x.inf hq.x, hp.y.inf hq.y⟩

lemma sup (hp : P.AtLevel F) (hq : Q.AtLevel F) :
    (P ⊔ Q).AtLevel F :=
  ⟨hp.seam.sup hq.seam, hp.x.sup hq.x, hp.y.sup hq.y⟩

lemma sum {s : Finset ι} {f : ι → Rx} (h : ∀ i ∈ s, (f i).AtLevel F) :
    (∑ i ∈ s, f i).AtLevel F :=
  Finset.sum_induction _ (fun P : Rx => P.AtLevel F) (fun _ _ => add) zero h

end AtLevel

@[simp] lemma atLevel_transpose :
    P.transpose.AtLevel F ↔ P.AtLevel F :=
  ⟨fun h => by simpa only [transpose_transpose] using h.transpose, AtLevel.transpose⟩

end Laws


variable (P Q : Rx)

@[simp] lemma transpose_zero :
    (0 : Rx).transpose = 0 :=
  Rx.ext (Profile.transpose_zero) rfl rfl

@[simp] lemma transpose_add :
    (P + Q).transpose = P.transpose + Q.transpose :=
  Rx.ext (Profile.transpose_add ..) rfl rfl

@[simp] lemma transpose_neg :
    (-P).transpose = -P.transpose :=
  Rx.ext (Profile.transpose_neg ..) rfl rfl

@[simp] lemma transpose_sub :
    (P - Q).transpose = P.transpose - Q.transpose :=
  Rx.ext (Profile.transpose_sub ..) rfl rfl

@[simp] lemma transpose_smul (r : ℝ) :
    (r • P).transpose = r • P.transpose :=
  Rx.ext (Profile.transpose_smul ..) rfl rfl

@[simp] lemma transpose_nsmul (n : ℕ) :
    (n • P).transpose = n • P.transpose :=
  Rx.ext (Profile.transpose_nsmul ..) rfl rfl

@[simp] lemma transpose_zsmul (n : ℤ) :
    (n • P).transpose = n • P.transpose :=
  Rx.ext (Profile.transpose_zsmul ..) rfl rfl

@[simp] lemma transpose_inf :
    (P ⊓ Q).transpose = P.transpose ⊓ Q.transpose :=
  Rx.ext (Profile.transpose_inf ..) rfl rfl

@[simp] lemma transpose_sup :
    (P ⊔ Q).transpose = P.transpose ⊔ Q.transpose :=
  Rx.ext (Profile.transpose_sup ..) rfl rfl

@[simp] lemma transpose_abs :
    (|P|).transpose = |P.transpose| :=
  Rx.ext (Profile.transpose_abs ..) rfl rfl

@[simp] lemma transpose_posPart :
    (P⁺).transpose = P.transpose⁺ :=
  Rx.ext (Profile.transpose_posPart ..) rfl rfl

@[simp] lemma transpose_negPart :
    (P⁻).transpose = P.transpose⁻ :=
  Rx.ext (Profile.transpose_negPart ..) rfl rfl

@[simp] lemma transpose_le_transpose : P.transpose ≤ Q.transpose ↔ P ≤ Q := by
  simp [le_iff, and_comm]

@[simp] lemma transpose_nonneg : 0 ≤ P.transpose ↔ 0 ≤ P := by
  simpa only [transpose_zero] using transpose_le_transpose 0 P

def transposeEquiv : Rx ≃+o Rx where
  toFun := transpose
  invFun := transpose
  left_inv := transpose_transpose
  right_inv := transpose_transpose
  map_add' := transpose_add
  map_le_map_iff' := transpose_le_transpose ..

def transposeLinearEquiv : Rx ≃ₗ[ℝ] Rx :=
  { transposeEquiv with map_smul' := fun _ _ => transpose_smul .. }

@[simp] lemma transpose_sum (s : Finset ι) (f : ι → Rx) :
    (∑ i ∈ s, f i).transpose = ∑ i ∈ s, (f i).transpose :=
  map_sum transposeEquiv _ _


def muLinear : Rx →ₗ[ℝ] ℝ :=
  Profile.muLinear.comp seamLinear + Pole.widthLinear.comp xLinear

@[simp] lemma muLinear_apply : muLinear P = P.mu := rfl

@[simp] lemma mu_zero :
    mu (0) = 0 :=
  map_zero muLinear

@[simp] lemma mu_add :
    mu (P + Q) = mu P + mu Q :=
  map_add muLinear _ _

@[simp] lemma mu_neg :
    mu (-P) = -mu P :=
  map_neg muLinear _

@[simp] lemma mu_sub :
    mu (P - Q) = mu P - mu Q :=
  map_sub muLinear _ _

@[simp] lemma mu_smul (r : ℝ) :
    mu (r • P) = r * mu P :=
  map_smul muLinear _ _

@[simp] lemma mu_nsmul (n : ℕ) :
    mu (n • P) = n • mu P :=
  map_nsmul muLinear _ _

@[simp] lemma mu_zsmul (n : ℤ) :
    mu (n • P) = n • mu P :=
  map_zsmul muLinear _ _

@[simp] lemma mu_sum (s : Finset ι) (g : ι → Rx) :
    mu (∑ i ∈ s, g i) = ∑ i ∈ s, mu (g i) :=
  map_sum muLinear _ _

@[simp] lemma mu_transpose : P.transpose.mu = P.nu := by
  simp [mu, nu]

@[gcongr] lemma mu_mono {P Q : Rx} (h : P ≤ Q) : P.mu ≤ Q.mu :=
  add_le_add (Profile.mu_mono h.1) (Pole.width_le_width h.2.1)

lemma mu_nonneg {P : Rx} (h : 0 ≤ P) : 0 ≤ P.mu := by
  simpa using mu_mono h

def nuLinear : Rx →ₗ[ℝ] ℝ :=
  Profile.nuLinear.comp seamLinear + Pole.widthLinear.comp yLinear

@[simp] lemma nuLinear_apply : nuLinear P = P.nu := rfl

@[simp] lemma nu_zero :
    nu (0) = 0 :=
  map_zero nuLinear

@[simp] lemma nu_add :
    nu (P + Q) = nu P + nu Q :=
  map_add nuLinear _ _

@[simp] lemma nu_neg :
    nu (-P) = -nu P :=
  map_neg nuLinear _

@[simp] lemma nu_sub :
    nu (P - Q) = nu P - nu Q :=
  map_sub nuLinear _ _

@[simp] lemma nu_smul (r : ℝ) :
    nu (r • P) = r * nu P :=
  map_smul nuLinear _ _

@[simp] lemma nu_nsmul (n : ℕ) :
    nu (n • P) = n • nu P :=
  map_nsmul nuLinear _ _

@[simp] lemma nu_zsmul (n : ℤ) :
    nu (n • P) = n • nu P :=
  map_zsmul nuLinear _ _

@[simp] lemma nu_sum (s : Finset ι) (g : ι → Rx) :
    nu (∑ i ∈ s, g i) = ∑ i ∈ s, nu (g i) :=
  map_sum nuLinear _ _

@[simp] lemma nu_transpose : P.transpose.nu = P.mu := by
  simp [mu, nu]

@[gcongr] lemma nu_mono {P Q : Rx} (h : P ≤ Q) : P.nu ≤ Q.nu :=
  add_le_add (Profile.nu_mono h.1) (Pole.width_le_width h.2.2)

lemma nu_nonneg {P : Rx} (h : 0 ≤ P) : 0 ≤ P.nu := by
  simpa using nu_mono h


section

variable (z z' : Profile)

@[simp] lemma pinned_ofSeam : (ofSeam z).Pinned := by
  simp [ofSeam]

@[simp] lemma atLevel_ofSeam (F) : (ofSeam z).AtLevel F ↔ z.AtLevel F := by
  simp [ofSeam]

@[simp] lemma mu_ofSeam : (ofSeam z).mu = z.mu := by simp [mu]
@[simp] lemma nu_ofSeam : (ofSeam z).nu = z.nu := by simp [nu]
@[simp] lemma transpose_ofSeam : (ofSeam z).transpose = ofSeam z.transpose := by
  apply Rx.ext <;> simp

def ofSeamLinear : (Profile) →ₗ[ℝ] Rx where
  toFun := ofSeam
  map_add' _ _ := by apply Rx.ext <;> simp
  map_smul' _ _ := by apply Rx.ext <;> simp

@[simp] lemma ofSeamLinear_apply : ofSeamLinear z = ofSeam z := rfl

lemma ofSeam_add :
    ofSeam (z + z') = ofSeam z + ofSeam z' :=
  map_add ofSeamLinear _ _

lemma ofSeam_neg :
    ofSeam (-z) = -ofSeam z :=
  map_neg ofSeamLinear _

lemma ofSeam_sub :
    ofSeam (z - z') = ofSeam z - ofSeam z' :=
  map_sub ofSeamLinear _ _

lemma ofSeam_smul (r : ℝ) :
    ofSeam (r • z) = r • ofSeam z :=
  map_smul ofSeamLinear _ _

lemma ofSeam_nsmul (n : ℕ) :
    ofSeam (n • z) = n • ofSeam z :=
  map_nsmul ofSeamLinear _ _

lemma ofSeam_zsmul (n : ℤ) :
    ofSeam (n • z) = n • ofSeam z :=
  map_zsmul ofSeamLinear _ _

lemma ofSeam_sum (s : Finset ι) (g : ι → Profile) :
    ofSeam (∑ i ∈ s, g i) = ∑ i ∈ s, ofSeam (g i) :=
  map_sum ofSeamLinear _ _

lemma ofSeam_inf : ofSeam (z ⊓ z') = ofSeam z ⊓ ofSeam z' := by apply Rx.ext <;> simp
lemma ofSeam_sup : ofSeam (z ⊔ z') = ofSeam z ⊔ ofSeam z' := by apply Rx.ext <;> simp

end

section

variable (z z' : Pole)

@[simp] lemma pinned_ofX : (ofX z).Pinned ↔ z.IsPin := by
  simp [ofX]

@[simp] lemma atLevel_ofX (F) : (ofX z).AtLevel F ↔ z.AtLevel F := by
  simp [ofX]

@[simp] lemma mu_ofX : (ofX z).mu = z.width := by simp [mu]
@[simp] lemma nu_ofX : (ofX z).nu = 0 := by simp [nu]
@[simp] lemma transpose_ofX : (ofX z).transpose = ofY z := by
  apply Rx.ext <;> simp

def ofXLinear : (Pole) →ₗ[ℝ] Rx where
  toFun := ofX
  map_add' _ _ := by apply Rx.ext <;> simp
  map_smul' _ _ := by apply Rx.ext <;> simp

@[simp] lemma ofXLinear_apply : ofXLinear z = ofX z := rfl

lemma ofX_add :
    ofX (z + z') = ofX z + ofX z' :=
  map_add ofXLinear _ _

lemma ofX_neg :
    ofX (-z) = -ofX z :=
  map_neg ofXLinear _

lemma ofX_sub :
    ofX (z - z') = ofX z - ofX z' :=
  map_sub ofXLinear _ _

lemma ofX_smul (r : ℝ) :
    ofX (r • z) = r • ofX z :=
  map_smul ofXLinear _ _

lemma ofX_nsmul (n : ℕ) :
    ofX (n • z) = n • ofX z :=
  map_nsmul ofXLinear _ _

lemma ofX_zsmul (n : ℤ) :
    ofX (n • z) = n • ofX z :=
  map_zsmul ofXLinear _ _

lemma ofX_sum (s : Finset ι) (g : ι → Pole) :
    ofX (∑ i ∈ s, g i) = ∑ i ∈ s, ofX (g i) :=
  map_sum ofXLinear _ _

lemma ofX_inf : ofX (z ⊓ z') = ofX z ⊓ ofX z' := by apply Rx.ext <;> simp
lemma ofX_sup : ofX (z ⊔ z') = ofX z ⊔ ofX z' := by apply Rx.ext <;> simp

end

section

variable (z z' : Pole)

@[simp] lemma pinned_ofY : (ofY z).Pinned ↔ z.IsPin := by
  simp [ofY]

@[simp] lemma atLevel_ofY (F) : (ofY z).AtLevel F ↔ z.AtLevel F := by
  simp [ofY]

@[simp] lemma mu_ofY : (ofY z).mu = 0 := by simp [mu]
@[simp] lemma nu_ofY : (ofY z).nu = z.width := by simp [nu]
@[simp] lemma transpose_ofY : (ofY z).transpose = ofX z := by
  apply Rx.ext <;> simp

def ofYLinear : (Pole) →ₗ[ℝ] Rx where
  toFun := ofY
  map_add' _ _ := by apply Rx.ext <;> simp
  map_smul' _ _ := by apply Rx.ext <;> simp

@[simp] lemma ofYLinear_apply : ofYLinear z = ofY z := rfl

lemma ofY_add :
    ofY (z + z') = ofY z + ofY z' :=
  map_add ofYLinear _ _

lemma ofY_neg :
    ofY (-z) = -ofY z :=
  map_neg ofYLinear _

lemma ofY_sub :
    ofY (z - z') = ofY z - ofY z' :=
  map_sub ofYLinear _ _

lemma ofY_smul (r : ℝ) :
    ofY (r • z) = r • ofY z :=
  map_smul ofYLinear _ _

lemma ofY_nsmul (n : ℕ) :
    ofY (n • z) = n • ofY z :=
  map_nsmul ofYLinear _ _

lemma ofY_zsmul (n : ℤ) :
    ofY (n • z) = n • ofY z :=
  map_zsmul ofYLinear _ _

lemma ofY_sum (s : Finset ι) (g : ι → Pole) :
    ofY (∑ i ∈ s, g i) = ∑ i ∈ s, ofY (g i) :=
  map_sum ofYLinear _ _

lemma ofY_inf : ofY (z ⊓ z') = ofY z ⊓ ofY z' := by apply Rx.ext <;> simp
lemma ofY_sup : ofY (z ⊔ z') = ofY z ⊔ ofY z' := by apply Rx.ext <;> simp

end

section

variable (z z' : Pole × Pole)

@[simp] lemma pinned_ofPins : (ofPins z).Pinned ↔ z.1.IsPin ∧ z.2.IsPin := by
  simp [ofPins]

@[simp] lemma atLevel_ofPins (F) : (ofPins z).AtLevel F ↔ z.1.AtLevel F ∧ z.2.AtLevel F := by
  simp [ofPins]

@[simp] lemma mu_ofPins : (ofPins z).mu = z.1.width := by simp [mu]
@[simp] lemma nu_ofPins : (ofPins z).nu = z.2.width := by simp [nu]
@[simp] lemma transpose_ofPins : (ofPins z).transpose = ofPins z.swap := by
  apply Rx.ext <;> simp

def ofPinsLinear : (Pole × Pole) →ₗ[ℝ] Rx where
  toFun := ofPins
  map_add' _ _ := by apply Rx.ext <;> simp
  map_smul' _ _ := by apply Rx.ext <;> simp

@[simp] lemma ofPinsLinear_apply : ofPinsLinear z = ofPins z := rfl

lemma ofPins_add :
    ofPins (z + z') = ofPins z + ofPins z' :=
  map_add ofPinsLinear _ _

lemma ofPins_neg :
    ofPins (-z) = -ofPins z :=
  map_neg ofPinsLinear _

lemma ofPins_sub :
    ofPins (z - z') = ofPins z - ofPins z' :=
  map_sub ofPinsLinear _ _

lemma ofPins_smul (r : ℝ) :
    ofPins (r • z) = r • ofPins z :=
  map_smul ofPinsLinear _ _

lemma ofPins_nsmul (n : ℕ) :
    ofPins (n • z) = n • ofPins z :=
  map_nsmul ofPinsLinear _ _

lemma ofPins_zsmul (n : ℤ) :
    ofPins (n • z) = n • ofPins z :=
  map_zsmul ofPinsLinear _ _

lemma ofPins_sum (s : Finset ι) (g : ι → Pole × Pole) :
    ofPins (∑ i ∈ s, g i) = ∑ i ∈ s, ofPins (g i) :=
  map_sum ofPinsLinear _ _

lemma ofPins_inf : ofPins (z ⊓ z') = ofPins z ⊓ ofPins z' := by apply Rx.ext <;> simp
lemma ofPins_sup : ofPins (z ⊔ z') = ofPins z ⊔ ofPins z' := by apply Rx.ext <;> simp

end

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Rx
