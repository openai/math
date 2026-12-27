module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Raw.Station
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.CRep.Ambient


@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Raw
open CategoryTheory Common

variable {n n' n'' : Node}

section
variable {R H Q : Type} [CommRing R]
  [Group H] [TopologicalSpace H] [Group Q] [TopologicalSpace Q]
  (M : CRep R H) (ι : H →ₜ* Q) {j : ℕ}

def sampleAux (g : Fin (j+1) → Q) :
    (M.ambient ι).X j ⟶ ModuleCat.of R M :=
  ModuleCat.ofHom (show M.Amb ι j →ₗ[R] M from
    { toFun := fun f => f.1 g
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl })

private lemma sampleAux_d (g : Fin (j+1+1) → Q) :
    (M.ambient ι).d j ↑(j+1) ≫ sampleAux M ι g =
      ∑ k : Fin (j+1+1), ((-1 : ℤ) ^ k.val) • sampleAux M ι (g ∘ k.succAbove) := by
  rw [CRep.ambient_d]
  apply ModuleCat.hom_ext
  rw [ModuleCat.hom_sum]
  simp only [ModuleCat.hom_zsmul]
  apply LinearMap.ext
  intro f
  rw [LinearMap.sum_apply]
  rfl
end

namespace Station
variable (X : Station n)

abbrev ambient := X.M.obj.ambient X.ι

variable {j : ℕ}

/-- Cochain evaluation at tuple. -/
def sample (g : Fin (j+1) → X.Q) : X.ambient.X j ⟶ X.A.obj :=
  sampleAux X.M.obj X.ι g

lemma sample_apply (g : Fin (j+1) → X.Q) (f : X.M.obj.Amb X.ι j) :
    X.sample g f = f.1 g := rfl

lemma sample_mul (g : Fin (j+1) → X.Q) (d : X.H) :
    X.sample (fun k => g k * X.ι d) = X.sample g ≫ (X.M.spin d⁻¹).hom :=
  ConcreteCategory.hom_ext _ _ fun f => CRep.Amb.equivariance f g d

lemma sample_d (g : Fin (j+1+1) → X.Q) :
    X.ambient.d j ↑(j+1) ≫ X.sample g =
      ∑ k : Fin (j+1+1), ((-1 : ℤ) ^ k.val) • X.sample (g ∘ k.succAbove) :=
  sampleAux_d ..

/-- Evaluation using labels. Root `i` and selected axes `e` belong to the face. -/
def listen (F : Finset ℝ) (i : ℝ) (e : Fin (j+1) → ℝ) :
    Paint → (X.ambient.X j ⟶ X.A.obj) :=
  X.seat.byTag F (fun g => X.sample (g ∘ e) ≫ (X.tick (g i)).hom)

variable {F : Finset ℝ} {i : ℝ} {x : Paint}

lemma listen_miss (i) (e : Fin (j+1) → ℝ) (h : ¬X.seat.Hit F x) :
    X.listen F i e x = 0 :=
  Seat.byTag_miss _ h

lemma listen_tags (hi : i ∈ F) {e : Fin (j+1) → ℝ} (he : ∀ k, e k ∈ F)
    {g} (h : X.seat.Tags F x g) :
    X.listen F i e x = X.sample (g ∘ e) ≫ (X.tick (g i)).hom := by
  apply h.byTag
  intro g' d eq
  have heq : g' ∘ e = fun k => (g ∘ e) k * X.ι d :=
    funext fun k => eq _ (he k)
  rw [heq, sample_mul, eq i hi, X.tick_mul, Category.assoc,
    ← ObjectProperty.FullSubcategory.comp_hom, X.M.spin_inv_mul_assoc]

lemma lc_sample (f : X.M.obj.Amb X.ι j) :
    IsLocallyConstant (fun g => X.sample g f) := by
  change IsLocallyConstant f.1
  exact fun _ => (isOpen_discrete _).preimage f.1.continuous

lemma label_listen (hi : i ∈ F) {e : Fin (j+1) → ℝ} (he : ∀ k, e k ∈ F) (f) :
    n.Label F (fun x => X.listen F i e x f) := by
  refine Seat.label_of_tags (s := X.seat) _
    (fun g => (X.tick (g i)).hom (X.sample (g ∘ e) f)) 0 ?_
    (fun _ g h => by rw [X.listen_tags hi he h]; rfl)
    (fun _ h => by rw [X.listen_miss i e h]; rfl)
  exact ((X.lc_tick.comp_continuous (continuous_apply i)).prodMk
    ((X.lc_sample f).comp_continuous (continuous_pi fun k => continuous_apply (e k)))).comp
    (fun p => p.1.hom p.2)

lemma listen_marker (F i) (e : Fin (j+1) → ℝ) (x) :
    X.listen F i e x ≫ (X.seat.marker F X.A x).hom = X.listen F i e x := by
  by_cases h : X.seat.Hit F x
  · rw [Seat.marker_hit _ h, ObjectProperty.FullSubcategory.id_hom, Category.comp_id]
  · rw [X.listen_miss _ _ h, Limits.zero_comp]

lemma listen_d (hi : i ∈ F) {e : Fin (j+1+1) → ℝ} (he : ∀ k, e k ∈ F) (x) :
    X.ambient.d j ↑(j+1) ≫ X.listen F i e x =
      ∑ k : Fin (j+1+1), ((-1 : ℤ) ^ k.val) • X.listen F i (e ∘ k.succAbove) x := by
  by_cases h : X.seat.Hit F x
  · obtain ⟨g,h⟩ := h
    rw [X.listen_tags hi he h, ← Category.assoc, X.sample_d, Preadditive.sum_comp]
    refine Finset.sum_congr rfl (fun k _ => ?_)
    rw [Preadditive.zsmul_comp, X.listen_tags hi (e := e ∘ k.succAbove) (fun _ => he _) h]
    rfl
  · simp only [X.listen_miss _ _ h, Limits.comp_zero, smul_zero, Finset.sum_const_zero]

lemma neg {i : ℤ} (h : i < 0) : Limits.IsZero (X.ambient.X i) := by
  unfold ambient CRep.ambient
  exact Nonneg.isZero_neg h

end Station

namespace Route
variable {X : Station n} {Y : Station n'} {Z : Station n''} (r : Route X Y)

/-- Map on ambient cochains. -/
def ambient : X.ambient ⟶ Y.ambient :=
  CRep.ambientMap r.change.φ r.u r.change.ψ r.change.comm

variable {j : ℕ}

lemma sample_naturality (g : Fin (j+1) → Y.Q) :
    r.ambient.f j ≫ Y.sample g = X.sample (r.change.ψ ∘ g) ≫ r.ab.hom := rfl

lemma listen_naturality {F F' : Finset ℝ} (le : F ⊆ F') {i i'}
    (hi : i ∈ F) (hi' : i' ∈ F') {e : Fin (j+1) → ℝ} (he : ∀ k, e k ∈ F) (x) :
    r.ambient.f j ≫ Y.listen F' i' e x =
      X.listen F i e x ≫ (r.turn F' i i' x).hom := by
  by_cases h : Y.seat.Hit F' x
  · obtain ⟨g,h⟩ := h
    rw [Y.listen_tags hi' (fun k => le (he k)) h, X.listen_tags hi he (r.change.tags (h.mono le)),
      r.turn_tags (le hi) hi' h, ← Category.assoc, sample_naturality, Category.assoc,
      Category.assoc, ← ObjectProperty.FullSubcategory.comp_hom, ← ObjectProperty.FullSubcategory.comp_hom,
      Function.comp_apply, X.tick_tock_assoc]
    rfl
  · rw [Y.listen_miss _ _ h, r.turn_miss _ _ h, Limits.comp_zero]
    exact Limits.comp_zero.symm

@[simp] lemma refl_ambient : (refl X).ambient = 𝟙 X.ambient :=
  Nonneg.hom_ext (A := X.ambient) X.neg (fun _ => rfl)

lemma trans_ambient (s : Route Y Z) : (r.trans s).ambient = r.ambient ≫ s.ambient :=
  Nonneg.hom_ext (A := X.ambient) X.neg (fun _ => rfl)

end Route
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Raw
