module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.RealizationBasic
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Probe.Up.UpSat
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Probe.Stone.Privacy.Up
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Probe.Stone.Privacy.Exact
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.CoeffMod.CoeffMod
public import Mathlib.Algebra.Category.Grp.ZModuleEquivalence
public import OAI.NumberTheory.BirchSwinnertonDyer.CategoryTheory.End
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.PolesWidth

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits

/-!
# Label groups at distinguished rectangles

At the saturated probe site. The coefficient functors are exact and
cocontinuous. This file also provides the mod m objects with change-of-level
and reduction.
-/

namespace BSD.P2.Realization

open Probe Probe.Stone P3.CoeffMod

variable (R : Realization)

abbrev sat := R.P.up

abbrev field (D : R.Rect) : R.B.up.Privacy := (R.rect D).up

lemma q_le_field (D : R.Rect) : R.q.up ≤ R.field D :=
  Privacy.up_mono (R.q_le_rect D)

lemma field_mono : Monotone R.field :=
  fun _ _ h => Privacy.up_mono (R.rect_mono h)

lemma field_inf (D E : R.Rect) : R.field (D ⊓ E) = R.field D ⊓ R.field E := by
  rw [field,R.rect_inf,Privacy.up_inf]

/-- Normalized volume. Agrees with `Box.volume` (see Geometry). -/
def vol (D : R.Rect) : ℝ := ∏ᶠ i, (max (D i).width 0 / R.b)

lemma field_width (D : R.Rect) : (R.field D).Width R.q.up (R.vol D) :=
  (R.rect_width D).up

abbrev labels (D : R.Rect) (M : Type) [AddCommGroup M] : Subobject (R.q.up.W M) :=
  (R.field D).group R.q.up M

lemma labels_mono {D E : R.Rect} {M : Type} [AddCommGroup M] (h : D ≤ E) :
    R.labels D M ≤ R.labels E M := Privacy.group_mono (R.field_mono h)

@[simp] lemma width_ref : R.ref.width = R.b := by simp [ref]
@[simp] lemma vol_base : R.vol .base = 1 := by
  simp [vol,max_eq_left R.b_pos.le,R.b_pos.ne']

lemma base_width : (R.field .base).Width R.q.up 1 :=
  R.vol_base ▸ R.field_width _

/-- Label functor in abelian coefficients. -/
@[instance_reducible]
def label (D : R.Rect) : ModuleCat.{0} ℤ ⥤ R.sat.RAb where
  obj M := R.labels D M
  map f := (R.field D).groupMap R.q.up f.hom.toAddMonoidHom
  map_id _ := Privacy.groupMap_id ..
  map_comp f g := (R.field D).groupMap_comp R.q.up g.hom.toAddMonoidHom f.hom.toAddMonoidHom

lemma label_def (D : R.Rect) :
    R.label D = forget₂ _ _ ⋙ (R.field D).groupCoeff R.q.up := rfl

lemma label_obj (D : R.Rect) (M : ModuleCat ℤ) :
    (R.label D).obj M = (R.labels D M : R.sat.RAb) := rfl

lemma label_map (D : R.Rect) {M N : ModuleCat ℤ} (f : M ⟶ N) :
    (R.label D).map f = (R.field D).groupMap R.q.up f.hom.toAddMonoidHom := rfl

instance (D : R.Rect) : (R.label D).Additive := by rw [label_def]; infer_instance
instance (D : R.Rect) : (R.label D).IsLeftAdjoint := by rw [label_def]; infer_instance
instance (D : R.Rect) : PreservesFiniteLimits (R.label D) :=
  by rw [label_def]; exact comp_preservesFiniteLimits _ _

/-- Inclusion in the ambient labels. -/
abbrev embed (D : R.Rect) (M : ModuleCat ℤ) : (R.label D).obj M ⟶ R.q.up.W M :=
  (R.labels D M).arrow

instance (D : R.Rect) (M : ModuleCat ℤ) : Mono (R.embed D M) :=
  inferInstanceAs (Mono (R.labels D M).arrow)

@[reassoc (attr := simp)]
lemma label_embed (D : R.Rect) {M N : ModuleCat ℤ} (f : M ⟶ N) :
    (R.label D).map f ≫ R.embed D N =
      R.embed D M ≫ R.q.up.push f.hom.toAddMonoidHom :=
  Privacy.groupMap_arrow _ _ _

/-- Label functor on rectangles. -/
@[instance_reducible]
def labelDiagram (M : ModuleCat ℤ) : R.Rect ⥤ R.sat.RAb where
  obj D := (R.label D).obj M
  map f := Subobject.ofLE _ _ (R.labels_mono (leOfHom f))
  map_id _ := Subobject.ofLE_refl _
  map_comp _ _ := (Subobject.ofLE_comp_ofLE ..).symm

lemma labelDiagram_obj (M : ModuleCat ℤ) (D : R.Rect) :
    (R.labelDiagram M).obj D = (R.label D).obj M := rfl

lemma labelDiagram_map (M : ModuleCat ℤ) {D E : R.Rect} (f : D ⟶ E) :
    (R.labelDiagram M).map f = Subobject.ofLE _ _ (R.labels_mono (leOfHom f)) := rfl

@[reassoc (attr := simp)]
lemma labelDiagram_embed (M : ModuleCat ℤ) {D E : R.Rect} (f : D ⟶ E) :
    (R.labelDiagram M).map f ≫ R.embed E M = R.embed D M :=
  Subobject.ofLE_arrow ..

instance (M : ModuleCat ℤ) {D E : R.Rect} (f : D ⟶ E) : Mono ((R.labelDiagram M).map f) :=
  mono_of_mono_fac (R.labelDiagram_embed M f)

@[reassoc]
lemma label_exchange {M N : ModuleCat ℤ} {D E : R.Rect} (f : M ⟶ N) (g : D ⟶ E) :
    (R.label D).map f ≫ (R.labelDiagram N).map g =
      (R.labelDiagram M).map g ≫ (R.label E).map f :=
  Privacy.groupMap_ofLE _ (R.field_mono (leOfHom g)) _

@[instance_reducible]
def labelFunctor : R.Rect ⥤ ModuleCat.{0} ℤ ⥤ R.sat.RAb where
  obj := R.label
  map g := { app := fun M => (R.labelDiagram M).map g
             naturality := fun _ _ f => R.label_exchange f g }
  map_id _ := NatTrans.ext (funext fun _ => (R.labelDiagram _).map_id _)
  map_comp f g := NatTrans.ext (funext fun _ => (R.labelDiagram _).map_comp f g)

abbrev coeff := R.label Box.base

abbrev Wmod (m : ℕ) := R.coeff.obj (cyc m)

/-- Transition quotient for cyclic coefficients. -/
def trans {m n : ℕ} (h : m ∣ n) : R.Wmod n ⟶ R.Wmod m := R.coeff.map (P3.CoeffMod.cast h)

def times (k m : ℕ) : R.Wmod m ⟶ R.Wmod (k*m) :=
  R.coeff.map (P3.CoeffMod.times k m)

/-- Reduction of endomorphisms. -/
def red {m n : ℕ} (h : m ∣ n) : End (R.Wmod n) →+* End (R.Wmod m) := P3.CoeffMod.red R.coeff h

attribute [-simp] End.one_def End.mul_def

variable {k m n : ℕ}

instance (h : m ∣ n) : Epi (R.trans h) := by unfold trans; infer_instance

lemma Wmod_char (m : ℕ) : m • 𝟙 (R.Wmod m) = 0 := map_char _ _

lemma Wmod_end_char (m : ℕ) : (m : End (R.Wmod m)) = 0 := by
  rw [← nsmul_one]; exact R.Wmod_char m

@[simp]
lemma trans_rfl (m : ℕ) : R.trans (dvd_refl m) = 𝟙 _ := by
  rw [trans,cast_rfl,R.coeff.map_id]

lemma trans_eqToHom (h : n = m) : R.trans (dvd_of_eq h.symm) = eqToHom (congrArg _ h) := by
  subst h
  exact R.trans_rfl _

@[reassoc (attr := simp)]
lemma trans_trans (h : m ∣ n) (h' : k ∣ m) :
    R.trans h ≫ R.trans h' = R.trans (h'.trans h) := by
  rw [trans,trans,trans,← Functor.map_comp,P3.CoeffMod.cast_cast]

lemma mono_times (hk : k ≠ 0) (m : ℕ) : Mono (R.times k m) := by
  have := P3.CoeffMod.mono_times hk m
  unfold times; infer_instance

instance (k m : ℕ) [NeZero k] : Mono (R.times k m) := R.mono_times (NeZero.ne k) _

@[reassoc]
lemma trans_times (k m : ℕ) :
    R.trans (dvd_mul_left m k) ≫ R.times k m = k • 𝟙 _ := by
  rw [trans,times,← Functor.map_comp,cast_times,Functor.map_nsmul,R.coeff.map_id]

@[reassoc]
lemma times_trans (k m : ℕ) :
    R.times k m ≫ R.trans (dvd_mul_left m k) = k • 𝟙 _ := by
  rw [times,trans,← Functor.map_comp,times_cast,Functor.map_nsmul,R.coeff.map_id]

lemma times_zero (k m : ℕ) :
    R.times k m ≫ R.trans (dvd_mul_right k m) = 0 := ((block k m).map R.coeff).zero

lemma times_exact (k m : ℕ) :
    (ShortComplex.mk _ _ (R.times_zero k m)).Exact :=
  (block_exact k m).map R.coeff

lemma times_ses (hk : k ≠ 0) (m : ℕ) :
    (ShortComplex.mk _ _ (R.times_zero k m)).ShortExact where
  exact := R.times_exact k m
  mono_f := R.mono_times hk m
  epi_g := inferInstanceAs (Epi (R.trans _))

lemma trans_zero (h : m ∣ n) : (m • 𝟙 _) ≫ R.trans h = 0 := by
  have e := ((seq h).map R.coeff).zero
  change R.coeff.map (m • 𝟙 (cyc n)) ≫ R.trans h = 0 at e
  rwa [Functor.map_nsmul,R.coeff.map_id] at e

lemma trans_exact (h : m ∣ n) :
    (ShortComplex.mk _ _ (R.trans_zero h)).Exact := by
  generalize_proofs e
  have w : m • 𝟙 (R.Wmod n) = R.coeff.map (m • 𝟙 (cyc n)) := by
    rw [Functor.map_nsmul,R.coeff.map_id]
  revert e
  rw [w]
  exact fun _ => (seq_exact h).map R.coeff

@[reassoc]
lemma trans_red (h : m ∣ n) (x : End (R.Wmod n)) :
    R.trans h ≫ (R.red h x).coeHom = x.coeHom ≫ R.trans h :=
  cast_red _ _ _ _

lemma red_iff (h : m ∣ n) (x : End (R.Wmod n)) (y : End (R.Wmod m)) :
    R.red h x = y ↔ x.coeHom ≫ R.trans h = R.trans h ≫ y.coeHom :=
  P3.CoeffMod.red_iff _ _ _ _ _

@[simp]
lemma red_rfl (x : End (R.Wmod m)) : R.red (dvd_refl m) x = x :=
  P3.CoeffMod.red_rfl _ _ _

@[simp]
lemma red_red (h : k ∣ m) (h' : m ∣ n) (x : End (R.Wmod n)) :
    R.red h (R.red h' x) = R.red (h.trans h') x :=
  P3.CoeffMod.red_red _ _ _ _ _

@[reassoc]
lemma red_times (x : End (R.Wmod (k*m))) :
    (R.red (dvd_mul_left m k) x).coeHom ≫ R.times k m = R.times k m ≫ x.coeHom :=
  P3.CoeffMod.red_times _ _ _

lemma red_zero_iff (e : n = k * m) (hk : k ≠ 0) (x : End (R.Wmod n)) :
    R.red (show m ∣ n from ⟨k,e.trans (mul_comm _ _)⟩) x = 0 ↔ k • x = 0 := by
  subst n
  exact P3.CoeffMod.red_zero_iff _ _ hk x.coeHom

lemma red_divide (e : n = k * m) (hk : k ≠ 0) (x : End (R.Wmod n))
    (hx : R.red (show k ∣ n from ⟨m,e⟩) x = 0) :
    ∃ y : End (R.Wmod m), k • y = R.red (show m ∣ n from ⟨k,e.trans (mul_comm _ _)⟩) x := by
  subst n
  exact P3.CoeffMod.divide _ _ hk x.coeHom hx

lemma red_ker_mul (e : n = k * m) (hk : k ≠ 0) (x y : End (R.Wmod n))
    (hx : R.red (show k ∣ n from ⟨m,e⟩) x = 0)
    (hy : R.red (show m ∣ n from ⟨k,e.trans (mul_comm _ _)⟩) y = 0) :
    y * x = 0 := by
  subst n
  exact P3.CoeffMod.ker_mul _ _ _ hk x.coeHom y.coeHom hx hy

end BSD.P2.Realization

end OAI.NumberTheory.BirchSwinnertonDyer
