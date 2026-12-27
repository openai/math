module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.Ban.Prod
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.GaugeRestrict


@[expose] public section
noncomputable section

universe u

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits Filter
open scoped ENNReal Topology

namespace BSD.P3.Vol
open Probe Probe.RAb

variable {P : Probe.{u}} {𝕜 : Type} [RCLike 𝕜]


namespace Ban

variable (X : Ban ℝ P) {U : P.C}

/-- Usual action of a complex scalar on the real double. -/
def cScale (a : ℂ) : X.obj.prod X.obj ⟶ X.obj.prod X.obj :=
  RAb.pair
    (RAb.fst _ _ ≫ X.scalar a.re - RAb.snd _ _ ≫ X.scalar a.im)
    (RAb.fst _ _ ≫ X.scalar a.im + RAb.snd _ _ ≫ X.scalar a.re)

@[simp] theorem cScale_apply (a : ℂ) (x : (X.obj.prod X.obj) U) :
    X.cScale a x =
    (X.scalar a.re x.1 - X.scalar a.im x.2, X.scalar a.im x.1 + X.scalar a.re x.2) := rfl

def cScalars : Scalars ℂ (X.obj.prod X.obj) where
  toFun := X.cScale
  zero' := by ext; simp; rfl
  one' := by ext; simp
  add' a b := by
    ext U x
    apply Prod.ext <;> simp [Scalars.add] <;> abel
  mul' a b := by
    ext U x
    apply Prod.ext <;> simp [Scalars.add, Scalars.sub, Scalars.mul] <;> abel

@[simp] theorem cScalars_eq_cScale (a : ℂ) : X.cScalars a = X.cScale a := rfl

theorem cScalars_ofReal (a : ℝ) :
    X.cScalars a = (X.prod X).scalar a := by ext; simp

def cBall (r : ℝ) : (X.obj.prod X.obj).Part :=
  ⨅ a : ℂ, ⨅ _ : ‖a‖ = 1, (X.ball r).preimage (X.cScalars a ≫ RAb.fst _ _)

theorem cBall_mem {r} {x : (X.obj.prod X.obj) U} : X.cBall r x ↔
    ∀ a : ℂ, ‖a‖ = 1 → X.ball r (X.cScalars a x).1 := by
  simp only [cBall, Part.iInf_apply]
  rfl

theorem cBall_le (r : ℝ) : X.cBall r ≤ (X.prod X).ball r := by
  intro U x hx
  rw [cBall_mem] at hx
  exact ⟨by simpa using hx 1 (by simp), by simpa using hx (-Complex.I) (by simp)⟩

theorem cBall_add {r s : ℝ} (hr : 0 ≤ r) (hs : 0 ≤ s) :
    X.cBall r + X.cBall s ≤ X.cBall (r+s) := by
  simp only [Part.add_le_iff, cBall_mem]
  intro U x y hx hy a ha
  rw [PreAb.Hom.app_add]
  exact X.gauge.add_mem hr hs (hx a ha) (hy a ha)

private theorem scalar_mem_unit {r a : ℝ} (ha : |a| ≤ 1)
    {x : X.obj U} (hx : X.ball r x) : X.ball r (X.scalar a x) := by
  rcases le_total 0 r with hr | hr
  · exact X.gauge.mono_mem (mul_le_of_le_one_left hr ha) (X.gauge.scalar_mem a hx)
  · simp [X.gauge.ball_nonpos hr] at hx
    simp [hx]

theorem cBall_re {r} {x : X.obj U} : X.cBall r (x,0) ↔ X.ball r x := by
  refine ⟨fun h => (X.cBall_le _ h).1, fun h => X.cBall_mem.mpr fun a ha => ?_⟩
  simpa using X.scalar_mem_unit ((Complex.abs_re_le_norm a).trans ha.le) h

theorem cBall_im {r} {x : X.obj U} : X.cBall r (0,x) ↔ X.ball r x := by
  refine ⟨fun h => (X.cBall_le _ h).2, fun h => X.cBall_mem.mpr fun a ha => ?_⟩
  simpa using X.scalar_mem_unit ((Complex.abs_im_le_norm a).trans ha.le) h

theorem le_cBall (r : ℝ) : (X.prod X).ball r ≤ X.cBall (2*r) := by
  rcases le_total 0 r with hr | hr
  · rw [two_mul]
    intro U x hx
    have e : x = (x.1,0) + (0,x.2) := Prod.ext (add_zero _).symm (zero_add _).symm
    rw [e]
    exact X.cBall_add hr hr (Part.mem_add (X.cBall_re.mpr hx.1) (X.cBall_im.mpr hx.2))
  · exact ((X.prod X).gauge.ball_nonpos hr).le.trans bot_le

def cBalls : Balls (X.obj.prod X.obj) where
  ball := X.cBall
  ball_nonpos hr :=
    bot_unique ((X.cBall_le _).trans_eq ((X.prod X).gauge.ball_nonpos hr))
  neg_ball r := by
    ext U x
    simp only [Part.neg_apply, cBall_mem, PreAb.Hom.app_neg]
    exact forall_congr' fun _ => forall_congr' fun _ => X.gauge.neg_mem_iff
  add_ball := X.cBall_add
  sep := by
    refine bot_unique (le_trans ?_ (X.prod X).gauge.sep.le)
    exact iInf_mono fun _ => iInf_mono fun _ => X.cBall_le _
  exhaust := by
    refine top_unique ((X.prod X).gauge.exhaust.ge.trans ?_)
    exact iSup_le fun _ => le_iSup_of_le _ (X.le_cBall _)

theorem cBalls_complete : X.cBalls.Complete := by
  intro U x r hr hs hx
  obtain ⟨y, hy⟩ := (X.prod X).gauge.complete.exists_hasLim x r hr hs fun n =>
    X.cBall_le _ (hx n)
  have hy' : X.cBalls.HasLim x y := fun s hs => (hy _ (half_pos hs)).mono fun n hn => by
    simpa only [two_mul, add_halves] using! X.le_cBall _ hn
  exact ⟨y, hy'.bounds hr hs hx⟩

theorem cBalls_rightCont : X.cBalls.RightCont := by
  intro r
  refine le_antisymm ?_ (le_iInf fun _ => le_iInf fun h => X.cBalls.ball_mono h.le)
  intro U x hx
  change (⨅ s, ⨅ _ : r < s, X.cBall s).has x at hx
  simp only [Part.iInf_apply, cBall_mem] at hx
  exact X.cBall_mem.mpr fun a ha => X.gauge.rightCont.mem fun s hs => hx s hs a ha

theorem cBall_norm {r} {x : (X.obj.prod X.obj) U}
    (hx : X.cBall r x) (a : ℂ) :
    X.ball (‖a‖ * r) (X.cScalars a x).1 := by
  by_cases h : a = 0
  · simp [h]
  let b : ℂ := a / ‖a‖
  have hb : ‖b‖ = 1 := by simp [b, h]
  have ha : (↑‖a‖:ℂ) * b = a := mul_div_cancel₀ _ (by simpa using h)
  have e : X.cScalars a = X.cScalars b ≫ (X.prod X).scalar ‖a‖ := by
    rw [← cScalars_ofReal, ← Scalars.mul, ha]
  rw [e]
  simpa only [norm_norm] using! X.gauge.scalar_mem ‖a‖ (X.cBall_mem.mp hx b hb)

/-- Complexification. -/
@[instance_reducible]
def complex : Ban ℂ P where
  obj := X.obj.prod X.obj
  gauge := {
    toBalls := X.cBalls
    complete := X.cBalls_complete
    rightCont := X.cBalls_rightCont
    scalar := X.cScalars
    scalar_ball := by
      intro z r U x hx
      refine X.cBall_mem.mpr fun a ha => ?_
      simpa only [norm_mul, ha, one_mul, Scalars.mul] using! X.cBall_norm hx (a*z)
  }

@[simp] theorem complex_obj : X.complex.obj = X.obj.prod X.obj := rfl

theorem complex_ball {r} (x : X.complex.obj U) : X.complex.ball r x ↔
    ∀ a : ℂ, ‖a‖ = 1 → X.ball r (X.complex.scalar a x).1 :=
  X.cBall_mem

theorem complex_ball_le (r) : X.complex.ball r ≤ (X.prod X).ball r := X.cBall_le _

theorem le_complex_ball (r) : (X.prod X).ball r ≤ X.complex.ball (2*r) := X.le_cBall _

theorem complex_scalar_real (a : ℝ) :
    X.complex.scalar a = (X.prod X).scalar a := X.cScalars_ofReal a

@[simp] theorem complex_scalar_apply (a : ℂ) (x : X.complex.obj U) :
    X.complex.scalar a x =
    (X.scalar a.re x.1 - X.scalar a.im x.2, X.scalar a.im x.1 + X.scalar a.re x.2) := rfl

def complexIso : X.complex.real ≅ X.prod X :=
  isoMk (Iso.refl _) fun a => X.complex_scalar_real a

@[simp] theorem complexIso_hom_hom : X.complexIso.hom.hom = 𝟙 (X.obj.prod X.obj) := rfl
@[simp] theorem complexIso_inv_hom : X.complexIso.inv.hom = 𝟙 (X.obj.prod X.obj) := rfl

def re : X.complex.real ⟶ X := X.complexIso.hom ≫ fst X X
def im : X.complex.real ⟶ X := X.complexIso.hom ≫ snd X X
def ofRe : X ⟶ X.complex.real := inl X X ≫ X.complexIso.inv
def ofIm : X ⟶ X.complex.real := inr X X ≫ X.complexIso.inv

@[simp] theorem re_hom : X.re.hom = RAb.fst X.obj X.obj := rfl
@[simp] theorem im_hom : X.im.hom = RAb.snd X.obj X.obj := rfl
@[simp] theorem ofRe_hom : X.ofRe.hom = RAb.pair (𝟙 X.obj) (0 : _ ⟶ X.obj) := rfl
@[simp] theorem ofIm_hom : X.ofIm.hom = RAb.pair (0 : _ ⟶ X.obj) (𝟙 X.obj) := rfl

@[reassoc (attr := simp)] theorem ofRe_re : X.ofRe ≫ X.re = 𝟙 X := rfl
@[reassoc (attr := simp)] theorem ofRe_im : X.ofRe ≫ X.im = 0 := rfl
@[reassoc (attr := simp)] theorem ofIm_re : X.ofIm ≫ X.re = 0 := rfl
@[reassoc (attr := simp)] theorem ofIm_im : X.ofIm ≫ X.im = 𝟙 X := rfl

instance : IsSplitMono X.ofRe := ⟨⟨X.re, rfl⟩⟩
instance : IsSplitMono X.ofIm := ⟨⟨X.im, rfl⟩⟩
instance : IsSplitEpi X.re := ⟨⟨X.ofRe, rfl⟩⟩
instance : IsSplitEpi X.im := ⟨⟨X.ofIm, rfl⟩⟩

@[reassoc (attr := simp)] theorem cIso_fst : X.complexIso.hom ≫ fst X X = X.re := rfl
@[reassoc (attr := simp)] theorem cIso_snd : X.complexIso.hom ≫ snd X X = X.im := rfl
@[reassoc (attr := simp)] theorem cIso_re : X.complexIso.inv ≫ X.re = fst X X := rfl
@[reassoc (attr := simp)] theorem cIso_im : X.complexIso.inv ≫ X.im = snd X X := rfl
@[reassoc (attr := simp)] theorem inl_cIso : inl X X ≫ X.complexIso.inv = X.ofRe := rfl
@[reassoc (attr := simp)] theorem inr_cIso : inr X X ≫ X.complexIso.inv = X.ofIm := rfl
@[reassoc (attr := simp)] theorem ofRe_cIso : X.ofRe ≫ X.complexIso.hom = inl X X := rfl
@[reassoc (attr := simp)] theorem ofIm_cIso : X.ofIm ≫ X.complexIso.hom = inr X X := rfl

variable {X} {Y Z : Ban ℝ P}

theorem complex_ext {f g : Y ⟶ X.complex.real}
    (hr : f ≫ X.re = g ≫ X.re) (hi : f ≫ X.im = g ≫ X.im) : f = g :=
  (cancel_mono X.complexIso.hom).mp (prod_ext hr hi)

theorem complex_ext' {f g : X.complex.real ⟶ Y}
    (hr : X.ofRe ≫ f = X.ofRe ≫ g) (hi : X.ofIm ≫ f = X.ofIm ≫ g) : f = g :=
  (cancel_epi X.complexIso.inv).mp (prod_ext' hr hi)

theorem complex_total (X : Ban ℝ P) : X.re ≫ X.ofRe + X.im ≫ X.ofIm = 𝟙 _ := by
  apply complex_ext <;> simp

def Hom.complex (f : X ⟶ Y) : X.complex ⟶ Y.complex where
  hom := RAb.prodMap f.hom f.hom
  linear a := by ext; simp

@[simp] theorem complex_hom (f : X ⟶ Y) :
    f.complex.hom = RAb.prodMap f.hom f.hom := rfl

@[instance_reducible]
def complexify (P : Probe.{u}) : Ban ℝ P ⥤ Ban ℂ P where
  obj X := X.complex
  map f := f.complex
  map_id _ := rfl
  map_comp _ _ := rfl

@[simp] theorem complexify_obj : (complexify P).obj X = X.complex := rfl
@[simp] theorem complexify_map (f : X ⟶ Y) : (complexify P).map f = f.complex := rfl

@[simp] theorem id_complex : Hom.complex (𝟙 X) = 𝟙 _ := rfl
@[simp] theorem comp_complex (f : X ⟶ Y) (g : Y ⟶ Z) :
    (f ≫ g).complex = f.complex ≫ g.complex := rfl

@[simp] theorem zero_complex : (0 : X ⟶ Y).complex = 0 := rfl
@[simp] theorem add_complex (f g : X ⟶ Y) : (f + g).complex = f.complex + g.complex := rfl
@[simp] theorem neg_complex (f : X ⟶ Y) : (-f).complex = -f.complex := rfl
@[simp] theorem sub_complex (f g : X ⟶ Y) : (f - g).complex = f.complex - g.complex := rfl
@[simp] theorem smul_complex (a : ℝ) (f : X ⟶ Y) :
    (a • f).complex = a • f.complex := by
  apply hom_ext
  rw [complex_hom, smul_real_hom, smul_real_hom]
  change _ = _ ≫ Y.complex.scalar (a:ℂ)
  rw [complex_scalar_real]
  rfl

instance : (complexify P).Additive where
  map_add := add_complex ..

instance : (complexify P).Linear ℝ where
  map_smul := by intros; exact smul_complex ..

@[simp] theorem sum_complex {ι : Type*} (s : Finset ι) (f : ι → (X ⟶ Y)) :
    (∑ i ∈ s, f i).complex = ∑ i ∈ s, (f i).complex := (complexify P).map_sum ..

instance (f : X ⟶ Y) [IsIso f] : IsIso f.complex :=
  inferInstanceAs (IsIso ((complexify P).map f))

@[simp] theorem inv_complex (f : X ⟶ Y) [IsIso f] :
    (inv f).complex = inv f.complex := (complexify P).map_inv f

@[reassoc (attr := simp)] theorem complex_re (f : X ⟶ Y) :
    f.complex.real ≫ Y.re = X.re ≫ f := rfl
@[reassoc (attr := simp)] theorem complex_im (f : X ⟶ Y) :
    f.complex.real ≫ Y.im = X.im ≫ f := rfl
@[reassoc (attr := simp)] theorem ofRe_complex (f : X ⟶ Y) :
    X.ofRe ≫ f.complex.real = f ≫ Y.ofRe := by apply complex_ext <;> simp
@[reassoc (attr := simp)] theorem ofIm_complex (f : X ⟶ Y) :
    X.ofIm ≫ f.complex.real = f ≫ Y.ofIm := by apply complex_ext <;> simp

@[reassoc] theorem complex_cIso (f : X ⟶ Y) :
    f.complex.real ≫ Y.complexIso.hom = X.complexIso.hom ≫ prodMap f f := rfl
@[reassoc] theorem cIso_complex (f : X ⟶ Y) :
    X.complexIso.inv ≫ f.complex.real = prodMap f f ≫ Y.complexIso.inv := rfl

theorem complex_injective : Function.Injective (fun f : X ⟶ Y => f.complex) := by
  intro f g h
  simpa using congrArg (fun k => X.ofRe ≫ Hom.real k ≫ Y.re) h

instance : (complexify P).Faithful where
  map_injective h := complex_injective h

theorem isIso_complex_iff (f : X ⟶ Y) : IsIso f.complex ↔ IsIso f := by
  refine ⟨fun h => ⟨⟨Y.ofRe ≫ inv f.complex.real ≫ X.re, ?_, ?_⟩⟩,
    fun _ => inferInstance⟩
  · rw [← ofRe_complex_assoc, IsIso.hom_inv_id_assoc, ofRe_re]
  · rw [Category.assoc, Category.assoc, ← complex_re, IsIso.inv_hom_id_assoc, ofRe_re]

instance : (complexify P).ReflectsIsomorphisms where
  reflects f h := (isIso_complex_iff f).mp h

/-! ### Real and imaginary parts of complex scalars -/

variable (X)

@[reassoc] theorem complex_action_re (a : ℂ) :
    (X.complex.action a).real ≫ X.re = a.re • X.re - a.im • X.im := rfl
@[reassoc] theorem complex_action_im (a : ℂ) :
    (X.complex.action a).real ≫ X.im = a.im • X.re + a.re • X.im := rfl

@[reassoc] theorem ofRe_complex_action (a : ℂ) :
    X.ofRe ≫ (X.complex.action a).real = a.re • X.ofRe + a.im • X.ofIm := by
  apply complex_ext <;> simp [complex_action_re, complex_action_im]
@[reassoc] theorem ofIm_complex_action (a : ℂ) :
    X.ofIm ≫ (X.complex.action a).real = a.re • X.ofIm - a.im • X.ofRe := by
  apply complex_ext <;> simp [complex_action_re, complex_action_im]

theorem ofRe_action_I :
    X.ofRe ≫ (X.complex.action Complex.I).real = X.ofIm := by
  simp [ofRe_complex_action]
theorem action_I_re :
    (X.complex.action Complex.I).real ≫ X.re = -X.im := by
  simp [complex_action_re]
theorem action_I_im :
    (X.complex.action Complex.I).real ≫ X.im = X.re := by
  simp [complex_action_im]

@[reassoc] theorem action_real_naturality {S T : Ban ℂ P} (f : S ⟶ T) (a : ℂ) :
    (S.action a).real ≫ f.real = f.real ≫ (T.action a).real := hom_ext (f.linear a)

variable {X}

@[reassoc] theorem ofIm_real {S : Ban ℂ P} (f : X.complex ⟶ S) :
    X.ofIm ≫ f.real = X.ofRe ≫ f.real ≫ (S.action Complex.I).real := by
  rw [← X.ofRe_action_I, Category.assoc, action_real_naturality]

theorem complex_hom_ext {S : Ban ℂ P} {f g : X.complex ⟶ S}
    (h : X.ofRe ≫ f.real = X.ofRe ≫ g.real) : f = g := by
  refine real_injective (complex_ext' h ?_)
  rw [ofIm_real, ofIm_real, ← Category.assoc, h, Category.assoc]

@[reassoc] theorem real_im {S : Ban ℂ P} (f : S ⟶ X.complex) :
    f.real ≫ X.im = -((S.action Complex.I).real ≫ f.real ≫ X.re) := by
  simp [action_real_naturality_assoc, X.action_I_re]

theorem complex_hom_ext' {S : Ban ℂ P} {f g : S ⟶ X.complex}
    (h : f.real ≫ X.re = g.real ≫ X.re) : f = g :=
  real_injective (complex_ext h (by rw [real_im, real_im, h]))

/-! ### Real and imaginary parts of morphisms -/

def mre : (X.complex ⟶ Y.complex) →ₗ[ℝ] (X ⟶ Y) where
  toFun f := X.ofRe ≫ f.real ≫ Y.re
  map_add' := by intros; simp
  map_smul' := by intros; simp

def mim : (X.complex ⟶ Y.complex) →ₗ[ℝ] (X ⟶ Y) where
  toFun f := X.ofRe ≫ f.real ≫ Y.im
  map_add' := by intros; simp
  map_smul' := by intros; simp

variable (f : X.complex ⟶ Y.complex)

theorem mre_eq : mre f = X.ofRe ≫ f.real ≫ Y.re := rfl
theorem mim_eq : mim f = X.ofRe ≫ f.real ≫ Y.im := rfl

theorem ofIm_real_re : X.ofIm ≫ f.real ≫ Y.re = -mim f := by
  simp [ofIm_real_assoc, Y.action_I_re, mim_eq]

theorem ofIm_real_im : X.ofIm ≫ f.real ≫ Y.im = mre f := by
  simp [ofIm_real_assoc, Y.action_I_im, mre_eq]

theorem real_re_eq : f.real ≫ Y.re = X.re ≫ mre f - X.im ≫ mim f := by
  apply complex_ext'
  · simp [mre_eq]
  · simp [ofIm_real_re]

theorem real_im_eq : f.real ≫ Y.im = X.re ≫ mim f + X.im ≫ mre f := by
  apply complex_ext'
  · simp [mim_eq]
  · simp [ofIm_real_im]

@[simp] theorem mre_complex (g : X ⟶ Y) : mre g.complex = g := by simp [mre_eq]
@[simp] theorem mim_complex (g : X ⟶ Y) : mim g.complex = 0 := by simp [mim_eq]

theorem real_csmul {S T : Ban ℂ P} (g : S ⟶ T) (c : ℂ) :
    (c • g).real = g.real ≫ (T.action c).real := rfl

@[simp] theorem mre_csmul (c : ℂ) :
    mre (c • f) = c.re • mre f - c.im • mim f := by
  simp [mre_eq, mim_eq, real_csmul, complex_action_re]

@[simp] theorem mim_csmul (c : ℂ) :
    mim (c • f) = c.im • mre f + c.re • mim f := by
  simp [mim_eq, mre_eq, real_csmul, complex_action_im]

theorem mre_comp (g : Y.complex ⟶ Z.complex) :
    mre (f ≫ g) = mre f ≫ mre g - mim f ≫ mim g := by
  rw [mre_eq, comp_real, Category.assoc, real_re_eq g]
  simp [mre_eq, mim_eq]

theorem mim_comp (g : Y.complex ⟶ Z.complex) :
    mim (f ≫ g) = mre f ≫ mim g + mim f ≫ mre g := by
  rw [mim_eq, comp_real, Category.assoc, real_im_eq g]
  simp [mim_eq, mre_eq]

theorem complex_hom_ext_mre {f g : X.complex ⟶ Y.complex}
    (hr : mre f = mre g) (hi : mim f = mim g) : f = g :=
  complex_hom_ext' (by rw [real_re_eq, real_re_eq, hr, hi])

theorem mre_add_I_mim : (mre f).complex + Complex.I • (mim f).complex = f := by
  apply complex_hom_ext_mre <;> simp

end Ban
end BSD.P3.Vol

end OAI.NumberTheory.BirchSwinnertonDyer
