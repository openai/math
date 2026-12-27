module

public import OAI.NumberTheory.BirchSwinnertonDyer.CategoryTheory.Subobject.PushPull
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.QOrigin
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.Count
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.LCFinite.Primary
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.OriginAPI
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.ExactRank


@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.SingleDegree

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits Category Subobject Probe

section

variable {C D : Type*} [Category* C] [Category* D] [Abelian C] [Abelian D]

lemma exact_iff {X Y Z : C} {f : X ⟶ Y} {g : Y ⟶ Z} :
    ExactPair f g ↔ imageSubobject f = kernelSubobject g :=
  ⟨fun h => h.sc.exact_iff_image_eq_kernel.mp h.exact,
    fun h => ⟨image_le_kernel_iff.mp h.le, (ShortComplex.exact_iff_image_eq_kernel _).mpr h⟩⟩

variable (F : C ⥤ D)

def Detects (Y : C) : Prop := ∀ {X : C} (f : X ⟶ Y), F.map f = 0 → f = 0

lemma image_epi {X Y Z : C} (f : X ⟶ Y) [Epi f] (g : Y ⟶ Z) :
    imageSubobject (f ≫ g) = imageSubobject g := by
  rw [image_comp, image_eq_top_iff.mpr (inferInstance : Epi f), push_top]

variable {B S X M N : C} {p : X ⟶ B} [Epi p] {i : S ⟶ M} {q : M ⟶ N}

lemma detects_mono [F.PreservesZeroMorphisms] {f : B ⟶ S} [Mono (F.map f)]
    (hB : Detects F B) : Mono f := by
  refine (ExactPair.kernel f).mono_iff.mpr (hB _ ?_)
  rw [← cancel_mono (F.map f), ← F.map_comp, kernel.condition, F.map_zero, zero_comp]

/-- Lifting a factorization on the real side via lattice targets. -/
private lemma factor {f : X ⟶ M} (s : IsSES i q) (hM : Detects F M) (hN : Detects F N)
    (left : F.map (kernel.ι p) ≫ F.map f = 0) (right : F.map f ≫ F.map q = 0) :
    ∃ a : B ⟶ S, p ≫ a ≫ i = f := by
  have ex := IsSES.kernel p
  have hl := hM (kernel.ι p ≫ f) (by rw [F.map_comp, left])
  have hq : ex.desc f hl ≫ q = 0 := by
    rw [← cancel_epi p, ex.g_desc_assoc, comp_zero]
    exact hN _ (by rw [F.map_comp, right])
  exact ⟨s.lift _ hq, by rw [s.lift_f, ex.g_desc]⟩

variable [PreservesFiniteLimits F] [PreservesFiniteColimits F]

private lemma factor_iso {f : X ⟶ M} (s : IsSES i q) (hM : Detects F M) (hN : Detects F N)
    (left : ExactPair (F.map (kernel.ι f)) (F.map p)) (right : ExactPair (F.map f) (F.map q)) :
    ∃ a : B ⟶ S, p ≫ a ≫ i = f ∧ IsIso (F.map a) := by
  have sf := (ExactPair.kernel f).map F
  obtain ⟨a, ha⟩ := factor F s hM hN
    (left.comp_eq_zero ((ExactPair.kernel p).map F).zero sf.zero) right.zero
  have := s.mono
  have fac : F.map p ≫ F.map a ≫ F.map i = F.map f := by rw [← F.map_comp, ← F.map_comp, ha]
  refine ⟨a, ha, (isIso_iff_mono_and_epi _).mpr ⟨?_, ?_⟩⟩
  · suffices Mono (F.map a ≫ F.map i) from mono_of_mono _ (F.map i)
    refine kernel_eq_bot_iff.mp (pull_injective (F.map p) ?_)
    rw [← kernel_comp, fac, pull_bot, ← exact_iff.mp sf, exact_iff.mp left]
  · refine image_eq_top_iff.mp (push_injective (F.map i) ?_)
    rw [← image_comp, ← image_epi (F.map p), fac, push_top,
      exact_iff.mp right, exact_iff.mp (s.map F).toExactPair]

/-- Given the saturation factorization and the maximal rank-zero subobject T of homology,
the inclusion of S induces precisely a quotient S → T with kernel B. -/
private lemma ses (c : ShortComplex C) {T R : C} {t : T ⟶ c.homology} {r : c.homology ⟶ R}
    (sr : IsSES t r) (z : IsZero (F.obj T)) (hR : Detects F R)
    {p : c.X₁ ⟶ B} [Epi p] {a : B ⟶ S} [IsIso (F.map a)] {i : S ⟶ c.X₂} {q : c.X₂ ⟶ N}
    (s : IsSES i q) (h : p ≫ a ≫ i = c.f)
    (hY : Detects F c.X₃) (hB : Detects F B) (hN : Detects F N) :
    ∃ b : S ⟶ T, IsSES a b ∧ b ≫ t ≫ c.homologyι = i ≫ c.pOpcycles := by
  have := sr.mono
  have := s.mono
  have ai : F.map (i ≫ c.pOpcycles) = 0 := by
    rw [← cancel_epi (F.map a), comp_zero, ← cancel_epi (F.map p), comp_zero,
      ← F.map_comp, ← F.map_comp, ← assoc a, ← assoc, h, c.f_pOpcycles, F.map_zero]
  have hz : (i ≫ c.pOpcycles) ≫ c.fromOpcycles = 0 :=
    hY _ (by rw [F.map_comp, ai, zero_comp])
  have hl : F.map (c.liftHomology _ hz) = 0 := by
    rw [← cancel_mono (F.map c.homologyι), ← F.map_comp, c.liftHomology_ι, ai, zero_comp]
  let b : S ⟶ T := sr.lift _ (hR (c.liftHomology _ hz ≫ r) (by rw [F.map_comp, hl, zero_comp]))
  have hb : b ≫ t ≫ c.homologyι = i ≫ c.pOpcycles := by
    rw [sr.lift_f_assoc, c.liftHomology_ι]
  refine ⟨b, ⟨?_, detects_mono F hB, ?_⟩, hb⟩
  · have ex := ExactPair.of_isCokernel _ c.opcyclesIsCokernel
    rw [← exactPair_comp_mono_iff (t ≫ c.homologyι), hb, exact_iff, kernel_comp, ← exact_iff.mp ex]
    conv => rhs; rw [← h, image_epi, image_comp, pull_push_of_mono]
  · have w : c.f ≫ q = 0 := by rw [← h, assoc, assoc, s.zero, comp_zero, comp_zero]
    refine image_eq_top_iff.mp (top_unique ((push_le_push_iff (t ≫ c.homologyι)).mp ?_))
    rw [push_top, ← image_comp, hb, image_comp i, exact_iff.mp s.toExactPair,
      ← c.p_descOpcycles q w, kernel_comp, push_pull_of_epi, image_le_kernel_iff]
    exact hN _ (z.eq_of_src ..)

end

universe u
variable {P : Probe.{u}} [P.Saturated]

open Form QForm

def Lattice (Y : Form P) : Prop := Mono Y.hom

omit [P.Saturated] in
lemma lattice (Y : Lat P) : Lattice Y.form := inferInstanceAs (Mono Y.incl)

lemma Lattice.sub {S Y : Form P} (h : Lattice Y) (i : S ⟶ Y) [Mono i] :
    Lattice S := by
  have : Mono Y.hom := h
  exact mono_of_mono_fac (Form.comm i)

lemma Lattice.detects {Y : Form P} (h : Lattice Y) : Detects (tgtFunctor P) Y := by
  intro X f hf
  change tgtMap f = 0 at hf
  have : Mono Y.hom := h
  apply eq_zero_of_srcMap_eq_zero
  rw [← cancel_mono Y.hom, ← Form.comm, hf, comp_zero, zero_comp]

lemma Lattice.detectsQ {Y : QForm P} (h : Lattice Y.model) :
    Detects (archFunctor P) Y := by
  intro X f hf
  have : Mono Y.model.hom := h
  have := Y.mono_toArch_of_mono
  apply archMap_injective
  rw [archMap_zero]
  exact hf

/-- Maximality of T (see `isZero_T` for rank zero). -/
lemma maximal {Y W : QForm P} (a : W ⟶ Y) (h : IsZero W.arch) :
    ∃ b, b ≫ Y.ιT = a :=
  ⟨_, Y.ses_T.lift_f _ ((lattice Y.lat).detectsQ _ (h.eq_of_src ..))⟩

/-- A saturated factorization: B is L′, S the saturated image and N = M/S. -/
structure Cut {X Y : QForm P} (f : X ⟶ Y) where
  B : Form P
  S : Form P
  N : Form P
  latB : Lattice B
  latS : Lattice S
  latN : Lattice N
  p : X.model ⟶ B
  i : S ⟶ Y.model
  q : Y.model ⟶ N
  epi : Epi p
  short : IsSES i q
  a : B.toQ ⟶ S.toQ
  fac : homQ p ≫ a ≫ homQ i = f
  iso : IsIso (archMap a)

attribute [instance] Cut.epi Cut.iso

variable {X Y : QForm P}

/-- Saturating the image via cokernel of a numerator, followed by the lattice functor. -/
lemma saturation (f : X ⟶ Y) :
    ∃ (N : Form P) (q : Y.model ⟶ N), Lattice N ∧ Epi q ∧
      ExactPair (archMap f) (archMap (homQ q)) := by
  obtain ⟨Z, s, b, _, h⟩ := exists_roof (L := X.model) (M := Y.model) f
  let C := cokernel b
  refine ⟨_, cokernel.π b ≫ C.πLat, lattice _, inferInstance, ?_⟩
  rw [archMap_homQ, tgtMap_comp, tgtMap_πLat, comp_id,
    ← exactPair_epi_comp_iff (archMap (homQ s)), ← archMap_comp, h, archMap_homQ]
  exact (ExactPair.cokernel b).map (tgtFunctor P)

theorem exists_cut (f : X ⟶ Y) (h : Lattice Y.model) : Nonempty (Cut f) := by
  obtain ⟨B, p, hB, hp, hl⟩ := saturation (kernel.ι f)
  obtain ⟨N, q, hN, _, hr⟩ := saturation f
  obtain ⟨a, fac, ha⟩ := factor_iso (archFunctor P) (p := homQ p)
    ((IsSES.kernel q).map (rat P)) h.detectsQ hN.detectsQ hl hr
  exact ⟨⟨_, _, _, hB, h.sub (kernel.ι q), hN, p, kernel.ι q, q, hp,
    IsSES.kernel q, a, fac, ha⟩⟩

namespace Cut

instance {f : X ⟶ Y} (c : Cut f) : Mono c.i := c.short.mono

instance {f : X ⟶ Y} (c : Cut f) : Mono c.a :=
  have : IsIso ((archFunctor P).map c.a) := c.iso
  detects_mono (archFunctor P) c.latB.detectsQ

instance {f : X ⟶ Y} (c : Cut f) (v : Place ℚ) : IsIso (realizeMap v c.a) := by
  rw [isIso_iff_mono_and_epi, mono_realizeMap_iff, epi_realizeMap_iff,
    ← isIso_iff_mono_and_epi]
  exact c.iso

theorem quotient (x : ShortComplex (QForm P)) (c : Cut x.f) (h : Lattice x.X₃.model) :
    ∃ b : c.S.toQ ⟶ x.homology.T, IsSES c.a b ∧
      b ≫ x.homology.ιT ≫ x.homologyι = homQ c.i ≫ x.pOpcycles :=
  have : IsIso ((archFunctor P).map c.a) := c.iso
  ses (archFunctor P) x x.homology.ses_T x.homology.isZero_T
    (lattice x.homology.lat).detectsQ (c.short.map (rat P)) c.fac
    h.detectsQ c.latB.detectsQ c.latN.detectsQ

theorem integral {L M : Form P} (f : L ⟶ M) (c : Cut (homQ f)) (h : Lattice M) :
    ∃ a : c.B ⟶ c.S, c.p ≫ a ≫ c.i = f ∧ homQ a = c.a := by
  obtain ⟨a, fac⟩ := factor (f := f) (p := c.p) (tgtFunctor P) c.short
    h.detects c.latN.detects (by
      rw [← Functor.map_comp, tgtFunctor_map, ← archMap_homQ, homQ_comp,
        ← _ ≫= c.fac, ← assoc, ← homQ_comp, kernel.condition, homQ_zero, zero_comp, archMap_zero])
    (by
      rw [← Functor.map_comp, tgtFunctor_map, ← archMap_homQ, homQ_comp,
        ← c.fac =≫ _, assoc, assoc, ← homQ_comp, c.short.zero, homQ_zero,
        comp_zero, comp_zero, archMap_zero])
  refine ⟨a, fac, ?_⟩
  rw [← cancel_mono (homQ c.i), ← cancel_epi (homQ c.p), c.fac,
    ← homQ_comp, ← homQ_comp, fac]

theorem quotient_int (x : ShortComplex (Form P)) (c : Cut (homQ x.f))
    (hm : Lattice x.X₂) (h : Lattice x.X₃) :
    ∃ (a : c.B ⟶ c.S) (b : c.S ⟶ x.homology.T), c.p ≫ a ≫ c.i = x.f ∧ homQ a = c.a ∧
      IsSES a b ∧ b ≫ x.homology.ιT ≫ x.homologyι = c.i ≫ x.pOpcycles := by
  obtain ⟨a, fac, ha⟩ := c.integral x.f hm
  have : IsIso ((tgtFunctor P).map a) := by
    change IsIso (tgtMap a)
    rw [← archMap_homQ, ha]
    exact c.iso
  obtain ⟨b, ex, hb⟩ := ses (tgtFunctor P) x x.homology.ses_T (isZero_zero _)
    (lattice x.homology.lat).detects c.short fac h.detects c.latB.detects c.latN.detects
  exact ⟨a, b, fac, ha, ex, hb⟩

end Cut

open SharedCat

variable (v : Place ℚ) {L M : Form P}

/-- The lattice or chart used for local normalization. -/
def mark (X : QForm P) : Subobject (X.realize v) :=
  match v with
  | .infinite _ => imageSubobject X.model.hom
  | .finite p => imageSubobject (X.chartι p)

/-- Quotient lattice or chart (transported to the local image by f). -/
def left (f : X ⟶ Y) : Subobject (image (realizeMap v f)) :=
  (mark v X).push (factorThruImage _)

/-- Intersection lattice or chart. -/
def right (f : X ⟶ Y) : Subobject (image (realizeMap v f)) :=
  (mark v Y).pull (image.ι _)

variable (P) in
def integral : Form P ⥤ P.RAb :=
  match v with
  | .infinite _ => srcFunctor P
  | .finite p => completionFunctor P p

instance : PreservesFiniteLimits (integral P v) := by
  cases v <;> simp only [integral] <;> infer_instance

instance : PreservesFiniteColimits (integral P v) := by
  cases v <;> simp only [integral] <;> infer_instance

def compare (L : Form P) : (integral P v).obj L ⟶ L.toQ.realize v :=
  match v with
  | .infinite _ => L.hom
  | .finite p => Frac.ι (some p.val) (L.completion p)

lemma natural (f : L ⟶ M) :
    compare v L ≫ realizeMap v (homQ f) = (integral P v).map f ≫ compare v M := by
  cases v with
  | infinite w => rw [realizeMap_infinite, archMap_homQ]; exact Form.comm f
  | finite p => rw [realizeMap_finite, adicMap_homQ]; exact Frac.ι_map ..

lemma mark_eq (L : Form P) : mark v L.toQ = imageSubobject (compare v L) := by
  cases v with
  | infinite w => rfl
  | finite p =>
    have : compare (.finite p) L = L.toQ.completionπLat p ≫ L.toQ.chartι p :=
      (L.toQ.π_chartι p).symm
    rw [this]
    exact (image_epi (L.toQ.completionπLat p) (L.toQ.chartι p)).symm

lemma mark_push (f : L ⟶ M) [Epi f] :
    (mark v L.toQ).push (realizeMap v (homQ f)) = mark v M.toQ := by
  rw [mark_eq v L, mark_eq v M, ← image_comp, natural, image_epi]

lemma Lattice.zero (h : Lattice L) : IsZero L.T := by
  rw [Form.isZero_iff]
  have : Mono L.hom := h
  exact isZero_kernel_of_mono L.hom

lemma Lattice.mono (h : Lattice L) : Mono (compare v L) := by
  cases v with
  | infinite w => exact h
  | finite p =>
    have : IsIso L.πLat := L.ses_T.isIso_g_iff.mpr h.zero
    have : IsIso (L.toQ.completionπLat p) :=
      inferInstanceAs (IsIso ((completionFunctor P p).map L.πLat))
    have m : Mono (L.toQ.completionπLat p ≫ L.toQ.chartι p) := inferInstance
    rw [π_chartι] at m
    exact m

lemma mark_pull {N : Form P} {i : L ⟶ M} {q : M ⟶ N} (s : IsSES i q) (h : Lattice N) :
    (mark v M.toQ).pull (realizeMap v (homQ i)) = mark v L.toQ := by
  have := s.mono
  have hx : ExactPair (realizeMap v (homQ i)) (realizeMap v (homQ q)) :=
    (s.toExactPair.map (rat P)).map (realizeFunctor P v)
  have hy := s.toExactPair.map (integral P v)
  apply push_injective (realizeMap v (homQ i))
  rw [push_pull, inf_comm, mark_eq v M, mark_eq v L, exact_iff.mp hx,
    ← push_pull, ← kernel_comp, natural, kernel_comp,
    kernel_eq_bot_iff.mpr (h.mono v), pull_bot, ← exact_iff.mp hy,
    ← image_comp, ← natural, image_comp]

private lemma exists_image_iso {C : Type*} [Category* C] [Abelian C] {A S B : C}
    {f : A ⟶ B} {a : A ⟶ S} {i : S ⟶ B} [Epi a] [Mono i] (w : a ≫ i = f) :
    ∃ e : S ⟶ image f, IsIso e ∧ e ≫ image.ι f = i := by
  let F : MonoFactorisation f := { I := S, e := a, m := i, fac := w }
  let g : image f ⟶ S := image.lift F
  have h : g ≫ i = image.ι f := image.lift_fac F
  have t : factorThruImage f ≫ g = a := by rw [← cancel_mono i, assoc, h, image.fac, w]
  have := (isIso_iff_mono_and_epi g).mpr ⟨mono_of_mono_fac h, epi_of_epi_fac t⟩
  exact ⟨inv g, inferInstance, by rw [← h, IsIso.inv_hom_id_assoc]⟩

/-- The quotient and intersection descriptions on the local image, using the saturated
data to present the map from coimage to image. -/
theorem Cut.identify {f : X ⟶ Y} (c : Cut f) :
    ∃ e : c.S.toQ.realize v ⟶ image (realizeMap v f), IsIso e ∧
      e ≫ image.ι _ = realizeMap v (homQ c.i) ∧
      realizeMap v (homQ c.p) ≫ realizeMap v c.a ≫ e = factorThruImage _ ∧
      (mark v c.B.toQ).push (realizeMap v c.a ≫ e) = left v f ∧
      (mark v c.S.toQ).push e = right v f := by
  have w : (realizeMap v (homQ c.p) ≫ realizeMap v c.a) ≫ realizeMap v (homQ c.i) =
      realizeMap v f := by rw [assoc, ← realizeMap_comp, ← realizeMap_comp, c.fac]
  obtain ⟨e, _, he⟩ := exists_image_iso w
  have t : realizeMap v (homQ c.p) ≫ realizeMap v c.a ≫ e =
      factorThruImage (realizeMap v f) := by
    rw [← cancel_mono (image.ι _), assoc, assoc, he, image.fac, ← assoc, w]
  refine ⟨e, inferInstance, he, t, ?_, ?_⟩
  · rw [← mark_push v c.p, ← push_comp, t]
    rfl
  · rw [← mark_pull v c.short c.latN, ← he, pull_comp, push_pull_of_epi]
    rfl

open Filter Topology Probe.RAb

variable {V W : P.RAb}

def Good (S : Subobject V) : Prop :=
  match v with
  | .infinite _ => LCLattice S
  | .finite p => ∃ (U : P.RAb) (i : U ⟶ V), PChart p i ∧ S = imageSubobject i

/-- Local normalization by lattice or chart. -/
def μ (S : Subobject V) : ℝ :=
  match v with
  | .infinite _ => latticeOrigin S
  | .finite _ => -volR S.part

lemma good_mark (X : QForm P) : Good v (mark v X) := by
  cases v with
  | infinite w => exact X.model.isForm.lattice
  | finite p => exact ⟨_, _, X.chart p, rfl⟩

lemma finite_image (f : X ⟶ Y) : FiniteBan (image (archMap f)) :=
  FiniteBan.finite_image X.finite_arch Y.finite_arch (archMap f)

variable {v}

lemma Good.push {S : Subobject V} (h : Good v S) (e : V ⟶ W) [IsIso e] :
    Good v (S.push e) := by
  cases v with
  | infinite w => exact LCLattice.push h _
  | finite p =>
    obtain ⟨U, i, hi, rfl⟩ := h
    exact ⟨_, i ≫ e, hi.iso (asIso e), (image_comp ..).symm⟩

lemma Good.μ_push {S : Subobject V} (h : Good v S) (e : V ⟶ W) [IsIso e] :
    μ v (S.push e) = μ v S - logDet e := by
  cases v with
  | infinite w => exact LCLattice.origin_push h _
  | finite p =>
    obtain ⟨U, i, hi, rfl⟩ := h
    simp only [μ, part_push, part_image]
    rw [hi.lc.volR_image e hi.finiteVol, neg_add, sub_eq_add_neg]

variable (v)

lemma μ_mark (h : Lattice X.model) : μ v (mark v X) = origin v X := by
  cases v with
  | infinite w =>
    have : Mono X.model.hom := h
    change latticeOrigin (imageSubobject X.model.hom) = integralOrigin X.model.hom
    rw [integralOrigin_mono, imageSubobject_mono]
  | finite p =>
    have t : IsZero (X.T.completion p) := (completionFunctor P p).map_isZero h.zero
    rw [origin_chart, RAb.entropy_eq_zero.mpr t, ENNReal.toReal_zero, neg_zero, zero_sub]
    change -volR (imageSubobject (X.chartι p)).part = _
    rw [part_image]

/-- Determinant from coimage with quotient normalization to image with intersection
normalization. We compute inside the local image. -/
def measurement (f : X ⟶ Y) : ℝ := μ v (right v f) - μ v (left v f)

theorem normalizations_good (f : X ⟶ Y) (h : Lattice Y.model) :
    Good v (left v f) ∧ Good v (right v f) := by
  obtain ⟨c⟩ := exists_cut f h
  obtain ⟨e, _, _, _, hl, hr⟩ := c.identify v
  rw [← hl, ← hr]
  exact ⟨(good_mark ..).push _, (good_mark ..).push _⟩

lemma Cut.measurement_eq {f : X ⟶ Y} (c : Cut f) :
    measurement v f = (haar P v).iso c.a := by
  obtain ⟨e, _, _, _, hl, hr⟩ := c.identify v
  rw [measurement, ← hl, ← hr, (good_mark ..).μ_push, (good_mark ..).μ_push,
    μ_mark v c.latS, μ_mark v c.latB, (c.B.toQ.lc_realize v).logDet_comp, haar_iso]
  ring

theorem count (f : X ⟶ Y) (hy : Lattice Y.model) (w : IPlace ℚ)
    (B : Banach ℝ (image (realizeMap (.infinite w) f))) :
    Tendsto
      (fun r =>
        (h ((right (.infinite w) f).part ⊓ B.ball r) 0).toReal -
        (h ((left (.infinite w) f).part ⊓ B.ball r) 0).toReal)
      atTop (𝓝 (measurement (.infinite w) f)) := by
  obtain ⟨hl, hr⟩ := normalizations_good (.infinite w) f hy
  exact LCLattice.tendsto_count_sub ⟨_, B⟩ hr hl

lemma rank_T (X : QForm P) : rank X.T = 0 :=
  X.T.rank_eq_zero.mpr X.isZero_T

theorem product (x : ShortComplex (QForm P))
    (hm : Lattice x.X₂.model) (hy : Lattice x.X₃.model) :
    HasSum (fun v => measurement v x.f) (QForm.entropy x.homology.T).toReal := by
  obtain ⟨c⟩ := exists_cut x.f hm
  obtain ⟨b, s, _⟩ := c.quotient x hy
  simp_rw [c.measurement_eq]
  exact sum_iso_left s (rank_T _)

private lemma detect_zero {C D : Type*} [Category* C] [Category* D] [Abelian C] [Abelian D]
    (F : C ⥤ D) [F.PreservesZeroMorphisms]
    {T H R : C} {t : T ⟶ H} {r : H ⟶ R} (s : IsSES t r) (d : Detects F R) :
    IsZero H ↔ IsZero (F.obj H) ∧ IsZero T := by
  have := s.mono
  refine ⟨fun z => ⟨F.map_isZero z, z.of_mono t⟩, fun ⟨z, zt⟩ => ?_⟩
  have := s.toExactPair.epi_iff.mpr (d r (z.eq_of_src ..))
  exact zt.of_epi t

theorem exactness (x : ShortComplex (QForm P))
    (hm : Lattice x.X₂.model) (hy : Lattice x.X₃.model) :
    x.Exact ↔ (x.map (realizeFunctor P v)).Exact ∧ ∑' v, measurement v x.f = 0 := by
  have hf := (entropy_ne_top _).mpr (rank_T x.homology)
  rw [x.exact_iff_isZero_homology, ShortComplex.exact_iff_isZero_homology,
    (x.mapHomologyIso (realizeFunctor P v)).isZero_iff, realizeFunctor_obj, isZero_realize_iff,
    (product x hm hy).tsum_eq, ENNReal.toReal_eq_zero_iff, or_iff_left hf,
    QForm.entropy_eq_zero]
  exact detect_zero (archFunctor P) x.homology.ses_T (lattice x.homology.lat).detectsQ

variable (x : ShortComplex (Form P)) (hm : Lattice x.X₂) (hy : Lattice x.X₃)

include hm hy

theorem integral_identity :
    measurement v (homQ x.f) = origin v x.homology.T.toQ := by
  obtain ⟨c⟩ := exists_cut (homQ x.f) hm
  obtain ⟨a, b, _, ha, s, _⟩ := c.quotient_int x hm hy
  have t : IsSES (homQ a) (homQ b) := s.map (rat P)
  rw [c.measurement_eq, ← ha,
    haar_iso_left v t (rank_T x.homology.toQ), haar_integral v s, zero_add]

theorem integral_arch (w : IPlace ℚ) :
    measurement (.infinite w) (homQ x.f) = x.homology.T.src.entropy.toReal := by
  rw [integral_identity _ x hm hy]
  exact x.homology.T.isForm.isLCForm.integral_of_isZero (isZero_zero _)

theorem integral_adic (p : Nat.Primes) :
    measurement (.finite p) (homQ x.f) =
      -(kernel (Frac.ι (some p.val) x.homology.T.src)).entropy.toReal := by
  have := x.homology.kernel_finite.primary_isIso p
  have e : kernel (Frac.ι (some p.val) x.homology.T.src) ≅ x.homology.T.completion p :=
    asIso (kernel.ι (Frac.ι (some p.val) x.homology.T.src) ≫ Adic.ι p.val _)
  rw [integral_identity _ x hm hy, entropy_iso e]
  exact (x.homology.T.adm_completion p).generator_of_zero
    ((x.homology.T.toQ.rank_eq_zero_realize (.finite p)).mp (rank_T x.homology.toQ))

theorem integral_exactness (w : IPlace ℚ) :
    x.Exact ↔ (x.map (tgtFunctor P)).Exact ∧ measurement (.infinite w) (homQ x.f) = 0 := by
  have hf : x.homology.T.src.entropy ≠ ⊤ := x.homology.kernel_finite
  rw [x.exact_iff_isZero_homology, ShortComplex.exact_iff_isZero_homology,
    (x.mapHomologyIso (tgtFunctor P)).isZero_iff,
    integral_arch x hm hy, ENNReal.toReal_eq_zero_iff, or_iff_left hf,
    RAb.entropy_eq_zero, ← Form.isZero_iff]
  exact detect_zero (tgtFunctor P) x.homology.ses_T (lattice x.homology.lat).detects

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.SingleDegree
