module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.QOrigin
import OAI.NumberTheory.BirchSwinnertonDyer.CategoryTheory.Subobject.PushPull
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Kernel
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.LCFinite.Primary
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.OriginAPI
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.Index
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Len.Len

/-!
# Models of rational forms

The canonical integral model and any other one can be used in
the product formula. Also: rank zero and lattice-source lemmas.
-/

@[expose] public noncomputable section

universe u

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

namespace BSD.P3.Vol.QForm

open _root_.CategoryTheory CategoryTheory Limits SharedCat

variable {P : Probe.{u}} [P.Saturated]
variable {X Y Z : QForm P} {L : Form P} (v : Place ℚ) (p : Nat.Primes)

attribute [local irreducible] Adic.Hat Frac.functor

structure Model (X : QForm P) where
  form : Form P
  e : form.toQ ≅ X

def standard (L : Form P) : Model L.toQ := ⟨L, Iso.refl _⟩

instance : Nonempty (Model X) := ⟨standard X.model⟩

/-- Transported model origin. -/
def μ (m : Model X) : ℝ :=
  origin v m.form.toQ - logDet (realizeMap v m.e.hom)

lemma μ_standard : μ v (standard L) = origin v L.toQ := by
  simp [μ,standard]
  exact (L.toQ.lc_realize v).logDet_id

lemma μ_integral {f : X ⟶ Y} {g : Y ⟶ Z} (t : IsSES f g)
    (x : Model X) (y : Model Y) (z : Model Z)
    {a : x.form ⟶ y.form} {b : y.form ⟶ z.form} (s : IsSES a b)
    (e : x.e.hom ≫ f = Form.homQ a ≫ y.e.hom)
    (d : y.e.hom ≫ g = Form.homQ b ≫ z.e.hom) :
    defect (realizeMap v f) (realizeMap v g) + μ v y = μ v x + μ v z := by
  have h : IsSES (Form.homQ a) (Form.homQ b) := s.map (Form.rat P)
  have E := (lc_ses P v h).defect_naturality (lc_ses P v t)
    (realizeMap v x.e.hom) (realizeMap v y.e.hom) (realizeMap v z.e.hom)
    (by rw [← realizeMap_comp, ← realizeMap_comp, e])
    (by rw [← realizeMap_comp, ← realizeMap_comp, d])
  have I := haar_integral v s
  rw [haar_ses] at I
  unfold μ
  linear_combination I + E

lemma sum_change (m : Model X) : HasSum (fun v => origin v X - μ v m) 0 :=
  (sum_iso m.e.hom).congr_fun (fun v => by rw [haar_iso, μ]; ring)

lemma product_iso (f : X ⟶ Y) [IsIso f] (x : Model X) (y : Model Y) :
    HasSum (fun v => logDet (realizeMap v f) + μ v y - μ v x) 0 := by
  have h := ((sum_iso f).sub (sum_change y)).add (sum_change x)
  simp only [sub_self, add_zero] at h
  refine h.congr_fun (fun v => ?_)
  rw [haar_iso]
  ring

theorem product {f : X ⟶ Y} {g : Y ⟶ Z} (s : IsSES f g)
    (x : Model X) (y : Model Y) (z : Model Z) :
    HasSum (fun v => defect (realizeMap v f) (realizeMap v g) + μ v y - μ v x - μ v z) 0 := by
  have h := (((sum_ses s).sub (sum_change y)).add (sum_change x)).add (sum_change z)
  simp only [sub_self, add_zero] at h
  refine h.congr_fun (fun v => ?_)
  rw [haar_ses]
  ring

lemma origin_rank_zero_arch (w : IPlace ℚ) (z : rank X = 0) :
    origin (.infinite w) X = X.model.src.entropy.toReal :=
  Form.integral_of_isZero_tgt (X.rank_eq_zero.mp z)

lemma origin_rank_zero_prime (z : rank X = 0) :
    origin (.finite p) X = -(X.completion p).entropy.toReal :=
  (X.adm_completion p).generator_of_zero ((X.rank_eq_zero_realize (.finite p)).mp z)

/-- Model by a uniquely divisible finite group. -/
def Model.UD (m : Model X) : Prop :=
  IsZero m.form.tgt ∧ Frac.IsLocal none m.form.src

namespace Model.UD

variable {m : Model X} (h : m.UD)
include h

lemma rank_zero : rank m.form.toQ = 0 := m.form.toQ.rank_eq_zero.mpr h.1

lemma finite : LCFinite m.form.src := m.form.toQ.finite_model_iff.mpr h.rank_zero

lemma isIso : IsIso (Frac.ι none m.form.src ≫ genericMap m.e.hom) := by
  have := h.2.isIso_ι
  infer_instance

lemma length : m.form.src.entropy = entropy X := by
  have := h.isIso
  exact Probe.RAb.entropy_iso (asIso (Frac.ι none m.form.src ≫ genericMap m.e.hom))

lemma completion : IsZero (m.form.toQ.completion p) := by
  have k := h.finite.primary_isIso p
  have z : Frac.IsLocal (some p.val) m.form.src := (Frac.isLocal_some_iff ..).mpr
    ((Frac.isLocal_none_iff _).mp h.2 p p.prop.pos)
  have := z.isIso_ι
  exact (isZero_kernel_of_mono _).of_iso
    (asIso (kernel.ι (Frac.ι (some p.val) m.form.src) ≫ Adic.ι p _)).symm

lemma μ_eq : μ v m = origin v m.form.toQ := by
  have z := (m.form.toQ.rank_eq_zero_realize v).mp h.rank_zero
  rw [μ, logDet_of_isZero z, sub_zero]

lemma μ_arch (w : IPlace ℚ) : μ (.infinite w) m = (entropy X).toReal := by
  rw [h.μ_eq, origin_rank_zero_arch w h.rank_zero, ← h.length]

lemma μ_prime : μ (.finite p) m = 0 := by
  rw [h.μ_eq, origin_rank_zero_prime p h.rank_zero,
    Probe.RAb.entropy_eq_zero.mpr (h.completion p), ENNReal.toReal_zero, neg_zero]

lemma sum_μ : HasSum (fun v => μ v m) (entropy X).toReal := by
  simpa only [h.μ_arch, zero_add] using
    (hasSum_place (f := fun v => μ v m) (a := 0) (by simp_rw [h.μ_prime]; exact hasSum_zero))

end Model.UD

lemma exists_ud (h : rank X = 0) : ∃ m : Model X, m.UD := by
  let L := (X.finite_generic_iff.mpr h).form
  have loc : Frac.IsLocal none L.src := X.local_generic
  have := loc.isIso_ι
  obtain ⟨g, hg⟩ := genericMap_surjective (X := L.toQ) h (inv (Frac.ι none L.src))
  have : IsIso g := (isIso_iff g).mpr (by rw [hg]; infer_instance)
  exact ⟨⟨L, asIso g⟩, isZero_zero _, loc⟩

namespace Model

variable {m : Model X} (z : IsZero m.form)
include z

lemma ud_of_zero : m.UD := by
  have s := (Form.srcFunctor P).map_isZero z
  exact ⟨(Form.tgtFunctor P).map_isZero z, (Frac.isLocal_none_iff _).mpr (fun _ _ => s.isIso s _)⟩

lemma isZero : IsZero X := ((Form.rat P).map_isZero z).of_iso m.e.symm

lemma μ_zero : μ v m = 0 := by
  rcases v with p|w
  · exact (ud_of_zero z).μ_prime p
  · rw [(ud_of_zero z).μ_arch w, X.entropy_eq_zero.mpr (isZero z), ENNReal.toReal_zero]

end Model

lemma origin_zero (z : IsZero L) : origin v L.toQ = 0 := by
  rw [← μ_standard]; exact Model.μ_zero v z

open scoped ZeroObject in
lemma zero_model (z : IsZero X) : ∃ m : Model X, IsZero m.form :=
  ⟨⟨0, ((Form.rat P).map_isZero (isZero_zero _)).iso z⟩, isZero_zero _⟩

lemma mono_toRealize (h : Mono L.hom) : Mono (L.toQ.toRealize v) := by
  rw [mono_toRealize_iff, isZero_iff]
  exact (Frac.functor none).map_isZero (isZero_kernel_of_mono L.hom)

lemma mono_toRealize_of_iso (h : Mono L.hom) (e : L.toQ ≅ X) : Mono (X.toRealize v) := by
  have := mono_toRealize v h
  exact mono_of_mono_fac (toRealize_naturality v e.inv).symm

open Category Preadditive in
/-- Direct sum model for a split SES; in particular for each term of a cone. -/
lemma split_model {f : X ⟶ Y} {g : Y ⟶ Z}
    (s : IsSES f g) (k : Z ⟶ Y) (hk : k ≫ g = 𝟙 _)
    (x : Model X) (z : Model Z) :
    ∃ y : Model Y, (IsZero x.form → IsZero z.form → IsZero y.form) ∧
      ∀ v, defect (realizeMap v f) (realizeMap v g) + μ v y = μ v x + μ v z := by
  have t : IsSES (biprod.inl : _ ⟶ x.form ⊞ z.form) biprod.snd :=
    ((⊤ : ObjectProperty (Form P)).ses_inl trivial trivial).shortExact.ses
  let b : (x.form ⊞ z.form).toQ ⟶ Y :=
    (Form.homQ biprod.fst ≫ x.e.hom ≫ f) + (Form.homQ biprod.snd ≫ z.e.hom ≫ k)
  have i : x.e.hom ≫ f = Form.homQ biprod.inl ≫ b := by
    unfold b
    rw [comp_add, ← assoc, ← Form.homQ_comp, biprod.inl_fst, Form.homQ_id, id_comp,
      ← assoc (Form.homQ biprod.inl), ← Form.homQ_comp, biprod.inl_snd,
      Form.homQ_zero, zero_comp, add_zero]
  have p : b ≫ g = Form.homQ biprod.snd ≫ z.e.hom := by
    simp [b, s.zero, hk]
  have : IsIso b := (t.map (Form.rat P)).isIso_middle s _ b _ i p
  exact ⟨⟨_, asIso b⟩, t.toExactPair.isZero, fun v => μ_integral v s _ _ _ t i p⟩

end BSD.P3.Vol.QForm

namespace BSD.P3.Vol

open _root_.CategoryTheory CategoryTheory Category Limits Preadditive SharedCat

/-! ### The actual subgroups in length and kernel formulas -/

variable {P : Probe.{u}} {T : P.RAb}

attribute [local irreducible] Adic.Hat Frac.functor

private lemma frac_lub (q : Option ℕ) :
    IsLUB (Set.range fun n => kernelSubobject (Frac.block q 0 n • 𝟙 T))
      (kernelSubobject (Frac.ι q T)) := by
  constructor
  · rintro _ ⟨n, rfl⟩
    exact (Frac.kernelSubobject_ι_le_iff q T).mp le_rfl n
  · intro _ h; exact (Frac.kernelSubobject_ι_le_iff q T).mpr (fun n => h ⟨n, rfl⟩)

def primaryGroup (p : ℕ) (T : P.RAb) : Subobject T :=
  kernelSubobject (Frac.ι (some p) T)

lemma primary_lub (p : ℕ) :
    IsLUB (Set.range fun n : ℕ => kernelSubobject (p^n • 𝟙 T)) (primaryGroup p T) := by
  simpa only [Frac.block_some] using! frac_lub (T := T) (some p)

lemma torsion_iff :
    IsLUB (Set.range fun n : ℕ => kernelSubobject (n.factorial • 𝟙 T)) ⊤ ↔
    IsZero (Frac.obj none T) := by
  have h := frac_lub (T := T) none
  simp only [Frac.block_none_zero] at h
  rw [Frac.isZero_iff, ← Subobject.kernel_eq_top_iff]
  exact ⟨h.unique, fun e => e ▸ h⟩

private lemma lower_hat {S : Subobject T} (p : ℕ)
    (h : ∀ n : ℕ, ∃ m : ℕ, p^n ∣ m ∧ S ≤ imageSubobject (m • 𝟙 T)) :
    S.arrow ≫ Adic.ι p T = 0 := by
  apply Adic.Hat.hom_ext
  intro n
  obtain ⟨m, d, e⟩ := h n
  rw [assoc, Adic.Hat.ι_π, zero_comp, ← Subobject.le_kernel_iff]
  refine e.trans (Subobject.image_le_kernel_iff.mpr ?_)
  rw [nsmul_comp, id_comp, Adic.nsmul_mk_of_dvd d]

lemma separated_glb {p : ℕ} (h : Adic.Separated p T) :
    IsGLB (Set.range fun n : ℕ => imageSubobject (p ^ n • 𝟙 T)) ⊥ := by
  refine ⟨fun _ _ => bot_le, fun S s => ?_⟩
  rw [← Subobject.kernel_eq_bot_iff.mpr h.mono, Subobject.le_kernel_iff]
  exact lower_hat p fun n => ⟨_, dvd_refl _, s ⟨n, rfl⟩⟩

variable [P.Saturated]

lemma LCFinite.primary (h : LCFinite T) (p : ℕ) :
    LCFinite (primaryGroup p T : P.RAb) ∧
      (primaryGroup p T : P.RAb).entropy = (Adic.Hat p T).entropy := by
  have := h.primary_isIso p
  have e : (primaryGroup p T : P.RAb).entropy = (Adic.Hat p T).entropy :=
    Probe.RAb.entropy_iso (kernelSubobjectIso (Frac.ι (some p) T) ≪≫
      asIso (kernel.ι _ ≫ Adic.ι p T))
  exact ⟨ne_of_eq_of_ne e (h.hat p), e⟩

lemma LCFinite.divPart (h : LCFinite T) :
    ∃ W : Subobject T,
      IsGLB (Set.range fun n : ℕ => imageSubobject (n.factorial • 𝟙 T)) W ∧
      IsIso (W.arrow ≫ Frac.ι none T) := by
  let r := Pi.lift (fun p : Nat.Primes => Adic.ι p.val T)
  have := h.splitting
  let e := asIso (biprod.lift (Frac.ι none T) r)
  let i := biprod.inl ≫ e.inv
  have ie : i ≫ e.hom = biprod.inl := by simp [i]
  have ef : e.hom ≫ biprod.fst = Frac.ι none T := biprod.lift_fst ..
  have er : e.hom ≫ biprod.snd = r := biprod.lift_snd ..
  have t : i ≫ Frac.ι none T = 𝟙 _ := by rw [← ef, ← assoc, ie, biprod.inl_fst]
  have : Mono i := mono_of_mono_fac t
  refine ⟨Subobject.mk i, ⟨?_, ?_⟩, ?_⟩
  · rintro _ ⟨n, rfl⟩
    have := (Frac.isLocal_none_iff _).mp (Frac.isLocal_obj none T) n.factorial n.factorial_pos
    let m := n.factorial • 𝟙 (Frac.obj none T)
    have em : i ≫ (n.factorial • 𝟙 T) = m ≫ i := by simp [m]
    apply Subobject.mk_le_of_comm (inv m ≫ i ≫ factorThruImageSubobject _)
    rw [assoc, assoc, imageSubobject_arrow_comp, em, IsIso.inv_hom_id_assoc]
  · intro S s
    apply Subobject.le_mk_of_comm (S.arrow ≫ Frac.ι none T)
    rw [← cancel_mono e.hom, assoc, ie]
    apply biprod.hom_ext
    · rw [assoc, biprod.inl_fst, comp_id, assoc S.arrow e.hom, ef]
    · rw [assoc, biprod.inl_snd, comp_zero, assoc, er]
      symm
      apply Pi.hom_ext
      intro p; dsimp only [r]
      rw [assoc, Pi.lift_comp_π, zero_comp]
      exact lower_hat p.val fun n =>
        ⟨_, Nat.dvd_factorial (pow_pos p.prop.pos n) le_rfl, s ⟨_, rfl⟩⟩
  · have e' : (Subobject.mk i).arrow ≫ Frac.ι none T = (Subobject.underlyingIso i).hom := by
      rw [← cancel_epi (Subobject.underlyingIso i).inv,
        Subobject.underlyingIso_arrow_assoc, t, Iso.inv_hom_id]
    rw [e']; infer_instance

namespace QForm

/-- Realization kernel as the divisible part of T. -/
lemma comparison_kernel (X : QForm P) (v : Place ℚ) :
    let f := X.toRealize v
    let t := kernel X.model.hom
    ∃ W : Subobject t,
      IsGLB (Set.range fun n : ℕ => imageSubobject (n.factorial • 𝟙 t)) W ∧
      ∃ e : (W : P.RAb) ≅ kernel f,
        e.hom ≫ kernel.ι f =
          W.arrow ≫ kernel.ι X.model.hom ≫ Frac.ι none X.model.src := by
  intro f t
  obtain ⟨W, h, g⟩ := X.model.kernel_finite.divPart
  let k := (X.exact_generic_ιT v).isKernel
  let e : X.T.generic ≅ kernel f := (k.conePointUniqueUpToIso (kernelIsKernel f) : _)
  refine ⟨W, h, asIso (W.arrow ≫ Frac.ι none _) ≪≫ e, ?_⟩
  have a : e.hom ≫ kernel.ι f = genericMap X.ιT :=
    k.conePointUniqueUpToIso_hom_comp (kernelIsKernel f) WalkingParallelPair.zero
  rw [Iso.trans_hom, asIso_hom, assoc, a, assoc, ιT, genericMap_homQ]
  rw [Frac.ι_map]
  rfl

end QForm

end BSD.P3.Vol

end OAI.NumberTheory.BirchSwinnertonDyer
