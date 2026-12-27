module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Spray.Scint.Actions

/-!
# Arithmetic class identities

Naturality, projection formulas, pull-trace, products of traces in a Cartesian
square, and degree zero presentations. The proofs illustrate the use of the
representative API: all operations are tautological on appropriate representatives.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Spray

open Plate

namespace Scint

open CategoryTheory Common
open scoped Analytic

variable {k l : Type} [Field k] [Field l] {B : Vista k} {C : Vista l}
variable {X X' X'' : QP k}
variable {P : Canopy B X} {Q : Canopy B X'} {R : Canopy B X''}
variable {f : X ⟶ X'} {f' : X' ⟶ X''}
variable {A : Type} [CommRing A]
variable {τ σ : GalAbs k →* A} {m n : ℕ}
variable {A' A'' : Type} [CommRing A'] [CommRing A'']
variable {c d : Scint B X A} {a b : P.net A}

open Filter


instance : MulAction A (Scint B X A) where
  one_smul c := by
    obtain ⟨_,_,h⟩ := c.exists_mark
    exact ext_eq rfl rfl (h.smul _) h (one_smul _ _)
  mul_smul a b c := by
    obtain ⟨_,_,h⟩ := c.exists_mark
    exact ext_eq rfl rfl (h.smul _) ((h.smul _).smul _) (mul_smul ..)

instance : IsScalarTower A (Scint B X A) (Scint B X A) where
  smul_assoc r c d := by
    change (r • c)*d = r • (c*d)
    obtain ⟨_,_,_,h,k⟩ := together c d
    exact ext_eq rfl rfl ((h.smul _).mul k) ((h.mul k).smul _) (Net.bilinear_cup.smul_left ..)

instance : SMulCommClass A (Scint B X A) (Scint B X A) where
  smul_comm r c d := by
    change r • (c*d) = c * (r • d)
    symm
    obtain ⟨_,_,_,h,k⟩ := together c d
    exact ext_eq rfl rfl (h.mul (k.smul _)) ((h.mul k).smul _) (Net.bilinear_cup.smul_right ..)

variable (c d)

lemma neg_one_smul : (-1:A) • c = -c := rfl

instance : InvolutiveNeg (Scint B X A) where
  neg_neg c := by rw [← neg_one_smul,← neg_one_smul,← mul_smul]; simp

lemma neg_mul : (-c)*d = -(c*d) := smul_mul_assoc (-1:A) c d

lemma mul_neg : c*(-d) = -(c*d) := mul_smul_comm (-1:A) c d

@[simp] lemma iscale_one : iscale 1 c = c := by simp [iscale]

lemma iscale_iscale (i j : ℤ) : iscale i (iscale j c) = iscale (i*j) c := by
  simp [iscale,mul_smul]

lemma iscale_mul (i : ℤ) : (iscale i c)*d = iscale i (c*d) := smul_mul_assoc (i:A) c d
lemma mul_iscale (i : ℤ) : c*(iscale i d) = iscale i (c*d) := mul_smul_comm (i:A) c d

@[simp] lemma sign_zero : sign 0 c = c := by simp [sign]
@[simp] lemma sign_one : sign 1 c = -c := by simp [sign,iscale,neg_one_smul]

lemma sign_add (m n : ℕ) : sign (m+n) c = sign m (sign n c) := by
  rw [sign,pow_add,← iscale_iscale]; rfl

lemma sign_even {m} (h : Even m) : sign m c = c := by rw [sign,h.neg_one_pow,iscale_one]

lemma sign_odd {m} (h : Odd m) : sign m c = -c := by
  simp [sign,h.neg_one_pow,iscale,neg_one_smul]

@[simp] lemma sign_sign (m : ℕ) : sign m (sign m c) = c := by
  rw [← sign_add,sign_even]; exact ⟨m,rfl⟩

variable {c d} {u v : B.pt X → A}

namespace Ink

lemma mkBare (hd : c.deg = 0) (hu : Steady u)
    (h : c.Mark (.bare ..) (Net.dye _ u hu)) : c.Ink u := by
  refine ⟨hd,hu,fun P => ?_⟩
  have e : P.toBare.pull A (Net.dye _ u hu) = Net.dye P.map u hu :=
    Net.ext_deg 0 ((P.toBare.pull A).graded (Net.deg_dye ..)) (Net.deg_dye ..)
      (fun t => by rw [Canopy.Lift.pull,Net.val_pull,Net.val_dye,Net.val_dye]; rfl)
  exact e ▸ h.refine _


lemma of_val (hd : c.deg = 0) {a} (h : c.Mark (.bare ..) a)
    (e : ∀ t, Net.val a 0 t = u t.x) : c.Ink u := by
  let P := Canopy.bare B X
  have hu : Steady u := by
    rintro x y ⟨γ⟩
    exact ((e (.pt P.map x)).symm.trans (Net.steady a 0
      ⟨γ.map (Tuple.continuous_pt P.continuous)⟩)).trans (e (.pt P.map y))
  apply mkBare hd hu
  have eq : a = Net.dye _ u hu :=
    Net.ext_deg 0 (h.deg.cast (by rw [hd])) (Net.deg_dye ..)
      (fun t => by rw [e,Net.val_dye])
  exact eq ▸ h

lemma congr (h : c.Ink u) (e : ∀ x, u x = v x) : c.Ink v := funext e ▸ h

lemma mul (h : c.Ink u) (k : d.Ink v) : (c*d).Ink (fun x => u x * v x) :=
  of_val (by simp [h.deg,k.deg]) ((h.mark _).mul (k.mark _)) (fun t => by
    rw [Canopy.cup,Net.val_dye_cup,Net.val_dye])

lemma smul (h : c.Ink u) (r : A) : (r • c).Ink (fun x => r * u x) :=
  of_val h.deg ((h.mark _).smul r) (fun t => by rw [Net.val_smul,Net.val_dye]; rfl)

lemma neg (h : c.Ink u) : (-c).Ink (fun x => -u x) :=
  of_val h.deg (h.mark _).neg (fun t => by rw [Net.val_neg,Net.val_dye])

lemma iscale (h : c.Ink u) (i : ℤ) : (iscale i c).Ink (fun x => i • u x) :=
  of_val h.deg ((h.mark _).iscale i) (fun t => by rw [Net.val_zsmul,Net.val_dye])

lemma coeff (h : c.Ink u) (φ : A →+* A') : (c.coeff φ).Ink (fun x => φ (u x)) :=
  of_val h.deg ((h.mark _).coeff φ) (fun t => by rw [Net.val_coeff,Net.val_dye])

lemma pull (h : c.Ink u) (g : X' ⟶ X) : (c.pull g).Ink (fun x => u (B.map g x)) :=
  of_val h.deg ((h.mark (.bare ..)).pull (.alg g rfl)) (fun t => by
    rw [Canopy.Lift.pull,Net.val_pull,Net.val_dye]; rfl)

lemma tr (h : c.Ink u) (hf : f.IsEtCover) :
    (c.tr hf).Ink (fun y => ∑ᶠ x : B.map f ⁻¹' {y}, u x) :=
  of_val h.deg ((h.mark _).tr hf) (fun t => by
    rw [Canopy.trace,Net.trace_dye,Net.val_dye,Net.spill_apply])

lemma bc (s : C.Step k) {c : Scint s.src X A} {u} (h : c.Ink u) :
    (c.bc s).Ink u :=
  mkBare h.deg h.steady ((h.mark (.bare ..)).bc s)

end Ink

/-! ## Pullback -/

section

variable (f) (c d : Scint B X' A)

@[simp] lemma pull_one : pull f (1 : Scint B X' A) = 1 :=
  (ink_one.pull f).eq ink_one rfl

lemma pull_mul : (c*d).pull f = c.pull f * d.pull f := by
  obtain ⟨Q,_,_,h,k⟩ := together c d
  exact ext_eq rfl rfl ((h.mul k).pull (Q.up f))
    ((h.pull (Q.up f)).mul (k.pull (Q.up f))) (Net.pull_cup ..)

lemma pull_smul (r : A) : (r • c).pull f = r • c.pull f := by
  obtain ⟨Q,_,h⟩ := c.exists_mark
  exact ext_eq rfl rfl ((h.smul r).pull (Q.up f)) ((h.pull (Q.up f)).smul r)
    (Net.linear_pull ..)

lemma pull_neg : (-c).pull f = -(c.pull f) := pull_smul f c (-1)

lemma pull_iscale (i : ℤ) : (iscale i c).pull f = iscale i (c.pull f) := pull_smul f c (i:A)

end

@[simp] lemma pull_id (c : Scint B X A) : c.pull (𝟙 X) = c := by
  obtain ⟨_,_,h⟩ := c.exists_mark
  exact ext_eq rfl rfl (h.pull (.refl _)) h (Canopy.Lift.pull_refl _)

lemma pull_comp (f : X ⟶ X') (f' : X' ⟶ X'') (c : Scint B X'' A) :
    c.pull (f ≫ f') = (c.pull f').pull f := by
  obtain ⟨R,_,h⟩ := c.exists_mark
  let v := R.up f'
  let u := (R.base f').up f
  exact ext_eq rfl rfl (h.pull (u.trans v)) ((h.pull v).pull u) (u.pull_trans ..)

/-! ## Transfer -/

section

variable (hf : f.IsEtCover) (c : Scint B X A) (d : Scint B X' A)

lemma tr_smul (r : A) : (r • c).tr hf = r • c.tr hf := by
  obtain ⟨_,_,h⟩ := (c.eventually_base hf).exists
  exact ext_eq rfl rfl ((h.smul r).tr hf) ((h.tr hf).smul r) (Net.linear_trace ..)

lemma tr_neg : (-c).tr hf = -(c.tr hf) := tr_smul hf c (-1)

lemma tr_iscale (i : ℤ) : (iscale i c).tr hf = iscale i (c.tr hf) := tr_smul hf c (i:A)

lemma tr_mul : c.tr hf * d = (c * d.pull f).tr hf := by
  obtain ⟨Q,⟨_,h⟩,⟨_,k⟩⟩ := ((c.eventually_base hf).and d.actually).exists
  exact ext_eq rfl rfl ((h.tr hf).mul k) ((h.mul (k.pull (Q.up f))).tr hf)
    (Net.trace_cup_left ..)

lemma mul_tr : d * c.tr hf = (d.pull f * c).tr hf := by
  obtain ⟨Q,⟨_,h⟩,⟨_,k⟩⟩ := ((c.eventually_base hf).and d.actually).exists
  exact ext_eq rfl rfl (k.mul (h.tr hf)) (((k.pull (Q.up f)).mul h).tr hf)
    (Net.trace_cup_right ..)

end

@[simp] lemma tr_id (c : Scint B X A) : c.tr (.id X) = c := by
  obtain ⟨P,_,h⟩ := c.exists_mark
  exact ext_eq rfl rfl (h.tr' _ (u := .refl P) (TopPB.refl P.continuous)) h (Net.trace_id P.continuous ..)


lemma tr_comp (hf : f.IsEtCover) (hf' : f'.IsEtCover) (c : Scint B X A) :
    c.tr (hf.comp hf') = (c.tr hf).tr hf' := by
  obtain ⟨R,_,h⟩ := ((Canopy.tendsto_base hf').eventually (c.eventually_base hf)).exists
  let v := R.up f'
  let u := (R.base f').up f
  have e : (u.trans v).Cartesian := ((R.base f').pb f).paste_horiz (R.pb f')
  exact ext_eq rfl rfl (h.tr' (hf.comp hf') e) ((h.tr hf).tr hf')
    (Net.trace_comp ((R.base f').pb f) _ (R.pb f') _ _ _)

section
variable {Y : QP k} {p : X'' ⟶ X} {q : X'' ⟶ Y} {g : Y ⟶ X'}

lemma pull_tr (sq : QP.PB p q f g) (hf : f.IsEtCover) (c : Scint B X A) :
    (c.tr hf).pull g = (c.pull p).tr (hf.pull sq) := by
  obtain ⟨Q,_,h⟩ := (c.eventually_base hf).exists
  let v := Q.up g
  let w := (Q.base g).up q
  obtain ⟨u,e⟩ := (Q.cartesian_up f).factor (w.trans v) p sq.comm
  symm
  exact ext_eq rfl rfl ((h.pull u).tr (hf.pull sq)) ((h.tr hf).pull v)
    (Net.trace_pull ((Q.base g).pb q) _ (Q.pb f) _ u.box v.box (sq.top _) e _)


lemma pull_tr_top (sq : TopPB (B.map p) (B.map q) (B.map f) (B.map g))
    (hf : f.IsEtCover) (hq : q.IsEtCover) (c : Scint B X A) :
    (c.tr hf).pull g = (c.pull p).tr hq :=
  pull_tr (.of_top hf hq sq) hf c

/-- Fubini in a Cartesian square. -/
lemma tr_mul_tr (sq : QP.PB p q f g) (hf : f.IsEtCover) (hg : g.IsEtCover)
    (c : Scint B X A) (d : Scint B Y A) :
    c.tr hf * d.tr hg =
    ((c.pull p) * (d.pull q)).tr ((hg.pull sq.flip).comp hf) := by
  rw [tr_mul,pull_tr sq.flip,mul_tr,tr_comp]

lemma tr_of_iso (i : X ≅ X') (c : Scint B X A) :
    c.tr (.of_isIso i.hom) = c.pull i.inv := by
  have sq : QP.PB i.inv (𝟙 X') i.hom (𝟙 X') := by
    refine Sch.PtPullback.of (IsPullback.of_vert_isIso ⟨?_⟩)
    exact congrArg QP.Hom.hom i.inv_hom_id
  simpa using pull_tr sq (.of_isIso _) c

end

/-! ## Change coefficients -/

@[simp] lemma coeff_id (c : Scint B X A) : c.coeff (.id A) = c := by
  obtain ⟨_,_,h⟩ := c.exists_mark
  exact ext_eq rfl rfl (h.coeff _) h (Net.coeff_id _)

section
variable (φ : A →+* A') (c d : Scint B X A)

lemma coeff_comp (ψ : A' →+* A'') : c.coeff (ψ.comp φ) = (c.coeff φ).coeff ψ := by
  obtain ⟨_,_,h⟩ := c.exists_mark
  exact ext_eq rfl rfl (h.coeff _) ((h.coeff _).coeff _) (Net.coeff_comp ..)

lemma coeff_mul : (c*d).coeff φ = c.coeff φ * d.coeff φ := by
  obtain ⟨_,_,_,h,k⟩ := together c d
  exact ext_eq rfl (MonoidHom.ext fun _ => map_mul φ _ _) ((h.mul k).coeff φ)
    ((h.coeff φ).mul (k.coeff φ)) (Net.coeff_cup ..)

@[simp] lemma coeff_one : (1 : Scint B X A).coeff φ = 1 :=
  ((ink_one.coeff φ).congr (fun _ => map_one φ)).eq ink_one (MonoidHom.ext fun _ => map_one φ)

lemma coeff_smul (r : A) : (r • c).coeff φ = φ r • c.coeff φ := by
  obtain ⟨_,_,h⟩ := c.exists_mark
  exact ext_eq rfl rfl ((h.smul r).coeff φ) ((h.coeff φ).smul _) (Net.semilinear_coeff ..)

lemma coeff_neg : (-c).coeff φ = -(c.coeff φ) := by
  rw [← neg_one_smul, coeff_smul, map_neg, map_one, neg_one_smul]

lemma coeff_iscale (i : ℤ) : (iscale i c).coeff φ = iscale i (c.coeff φ) := by
  rw [iscale, coeff_smul, map_intCast, iscale]

lemma coeff_pull (g : X' ⟶ X) : (c.pull g).coeff φ = (c.coeff φ).pull g := by
  obtain ⟨P,_,h⟩ := c.exists_mark
  exact ext_eq rfl rfl ((h.pull (P.up g)).coeff φ) ((h.coeff φ).pull (P.up g)) (Net.coeff_pull ..)

lemma coeff_tr (hf : f.IsEtCover) : (c.tr hf).coeff φ = (c.coeff φ).tr hf := by
  obtain ⟨_,_,h⟩ := (c.eventually_base hf).exists
  exact ext_eq rfl rfl ((h.tr hf).coeff φ) ((h.coeff φ).tr hf) (Net.coeff_trace ..)

end

/-! ## Base change -/

section
variable (s : C.Step k) (c d : Scint s.src X A)

@[simp] lemma bc_one : (1 : Scint s.src X A).bc s = 1 :=
  (ink_one.bc s).eq ink_one rfl

lemma bc_mul : (c*d).bc s = c.bc s * d.bc s := by
  obtain ⟨_,_,_,h,k⟩ := together c d
  exact ext rfl rfl ((h.mul k).bc s) ((h.bc s).mul (k.bc s))

lemma bc_smul (r : A) : (r • c).bc s = r • c.bc s := by
  obtain ⟨_,_,h⟩ := c.exists_mark
  exact ext rfl rfl ((h.smul r).bc s) ((h.bc s).smul r)

lemma bc_neg : (-c).bc s = -(c.bc s) := bc_smul s c (-1)

lemma bc_iscale (i : ℤ) : (iscale i c).bc s = iscale i (c.bc s) := bc_smul s c (i:A)

lemma bc_coeff (φ : A →+* A') :
    (c.coeff φ).bc s = (c.bc s).coeff φ := by
  obtain ⟨_,_,h⟩ := c.exists_mark
  exact ext rfl rfl ((h.coeff φ).bc s) ((h.bc s).coeff φ)

lemma bc_pull (g : X' ⟶ X) :
    (c.pull g).bc s = (c.bc s).pull (g.bc s.map) := by
  obtain ⟨P,_,h⟩ := c.exists_mark
  exact ext rfl rfl ((h.pull (P.up g)).bc s) ((h.bc s).pull ((P.up g).bc s))

lemma bc_tr (hf : f.IsEtCover) :
    (c.tr hf).bc s = (c.bc s).tr (hf.bc s.map) := by
  obtain ⟨Q,_,h⟩ := (c.eventually_base hf).exists
  have cart : ((Q.up f).bc s).Cartesian := Q.cartesian_up f
  exact ext rfl rfl ((h.tr hf).bc s) ((h.bc s).tr' _ cart)

end

lemma bc_refl (c : Scint B X A) : c.bc (.refl B) = c := by
  obtain ⟨_,_,h⟩ := c.exists_mark
  exact ext rfl (MonoidHom.ext fun g => congrArg c.tw (Vista.Step.refl_res B g)) (h.bc (.refl B)) h

end Scint
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Spray
