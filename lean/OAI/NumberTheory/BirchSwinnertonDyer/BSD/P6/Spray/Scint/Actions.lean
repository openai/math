module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Spray.Core

/-!
# Scint operations and their characterization on representatives

Each operation is defined by how it acts on representatives,
proving existence via `Agree` compatibility previously established.
Downstream proofs should need only the `Mark` API: choose representatives
and calculate.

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


lemma together (c d : Scint B X A) : ∃ P a b, c.Mark P a ∧ d.Mark P b := by
  obtain ⟨P,⟨a,ha⟩,⟨b,hb⟩⟩ := (c.actually.and d.actually).exists
  exact ⟨P,a,b,ha,hb⟩

lemma ext_eq (h : c.deg = d.deg) (t : c.tw = d.tw)
    (ha : c.Mark P a) (hb : d.Mark P b) (e : a=b) : c=d :=
  ext h t ha (e.symm ▸ hb)

/-- Presentation by a degree zero section. -/
structure Ink (c : Scint B X A) (u : B.pt X → A) : Prop where
  deg : c.deg = 0
  steady : Steady u
  mark (P : Canopy B X) : c.Mark P (Net.dye P.map u steady)


lemma Ink.eq {u : B.pt X → A} (h : c.Ink u) (k : d.Ink u) (t : c.tw = d.tw) : c=d :=
  ext (h.deg.trans k.deg.symm) t (h.mark (.bare ..)) (k.mark _)

lemma Ink.turn {u : B.pt X → A} (h : c.Ink u) (t : B.Turn) (x) :
    u (t.on _ x) = c.tw t.res * u x := by
  have e := (h.mark (.bare ..)).respects t 0 (Tuple.pt _ x)
  rw [Net.val_dye,Net.val_dye] at e
  exact e

section
variable (B X) (τ : GalAbs k →* A) (u : B.pt X → A)
    (hl : IsLocallyConstant τ) (hu : Steady u)
    (ht : ∀ (t : B.Turn) x, u (t.on X x) = τ t.res * u x)
include hl hu ht

lemma can_ink : Can 0 τ (fun c : Scint B X A => c.Ink u) := by
  let P := Canopy.bare B X
  have h : P.Valid 0 τ (Net.dye P.map u hu) :=
    ⟨Net.deg_dye .., Net.cycle_dye ..,
      .of_deg 0 (Net.deg_dye ..) (fun t v => by rw [Net.val_dye,Net.val_dye]; exact ht t v.x)⟩
  refine can_demo hl h ⟨rfl, hu,fun Q => ?_⟩
  have e : Q.toBare.pull A (Net.dye P.map u hu) = Net.dye Q.map u hu :=
    Net.ext_deg 0 ((Q.toBare.pull A).graded (Net.deg_dye ..)) (Net.deg_dye ..)
      (fun t => by rw [Canopy.Lift.pull,Net.val_pull,Net.val_dye,Net.val_dye]; rfl)
  exact e ▸ (demo_mark hl h).refine Q.toBare


def ink : Scint B X A :=
  forge (can_ink B X τ u hl hu ht)

lemma ink_spec : (ink B X τ u hl hu ht).Ink u :=
  forged (can_ink B X τ u hl hu ht)

@[simp] lemma deg_ink : (ink B X τ u hl hu ht).deg = 0 := rfl
@[simp] lemma tw_ink : (ink B X τ u hl hu ht).tw = τ := rfl

end


instance : One (Scint B X A) :=
  ⟨ink B X 1 (fun _ => 1) (IsLocallyConstant.const (1:A)) (fun _ _ _ => rfl)
    (fun _ _ => (one_mul _).symm)⟩

@[simp] lemma deg_one : (1 : Scint B X A).deg = 0 := rfl
@[simp] lemma tw_one : (1 : Scint B X A).tw = 1 := rfl

lemma ink_one : (1 : Scint B X A).Ink (fun _ => 1) :=
  ink_spec ..

lemma mark_one (P : Canopy B X) :
    (1 : Scint B X A).Mark P (Net.dye P.map (fun _ => 1) (fun _ _ _ => rfl)) :=
  ink_one.mark P

lemma can_mul (c d : Scint B X A) :
    Can (c.deg+d.deg) (c.tw*d.tw) (fun e : Scint B X A =>
      ∀ P a b, c.Mark P a → d.Mark P b → e.Mark P (P.cup A a b)) := by
  obtain ⟨P,a,b,ha,hb⟩ := together c d
  refine can_demo ?_ (ha.valid.cup hb.valid) ?_
  · exact c.lc.mul d.lc
  · exact fun _ _ _ hc hd =>
      ⟨hc.valid.cup hd.valid, (ha.agree hc).cup (hb.agree hd) ha.valid hd.valid⟩

instance : Mul (Scint B X A) :=
  ⟨fun c d => forge (can_mul c d)⟩

lemma Mark.mul (ha : c.Mark P a) (hb : d.Mark P b) :
    (c*d).Mark P (P.cup A a b) :=
  forged (can_mul c d) P a b ha hb

@[simp] lemma deg_mul (c d : Scint B X A) : (c*d).deg = c.deg+d.deg := rfl
@[simp] lemma tw_mul (c d : Scint B X A) : (c*d).tw = c.tw*d.tw := rfl

instance : Monoid (Scint B X A) where
  mul_assoc c d e := by
    obtain ⟨P,⟨_,h⟩,⟨_,k⟩,⟨_,l⟩⟩ := (c.actually.and (d.actually.and e.actually)).exists
    exact ext_eq (Nat.add_assoc c.deg d.deg e.deg) (mul_assoc c.tw d.tw e.tw)
      ((h.mul k).mul l) (h.mul (k.mul l)) (Net.cup_assoc ..)
  one_mul c := by
    obtain ⟨P,a,h⟩ := c.exists_mark
    exact ext_eq (Nat.zero_add _) (one_mul c.tw) ((mark_one _).mul h) h
      ((Net.dye_const_cup ..).trans (one_smul _ _))
  mul_one c := by
    obtain ⟨P,a,h⟩ := c.exists_mark
    exact ext_eq rfl (mul_one c.tw) (h.mul (mark_one _)) h
      ((Net.cup_dye_const ..).trans (one_smul _ _))

lemma can_smul (r : A) (c : Scint B X A) :
    Can c.deg c.tw (fun d : Scint B X A =>
      ∀ P a, c.Mark P a → d.Mark P (r • a)) := by
  obtain ⟨P,a,h⟩ := c.exists_mark
  exact can_demo c.lc (h.valid.smul r) fun _ _ k =>
    ⟨k.valid.smul r,(h.agree k).smul r⟩

instance : SMul A (Scint B X A) := ⟨fun r c => forge (can_smul r c)⟩

lemma Mark.smul (ha : c.Mark P a) (r : A) : (r • c).Mark P (r • a) :=
  forged (can_smul r c) P a ha

@[simp] lemma deg_smul (r : A) (c : Scint B X A) : (r • c).deg = c.deg := rfl
@[simp] lemma tw_smul (r : A) (c : Scint B X A) : (r • c).tw = c.tw := rfl

instance : Neg (Scint B X A) := ⟨fun c => (-1:A) • c⟩

lemma Mark.neg (ha : c.Mark P a) : (-c).Mark P (-a) :=
  neg_one_smul A a ▸ ha.smul _

@[simp] lemma deg_neg (c : Scint B X A) : (-c).deg = c.deg := rfl
@[simp] lemma tw_neg (c : Scint B X A) : (-c).tw = c.tw := rfl

def iscale (i : ℤ) (c : Scint B X A) := (i:A) • c

lemma Mark.iscale (ha : c.Mark P a) (i : ℤ) : (iscale i c).Mark P (i • a) :=
  Int.cast_smul_eq_zsmul A i a ▸ ha.smul _

@[simp] lemma deg_iscale (i : ℤ) (c : Scint B X A) : (iscale i c).deg = c.deg := rfl
@[simp] lemma tw_iscale (i : ℤ) (c : Scint B X A) : (iscale i c).tw = c.tw := rfl

def sign (n : ℕ) (c : Scint B X A) := iscale ((-1)^n) c

lemma Mark.sign (ha : c.Mark P a) (n : ℕ) : (sign n c).Mark P (Plate.tw n a) :=
  (Net.tw_nat n a).symm ▸ ha.iscale _

@[simp] lemma deg_sign (n : ℕ) (c : Scint B X A) : (sign n c).deg = c.deg := rfl
@[simp] lemma tw_sign (n : ℕ) (c : Scint B X A) : (sign n c).tw = c.tw := rfl

lemma koszul (c d : Scint B X A) :
    c*d = sign (c.deg*d.deg) (d*c) := by
  obtain ⟨P,_,_,h,k⟩ := together c d
  exact ext_fuse (Nat.add_comm c.deg d.deg) (mul_comm c.tw d.tw)
    (h.mul k) ((k.mul h).sign _) (h.valid.skew k.valid)

/-! ## Pullback -/

lemma can_pull (f : X ⟶ X') (c : Scint B X' A) :
    Can c.deg c.tw (fun d : Scint B X A =>
      ∀ P Q (u : P.Lift Q f) a, c.Mark Q a → d.Mark P (u.pull A a)) := by
  obtain ⟨Q,a,h⟩ := c.exists_mark
  exact can_demo c.lc (h.valid.pull (Q.up f)) fun _ _ u _ k =>
    ⟨k.valid.pull u,(h.agree k).pull h.valid k.valid _ u⟩

def pull (f : X ⟶ X') (c : Scint B X' A) : Scint B X A :=
  forge (can_pull f c)

lemma Mark.pull {c : Scint B X' A} {a} (ha : c.Mark Q a) (u : P.Lift Q f) :
    (c.pull f).Mark P (u.pull A a) :=
  forged (can_pull f c) P Q u a ha

@[simp] lemma deg_pull (f : X ⟶ X') (c : Scint B X' A) : (c.pull f).deg = c.deg := rfl
@[simp] lemma tw_pull (f : X ⟶ X') (c : Scint B X' A) : (c.pull f).tw = c.tw := rfl

/-! ## Trace -/

lemma eventually_base (hf : f.IsEtCover) (c : Scint B X A) :
    ∀ᶠ Q : Canopy B X' in atTop, ∃ a, c.Mark (Q.base f) a :=
  (Canopy.tendsto_base hf).eventually c.actually

lemma can_tr (hf : f.IsEtCover) (c : Scint B X A) :
    Can c.deg c.tw (fun d : Scint B X' A =>
      ∀ P Q (u : P.Lift Q f) (h : u.Cartesian) a,
        c.Mark P a → d.Mark Q (h.trace hf A a)) := by
  obtain ⟨Q,a,k⟩ := (c.eventually_base hf).exists
  exact can_demo c.lc (k.valid.trace (Q.cartesian_up f) hf) fun _ _ _ h _ l =>
    ⟨l.valid.trace h hf, (k.agree l).trace _ h hf⟩

/-- Trace (finite étale transfer). -/
def tr (hf : f.IsEtCover) (c : Scint B X A) : Scint B X' A :=
  forge (can_tr hf c)

lemma Mark.tr' (ha : c.Mark P a) (hf : f.IsEtCover) {u : P.Lift Q f} (h : u.Cartesian) :
    (c.tr hf).Mark Q (h.trace hf A a) :=
  forged (can_tr hf c) P Q u h a ha

lemma Mark.tr {a} (ha : c.Mark (Q.base f) a) (hf : f.IsEtCover) :
    (c.tr hf).Mark Q (Q.trace hf A a) :=
  ha.tr' hf (Q.cartesian_up f)

@[simp] lemma deg_tr (hf : f.IsEtCover) (c : Scint B X A) : (c.tr hf).deg = c.deg := rfl
@[simp] lemma tw_tr (hf : f.IsEtCover) (c : Scint B X A) : (c.tr hf).tw = c.tw := rfl

/-! ## Change of coefficients -/

lemma can_coeff (φ : A →+* A') (c : Scint B X A) :
    Can c.deg (φ.toMonoidHom.comp c.tw) (fun d : Scint B X A' =>
      ∀ P a, c.Mark P a → d.Mark P (Net.coeff P.map φ a)) := by
  obtain ⟨_,_,h⟩ := c.exists_mark
  exact can_demo (c.lc.comp φ) (h.valid.coeff φ) fun _ _ k =>
    ⟨k.valid.coeff φ,(h.agree k).coeff φ⟩

def coeff (φ : A →+* A') (c : Scint B X A) : Scint B X A' :=
  forge (can_coeff φ c)

lemma Mark.coeff (ha : c.Mark P a) (φ : A →+* A') :
    (c.coeff φ).Mark P (Net.coeff P.map φ a) :=
  forged (can_coeff φ c) P a ha

@[simp] lemma deg_coeff (φ : A →+* A') (c : Scint B X A) : (c.coeff φ).deg = c.deg := rfl
@[simp] lemma tw_coeff (φ : A →+* A') (c : Scint B X A) :
    (c.coeff φ).tw = φ.toMonoidHom.comp c.tw := rfl
lemma tw_coeff_apply (φ : A →+* A') (c : Scint B X A) (g) :
    (c.coeff φ).tw g = φ (c.tw g) := rfl

/-! ## Base change -/

lemma can_bc (s : C.Step k) (c : Scint s.src X A) :
    Can c.deg (c.tw.comp s.res.toMonoidHom) (fun d : Scint C (X.bc s.map) A =>
      ∀ P a, c.Mark P a → d.Mark (P.bc s) a) := by
  obtain ⟨_,_,h⟩ := c.exists_mark
  exact can_demo (c.lc.comp_continuous (f := s.res) s.res.continuous) (h.valid.bc s) fun _ _ k =>
    ⟨k.valid.bc s,(h.agree k).bc s h.valid k.valid⟩

def bc (s : C.Step k) (c : Scint s.src X A) : Scint C (X.bc s.map) A :=
  forge (can_bc s c)

lemma Mark.bc (s : C.Step k) {c : Scint s.src X A} {P a} (ha : c.Mark P a) :
    (c.bc s).Mark (P.bc s) a :=
  forged (can_bc s c) P a ha

@[simp] lemma deg_bc (s : C.Step k) (c : Scint s.src X A) : (c.bc s).deg = c.deg := rfl
@[simp] lemma tw_bc (s : C.Step k) (c : Scint s.src X A) :
    (c.bc s).tw = c.tw.comp s.res.toMonoidHom := rfl
lemma tw_bc_apply (s : C.Step k) (c : Scint s.src X A) (g) :
    (c.bc s).tw g = c.tw (s.res g) := rfl

end Scint
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Spray
