module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Realization.AQFinite
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.AdeScalar
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.Lat.AdicDenom
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.CoeffMod.AdicIso
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Adic.Properties
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Probe.Towers

/-!
# Comparing tower operators with adic operators

Canonical action on the integral chart and on the adic object.
Integral towers are exactly chart endomorphisms; towers with uniformly
bounded denominators are detected faithfully on `adic`. Compatibility
with the arithmetic action (and hence the local–global denominator test).
-/

public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits

namespace BSD.P2.Realization

open P3 P3.Vol Probe Probe.RAb SharedCat

attribute [local irreducible] Adic.Hat Frac.functor
attribute [-simp] End.one_def End.mul_def

variable (R : Realization) (p : Nat.Primes)

private def discIso (m : ℕ) : Adic.Red m R.W.disc ≅ R.Wmod m :=
  CoeffMod.adicIso R.coeff m

@[reassoc]
private lemma discIso_trans {m n : ℕ} (h : m ∣ n) :
    (discIso R n).hom ≫ R.trans h =
      Adic.Red.restrict h R.W.disc ≫ (discIso R m).hom :=
  (CoeffMod.restrict_adicIso ..).symm

/-- Quotient of the chart. -/
def fcπ (n : ℕ) : R.W.unit p ⟶ R.Wmod (p.val ^ n) :=
  Adic.Hat.π _ _ _ ≫ (discIso R _).hom

@[reassoc]
lemma ι_fcπ (n : ℕ) :
    Adic.ι p.val R.W.disc ≫ R.fcπ p n = R.trans (dvd_zero _) := by
  rw [fcπ,Adic.Hat.ι_π_assoc]
  exact CoeffMod.mk_adicIso R.coeff _

instance (n : ℕ) : Epi (R.fcπ p n) := by unfold fcπ; infer_instance

@[reassoc]
lemma fcπ_trans {m n : ℕ} (h : m ≤ n) :
    R.fcπ p n ≫ R.trans (pow_dvd_pow _ h) = R.fcπ p m := by
  rw [fcπ, Category.assoc, discIso_trans, Adic.Hat.π_restrict_assoc _ _ h, fcπ]

lemma fcπ_ext {X} {f g : X ⟶ R.W.unit p}
    (h : ∀ n, f ≫ R.fcπ p n = g ≫ R.fcπ p n) : f = g :=
  Adic.Hat.hom_ext fun n => by
    specialize h n
    rwa [fcπ, ← Category.assoc, ← Category.assoc, cancel_mono] at h

private lemma integral_exists (x : R.Fi p) :
    ∃ f : R.W.unit p ⟶ R.W.unit p, ∀ n, f ≫ R.fcπ p n =
      R.fcπ p n ≫ (R.redF p n x).coeHom := by
  let v (n) := R.fcπ p n ≫ (R.redF p n x).coeHom ≫ (discIso R _).inv
  refine ⟨Adic.Hat.lift v ?_, ?_⟩
  · intro m n h
    rw [← cancel_mono (discIso R _).hom, Category.assoc, ← discIso_trans]
    unfold v
    rw [Category.assoc, Category.assoc, Iso.inv_hom_id_assoc, Category.assoc,
      Category.assoc, Iso.inv_hom_id, Category.comp_id,
      (R.red_iff ..).mp (R.red_redF p h x), fcπ_trans_assoc _ _ h]
  · intro n
    conv_lhs => rw [fcπ, Adic.Hat.lift_π_assoc]
    simp [v]

/-- Action of integral towers on the chart. -/
def fci : R.Fi p →+* End (R.W.unit p) :=
  (Vol.Scalars.ofJointlyMono (fun n => Vol.Scalars.ofRingHom (R.redF p n))
    (R.fcπ p) (R.fcπ_ext p)
    (fun x => (integral_exists R p x).choose)
    (fun x => (integral_exists R p x).choose_spec)).ringHom

@[reassoc]
lemma fci_π (x : R.Fi p) (n : ℕ) :
    (R.fci p x).coeHom ≫ R.fcπ p n =
      R.fcπ p n ≫ (R.redF p n x).coeHom :=
  (integral_exists R p x).choose_spec n

lemma fci_injective : Function.Injective (R.fci p) := by
  intro x y h
  refine R.redF_ext p fun n => End.coeHom_injective ?_
  rw [← cancel_epi (R.fcπ p n), ← fci_π, ← fci_π, h]

def fcIso (n : ℕ) : Adic.Red (p.val ^ n) (R.W.unit p) ≅ R.Wmod (p.val ^ n) :=
  Adic.Hat.redIso _ _ _ ≪≫ discIso R _

@[reassoc]
lemma mk_fcIso (n : ℕ) :
    Adic.mk _ _ ≫ (R.fcIso p n).hom = R.fcπ p n := by
  rw [fcIso, Iso.trans_hom, Adic.Hat.mk_redIso_assoc, fcπ]

lemma fci_surjective : Function.Surjective (R.fci p) := by
  intro f
  let x (n : ℕ) : End (R.Wmod (p.val ^ n)) := End.coeEnd
    ((R.fcIso p n).inv ≫ Adic.Red.map _ f.coeHom ≫ (R.fcIso p n).hom)
  have hx (n : ℕ) : R.fcπ p n ≫ (x n).coeHom = f.coeHom ≫ R.fcπ p n := by
    dsimp [x]
    rw [← mk_fcIso, Category.assoc, Iso.hom_inv_id_assoc, Adic.Red.mk_map_assoc]
  refine ⟨R.mkFi p x ?_, ?_⟩
  · intro m n h
    rw [R.red_iff, ← cancel_epi (R.fcπ p n), ← Category.assoc, hx,
      Category.assoc, fcπ_trans _ _ h, fcπ_trans_assoc _ _ h, hx]
  · apply End.coeHom_injective
    apply R.fcπ_ext p
    intro n
    rw [fci_π, redF_mkFi, hx]

lemma fci_afi (x : R.A) :
    (R.fci p (R.afi p x)).coeHom = Adic.Hat.map p (R.W.actDisc x).coeHom := by
  apply R.fcπ_ext p
  intro n
  rw [fci_π, redF_afi, fcπ, Adic.Hat.map_π_assoc, Category.assoc]
  congr 1
  erw [← act_Z_apply]
  exact (CoeffMod.adicIso_natural _ _ (R.actCoeff x).coeHom _).symm

lemma fci_scalarF (a : ℤ_[p]) :
    (R.fci p (R.scalarF p a)).coeHom =
      Adic.act p (R.W.pc_unit p).complete a :=
  DFunLike.congr_fun (Adic.action_unique p
    (R.W.pc_unit p).complete.separated ((R.fci p).comp (R.scalarF p))
    (Adic.smul p (R.W.pc_unit p).complete)) a

/-! ## Inverting p -/

private def onFi : R.Fi p →+* End (R.W.adic p) :=
  ((Frac.functor (some p.val)).mapEndRingHom _).comp (R.fci p)

@[reassoc] private lemma unitι_onFi (x : R.Fi p) :
    R.W.unitι p ≫ (onFi R p x).coeHom =
      (R.fci p x).coeHom ≫ R.W.unitι p :=
  Frac.ι_map ..

private local instance : Algebra ℚ (End (R.W.adic p)) :=
  let g := (R.W.padicScalars p).ringHom.comp (algebraMap ℚ _)
  g.toAlgebra' (fun a f => (Frac.rat_comm g g f.coeHom a).symm)

/-- Adic action of bounded towers. -/
def fc : R.F p →+* End (R.W.adic p) :=
  (R.fi_isSpan p).lift (onFi R p)

lemma fc_val (x : R.Fi p) :
    (R.fc p x).coeHom =
      (Frac.functor (some p.val)).map (R.fci p x).coeHom :=
  (R.fi_isSpan p).lift_apply (onFi R p) x

@[reassoc]
lemma unitι_fc (x : R.Fi p) :
    R.W.unitι p ≫ (R.fc p x).coeHom =
      (R.fci p x).coeHom ≫ R.W.unitι p := by
  rw [fc_val]
  exact unitι_onFi R p x

lemma fc_injective : Function.Injective (R.fc p) := by
  apply (R.fi_isSpan p).lift_injective
  intro x y h
  apply R.fci_injective p
  apply End.coeHom_injective
  rw [← cancel_mono (R.W.unitι p), ← unitι_onFi, ← unitι_onFi, h]

lemma fc_af (x : R.AQ) :
    (R.fc p (R.af p x)).coeHom = (R.W.actAQ x).coeHom.adic p := by
  have e : (R.fc p).comp (R.af p) =
      ((Lat.adicFunctor _ p).mapEndRingHom R.W).comp R.W.actAQ := by
    apply R.W.aAQ_isSpan.ext
    intro a
    change R.fc p (R.af p (R.W.aAQ a)) =
      (Lat.adicFunctor _ p).mapEndRingHom R.W (R.W.actAQ (R.W.aAQ a))
    rw [af_aAQ, Lat.actAQ_aAQ]
    apply End.coeHom_injective
    rw [fc_val, fci_afi]
    exact (Lat.adic_integral p _ (R.W.integral_actA a)).symm
  exact DFunLike.congr_fun e x

lemma fc_algebraMap (a : ℚ_[p]) :
    (R.fc p (algebraMap _ _ a)).coeHom = R.W.padicScalars p a := by
  have e : (R.fc p).comp (algebraMap ℚ_[p] _) = (R.W.padicScalars p).ringHom := by
    refine Frac.extPadic _ _ fun a => End.coeHom_injective ?_
    apply Frac.hom_ext (Frac.isLocal_obj _ _)
    change R.W.unitι p ≫ (R.fc p (R.scalarF p a)).coeHom =
      R.W.unitι p ≫ R.W.padicScalars p a
    rw [unitι_fc, fci_scalarF, Lat.unit_act]
  exact DFunLike.congr_fun e a

lemma fc_smul (a : ℚ_[p]) (x : R.F p) :
    (R.fc p (a • x)).coeHom =
      (R.fc p x).coeHom ≫ R.W.padicScalars p a := by
  rw [Algebra.smul_def, map_mul, End.coeHom_mul, fc_algebraMap]

lemma fc_mem_iff_factors (x : R.F p) :
    x ∈ R.fi p ↔
      ∃ g, R.W.unitι p ≫ (R.fc p x).coeHom = g ≫ R.W.unitι p := by
  refine ⟨fun h => ⟨_,R.unitι_fc p ⟨x,h⟩⟩, ?_⟩
  rintro ⟨g,h⟩
  obtain ⟨y,hy⟩ := R.fci_surjective p (End.coeEnd g)
  have e : x = y := by
    refine R.fc_injective p (End.coeHom_injective (Frac.hom_ext (Frac.isLocal_obj _ _) ?_))
    rw [h, unitι_fc, hy]; rfl
  rw [e]
  exact y.property

lemma fc_mem_iff_unit (x : R.F p) :
    x ∈ R.fi p ↔ R.W.unitPart p ≤ (R.W.unitPart p).preimage (R.fc p x).coeHom := by
  rw [fc_mem_iff_factors, Lat.unitPart, ← Part.image_le_iff_le_preimage, ← Part.image_comp]
  constructor
  · rintro ⟨g,h⟩
    rw [h, Part.image_comp]
    exact Part.image_mono _ le_top
  · intro h
    obtain ⟨g,hg⟩ := lift_mono_exists (R.W.unitι p)
        (R.W.unitι p ≫ (R.fc p x).coeHom) fun y => by
      obtain ⟨z,-,hz⟩ := (Part.image_apply_of_mono ..).mp (h (Part.mem_image _ (Part.top_apply y)))
      exact ⟨z,hz⟩
    exact ⟨g,hg.symm⟩

lemma mem_iAQ_iff_fin (x : R.AQ) :
    x ∈ R.W.iAQ ↔ ∀ p, R.af p x ∈ R.fi p := by
  rw [Lat.mem_iAQ_act, Lat.Hom.integral_iff_unit]
  simp_rw [fc_mem_iff_unit, fc_af]

end BSD.P2.Realization

end OAI.NumberTheory.BirchSwinnertonDyer
