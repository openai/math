module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Disk.Dir
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.MatRep.ActIso
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.LocalRep
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.MerGal
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.MatRep.Frame
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.EdgeProfile.Mask


@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD

open BSD.Common BSD.Common.Hodge P3

namespace P4.Disk.Dir

variable {p : Nat.Primes}

/-- Endpoint frequency coverage at every active degree. Both the source frequency
and the profile height shall be covered by the destination frequency, all in X-units. -/
def Covers (o : Dir) (h : EdgeProfile p) (i j : ℤ) : Prop :=
  ∀ d ∈ h.degrees, o.src i (j-d) ≤ o.dest i (j-d) ∧
    h.height d ≤ (p : ℝ) ^ o.dest i (j-d)

lemma Covers.mono {o : Dir} {h k : EdgeProfile p} {i j : ℤ}
    (hc : o.Covers h i j) (le : k ≤ h) : o.Covers k i j := by
  intro d md
  have t := EdgeProfile.height_mono le d
  have r := hc d (h.height_pos.mp ((k.height_pos.mpr md).trans_le t))
  exact ⟨r.1,t.trans r.2⟩

variable (o : Dir) {ι R S : Type*} [Fintype ι] [DecidableEq ι] [Semiring R] [Semiring S]

/-- The value or inverse of the matrix depending on direction. -/
def mat (o : Dir) (M : MIso ι ι R) : Matrix ι ι R := o.dest M.val M.inv

variable (M : MIso ι ι R)

@[simp] lemma mat_toX : toX.mat M = M.val := rfl
@[simp] lemma mat_toY : toY.mat M = M.inv := rfl
lemma map_mat {F : Type*} [FunLike F R S] [RingHomClass F R S] (f : F) :
    (o.mat M).map f = o.mat (M.map f) := by cases o <;> rfl

end P4.Disk.Dir

namespace P3.EdgeProfile

open P4.Disk

variable {p : Nat.Primes} (h k : EdgeProfile p)

/-- The X-map on meromorphic elements. -/
def xMer : Mer p →+* h.Laurent :=
  Mer.lift (h.toLaurent.comp h.x).toRingHom fun j =>
    h.isUnitL_x (d_reduction_ne_zero p j)

/-- The Y-map on meromorphic elements. -/
def yMer : Mer p →+* h.Laurent :=
  Mer.lift (h.toLaurent.comp h.y).toRingHom fun j =>
    h.isUnitL_y (d_reduction_ne_zero p j)

lemma xMer_of (a : AInf p) : h.xMer (Mer.of p a) = h.toLaurent (h.x a) :=
  Mer.lift_of _ _ _

lemma yMer_of (a : AInf p) : h.yMer (Mer.of p a) = h.toLaurent (h.y a) :=
  Mer.lift_of _ _ _

lemma xMer_algebraMap (a : ℤ_[p]) : h.xMer (algebraMap _ _ a) = algebraMap _ _ a := by
  change h.xMer (Mer.of p (algebraMap _ _ a)) = _
  rw [xMer_of, AlgHom.commutes, AlgHom.commutes]

lemma yMer_algebraMap (a : ℤ_[p]) : h.yMer (algebraMap _ _ a) = algebraMap _ _ a := by
  change h.yMer (Mer.of p (algebraMap _ _ a)) = _
  rw [yMer_of, AlgHom.commutes, AlgHom.commutes]

@[simp] lemma resL_xMer (le : k ≤ h) (a : Mer p) : h.resL k le (h.xMer a) = k.xMer a := by
  have e : (h.resL k le).toRingHom.comp h.xMer = k.xMer := Mer.ringHom_ext fun _ => by
    rw [RingHom.comp_apply, xMer_of, xMer_of]
    exact (h.resL_toLaurent ..).trans (congrArg _ (h.res_x ..))
  exact RingHom.congr_fun e _

@[simp] lemma resL_yMer (le : k ≤ h) (a : Mer p) : h.resL k le (h.yMer a) = k.yMer a := by
  have e : (h.resL k le).toRingHom.comp h.yMer = k.yMer := Mer.ringHom_ext fun _ => by
    rw [RingHom.comp_apply, yMer_of, yMer_of]
    exact (h.resL_toLaurent ..).trans (congrArg _ (h.res_y ..))
  exact RingHom.congr_fun e _

end P3.EdgeProfile

namespace P4.MatRep

open Disk

variable {p : Nat.Primes} {ι : Type} [Fintype ι] [DecidableEq ι]
  (X : LocalRep p ι) (h k : EdgeProfile p) (o : Dir)

/-- Coefficients of action matrices as continuous functions. -/
def contAct (o : Dir) : Matrix ι ι C(WeilGroup p, ℤ_[p]) :=
  Matrix.of fun i j => ⟨fun g => o.mat (X.actIso (WeilGroup.gal g)) i j, by
    cases o
    · exact (X.continuous_act.comp WeilGroup.gal.continuous).matrix_elem ..
    · exact (X.continuous_act.comp WeilGroup.gal.continuous.inv).matrix_elem ..⟩

lemma contAct_apply (i j : ι) (g : WeilGroup p) :
    X.contAct o i j g = o.mat (X.actIso (WeilGroup.gal g)) i j := rfl

lemma contAct_mul : X.contAct o * X.contAct o.rev = 1 := by
  refine Matrix.ext fun i j => ContinuousMap.ext fun g => ?_
  let f := ContinuousMap.evalAlgHom ℤ_[p] ℤ_[p] g
  suffices (X.contAct o * X.contAct o.rev).map f =
      (1 : Matrix ι ι C(WeilGroup p, ℤ_[p])).map f by exact congrArg (· i j) this
  rw [Matrix.map_mul, Matrix.map_one _ (map_zero f) (map_one f)]
  cases o
  · exact (X.actIso _).val_inv
  · exact (X.actIso _).inv_val

/-- Masked action of the variable Galois label. -/
def maskAct : MIso ι ι h.Laurent :=
  (⟨_, _, X.contAct_mul .toX, X.contAct_mul .toY⟩ :
    MIso ι ι C(WeilGroup p, ℤ_[p])).map h.maskCont

lemma mat_maskAct : o.mat (X.maskAct h) = (X.contAct o).map h.maskCont := by cases o <;> rfl

lemma val_maskAct : (X.maskAct h).val = (X.contAct .toX).map h.maskCont := rfl
lemma inv_maskAct : (X.maskAct h).inv = (X.contAct .toY).map h.maskCont := rfl

@[simp] lemma resL_maskAct (le : k ≤ h) :
    (X.maskAct h).map (h.resL k le) = X.maskAct k :=
  MIso.ext (Matrix.ext fun _ _ => h.resL_maskCont ..)

lemma maskAct_mod (i j : ι) (n : ℕ) (a : ℤ_[p])
    (hc : ∀ g ∈ h.support, (p : ℤ_[p]) ^ n ∣ o.mat (X.actIso (WeilGroup.gal g)) i j - a) :
    (p : h.Laurent) ^ n ∣ o.mat (X.maskAct h) i j - algebraMap _ _ a := by
  rw [mat_maskAct]
  exact h.maskCont_mod_const _ _ _ hc

variable (B C : MIso ι ι (Mer p))

/-- The Laurent transport in frame coordinates, from Y-frame C to X-frame B. -/
def transport (B C : MIso ι ι (Mer p)) : MIso ι ι h.Laurent :=
  (B.map h.xMer).symm * X.maskAct h * C.map h.yMer

lemma mat_transport :
    o.mat (X.transport h B C) =
      (o.dest (B.map h.xMer) (C.map h.yMer)).inv * o.mat (X.maskAct h) *
      (o.src (B.map h.xMer) (C.map h.yMer)).val := by
  cases o
  · rfl
  · rw [Matrix.mul_assoc]; rfl

@[simp] lemma resL_transport (le : k ≤ h) :
    (X.transport h B C).map (h.resL k le) = X.transport k B C := by
  simp only [transport, MIso.map_mul, MIso.map_symm, resL_maskAct]
  have bx : (B.map h.xMer).map (h.resL k le) = B.map k.xMer :=
    MIso.ext (Matrix.ext fun _ _ => h.resL_xMer ..)
  have cy : (C.map h.yMer).map (h.resL k le) = C.map k.yMer :=
    MIso.ext (Matrix.ext fun _ _ => h.resL_yMer ..)
  rw [bx, cy]

/-- An integral presentation of a multiple of the transport matrix. -/
def IsClear (X : LocalRep p ι) (h : EdgeProfile p) (o : Dir)
    (B C : MIso ι ι (Mer p)) (w : h.R) (T : Matrix ι ι h.R) : Prop :=
  T.map h.toLaurent = h.toLaurent w • o.mat (X.transport h B C)

namespace IsClear
variable {X h k o B C} {w w' : h.R} {T T' : Matrix ι ι h.R}

lemma map (ht : X.IsClear h o B C w T) :
    T.map h.toLaurent = h.toLaurent w • o.mat (X.transport h B C) := ht

lemma unique (ht : X.IsClear h o B C w T) (ht' : X.IsClear h o B C w T') :
    T = T' :=
  Matrix.map_injective h.toLaurent_injective (ht.map.trans ht'.map.symm)

lemma smul (ht : X.IsClear h o B C w T) (a : h.R) :
    X.IsClear h o B C (a * w) (a • T) := by
  unfold IsClear
  rw [map_mul, mul_smul, ← ht.map]
  exact Matrix.ext fun _ _ => map_mul h.toLaurent ..

lemma cross (ht : X.IsClear h o B C w T) (ht' : X.IsClear h o B C w' T') :
    w' • T = w • T' :=
  (ht.smul _).unique (by rw [mul_comm]; exact ht'.smul _)

lemma res (ht : X.IsClear h o B C w T) (le : k ≤ h) :
    X.IsClear k o B C (h.res k le w) (T.map (h.res k le)) := by
  unfold IsClear
  rw [← resL_transport X h k B C le, ← Dir.map_mat]
  ext i j
  simp only [Matrix.map_apply, Matrix.smul_apply, smul_eq_mul,
    ← h.resL_toLaurent k le, ← map_mul]
  exact congrArg _ (congrArg (· i j) ht.map)

end IsClear

/-- A valid uniform bound in the case of profiles supported on a single degree.
The variable `c` is the factor by which to multiply the profile height to get
the pole bound; in the crystalline case there isn't any pole. -/
def SingleBound (X : LocalRep p ι) (c : ℝ) : Prop :=
  ∀ (h : EdgeProfile p) (o : Dir) {i j d : ℤ} {B C : MIso ι ι (Mer p)} {m : ℕ},
    X.DRWeights 0 m → X.IsFrame i B → X.IsFrame j C →
    o.Covers h i j → h.OnDegree d →
    ∀ r : ℚ≥0, (c * h.height d < r ∨ X.IsCris) →
    ∃ T, X.IsClear h o B C (h.x (AInf.zPow p r)) T

def boundSet (X : LocalRep p ι) : Set ℝ := {c | 0 ≤ c ∧ X.SingleBound c}

variable (X : LocalRep p ι)

lemma bddBelow_boundSet : BddBelow X.boundSet := ⟨0, fun _ hx ↦ hx.1⟩

lemma boundSet_nonneg : 0 ≤ sInf X.boundSet := Real.sInf_nonneg fun _ hx ↦ hx.1

lemma boundSet_cris (hc : X.IsCris) : sInf X.boundSet = 0 := by
  rcases X.boundSet.eq_empty_or_nonempty with e|⟨c, _, hb⟩
  · rw [e, Real.sInf_empty]
  refine le_antisymm (csInf_le X.bddBelow_boundSet ⟨le_rfl, ?_⟩) X.boundSet_nonneg
  intro h o i j d B C m hw hB hC hk hd r _
  exact hb h o hw hB hC hk hd r (.inr hc)

lemma singleBound_inf (hne : X.boundSet.Nonempty) : X.SingleBound (sInf X.boundSet) := by
  intro h o i j d B C m hw hB hC hk hd r hr
  obtain ⟨c, hc⟩ := hne
  cases hr with
  | inr cr => exact hc.2 h o hw hB hC hk hd r (.inr cr)
  | inl lt =>
    rcases (h.height_nonneg d).eq_or_lt with e | pos
    · exact hc.2 h o hw hB hC hk hd r (.inl (by rwa [← e, mul_zero] at lt ⊢))
    obtain ⟨b,hb,hlt⟩ := (csInf_lt_iff X.bddBelow_boundSet ⟨_, hc⟩).mp ((lt_div_iff₀ pos).mpr lt)
    exact hb.2 h o hw hB hC hk hd r (.inl ((lt_div_iff₀ pos).mp hlt))

/-- The choice used in `OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.MatRep.Fee`. -/
def edgeFeePack (X : LocalRep p ι) : {c : ℝ // 0 ≤ c ∧ (X.IsCris → c = 0)} :=
  ⟨sInf X.boundSet, X.boundSet_nonneg, X.boundSet_cris⟩

end P4.MatRep
end OAI.NumberTheory.BirchSwinnertonDyer.BSD
