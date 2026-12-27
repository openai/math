module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Seed.Flint
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Sense.EffectBound
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.WInt
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Disk.Mer.Scalar
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.MatRep.FrameRules
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.MatRep.WeightsOps
import OAI.NumberTheory.BirchSwinnertonDyer.Simple


@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Seed

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open Common.Hodge
open P3 (WInt)

local notation "G" => GalAbs ℚ

/-- Row equivalence. -/
def Together {R : Type*} [Semigroup R] (x y : R) : Prop :=
  (∃ a, a * x = y) ∧ (∃ b, b * y = x)


namespace Frame

open P3 Disk

variable {p : Nat.Primes} {ι : Type} [Fintype ι] [DecidableEq ι]

abbrev Global (p : Nat.Primes) (ι : Type) [Fintype ι] [DecidableEq ι] :=
  MatRep ℤ_[p] (GalAbs ℚ) ι

variable (T : Global p ι) (q : ℤ)

abbrev loc (p : Nat.Primes) := (ratPlace p).loc

abbrev weight : Prop := (T.res (loc p)).DRWeights 0 1
abbrev basis : MIso ι ι (Mer p) := (T.res (loc p)).frame q


def twist (δ : Gp p) : AInf p →+* AInf p :=
  MulSemiringAction.toRingHom _ _ δ


/-- Étale-to-frame matrix, at a phase represented by g, in A_inf. -/
def native (g : G) : Matrix ι ι (AInf p) :=
  (basis T q).inv.descend (Mer.of p) *
    (T.act g⁻¹).map (algebraMap _ _)

/-- Étale-to-frame matrix mod p^n. -/
def nativeMod (n : ℕ) (g : G) : Matrix ι ι (WInt p n) :=
  (native T q g).map (WInt.map p n)

theorem map_native (g : G) (hw : weight T) :
    (native T q g).map (Mer.of p) =
      (basis T q).inv * (T.act g⁻¹).map (algebraMap _ _) := by
  have h : (basis T q).inv.Descends (Mer.of p) := (hw.isDR.isFrame q).inv_descends hw
  rw [native, Matrix.map_mul, h.map_descend]
  rfl

private lemma lc_pi {X : Type*} [TopologicalSpace X] {ι : Type*} [Finite ι]
    {Y : ι → Type*} (f : (j : ι) → X → Y j) (hf : ∀ j, IsLocallyConstant (f j)) :
    IsLocallyConstant fun x j => f j x := by
  rw [IsLocallyConstant.iff_eventually_eq]
  intro x
  filter_upwards [Filter.eventually_all.mpr (fun j => (hf j).eventually_eq x)] with y hy
  exact funext hy

theorem lc_nativeMod (n : ℕ) : IsLocallyConstant (nativeMod T q n) := by
  let R := WInt p n
  let M := ((basis T q).inv.descend (Mer.of p)).map (WInt.map p n)
  have h : IsLocallyConstant fun g i j => algebraMap _ R (T.act g⁻¹ i j) :=
    lc_pi (fun i g j => algebraMap _ R (T.act g⁻¹ i j)) fun i =>
      lc_pi (fun j g => algebraMap _ R (T.act g⁻¹ i j)) fun j =>
        (WInt.lc_algebraMap _ _).comp_continuous
          ((T.continuous_act.matrix_elem i j).comp continuous_inv)
  have e : nativeMod T q n = (fun f => M * Matrix.of f) ∘
      (fun g i j => algebraMap _ R (T.act g⁻¹ i j)) := by
    funext g
    rw [nativeMod, native, Matrix.map_mul,
      Function.comp_apply]
    congr 1
    ext i j
    exact (IsScalarTower.algebraMap_apply ℤ_[p] (AInf p) R _).symm
  rw [e]
  exact h.comp _

/-- Compatibility at a single Galois argument. -/
theorem ι_nativeMod (n : ℕ) (g : G) (hw : weight T) :
    (nativeMod T q n g).map WLoc.ι =
      ((basis T q).map (Mer.toWLoc p n)).inv *
        (T.act g⁻¹).map (algebraMap _ _) := by
  have h : (nativeMod T q n g).map WLoc.ι =
      ((native T q g).map (Mer.of p)).map (Mer.toWLoc p n) := by
    ext i j
    simp [nativeMod, WLoc.ι_map]
  rw [h, map_native T q g hw, Matrix.map_mul]
  congr 1
  ext i j
  exact (Mer.toWLoc_of p n (algebraMap _ _ _)).trans
    (IsScalarTower.algebraMap_apply ℤ_[p] (AInf p) _ _).symm

lemma continuous_gal :
    Continuous (fun g => (T.act g).map (algebraMap _ (AInf p))) :=
  continuous_matrix fun i j =>
    (continuous_algebraMap ..).comp (T.continuous_act.matrix_elem i j)

lemma continuous_native : Continuous (native T q) :=
  continuous_const.matrix_mul ((continuous_gal T).comp continuous_inv)


lemma native_clear (hw : weight T) :
    ∃ C, Continuous C ∧ ∀ g,
      native T q g * C g = Matrix.scalar ι (AInf.d p q) ∧
      C g * native T q g = Matrix.scalar ι (AInf.d p q) := by
  have h : ((Mer.of p (AInf.d p q)) • (basis T q).val).Descends (Mer.of p) := by
    simpa only [zpow_one, Mer.val_dUnit] using (hw.isDR.isFrame q).upper hw
  obtain ⟨X, hX⟩ := h
  refine ⟨fun g => (T.act g).map (algebraMap _ _) * X,
    (continuous_gal T).matrix_mul continuous_const,fun g => ?_⟩
  have hd : (Matrix.scalar ι (AInf.d p q)).map (Mer.of p) =
      (Mer.of p (AInf.d p q)) • (1 : Matrix ι ι (Mer p)) := by
    ext i j; by_cases hij : i = j <;> simp [hij,Matrix.scalar_apply]
  have he : ((T.act g).map (algebraMap _ _)).map (Mer.of p) =
      (T.act g).map (algebraMap _ _) := rfl
  constructor
  · refine Matrix.map_injective (Mer.of_injective p) ?_
    dsimp only
    rw [hd, Matrix.map_mul, map_native T q g hw, Matrix.map_mul, he,
    mul_assoc, ← mul_assoc ((T.act g⁻¹).map _),
    ← Matrix.map_mul, ← map_mul, inv_mul_cancel, map_one,
    Matrix.map_one _ (map_zero _) (map_one _), one_mul, hX, Matrix.mul_smul,
    MIso.inv_val]
  · refine Matrix.map_injective (Mer.of_injective p) ?_
    dsimp only
    rw [hd, Matrix.map_mul, map_native T q g hw, Matrix.map_mul, he,hX,mul_assoc,
      Matrix.smul_mul,MIso.val_inv_mul,Matrix.mul_smul,← Matrix.map_mul,
      ← map_mul,mul_inv_cancel,map_one,Matrix.map_one _ (map_zero _) (map_one _)]

private lemma together_of_same {A B : Type*} [CommRing A] [CommRing B]
    (i : A →+* B) (hi : Function.Injective i)
    {P Q : MIso ι ι B} (h : P.SameLattice i Q)
    (W : Matrix ι ι B) {X Y : Matrix ι ι A}
    (hx : X.map i = P.inv * W) (hy : Y.map i = Q.inv * W) :
    Together X Y := by
  obtain ⟨a, ha⟩ := h.symm.val
  obtain ⟨b, hb⟩ := h.val
  refine ⟨⟨a, Matrix.map_injective hi ?_⟩, ⟨b, Matrix.map_injective hi ?_⟩⟩
  · dsimp only
    rw [Matrix.map_mul, hx, hy, ha, mul_assoc, MIso.val_inv_mul]
  · dsimp only
    rw [Matrix.map_mul, hx, hy, hb, mul_assoc, MIso.val_inv_mul]

private lemma fixZ {p : Nat.Primes} (δ : Gp p) (x : ℤ_[p]) :
    δ • algebraMap _ (AInf p) x = algebraMap _ (AInf p) x := by
  let z : ZMod p →+* TiltInt p := ZMod.castHom (dvd_refl _) _
  apply AInf.toWitt.injective
  rw [AInf.toWitt_smul, AInf.algebraMap_apply]
  have e : AInf.toWitt (AInf.padicMap x) = WittVector.map z (WittVector.fromPadicInt p x) :=
    AInf.toWitt.apply_symm_apply _
  rw [e]
  ext n : 1
  rw [WittVector.map_coeff, WittVector.map_coeff]
  exact DFunLike.congr_fun (Subsingleton.elim
    ((MulSemiringAction.toRingHom _ _ δ).comp z) z) _

lemma native_invariance (g : G) (hw : weight T) (δ : Gp p) :
    Together (native T q g) ((native T q (g * loc p δ)).map (twist δ)) := by
  let X := T.res (loc p)
  let B := basis T q
  let j := algebraMap ℤ_[p] (Mer p)
  let l := loc p δ
  let B' := ((X.actIso δ).map j) * B.map (Mer.gal δ)
  have hB : X.IsFrame q B := hw.isDR.isFrame q
  have hB' : X.IsFrame q B' := hB.gal _
  refine together_of_same (Mer.of p) (Mer.of_injective p) (hB.sameLattice hB')
    _ (map_native T q g hw) ?_
  have twist_mer (M : Matrix ι ι (AInf p)) :
      (M.map (twist δ)).map (Mer.of p) = (M.map (Mer.of p)).map (Mer.gal δ) :=
    Matrix.ext fun i k => (Mer.gal_of δ _).symm
  have fix_mer (M : Matrix ι ι ℤ_[p]) :
      (M.map j).map (Mer.gal δ) = M.map j :=
    Matrix.ext fun i k => (Mer.gal_of δ (algebraMap _ _ (M i k))).trans
      (congrArg _ (fixZ δ _))
  have r : B'.inv =
      B.inv.map (Mer.gal δ) * (T.act l⁻¹).map j := by
    simp only [B', MIso.inv_mul, MIso.inv_map, MatRep.inv_actIso]
    congr 1
    change (T.act (loc p (δ⁻¹))).map j = _
    rw [map_inv]
  rw [twist_mer, map_native T q _ hw, Matrix.map_mul, fix_mer,
    mul_inv_rev, map_mul, Matrix.map_mul, r, mul_assoc]



end Frame
open Sense Sense.Knee P3 Phase _root_.MeasureTheory MeasureTheory SimpleFunc
open scoped NNRat

abbrev Kit (p : Nat.Primes) := Bool → PlaceForm p

namespace Kit

variable {p : Nat.Primes} (c : ℝ)

/-- Time prefix for the first cutoff frequency. -/
def stop : Stamp p :=
  ⟨hinge p c * period p - c,sub_nonneg.mpr (hinge_spec p c).1,
    by linarith [(hinge_spec p c).2]⟩

def turn : Skin p := cap p (stop (p := p) c)

def test (θ : Phase p) := decide (¬θ.time ≤ hinge p c * period p - c)

def piece (b : Bool) : Skin p := cond b (turn c)ᶜ (turn c)

def sum (s : Sample p) (f : Kit p) : Mist p :=
  coin (piece c false) * s.take (f false) + coin (piece c true) * s.take (f true)


def atPlace (b : Bool) (w : PhasePlace p) : Kit p →+* AInf p where
  toFun f := f b w
  map_add' _ _ := rfl
  map_mul' _ _ := rfl
  map_one' := rfl
  map_zero' := rfl

def value (s : Sample p) (θ : Phase p) : Kit p →+* AInf p :=
  (Frame.twist (s θ).adjust⁻¹).comp (atPlace (test c θ) (s θ).place)

lemma sum_eq (s : Sample p) (f θ) : sum c s f θ = value c s θ f := by
  simp only [sum,piece,Bool.cond_false,Bool.cond_true,SimpleFunc.add_apply,SimpleFunc.mul_apply,coin_apply]
  by_cases h : θ ∈ (turn c).1
  · rw [ite_eq_left h, ite_eq_right (fun e => e h),one_mul,zero_mul,add_zero]
    rw [value,show test c θ = false from decide_eq_false (not_not.mpr h)]
    rfl
  · rw [ite_eq_right h,ite_eq_left (show θ ∈ ((turn c)ᶜ).1 from h),one_mul,zero_mul,zero_add]
    rw [value,show test c θ = true from decide_eq_true h]
    rfl

def pick (s : Sample p) : Kit p →+* Mist p where
  toFun := sum c s
  map_one' := by ext θ; simp [sum_eq]
  map_zero' := by ext θ; simp [sum_eq]
  map_add' _ _ := by ext θ; simp [sum_eq]
  map_mul' _ _ := by ext θ; simp [sum_eq]

def both (x : Bool → AInf p) : Kit p := fun b => .const _ (x b)

variable (p)
def z (r : ℚ≥0) : Kit p := both fun _ => AInf.zPow p r

def d : Kit p := both fun b => AInf.d p (q p c b)
variable {p}

lemma pick_z (s : Sample p) (r) : pick c s (z p r) = s.coal r := by
  ext θ
  exact sum_eq c s _ _

end Kit


lemma cast_scalar {A B : Type*} [Semiring A] [Semiring B] (f : A →+* B)
    (ι : Type*) [Fintype ι] [DecidableEq ι] (a) :
    (Matrix.scalar ι a).map f = Matrix.scalar ι (f a) := by
  ext i j
  by_cases h : i = j <;> simp [Matrix.scalar_apply,h]


namespace Frame

open Kit Filter Sample
variable {p : Nat.Primes} {ι : Type} [Fintype ι] [DecidableEq ι]
variable (T : Global p ι) (c : ℝ)

def pack (C : Bool → GalAbs ℚ → Matrix ι ι (AInf p)) (h : ∀ b, Continuous (C b)) :
    Matrix ι ι (Kit p) :=
  Matrix.of fun i j b => ⟨fun w => C b w.transport i j,
    ((h b).matrix_elem i j).comp PhasePlace.continuous_transport⟩

/-- Etale-to-frame in place form. -/
def N : Matrix ι ι (Kit p) :=
  pack (fun b => native T (q p c b)) (fun _ => continuous_native T _)

omit [Fintype ι] [DecidableEq ι] in
private lemma kit_ext {X Y : Matrix ι ι (Kit p)} (e : ∀ b w,
    X.map (atPlace b w) = Y.map (atPlace b w)) :
    X = Y := by
  ext i j b w
  exact congrArg (fun M => M i j) (e b w)


lemma N_clear (hw : weight T) : ∃ C,
    N T c * C = Matrix.scalar ι (d p c) ∧ C * N T c = Matrix.scalar ι (d p c) := by
  choose C h e using fun b => native_clear T (q p c b) hw
  refine ⟨pack C h,kit_ext (fun b w => ?_),kit_ext (fun b w => ?_)⟩
  · rw [Matrix.map_mul,cast_scalar]; exact (e b w.transport).1
  · rw [Matrix.map_mul,cast_scalar]; exact (e b w.transport).2

def song (s : Sample p) : Matrix ι ι (Mist p) :=
  (N T c).map (pick c s)

def Tuned (n : ℕ) (M : Matrix ι ι (Mist p)) : Prop :=
  ∀ θ, Together (nativeMod T (freq p c θ) n θ.rep.g)
    ((M.map (Mist.red p n)).map (evalRingHom θ))

lemma past (hw : weight T) (n) : ∀ᶠ s in fine p, Tuned T c n (song T c s) := by
  filter_upwards [eventually_all.mpr (fun b =>
    eventually_lc (p := p) (lc_nativeMod T (q p c b) n))] with s hs θ
  let b := test c θ
  rw [show freq p c θ = q p c b from freq_pair ..,← hs]

  have e :
      ((song T c s).map (Mist.red p n)).map (evalRingHom θ) =
      ((native T (q p c b) (s θ).place.transport).map
        (twist (s θ).adjust⁻¹)).map (WInt.map p n) := by
    ext i j
    exact congrArg (WInt.map p n) (sum_eq c s (N T c i j) θ)
  have id : (s θ).rep.g * loc p (s θ).adjust⁻¹ = (s θ).place.transport := by
    rw [map_inv,loc,(s θ).loc_adjust,mul_inv_rev,inv_inv,mul_inv_cancel_left]
  rw [e,← id]
  obtain ⟨⟨x,hx⟩,⟨y,hy⟩⟩ := native_invariance T (q p c b) (s θ).rep.g hw (s θ).adjust⁻¹
  let F := (WInt.map p n).mapMatrix (m := ι)
  exact ⟨⟨F x,(map_mul F ..).symm.trans (congrArg F hx)⟩,
    ⟨F y,(map_mul F ..).symm.trans (congrArg F hy)⟩⟩

end Frame
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Seed
