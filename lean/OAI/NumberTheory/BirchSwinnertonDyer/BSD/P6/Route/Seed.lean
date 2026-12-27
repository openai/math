module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Aim
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.PrefixStatic
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.PMor.Absorb
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Tilt
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.MomentBasic


@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Route

open CategoryTheory BSD.Bound BSD.P3.Vol

variable {C : Type*} [Category C] [Preadditive C] [Linear ℝ C] [CostCat C] [CostLinear ℝ C]
variable {W : C}

open BSD.SharedCat

variable {b : PBase W Unit}
section
variable {X Y : PCat b}

/-- Raw matrix at a point (before rescaling). -/
def pointMat (f : X ⟶ Y) : RMat W (X.l ()) (Y.l ()) :=
  fun i j => f.mat () i j

lemma pointMat_supported (f : X ⟶ Y) (i j) :
    pointMat f i j ∈ Formal.support (b.S ()) :=
  f.supported () i j

variable {f : X ⟶ Y}

private lemma convert_decay {a : ℝ} {d} (hf : f.mat.Decay b a d)
    {k : ℕ} {c : ℝ} (hc : 0 < c)
    (hd : ∀ i j, c * RMat.gap (X.l ()) (Y.l ()) k i j ≤ d ⟨(), i, j⟩) :
    (pointMat f).Decay a (RMat.gap _ _ k) := by
  obtain ⟨K, hK, _, h⟩ := hf
  have hp : 0 < K * b.rate () := mul_pos (zero_lt_one.trans_le hK) (b.rate_pos ())
  let e (p : (Y.l ()) × (X.l ())) : PCoord Y.l X.l := ⟨(), p.1, p.2⟩
  have he : Poly (RMat.size _ _) (fun p => PCoord.param b.u (e p)) :=
    ((Poly.const _ |b.u ()|).add (RMat.moderate_dx (X.l ()) (Y.l ())).ell).add (RMat.moderate_dy ..).ell
  refine Decays.of_pm (b := K * b.roof ()) (fun _ => RMat.gap_nonneg ..)
    (show 0 < c / (K * b.rate ()) by positivity)
    (((PMWeight.reindex h e).mono he).of_le (fun p => ?_))
  dsimp only [e]
  rw [neg_mul,div_mul_eq_mul_div,←neg_div]
  exact div_le_div_of_nonneg_right (neg_le_neg (hd ..)) hp.le

lemma pointMat_gap (hf : Forward f) :
    (pointMat f).Decay 0 (RMat.gap _ _ 1) := by
  apply convert_decay hf zero_lt_one
  intro i j
  rw [one_mul,RMat.gap, one_mul]
  exact le_rfl

lemma pointMat_del {a : ℝ} (hf : Del a f) {k : ℕ} (hk : (k : ℝ) < Real.exp a) :
    (pointMat f).Decay a (RMat.gap _ _ k) := by
  have h : Real.exp (-a) * k < 1 := by
    rwa [Real.exp_neg,inv_mul_lt_iff₀ (Real.exp_pos _),mul_one]
  apply convert_decay (PCat.del_def.mp hf) (sub_pos.mpr h)
  intro i j
  simp only [PMatrix.drop, PCoord.dx, PCoord.dy, RMat.gap]
  split
  · rename_i h'
    apply le_max_of_le_left
    have hi : ((Y.l ()).d i : ℝ) ≤ k * ((X.l ()).d j : ℝ) := by exact_mod_cast h'.le
    linarith [mul_le_mul_of_nonneg_left hi (Real.exp_pos (-a)).le]
  · rw [mul_zero]; exact le_max_right ..

lemma pointMat_strong (hf : Del 10 f) :
    (pointMat f).Decay 10 (RMat.gap _ _ 100) :=
  pointMat_del hf <| calc
    ((100:ℕ) : ℝ) < 2 ^ 10 := by norm_num
    _ ≤ Real.exp 1 ^ 10 :=
      pow_le_pow_left₀ (by norm_num) (by linarith [Real.add_one_le_exp 1]) _
    _ = _ := by rw [← Real.exp_nat_mul]; norm_num

variable {s t : Slope}

/-- Tilt exists as a regular operator. -/
def Fit (s t : Slope) (f : X ⟶ Y) : Prop :=
  ((pointMat f).tilt ((X.l ()).level s) ((Y.l ()).level t)).Regular

namespace Fit

def rm (hf : Fit s t f) : RM W (X.l ()) (Y.l ()) := ⟨_,hf⟩

lemma apply (hf : Fit s t f) (i j) :
    hf.rm i j =
      Real.exp (s * Real.sqrt ((X.l ()).d j) - t * Real.sqrt ((Y.l ()).d i)) •
        f.mat () i j := by
  simp [rm, pointMat, RMat.tilt, RList.level, neg_mul, sub_eq_add_neg, add_comm]

lemma supported (hf : Fit s t f) : hf.rm.Supported (b.S ()) := by
  intro i j n
  rw [hf.apply]
  exact (b.S ()).toSubmodule.smul_mem _ (f.supported () i j n)

lemma deep (hd : Del 10 f) (s t : Slope) : Fit s t f :=
  (((pointMat_strong hd).tilt_strong s.prop.2 t.prop.1).of_le (fun _ _ =>
    le_add_of_nonneg_of_le (RMat.gap_nonneg ..) (RMat.band_le ..))).relax (by norm_num)

lemma flat (hf : Fit s t f) (hd : Del 10 f) : hf.rm.Flat :=
  ⟨10, by norm_num, ((pointMat_strong hd).tilt_strong s.prop.2 t.prop.1).of_le
    (fun _ _ => le_add_of_nonneg_left (RMat.gap_nonneg ..))⟩

lemma rise (hf : Forward f) (h : s < t) : Fit s t f :=
  ((pointMat_gap hf).tilt_up s.prop.1 t.prop.2 h).of_le (fun _ _ =>
    le_add_of_nonneg_of_le (RMat.gap_nonneg ..) (RMat.band_le ..))

variable {g : X ⟶ Y} {Z : PCat b} {h : Y ⟶ Z} {u : Slope}

lemma congr (hf : Fit s t f) (hg : Fit s t g) (e : f = g) : hf.rm = hg.rm := by
  cases e; rfl

lemma zero : Fit s t (0 : X ⟶ Y) := by
  change ((0 : RMat _ _ _).tilt _ _).Regular
  rw [RMat.zero_tilt]
  exact .zero

lemma add (hf : Fit s t f) (hg : Fit s t g) : Fit s t (f+g) := by
  change ((pointMat f + pointMat g).tilt _ _).Regular
  rw [RMat.add_tilt]
  exact .add hf hg

lemma sub (hf : Fit s t f) (hg : Fit s t g) : Fit s t (f-g) := by
  change ((pointMat f - pointMat g).tilt _ _).Regular
  rw [RMat.sub_tilt]
  exact .sub hf hg

lemma comp (hf : Fit s t f) (hh : Fit t u h) : Fit s u (f ≫ h) := by
  change ((pointMat h * pointMat f).tilt _ _).Regular
  rw [RMat.mul_tilt]
  exact .mul hh hf

lemma zero_rm : (zero : Fit s t (0 : X ⟶ Y)).rm = 0 :=
  RM.mat_injective (RMat.zero_tilt ..)

lemma add_rm (hf : Fit s t f) (hg : Fit s t g) : (hf.add hg).rm = hf.rm + hg.rm :=
  RM.mat_injective (RMat.add_tilt ..)

lemma sub_rm (hf : Fit s t f) (hg : Fit s t g) : (hf.sub hg).rm = hf.rm - hg.rm :=
  RM.mat_injective (RMat.sub_tilt ..)

lemma comp_rm (hf : Fit s t f) (hh : Fit t u h) : (hf.comp hh).rm = hh.rm * hf.rm :=
  RM.mat_injective (RMat.mul_tilt ..)

end Fit

/-- Static plus positive delay. -/
def Bright (f : X ⟶ Y) : Prop :=
  ∃ g h : X ⟶ Y, g.Static ∧ (∃ a : ℝ, 0 < a ∧ Del a h) ∧ g + h = f

lemma Bright.shining (hf : Bright f) (fw : Forward f) (st : s < t) :
    (Fit.rise fw st).rm.Shining := by
  obtain ⟨g,h,hg,⟨a,ha,hd⟩,rfl⟩ := hf
  have fh := Forward.of_del ha hd
  have fg : Forward g := by simpa using fw.sub fh
  refine ⟨(Fit.rise fg st).rm, (Fit.rise fh st).rm, ?_, ?_, ⟨a, ha, ?_⟩, (Fit.add_rm ..).symm⟩
  · intro i j n
    rw [Fit.apply, hg]
    simp
    rfl
  · exact ((pointMat_gap fg).tilt_up s.prop.1 t.prop.2 st).of_le
      (fun _ _ => le_add_of_nonneg_left (RMat.gap_nonneg ..))
  · have hk : ((1:ℕ) : ℝ) < Real.exp a := by simpa using ha
    exact ((pointMat_del hd hk).tilt_up s.prop.1 t.prop.2 st).of_le
      (fun _ _ => le_add_of_nonneg_left (RMat.gap_nonneg ..))

lemma forward_of_ten (hd : Del 10 f) : Forward f :=
  .of_del (by norm_num) hd

end
variable {k : ℤ}

/-- Data giving a target. -/
structure Seed (A : CochainComplex (PCat b) ℤ) (p : PMor k A A) : Prop where
  forward : ∀ i j, Forward (A.d i j)
  bright (i) : Bright (A.d i (i+1))
  bounded : RList.Bounded (fun i => (A.X i).l ())
  delayed : p.Delayed 10
  idem : PMor.DelEq 10 (p.comp p) p

namespace Seed

variable {A : CochainComplex (PCat b) ℤ} {p : PMor k A A} (X : Seed A p)

include X
lemma forward_p (i) : Forward (p.f i) :=
  forward_of_ten (X.delayed i)

def homotopy : (p.comp p).Homotopy p := X.idem.choose

lemma forward_h (i j) (h : i + -1 = j) :
    Forward (X.homotopy.h.v i j h) :=
  forward_of_ten (X.idem.choose_spec ..)

lemma fit_d (i) : Fit (ramp 0 i) (ramp 0 (i+1)) (A.d i (i+1)) :=
  .rise (X.forward _ _) (ramp_strictMono _ (by omega))

lemma fit_P (i) : Fit (ramp 0 i) (ramp 0 i) (p.f i) :=
  .deep (X.delayed i) _ _

lemma fit_H (i) : Fit (ramp 0 (i+1)) (ramp 0 i) (X.homotopy.h.v (i+1) i (by omega)) :=
  .deep (X.idem.choose_spec ..) _ _

def d (i) := (X.fit_d i).rm

def P (i) := (X.fit_P i).rm

def H (i) := (X.fit_H i).rm

lemma zero (i) : X.d (i+1) * X.d i = 0 := by
  unfold d
  rw [← Fit.comp_rm, ← Fit.zero_rm]
  exact Fit.congr _ _ (A.d_comp_d ..)

lemma comm (i) (hi : i ≤ k) :
    X.P (i+1) * X.d i = X.d i * X.P i := by
  unfold P d
  rw [← Fit.comp_rm, ← Fit.comp_rm]
  exact Fit.congr _ _ (p.comm _ _ hi).symm

lemma flat (i) : (X.P i).Flat :=
  Fit.flat _ (X.delayed i)

lemma boundary (i) (hi : i+1 ≤ k) :
    X.P (i+1) * X.P (i+1) - X.P (i+1) =
      X.d i * X.H i + X.H (i+1) * X.d (i+1) := by
  unfold P d H
  rw [← Fit.comp_rm, ← Fit.comp_rm, ← Fit.comp_rm,
    ← Fit.sub_rm, ← Fit.add_rm]
  apply Fit.congr
  rw [X.homotopy.comm _ _ _ _ _ hi, PMor.comp_f]

/-- Target through any degree ≤ k. -/
@[instance_reducible] def aim (m : ℤ) (hm : m ≤ k) : Aim W m where
  l i := (A.X i).l ()
  bounded := X.bounded
  d := X.d
  P := X.P
  H := X.H
  zero := X.zero
  comm i hi := X.comm i (hi.trans hm)
  idem i hi := X.boundary i (hi.trans hm)
  shining_d i := (X.bright i).shining (X.forward ..) (ramp_strictMono _ (by omega))
  flat_P := X.flat
  flat_H i := Fit.flat _ (X.idem.choose_spec ..)

lemma supported_aim (m : ℤ) (hm : m ≤ k) :
    (X.aim m hm).Supported (b.S ()) :=
  ⟨fun i => (X.fit_d i).supported,
    fun i => (X.fit_P i).supported, fun i => (X.fit_H i).supported⟩

abbrev target (i : ℤ) (hi : i+1 ≤ k) : Target W :=
  (X.aim k le_rfl).target i hi

lemma supported (i : ℤ) (hi : i+1 ≤ k) :
    (X.target i hi).Supported (b.S ()) :=
  (X.supported_aim _ le_rfl).target i hi

end Seed
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Route
