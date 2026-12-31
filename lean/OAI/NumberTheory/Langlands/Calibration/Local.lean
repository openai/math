module

public import OAI.NumberTheory.Langlands.Calibration.API
public import OAI.NumberTheory.Langlands.Calibration.Wedge
public import OAI.NumberTheory.Langlands.Price.Deformation.DeformationAPI
import OAI.NumberTheory.Langlands.Calibration.Directions
import OAI.NumberTheory.Langlands.Calibration.Two
import OAI.NumberTheory.Langlands.Price.D
import OAI.NumberTheory.Langlands.MassBasic
import OAI.NumberTheory.Langlands.Price.Comparison
import OAI.NumberTheory.Langlands.Price.CompareBasic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# Local flatness

In two real shadow coordinates, having a calibrated reading near a
lit price is governed by a common predicate, locally closed under
addition. To obtain a line germ from a broad probe we make an actual
charge deformation, using both the price deformation theorem and
the wedge.
-/

noncomputable section

namespace OAI.NumberTheory.Langlands.Calibration.Local

open Price

variable {C : TriCat.{0}} {P Q : Price C} {p : ℝ} {x y : C → ℝ}

def X (P : Price C) (U : C) := (P.Z U).re
def Y (P : Price C) (U : C) := -(P.Z U).im

lemma x_eq (P : Price C) (U) : turnIm (-1/2) (P.Z U) = X P U := by
  rw [show (-1/2 : ℝ) = 0-1/2 by ring, turnIm_sub_half, turnRe_zero_left]; rfl

lemma y_eq (P : Price C) (U) : turnIm (-1) (P.Z U) = Y P U := by
  have h := turnIm_add_one (-1) (P.Z U)
  rw [neg_add_cancel, turnIm_zero_left] at h
  unfold Y; linarith

lemma diag (P : Price C) (U) :
    turnIm (-3/4) (P.Z U) = Real.sqrt 2 / 2 * (X P U + Y P U) := by

  unfold X Y turnIm
  rw [Complex.mul_im, ray_re, ray_im,
    show Real.pi * -(-3/4) = Real.pi - Real.pi/4 by ring,
    Real.cos_pi_sub, Real.sin_pi_sub, Real.cos_pi_div_four, Real.sin_pi_div_four]
  ring

lemma high_same {d : ℝ} (h : P.Disp Q d) (lt : d < 1)
    (le : ∀ U, P.Ioc p (p+d) U → turnIm p (P.Z U) ≤ turnIm p (Q.Z U)) (U)
    (u : P.High p U) : Q.High p U := by
  refine h.compare_high (by linarith) ?_ u
  intro V a b
  by_contra nz
  have i : P.Ioc p (p+d) V := ⟨a, h.symm.low b⟩
  exact ((P.turnIm_pos (by linarith) i nz).trans_le (le _ i)).not_ge
    (Q.turnIm_nonpos ⟨Q.high_mono (h.high a) (by linarith),b⟩)

structure Small (P : Price C) (x : C → ℝ) : Prop where
  charge : IsCharge x
  bound : Bound P x (1/100)

lemma zero (P : Price C) : Small P 0 :=
  ⟨(Vector.zero P).charge, (Bound.zero P).mono (by norm_num)⟩

lemma Small.vector (h : Small P x) : Vector P x := ⟨h.charge, _, h.bound⟩

lemma Small.scale (h : Small P x) {a : ℝ} (l : |a| ≤ 1) : Small P (a • x) :=
  ⟨(h.vector.smul a).charge, (h.bound.smul a).mono (by linarith)⟩

lemma Small.neg (h : Small P x) : Small P (-x) := by
  simpa using h.scale (a := -1) (by norm_num)

open Filter Topology

lemma tiny {a b : ℝ} (h : Bound P x a) (hb : 0 < b) :
    ∀ᶠ t : ℝ in 𝓝 0, Bound P (t • x) b := by
  have lim : Tendsto (fun t => |t| * a) (𝓝 0) (𝓝 0) := by
    simpa [ContinuousAt] using (continuousAt_id (x := (0:ℝ))).abs.mul_const a
  exact (lim.eventually (ge_mem_nhds hb)).mono fun t e => (h.smul t).mono e

lemma tiny_small (h : Vector P x) : ∀ᶠ t : ℝ in 𝓝 0, Small P (t • x) :=
  (tiny h.bound.choose_spec (by norm_num : (0:ℝ)<1/100)).mono fun t b => ⟨(h.smul t).charge, b⟩

structure Visit (P Q : Price C) (x y : C → ℝ) : Prop where
  close : P.Close Q (1/8)
  along : X Q = X P + x
  up : Y Q = Y P + y

lemma visit [Deformation] (cp : P.Complete) (hx : Small P x) (hy : Small P y) :
    ∃ Q, Visit P Q x y := by
  let Z U := P.Z U + (x U - y U * Complex.I)
  have z : IsCharge Z := by
    intro _ _ _ t
    simp only [Z, P.add t, hx.charge t, hy.charge t, Complex.ofReal_add]; ring
  have err : P.Error Z (1/50) := by
    intro U
    rw [show Z U - P.Z U = x U - y U * Complex.I from add_sub_cancel_left ..]
    refine (norm_sub_le ..).trans ?_
    rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Complex.norm_real,
      Real.norm_eq_abs, Real.norm_eq_abs]
    linarith [hx.bound U, hy.bound U]

  obtain ⟨Q, _, e, d⟩ := Deformation.exists_price P Z _ cp z (by norm_num) (by norm_num) err
  rw [← e] at err
  have a : P.Disp Q (1/8) := d.mono ((arc_le (by norm_num) (by norm_num)).trans (by norm_num))
  refine ⟨Q, (a.close err (by norm_num) (by norm_num) (by norm_num)).mono (by norm_num),
    funext fun U => by simp [X,e,Z], funext fun U => by simp [Y,e,Z]; ring⟩

variable {A : Ac.{0}} [Tensor A] [Abel A] [Measured A] [TensorMeasured A] [Law.Calc]
  {S : ActionA C.ac A}

lemma shadow (h : Probe S (P.r p)) (d : P.Disp Q (1/4))
    (e : ∀ X, turnIm p (P.Z X) = turnIm p (Q.Z X)) : Probe S (Q.r p) := by
  have s : Supported Q (P.r p) p (p+1) := by
    constructor
    · intro X l
      exact P.r_low (high_imp_iff_low_imp.mp
        (high_same d (by norm_num) (fun X _ => (e X).le)) X l)
    · intro X u
      obtain ⟨_,s⟩ := C.exists_loop X
      exact P.r_ge (P.high_ge ((P.high_susp s).mpr
        (high_same d.symm (by norm_num) (fun X _ => (e X).ge) _ ((Q.high_susp s).mp u))))
  rw [h.of_charge (c := 1) s (fun X => by rw [one_mul, h.chi_floor, e]), one_smul]
  exact h
def Shadow (S : ActionA C.ac A) (P : Price C) (p : ℝ)
    (F : Price C → C → ℝ) (x : C → ℝ) : Prop :=
  ∃ Q, P.Close Q (1/8) ∧ F Q = F P + x ∧ Probe S (Q.r p)

abbrev H (S : ActionA C.ac A) (P : Price C) := Shadow S P (-1/2) X
abbrev V (S : ActionA C.ac A) (P : Price C) := Shadow S P (-1) Y
abbrev Dg (S : ActionA C.ac A) (P : Price C) :=
  Shadow S P (-3/4) (fun Q => X Q + Y Q)

lemma shadow_iff {F : Price C → C → ℝ}
    (eq : ∀ R, F R = F Q → ∀ U, turnIm p (R.Z U) = turnIm p (Q.Z U))
    (cl : P.Close Q (1/8)) (e : F Q = F P + x) :
    Shadow S P p F x ↔ Probe S (Q.r p) := by
  refine ⟨?_, fun h => ⟨Q,cl,e,h⟩⟩
  rintro ⟨R,c,r,h⟩
  exact shadow h ((c.symm.trans cl).disp.mono (by norm_num)) (eq R (r.trans e.symm))

namespace Visit
variable (v : Visit P Q x y)
include v

lemma hor : H S P x ↔ Probe S (Q.r (-1/2)) :=
  shadow_iff (fun _ e U => by rw [x_eq,x_eq,e]) v.close v.along

lemma ver : V S P y ↔ Probe S (Q.r (-1)) :=
  shadow_iff (fun _ e U => by rw [y_eq,y_eq,e]) v.close v.up

lemma dg : Dg S P (x+y) ↔ Probe S (Q.r (-3/4)) := by
  refine shadow_iff ?_ v.close ?_
  · intro R e U
    rw [diag, diag]
    exact congrArg (_ * ·) (congrFun e U)
  · change X Q + Y Q = _
    rw [v.along,v.up,add_add_add_comm]

variable [WedgeAPI A] [AllLengths A] (r : Regular S)
include r

lemma lit (h : H S P x) (k : V S P y) : Lit S Q :=
  two r (by norm_num) (by norm_num) (v.ver.mp k) (v.hor.mp h)

lemma plus (h : H S P x) (k : V S P y) : Dg S P (x+y) :=
  v.dg.mpr (v.lit r h k _)

lemma left (h : Dg S P (x+y)) (k : V S P y) : H S P x :=
  v.hor.mpr (two r (by norm_num) (by norm_num) (v.ver.mp k) (v.dg.mp h) _)

lemma right (h : Dg S P (x+y)) (k : H S P x) : V S P y :=
  v.ver.mpr (two r (by norm_num) (by norm_num) (v.dg.mp h) (v.hor.mp k) _)

end Visit

lemma wide_wedge {w} (h : Probe S w)
    (s : Supported P w (p+1/8) (p+7/8+1)) (b : Bound P w (1/4))
    (c : P.Close Q (1/8))
    (e : ∀ X, turnIm p (Q.Z X) = turnIm p (P.Z X) - chi w X) :
    Wedge P Q p (p+7/8) p 1 w := by
  have bound {X} (i : P.Ioc (p+1/8) (p+7/8) X) : w X ≤ P.r p X := by
    have j : P.Icc (p+1/8) (p+1-1/8) X :=
      ⟨P.high_ge i.1,P.low_mono i.2 (by linarith)⟩
    have k : P.Icc p (p+1) X :=
      ⟨P.high_ge (P.high_mono i.1 (by linarith)), P.low_mono i.2 (by linarith)⟩
    have f : 1/4 ≤ Real.sin (Real.pi * (1/8)) := by
      rw [show Real.pi * (1/8) = Real.pi / 2 * (1/4) by ring]
      exact Real.le_sin_mul (by norm_num) (by norm_num)
    rw [P.r_of_icc k]
    exact ((le_abs_self _).trans (b X)).trans ((mul_le_mul_of_nonneg_right f
      (P.mass_nonneg _)).trans (P.sin_mass_le (by norm_num) (by norm_num) j))
  refine ⟨by linarith, by linarith, s.wide (by linarith) le_rfl, ?_, ?_,
    fun X a => P.high_mono (c.symm.disp.high a) (by linarith), by norm_num,
    fun X => by rw [one_mul, e]⟩

  · intro X i
    let t := P.cut (p+1/8) X
    rw [P.r_split p t]
    refine (h.triangle t.ext).trans (add_le_add (bound ⟨t.high,t.low_A i.2⟩) ?_)
    rw [s.low t.low]
    exact P.r_nonneg ..
  · refine fun X a => high_same c.disp (by norm_num) ?_ X a
    intro U i
    have supp : Supported P w p (p+2) := s.wide (by linarith) (by linarith)
    rw [e, supp.chi_pair ⟨i.1,P.low_mono i.2 (by linarith)⟩,
      s.low (P.low_mono i.2 (by linarith))]
    linarith [h.nonneg (C.shift U 1)]

omit [TensorMeasured A] [Law.Calc] in
lemma hz (l : Lit S P) : H S P 0 :=
  ⟨P,(Close.refl P).mono (by norm_num),(add_zero _).symm,l _⟩

omit [TensorMeasured A] [Law.Calc] in
lemma vz (l : Lit S P) : V S P 0 :=
  ⟨P,(Close.refl P).mono (by norm_num),(add_zero _).symm,l _⟩

structure Base (S : ActionA C.ac A) (P : Price C) : Prop where
  reg : Regular S
  lit : Lit S P
  complete : P.Complete

variable [WedgeAPI A] [AllLengths A] [Deformation]

namespace Base

variable (b : Base S P)
include b

lemma h_d (sx : Small P x) : H S P x ↔ Dg S P x := by
  obtain ⟨_,v⟩ := visit b.complete sx (zero P)
  have k := vz b.lit
  simpa using (show H S P x ↔ Dg S P (x+0) from
    ⟨fun h => v.plus b.reg h k, fun h => v.left b.reg h k⟩)

lemma h_v (sx : Small P x) : H S P x ↔ V S P x := by
  rw [b.h_d sx]
  obtain ⟨_,v⟩ := visit b.complete (zero P) sx
  have k := hz b.lit
  simpa using (show Dg S P (0+x) ↔ V S P x from
    ⟨fun h => v.right b.reg h k, v.plus b.reg k⟩)

lemma neg (sx : Small P x) (h : H S P x) : H S P (-x) := by
  obtain ⟨_,v⟩ := visit b.complete sx.neg sx
  apply v.left b.reg _ ((b.h_v sx).mp h)
  rw [neg_add_cancel, ← b.h_d (zero P)]
  exact hz b.lit

lemma add (sx : Small P x) (sy : Small P y) (s : Small P (x+y))
    (h : H S P x) (k : H S P y) : H S P (x+y) := by
  obtain ⟨_,v⟩ := visit b.complete sx sy
  rw [b.h_d s]
  exact v.plus b.reg h ((b.h_v sy).mp k)

lemma wide {w} (h : Probe S w)
    (supp : Supported P w (-3/8) (11/8) ∨ Supported P w (-7/8) (7/8))
    (k : Bound P w (1/4)) (s : Small P (chi w)) :
    H S P (-chi w) := by
  rcases supp with a|a
  · obtain ⟨Q,v⟩ := visit b.complete s.neg (zero P)
    refine v.hor.mpr (WedgeAPI.floor b.reg (wide_wedge h
      (a.wide (by norm_num) (by norm_num)) k v.close ?_) (b.lit _) h)
    intro U
    rw [x_eq,x_eq,v.along]; rfl

  · obtain ⟨Q,v⟩ := visit b.complete (zero P) s.neg
    rw [b.h_v s.neg]
    refine v.ver.mpr (WedgeAPI.floor b.reg (wide_wedge h
      (a.wide (by norm_num) (by norm_num)) k v.close ?_) (b.lit _) h)
    intro U
    rw [y_eq,y_eq,v.up]; rfl

omit b [TensorMeasured A] [Law.Calc] [WedgeAPI A] [AllLengths A] [Deformation] in
private lemma smul_supported {a d : ℝ} (s : Supported P x a d) (t : ℝ) :
    Supported P (t • x) a d :=
  ⟨fun X h => by simp [s.low h], fun X h => by simp [s.high h]⟩

lemma gen {w} (h : Probe S w)
    (supp : Supported P w (-3/8) (11/8) ∨ Supported P w (-7/8) (7/8))
    {a : ℝ} (bd : Bound P w a) (v : Vector P (chi w)) :
    ∀ᶠ t : ℝ in 𝓝 0, H S P (t • chi w) := by
  have lim : Tendsto (fun t : ℝ => |t|) (𝓝 0) (𝓝 0) := by
    simpa [ContinuousAt] using (continuousAt_id (x := (0:ℝ))).abs
  filter_upwards [lim.eventually (tiny bd (by norm_num : (0:ℝ) < 1/4)),
    lim.eventually (tiny_small v)] with t a s
  have s' : Small P (chi (|t| • w)) := by rwa [chi_smul]
  have neg := b.wide (h.smul (abs_nonneg t))
    (supp.imp (fun l => smul_supported l _) (fun l => smul_supported l _)) a s'
  rw [chi_smul] at neg
  rcases le_total 0 t with ht|ht
  · simpa [abs_of_nonneg ht] using b.neg s.neg neg
  · simpa [abs_of_nonpos ht] using neg

lemma line (m : x ∈ dir S P) : ∀ᶠ t : ℝ in 𝓝 0, H S P (t • x) := by
  induction m using Submodule.span_induction with
  | zero => exact .of_forall fun t => by rw [smul_zero]; exact hz b.lit
  | mem _ h =>
    obtain ⟨_,h,k,rfl⟩ := h
    exact b.gen h (k.supported.imp (fun s => s.wide (by norm_num) (by norm_num))
      (fun s => s.wide (by norm_num) (by norm_num))) k.bound.choose_spec (h.vector k)
  | add x y hx hy p q =>
    have a := vector_of_dir (S := S) hx
    have d := vector_of_dir (S := S) hy
    filter_upwards [p,q,tiny_small a,tiny_small d,tiny_small (a.add d)] with t h k u v w
    rw [smul_add] at w ⊢
    exact b.add u v w h k
  | smul a x _ p =>
    have lim : Tendsto (fun t => t * a) (𝓝 0) (𝓝 0) := by
      simpa [ContinuousAt] using (continuousAt_id (x := (0:ℝ))).mul_const a
    filter_upwards [lim.eventually p] with t h
    rwa [smul_smul]

lemma admitted (m : x ∈ dir S P) (sx : Small P x) : H S P x := by
  have lim : Tendsto (fun n : ℕ => 1/(n:ℝ)) atTop (𝓝 0) := by
    simp only [one_div]
    exact tendsto_natCast_atTop_atTop.inv_tendsto_atTop
  obtain ⟨n,hn,h⟩ := ((eventually_gt_atTop 0).and (lim.eventually (b.line m))).exists
  have np : 0 < (n:ℝ) := by exact_mod_cast hn
  have sm (i : ℕ) (hi : i ≤ n) : Small P (((i:ℝ)/n) • x) := by
    apply sx.scale
    rw [abs_of_nonneg (by positivity : 0 ≤ (i:ℝ)/n), div_le_one np]
    exact_mod_cast hi

  have all (i : ℕ) (hi : i ≤ n) : H S P (((i:ℝ)/n) • x) := by
    induction i with
    | zero => simpa using hz b.lit
    | succ i ih =>
      have s := sm _ hi
      rw [Nat.cast_succ, add_div, add_smul] at s ⊢
      exact b.add (sm i (by omega)) (by simpa using sm 1 hn) s (ih (by omega)) h
  simpa [np.ne'] using all _ le_rfl

lemma go (c : P.Close Q (1/8)) (e : P.Error Q.Z (1/100))
    (m : Admits S P Q.Z) : Lit S Q := by
  let x := X Q - X P
  let y := Y Q - Y P
  have v : Visit P Q x y := ⟨c, by dsimp [x]; abel, by dsimp [y]; abel⟩
  have n := b.lit.admits
  have hx : x ∈ dir S P := (dir S P).sub_mem m.1 n.1
  have hy : y ∈ dir S P := (dir S P).sub_mem ((dir S P).neg_mem m.2) ((dir S P).neg_mem n.2)
  have sx : Small P x := ⟨(vector_of_dir hx).charge, fun U => (Complex.abs_re_le_norm
    (Q.Z U - P.Z U)).trans (e U)⟩
  have sy : Small P y := by
    refine ⟨(vector_of_dir hy).charge, fun U => ?_⟩
    have eq : y U = -(Q.Z U - P.Z U).im := by simp [y,Y]; ring
    rw [eq, abs_neg]
    exact (Complex.abs_im_le_norm _).trans (e U)
  exact v.lit b.reg (b.admitted hx sx) ((b.h_v sy).mp (b.admitted hy sy))

lemma mem_dir (c : Q.Close P (1/8)) (h : Vector P x)
    (k : ∀ᶠ t : ℝ in 𝓝 0, H S P (t • x)) : x ∈ dir S Q := by
  obtain ⟨t,ht,s,a⟩ : ∃ t : ℝ, t ≠ 0 ∧ Small P (t • x) ∧ H S P (t • x) :=
    (eventually_mem_nhdsWithin.and (((tiny_small h).and k).filter_mono
      (nhdsWithin_le_nhds (s := ({0} : Set ℝ)ᶜ)))).exists
  obtain ⟨R,v⟩ := visit b.complete s (zero P)
  have l := v.lit b.reg a (vz b.lit)
  have g := c.trans v.close
  have r : X R ∈ dir S Q :=
    (l.admits_near (g.disp.mono (by norm_num)) g.mass).1
  have p : X P ∈ dir S Q :=
    (b.lit.admits_near (c.disp.mono (by norm_num)) c.mass).1
  have m := (dir S Q).sub_mem r p
  rw [v.along, add_sub_cancel_left] at m
  simpa [ht] using (dir S Q).smul_mem t⁻¹ m

lemma include_dir (c : Q.Close P (1/8)) : dir S P ≤ dir S Q :=
  fun _ hx => b.mem_dir c (vector_of_dir hx) (b.line hx)

end Base

public lemma wide_dir (r : Regular S) (l : Lit S P) (c : P.Complete)
    {w} (h : Probe S w) (s : Supported P w (-3/8) (11/8) ∨ Supported P w (-7/8) (7/8))
    {a k : ℝ} (d : Bound P w a) (f : Bound P (chi w) k) :
    chi w ∈ dir S P :=
  have b : Base S P := ⟨r,l,c⟩
  have v : Vector P (chi w) := ⟨h.charge,_,f⟩
  b.mem_dir ((Close.refl P).mono (by norm_num)) v (b.gen h s d v)

omit [TensorMeasured A] [Law.Calc] [WedgeAPI A] [AllLengths A] [Deformation] in
lemma close (d : P.Disp Q (1/8)) (e : P.Error Q.Z (1/100)) : P.Close Q (1/8) :=
  (d.close e (by norm_num) (by norm_num) (by norm_num)).mono (by norm_num)

public theorem api (A : Ac.{0}) [Tensor A] [Abel A] [Measured A] [TensorMeasured A]
    [AllLengths A] [WedgeAPI A] : LocalAPI A := by
  constructor
  · exact fun r => two r

  · intro _ S P Q r l cp d e
    have b : Base S P := ⟨r,l,cp⟩
    exact ⟨fun v => v.admits_near (d.mono (by norm_num)) (close d e).mass, b.go (close d e) e⟩
  · intro _ S P Q r l k cp cq d e
    have p : Base S P := ⟨r,l,cp⟩
    have q : Base S Q := ⟨r,k,cq⟩
    exact le_antisymm (p.include_dir (close d e).symm) (q.include_dir (close d e))

end OAI.NumberTheory.Langlands.Calibration.Local

namespace OAI.NumberTheory.Langlands.Calibration

open LatticeModifications

/-- Local calibration from the joining principle (given elementary
law, envelope, d-deformation, and price deformation APIs). -/
public theorem localAPI {A : Ac.{0}} [Tensor A] [Abel A] [Measured A] [TensorMeasured A]
    [AllLengths A] [Law.Calc] [Law.EnvelopeAPI] [Lifting.DeformationAPI]
    [Price.Deformation] (join : Law.JoinPrinciple A) : LocalAPI A :=
  haveI := wedgeAPI join
  Local.api A

end OAI.NumberTheory.Langlands.Calibration
