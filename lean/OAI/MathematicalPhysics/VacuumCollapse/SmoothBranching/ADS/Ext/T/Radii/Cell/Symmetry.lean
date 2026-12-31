module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.Radii.Cell.Base

/-!
# Symmetric radial solutions by monotone fixed point

At a=1/2 both potentials can be even. We construct the profiles
with no compactness or variational minimization: shoot for each
coordinate separately and use Tarski on the cumulative densities
on the positive half-line.

# Extreme-ratio tests via oscillator limit

For each hand separately:
* the action is not constant on the symmetric sheet;
* no fixed harmonic number k>1 can have decaying modes everywhere on
  that sheet.

The quartic softening of a limiting quadratic well gives different
first-order energy shifts for different k, by a virial identity on
the oscillator. We use only ODE compactness and pairing with the limiting
mode, avoiding spectral theory. Compare ADS ttorus.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.Radii.Cell

set_option autoImplicit false

@[expose] public section

noncomputable section

section

open Filter Set Topology

open MeasureTheory

theorem even_abs {f : Line} (h : f.Even) (x) : f |x| = f x := by
  rcases le_total x 0 with l|l
  · rw [abs_of_nonpos l,h x]
  · rw [abs_of_nonneg l]

theorem even_slope {f : Line} (h : f.Even) (d : Differentiable ℝ f) :
    deriv f 0 = 0 := by
  have e := ((d _).hasDerivAt.comp (0:ℝ) (hasDerivAt_id' _).neg).deriv
  simp [Function.comp_def,h _] at e
  linarith

theorem cumul_even {f : Line} (t : Tame 2 f) (h : f.Even) (x : ℝ) :
    cumul f x + cumul f (-x) = money f := by
  have d (x) : HasDerivAt (fun x => cumul f x + cumul f (-x)) 0 x := by
    simpa [h _] using! (t.cumul_d x).add ((t.cumul_d _).comp x (hasDerivAt_id' x).neg)
  have e := is_const_of_deriv_eq_zero (fun x => (d x).differentiableAt)
    (fun x => (d x).deriv)
  exact tendsto_nhds_unique (tendsto_const_nhds.congr (e x))
    (by simpa using! t.cumul_right.add ((cumul_left f).comp tendsto_neg_atTop_atBot))

theorem money_odd {f : Line} (t : Tame 2 f) (h : f.Odd) :
    money f = 0 := by
  have g := Measure.integral_comp_mul_left f (-1)
  simp [h _,integral_neg] at g
  rw [t.money_eq]
  linarith

namespace Symmetry

/-- Half-line cumulative cone, with a lower bound at 1024 to avoid
escape to infinity. Negative half of the input is padding. -/
structure Cone (F : Line) : Prop where
  mono : Monotone F
  nn (x) : 0 ≤ F x
  bd (x) : F x ≤ 1/2
  far : 1/8 ≤ F 1024

def bowl (F : Line) (x : ℝ) := ∫ t in (0:ℝ)..|x|, F t

@[simp] theorem bowl_zero (F) : bowl F 0 = 0 := by simp [bowl]

theorem bowl_even (F) : (bowl F).Even := by intro x; simp [bowl]

variable {F G y z : Line} {q e : ℝ}

namespace Cone

variable (h : Cone F)
include h

theorem int {a b : ℝ} : IntervalIntegrable F volume a b := h.mono.intervalIntegrable

theorem ct : Continuous (bowl F) :=
  (intervalIntegral.continuous_primitive (fun _ _ => h.int) 0).comp continuous_id.abs

theorem nonneg (x) : 0 ≤ bowl F x :=
  intervalIntegral.integral_nonneg (abs_nonneg x) (fun t _ => h.nn t)

theorem upper (x) : bowl F x ≤ |x| := by
  simpa [bowl] using! intervalIntegral.integral_mono (abs_nonneg x) h.int
    (intervalIntegrable_const (c := (1:ℝ))) (fun t => (h.bd t).trans (by norm_num))

theorem sub {x y : ℝ} (a : 0 ≤ x) (b : 0 ≤ y) :
    bowl F y - bowl F x = ∫ t in x..y, F t := by
  unfold bowl
  rw [abs_of_nonneg a, abs_of_nonneg b, sub_eq_iff_eq_add', intervalIntegral.integral_add_adjacent_intervals h.int h.int]

theorem increasing : MonotoneOn (bowl F) (Ici 0) := by
  intro x a y b l
  rw [← sub_nonneg, h.sub a b]
  exact intervalIntegral.integral_nonneg l fun t _ => h.nn t

theorem lower (x) : (|x| - 1024) * (1/8) ≤ bowl F x := by
  rcases le_total |x| 1024 with l|l
  · linarith [h.nonneg x]
  · have j : (|x| - 1024) * (1/8) ≤ bowl F x - bowl F 1024 := by
      rw [← even_abs (bowl_even F) x,h.sub (by norm_num) (abs_nonneg _)]
      simpa using intervalIntegral.integral_mono_on l (intervalIntegrable_const (c := (1/8:ℝ))) h.int
        (fun _ t => h.far.trans (h.mono t.1))
    linarith [h.nonneg 1024]

theorem tame : Tame (-1) (bowl F) :=
  (Cost.arg.smaller fun x => by rw [abs_of_nonneg (h.nonneg x)]; exact h.upper x).tame h.ct

theorem cost (q e) : Tame (-1) (fun x => q * (bowl F x - e)) :=
  (h.tame.sub ((Tame.const e).mono (by decide))).scale q

theorem grows (p : 0 < q) (e) : Grows (fun x => q * (bowl F x - e)) :=
  Grows.scale ⟨1/8,by norm_num,1025/8 + e,fun x => by unfold w; linarith [h.lower x]⟩ p

end Cone

/-- Response of the other hand to a cumulative. -/
structure Echo (q : ℝ) (F : Line) (y : Line) (e : ℝ) : Prop where
  cone : Cone F
  qp : 0 < q
  energy : e ∈ Icc (0:ℝ) 8
  hom : Hom (fun x => q * (bowl F x - e)) y
  even : y.Even
  pos (x) : 0 < y x
  decreases : AntitoneOn y (Ici 0)
  normed : mass y = 1
  fleeting : Fleeting y

theorem shoot (h : Cone F) (u : 1 ≤ q) : ∃ y e, Echo q F y e := by
  obtain ⟨e,he,y,hom,ev,pos,m⟩ := even_shoot h.ct (bowl_even F) h.increasing (h.nonneg 0)
    (fun x hx => (h.upper x).trans (by rw [abs_of_pos hx.1]; exact hx.2.le)) u
  have p := zero_lt_one.trans_le u
  have b (x) : |y x| ≤ y 0 := by
    rw [abs_of_pos (pos x), ← even_abs ev x]
    exact m self_mem_Ici (abs_nonneg x) (abs_nonneg x)
  have t := (h.grows p e).hom_fleeting hom ((Cost.of_bounded b).tame hom.ct)
  have v := (t 1).money_sq_pos (Function.ne_iff.mpr ⟨0,(pos 0).ne'⟩)
  have a := (Real.sqrt_pos.mpr v).trans_eq (Eq.refl (√(mass y)))
  refine ⟨_,e,h,p,he,hom.scale ((√(mass y))⁻¹), fun x => by rw [ev x],
    fun x => mul_pos (inv_pos.mpr a) (pos x), ?_, ?_, t.scale _⟩
  · exact fun _ s _ t g => mul_le_mul_of_nonneg_left (m s t g) (inv_pos.mpr a).le
  · simp only [mass,mul_pow,inv_pow,Real.sq_sqrt v.le,money_scale]
    exact inv_mul_cancel₀ v.ne'

def halfMass (y : Line) (x : ℝ) := cumul (fun t => y t ^ 2) x - 1/2

def response (y : Line) (x : ℝ) := halfMass y (max x 0)

namespace Echo

variable (h : Echo q F y e)
include h

theorem peak (x) : y x ≤ y 0 := by
  rw [← even_abs h.even x]
  exact h.decreases self_mem_Ici (abs_nonneg x) (abs_nonneg x)

theorem half_odd : (halfMass y).Odd := by
  intro x
  have j := cumul_even (h.fleeting 1).sq (fun x => by simp only [h.even x]) x
  unfold halfMass
  linarith [j.trans h.normed]

theorem at_zero : halfMass y 0 = 0 := by
  have g := h.half_odd 0
  rw [neg_zero] at g
  linarith

theorem half_limit : Tendsto (halfMass y) atTop (𝓝 (1/2)) := by
  have j := h.normed
  unfold mass at j
  have g := (h.fleeting 1).sq.cumul_right
  rw [j] at g
  exact (show (1:ℝ)-1/2=1/2 by norm_num) ▸ g.sub_const (1/2)

theorem half_d (x) : HasDerivAt (halfMass y) (y x ^ 2) x :=
  ((h.fleeting 1).sq.cumul_d x).sub_const _

theorem half_mono : Monotone (halfMass y) :=
  monotone_of_deriv_nonneg (fun x => (h.half_d x).differentiableAt) fun x => by
    rw [(h.half_d x).deriv]
    exact sq_nonneg _

theorem conc : money (fun x => bowl F x * y x ^ 2) ≤ e := by
  have n := (Hom.fleeting_d h.hom (h.cone.cost q e) h.fleeting 1).sq.money_nonneg fun _ => sq_nonneg _
  have j := Hom.energy h.hom (h.cone.cost q e) h.fleeting
  simp only [mul_assoc,sub_mul,money_scale,money_sub] at j
  have u := h.normed
  unfold mass at u
  rw [u,mul_one] at j
  by_contra! r
  exact (add_pos_of_nonneg_of_pos n (mul_pos h.qp (sub_pos.mpr r))).ne' j

theorem far : 1/8 ≤ halfMass y 1024 := by
  have a := (h.fleeting 2).sq
  have b := h.cone.tame.mul a
  have c : 128 * (∫ x in Ioi (2048:ℝ), y x ^ 2) ≤ e := by
    refine le_trans ?_ h.conc
    rw [← integral_const_mul, b.money_eq]
    refine le_trans ?_ (setIntegral_le_integral (s := Ioi (2048:ℝ)) b.integrable
      (Eventually.of_forall fun x => mul_nonneg (h.cone.nonneg x) (sq_nonneg _)))
    refine setIntegral_mono_on (a.scale 128).integrable.integrableOn b.integrable.integrableOn
      measurableSet_Ioi fun x hx => mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
    linarith [h.cone.lower x, le_abs_self x, mem_Ioi.mp hx]
  have lo : (1:ℝ)/4 ≤ halfMass y 2048 := by
    have j := intervalIntegral.integral_Iic_add_Ioi (b := 2048) a.integrable.integrableOn
      a.integrable.integrableOn |>.trans (a.money_eq.symm.trans h.normed)
    unfold halfMass cumul
    linarith [h.energy.2]
  obtain ⟨s,⟨p,q⟩,j⟩ := mvt h.half_d (by norm_num : (0:ℝ) < 1024)
  obtain ⟨t,⟨r,-⟩,k⟩ := mvt h.half_d (by norm_num : (1024:ℝ) < 2048)
  have l := (q.trans r).le
  linarith [h.at_zero, pow_le_pow_left₀ (h.pos t).le
    (h.decreases p.le (p.le.trans l) l) 2]

theorem center_lb : 1/8192 ≤ y 0 ^ 2 := by
  obtain ⟨s,-,j⟩ := mvt h.half_d (by norm_num : (0:ℝ) < 1024)
  linarith [h.at_zero, h.far, pow_le_pow_left₀ (h.pos s).le (h.peak s) 2]

theorem maps : Cone (response y) where
  mono _ _ g := h.half_mono (max_le_max g le_rfl)
  nn x := h.at_zero ▸ h.half_mono (le_max_right x 0)
  bd _ := ge_of_tendsto h.half_limit
    ((eventually_ge_atTop _).mono fun _ j => h.half_mono j)
  far := h.far.trans (h.half_mono (le_max_left ..))

theorem compare {d : ℝ} (g : Echo q G z d) (c : F ≤ G) :
    response y ≤ response z := by
  let Δ x := (bowl F x - e) - (bowl G x - d)
  have a : AntitoneOn Δ (Ici 0) := by
    intro s hs t ht j
    have i := intervalIntegral.integral_mono j h.cone.int g.cone.int c
    rw [← h.cone.sub hs ht, ← g.cone.sub hs ht] at i
    unfold Δ
    linarith
  have j : Cross (wr y z) Δ :=
    Hom.cross h.hom g.hom h.pos g.pos h.qp (fun x => (mul_sub ..).symm)
  have r := Hom.wr_tail h.hom g.hom h.fleeting g.fleeting (h.cone.cost ..) (g.cone.cost ..)
  have zero : wr y z 0 = 0 := by
    simp [wr,even_slope h.even h.hom.diff,even_slope g.even g.hom.diff]
  have m := (h.hom.ratio_cross g.hom g.pos 1).right_mono (fun _ => j.right_rule zero r.right a)
  have n : Cross (fun x => halfMass z x - halfMass y x) (fun x => -(y x / z x - 1)) := by
    refine .of fun x => ⟨(z x + y x) * z x, mul_pos (add_pos (g.pos x) (h.pos x)) (g.pos x), ?_⟩
    convert! (g.half_d x).sub (h.half_d x) using 1
    field_simp [(g.pos x).ne']
    ring
  intro x
  exact sub_nonneg.mp (n.right_rule (by simp [h.at_zero,g.at_zero])
    (by simpa using g.half_limit.sub h.half_limit) m.neg (le_max_right x 0))

theorem centered : firstMoment y = 0 :=
  money_odd ((Tame.arg.mul (h.fleeting 2).sq).mono (by decide))
    (fun x => by simp [h.even x])

theorem potential (x) :
    bowl (response y) x =
      pit (fun t => y t ^ 2) x - 1/2 * x - pit (fun t => y t ^ 2) 0 := by
  let p x := pit (fun t => y t ^ 2) x - 1/2 * x
  have d (x) : HasDerivAt p (halfMass y x) x :=
    ((h.fleeting 2).sq.pit_d x).sub
      (by simpa only [mul_one] using! (hasDerivAt_id' x).const_mul (1/2))
  have ev : p.Even := by
    have j (x) : HasDerivAt (fun x => p (-x) - p x) 0 x := by
      simpa [h.half_odd x] using! ((d _).comp x (hasDerivAt_id' x).neg).sub (d x)
    intro x
    simpa [sub_eq_zero] using is_const_of_deriv_eq_zero
      (fun x => (j x).differentiableAt) (fun x => (j x).deriv) x 0
  have f (t) (ht : t ∈ uIcc 0 |x|) : HasDerivAt p (response y t) t := by
    rw [uIcc_of_le (abs_nonneg x)] at ht
    rw [response,max_eq_left ht.1]
    exact d t
  rw [bowl, intervalIntegral.integral_eq_sub_of_hasDerivAt f h.maps.int, even_abs ev x]
  simp [p]

end Echo

/-- Tarski's argument specialized to our cone. -/
theorem fixed_point (R : {F : Hand2 → Line // ∀ i, Cone (F i)} →
    {F : Hand2 → Line // ∀ i, Cone (F i)}) (m : Monotone R) :
    ∃ F, R F = F := by
  let P := {F : Hand2 → Line // ∀ i, Cone (F i)}
  let S := {F : P // R F ≤ F}
  let T : P := ⟨fun _ _ => 1/2, fun _ =>
    ⟨monotone_const,fun _ => by norm_num,fun _ => le_rfl, by norm_num⟩⟩
  have t : R T ≤ T := fun i => ((R T).property i).bd
  have : Nonempty S := ⟨T,t⟩
  let f i x := ⨅ F : S, F.val.val i x
  have low i x (F : S) : f i x ≤ F.val.val i x :=
    ciInf_le (by exact ⟨0, by rintro _ ⟨G,rfl⟩; exact (G.val.property i).nn _⟩) F
  let A : P := ⟨f, fun i => {
    mono := fun _ _ e => le_ciInf fun F => (low i _ F).trans ((F.val.property i).mono e)
    nn := fun _ => le_ciInf fun F => (F.val.property i).nn _
    bd := fun _ => low _ _ ⟨T,t⟩
    far := le_ciInf fun F => (F.val.property i).far
  }⟩
  have l (F : S) : A ≤ F.val := fun _ _ => low _ _ F
  have g : R A ≤ A := fun i x => le_ciInf fun F => ((m (l F)).trans F.property) i x
  exact ⟨A, le_antisymm g (l ⟨R A,m g⟩)⟩

theorem echoes {p : Params} (q : ∀ i, 1 ≤ Q p i) :
    ∃ (y : Hand2 → Line) (e : Hand2 → ℝ),
      ∀ i, Echo (Q p i) (response (y i.rev)) (y i) (e i) := by
  let P := {F : Hand2 → Line // ∀ i, Cone (F i)}
  choose y e h using fun (F : P) i => shoot (F.property i.rev) (q i)
  let R (F : P) : P := ⟨fun i => response (y F i), fun i => (h F i).maps⟩
  obtain ⟨F,f⟩ := fixed_point R
    (fun A B g i => (h A i).compare (h B i) (g _))
  refine ⟨y F,e F,fun i => ?_⟩
  have v : response (y F i.rev) = F.val i.rev := congrFun (congrArg Subtype.val f) i.rev
  rw [v]
  exact h F i

end Symmetry

def depth (p : Params) (L : Data) (i : Hand2) := -W p L i 0

structure Sheet (p : Params) : Prop where
  large (i) : 1 ≤ Q p i
  half : p.2.1 = 1/2
  centered : center p = 0

structure Peak (p : Params) (L : Data) : Prop extends Ground p L where
  even (i) : (L.f i).Even
  peak (i) (x) : L.f i x ≤ L.f i 0
  center_lb (i) : 1/8192 ≤ L.f i 0 ^ 2
  wall_even (i) : (W p L i).Even
  increasing (i) : MonotoneOn (W p L i) (Ici 0)
  depth_bound (i) : depth p L i ∈ Icc (0:ℝ) 8
  rise (i) (x) : W p L i x + depth p L i ≤ |x|

variable {p : Params} {L : Data}

open Symmetry in
theorem Sheet.solve (s : Sheet p) : ∃ L, Peak p L := by
  obtain ⟨y,e,h⟩ := echoes s.large
  let L : Data := ⟨y,fun i => pit (fun t => y i.rev t ^ 2) 0 + e i⟩
  have a i : a p i = 1/2 := by rw [Cell.a,s.half]; split <;> norm_num
  have v i : W p L i = fun x => bowl (response (y i.rev)) x - e i := by
    funext x
    rw [W,a,(h i.rev).potential]
    simp only [L]
    ring
  have d i : depth p L i = e i := by simp [depth,v]
  exact ⟨L,{
    qpos := fun i => (h i).qp
    apos := fun _ => by rw [a]; norm_num
    pos := fun i => (h i).pos
    normed := fun i => (h i).normed
    sliced := (h 0).centered.trans s.centered.symm
    small := fun i => (h i).fleeting 2
    hom := fun i => by rw [v]; exact (h i).hom
    even := fun i => (h i).even
    peak := fun i => (h i).peak
    center_lb := fun i => (h i).center_lb
    wall_even := fun i => by rw [v]; intro x; simp only [bowl_even _ x]
    increasing := fun i => by rw [v]; exact fun _ a _ b g => sub_le_sub_right ((h i).cone.increasing a b g) _
    depth_bound := fun i => by rw [d]; exact (h i).energy
    rise := fun i x => by rw [d,v,sub_add_cancel]; exact (h i).cone.upper x
  }⟩

/-! ## Uniform quartic expansion in the asymmetric limit -/

namespace Bend

variable {y z b c : Line}

theorem compare_right (h : Bend y b) (g : Bend z c) (yv : y.Even) (zv : z.Even)
    (i : y 0 ≤ z 0) (x : ℝ) (le : ∀ t ∈ Icc 0 |x|, b t ≤ c t) :
    y x ≤ z x := by
  rw [← even_abs yv,← even_abs zv]
  rcases (abs_nonneg x).eq_or_lt with e|p
  · rwa [← e]
  obtain ⟨s,⟨l,r⟩,d⟩ := mvt (fun t => (h.d t).sub (g.d t)) p
  obtain ⟨t,⟨u,v⟩,j⟩ := mvt (fun t => (h.sec t).sub (g.sec t)) l
  simp only [Pi.sub_apply, sub_zero,even_slope yv h.diff, even_slope zv g.diff] at d j
  rw [j] at d
  have w := mul_nonpos_of_nonpos_of_nonneg
    (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (le t ⟨u.le,(v.trans r).le⟩)) l.le) p.le
  linarith

theorem quad : Bend (fun x => x^2) (fun _ => 2) := by
  refine .of (y' := fun x => 2*x) (fun x => by simpa using (hasDerivAt_id' x).fun_pow 2) ?_
  exact fun x => by simpa using (hasDerivAt_id' x).const_mul 2

theorem quart : Bend (fun x => x^4) (fun x => 12*x^2) := by
  refine .of (y' := fun x => 4*x^3) (fun x => by simpa using (hasDerivAt_id' x).fun_pow 4) ?_
  intro x
  convert! ((hasDerivAt_id' x).fun_pow 3).const_mul (4:ℝ) using 1
  ring

end Bend

def broad (L : Data) (i : Hand2) (x) := (L.f i 0)⁻¹ * L.f i x

namespace Peak

variable (h : Peak p L)
include h

theorem broad_even (i) : (broad L i).Even := fun x => by simp [broad,h.even i x]

theorem broad_bound (i) (x) : broad L i x ∈ Icc (0:ℝ) 1 :=
  ⟨mul_nonneg (inv_pos.mpr (h.pos i 0)).le (h.pos i x).le,
    (inv_mul_le_one₀ (h.pos i 0)).mpr (h.peak i x)⟩

theorem broad_zero (i) : broad L i 0 = 1 := inv_mul_cancel₀ (h.pos i 0).ne'

variable {i : Hand2} (q : Q p i = 2)
include q

theorem broad_hom : Hom (fun x => 2 * W p L i x) (broad L i) := by
  rw [← q]
  exact Hom.scale (h.hom i) _

theorem broad_low (x) : 1 - depth p L i * x^2 ≤ broad L i x := by
  refine Bend.compare_right ((Bend.const 1).sub (Bend.quad.mul _))
    (h.broad_hom q) (by intro t; simp) (h.broad_even i)
    (by simp [h.broad_zero]) x fun t ht => ?_
  have m : -depth p L i ≤ W p L i t := by
    simpa [depth] using h.increasing i self_mem_Ici ht.1 ht.1
  linarith [mul_le_mul_of_nonneg_right m (h.broad_bound i t).1,
    mul_le_mul_of_nonneg_left (h.broad_bound i t).2 (h.depth_bound i).1]

theorem broad_sq_low (x) : 1 - 2*depth p L i * x^2 ≤ broad L i x ^ 2 := by
  linarith [h.broad_low q x, sq_nonneg (1-broad L i x)]

theorem deep : 1/8589934592 ≤ depth p L i := by
  by_contra! e
  have s := h.small i
  have j : (32768:ℝ) * (1/16384) ≤ 1 := by
    calc
      _ = ∫ _ in (0:ℝ)..32768, (1/16384:ℝ) := by simp
      _ ≤ ∫ x in (0:ℝ)..32768, L.f i x ^ 2 := by
        refine intervalIntegral.integral_mono_on (by norm_num) intervalIntegrable_const
          (s.sq.ct.intervalIntegrable ..) fun x hx => ?_
        have b : (1:ℝ)/2 ≤ broad L i x ^ 2 := by
          linarith [h.broad_sq_low q x, mul_le_mul e.le (pow_le_pow_left₀ hx.1 hx.2 2)
            (sq_nonneg _) (by norm_num)]
        rw [broad,mul_pow,inv_pow,le_inv_mul_iff₀ (pow_pos (h.pos i 0) _)] at b
        linarith [h.center_lb i]
      _ ≤ ∫ x, L.f i x ^ 2 := by
        rw [intervalIntegral.integral_of_le (by norm_num)]
        exact setIntegral_le_integral s.sq.integrable (Eventually.of_forall fun _ => sq_nonneg _)
      _ = 1 := s.sq.money_eq.symm.trans (h.normed i)
  norm_num at j

omit q in
theorem broad_deficit (q : Q p i = 2) (R x : ℝ) (hx : |x| ≤ R) :
    1 - depth p L i * x^2 + (R+64*R^2) * x^2 ≥ broad L i x := by
  refine Bend.compare_right (h.broad_hom q)
    (((Bend.const 1).sub (Bend.quad.mul _)).add (Bend.quad.mul _))
    (h.broad_even i) (by intro t; simp) (by simp [h.broad_zero]) x fun t ht => ?_
  have tr := ht.2.trans hx
  have n := ht.1.trans tr
  have j : depth p L i * (1-broad L i t) ≤ 8 * (8 * R^2) := by
    apply mul_le_mul (h.depth_bound i).2 _ (sub_nonneg.mpr (h.broad_bound i t).2) (by norm_num)
    exact (sub_le_comm.mp (h.broad_low q t)).trans (mul_le_mul (h.depth_bound i).2
      (pow_le_pow_left₀ ht.1 tr 2) (sq_nonneg _) (by norm_num))
  have r := (h.rise i t).trans ((abs_of_nonneg ht.1).trans_le tr)
  linarith [mul_le_mul r (h.broad_bound i t).2 (h.broad_bound i t).1 n]

theorem broad_gap (R x : ℝ) (hx : |x| ≤ R) :
    broad L i x ^ 2 ≤ 1 - 2*(depth p L i - (R+96*R^2)) * x^2 := by
  have j := h.broad_deficit q R x hx
  have l : 1-broad L i x ≤ 8*x^2 :=
    (sub_le_comm.mp (h.broad_low q x)).trans
      (mul_le_mul_of_nonneg_right (h.depth_bound i).2 (sq_nonneg x))
  have m : 1-broad L i x ≤ 8*R^2 :=
    l.trans (by rw [← sq_abs x]; gcongr)
  linarith [mul_le_mul l m (sub_nonneg.mpr (h.broad_bound i x).2) (by positivity)]

end Peak

/-! ## Scaling controls -/

def action (p : Params) (L : Data) (i : Hand2) :=
  ∫ x, √(- (Q p i * W p L i x))

/-- Existence of a nonzero decaying solution. -/
def Mode (p : Params) (L : Data) (i : Hand2) (k : ℝ) : Prop :=
  ∃ y : Line, Hom (fun x => k^2 * Q p i * W p L i x) y ∧ Fleeting y ∧ y ≠ 0

structure Sample (i : Hand2) where
  p : Params
  L : Data
  r : ℝ
  sheet : Sheet p
  peak : Peak p L
  wide : Q p i.rev = 2
  rp : 0 < r
  scale : r^2 * Q p i * (L.f i.rev 0 ^ 2 * r^2) = 2

namespace Sample

theorem tiny (i) {R : ℝ} (b : 0 < R) : ∃ s : Sample i, s.r ≤ R := by
  let q := max 1 (128 / R^2)
  have one : 1 ≤ q := le_max_left ..
  have qp := zero_lt_one.trans_le one
  let p : Params := (fun j => if i = j then 2*q^2 else 2, 1/2, 0)
  have h : Sheet p := by
    refine ⟨fun j => ?_,rfl,rfl⟩
    simp only [Q,p]
    split <;> nlinarith
  obtain ⟨L,g⟩ := h.solve
  have fp := g.pos i.rev 0
  have pos := inv_pos.mpr (mul_pos qp fp)
  have ne : i ≠ i.rev := by fin_cases i <;> decide
  refine ⟨⟨p,L,_,h,g,by simp [Q,p,ne],Real.sqrt_pos.mpr pos,?_⟩, ?_⟩
  · simp only [Q,p,ite_true,Real.sq_sqrt pos.le]
    field_simp
  · have j : 128 ≤ q * R ^ 2 := (div_le_iff₀ (by positivity)).mp (le_max_right ..)
    have l : 1/128 ≤ L.f i.rev 0 := by nlinarith [g.center_lb i.rev]
    exact (Real.sqrt_le_iff).mpr ⟨b.le,(inv_le_iff_one_le_mul₀' (mul_pos qp fp)).mpr
      (by linarith [mul_le_mul j l (by norm_num) (by positivity)])⟩

variable {i : Hand2} (s : Sample i)

def t := s.L.f i.rev 0 ^ 2 * s.r^2
def d := depth s.p s.L i.rev
def δ := s.d * s.r^2 / 6
def U (x) := s.t⁻¹ * (W s.p s.L i (s.r*x) + depth s.p s.L i)
def e := s.t⁻¹ * depth s.p s.L i

/-- Oscillator deficit in the scaled coordinates. -/
def D (x) := (1/2 * x^2 - s.U x) / s.δ

def V (k x : ℝ) := 2*k^2 * (s.U x - s.e)

theorem tp : 0 < s.t :=
  mul_pos (pow_pos (s.peak.pos _ _) _) (pow_pos s.rp _)

theorem dp : 0 < s.d :=
  lt_of_lt_of_le (by norm_num) (s.peak.deep s.wide)

theorem δp : 0 < s.δ :=
  div_pos (mul_pos s.dp (pow_pos s.rp _)) (by norm_num)

theorem even : s.U.Even := fun x => by simp [U,s.peak.wall_even i _]

theorem zero : s.U 0 = 0 := by simp [U,depth]

theorem mono : MonotoneOn s.U (Ici 0) := fun _ a _ b l =>
  mul_le_mul_of_nonneg_left
    (add_le_add_left (s.peak.increasing i (mul_nonneg s.rp.le a) (mul_nonneg s.rp.le b)
      (mul_le_mul_of_nonneg_left l s.rp.le)) _)
    (inv_pos.mpr s.tp).le

theorem nonneg (x) : 0 ≤ s.U x := by
  rw [← s.zero,← even_abs s.even x]
  exact s.mono self_mem_Ici (abs_nonneg x) (abs_nonneg x)

theorem bend : Bend s.U (fun x => broad s.L i.rev (s.r*x) ^ 2) := by
  have b := s.peak.toGround.bend i |>.pull s.r 0
  simp only [add_zero] at b
  refine ((b.add (Bend.const _)).mul _).change fun x => ?_
  simp only [broad,t,add_zero]
  field_simp [s.rp.ne']

theorem upper (x) : s.U x ≤ 1/2 * x^2 := by
  refine s.bend.compare_right (Bend.quad.mul (1/2)) s.even (by intro t; simp)
    (by simp [s.zero]) x fun t _ => ?_
  obtain ⟨a,b⟩ := s.peak.broad_bound i.rev (s.r*t)
  linarith [pow_le_pow_left₀ a b 2]

theorem lower (x) : 1/2 * x^2 - s.δ*x^4 ≤ s.U x := by
  refine Bend.compare_right ((Bend.quad.mul _).sub (Bend.quart.mul _)) s.bend
    (by intro t; ring) s.even (by simp [s.zero]) x fun t _ => ?_
  unfold δ d
  linarith [s.peak.broad_sq_low s.wide (s.r*t)]

theorem bound (x) : s.D x ∈ Icc 0 (x^4) :=
  ⟨div_nonneg (sub_nonneg.mpr (s.upper x)) s.δp.le,
    (div_le_iff₀ s.δp).mpr (by linarith [s.lower x])⟩

theorem exact_gap (x) : s.δ * s.D x = 1/2 * x^2 - s.U x :=
  mul_div_cancel₀ _ s.δp.ne'

theorem sharp (x) :
    x^4 - 8589934592 * (s.r*|x| + 96*(s.r*|x|)^2) * x^4 ≤ s.D x := by
  let R := s.r*|x|
  let c := R+96*R^2
  have b : s.U x ≤ 1/2*x^2 - ((s.d-c)*s.r^2/6)*x^4 := by
    refine s.bend.compare_right ((Bend.quad.mul _).sub (Bend.quart.mul _))
      s.even (by intro t; ring) (by simp [s.zero]) x fun t ht => ?_
    have h : |s.r*t| ≤ R := by
      rw [abs_of_nonneg (mul_nonneg s.rp.le ht.1)]
      exact mul_le_mul_of_nonneg_left ht.2 s.rp.le
    unfold d c
    linarith [s.peak.broad_gap s.wide _ _ h]
  have rp : 0 ≤ R := mul_nonneg s.rp.le (abs_nonneg _)
  have cp : 0 ≤ c := by unfold c; positivity
  apply (le_div_iff₀ s.δp).mpr
  change (x^4 - 8589934592 * c * x^4) * s.δ ≤ _
  unfold δ
  have low : 1/8589934592 ≤ s.d := s.peak.deep s.wide
  linarith [mul_le_mul_of_nonneg_right low (show 0 ≤ c * x^4 * s.r^2 by positivity)]

theorem scale_V (k x) :
    s.V k x = s.r^2 * (k^2 * Q s.p i * W s.p s.L i (s.r*x)) := by
  have j : s.r^2 * Q s.p i * s.t = 2 := s.scale
  unfold V U e
  rw [← j]
  field_simp [s.tp.ne']
  ring

theorem pull_mode {k : ℝ} {y : Line} (h : Hom (fun x => k^2 * Q s.p i * W s.p s.L i x) y) :
    Hom (s.V k) (fun x => y (s.r*x)) := by
  have j := h.pull s.r 0
  simp only [add_zero] at j
  exact j.change fun x => by rw [s.scale_V]; ring

theorem positive_mode :
    Hom (s.V 1) (fun x => s.L.f i (s.r*x)) :=
  s.pull_mode (by simpa using s.peak.hom i)

theorem energy : s.e ∈ Icc (0:ℝ) 8 := by
  refine ⟨mul_nonneg (inv_pos.mpr s.tp).le (s.peak.depth_bound i).1, ?_⟩
  by_contra! n
  apply Hom.concavity_test s.positive_mode (fun x => s.peak.pos ..)
    (even_slope (fun x => by simp [s.peak.even i _]) s.positive_mode.diff)
  rintro x ⟨a,b⟩
  unfold V
  linarith [s.upper x, pow_le_pow_left₀ a.le b.le 2]

theorem ctD : Continuous s.D :=
  ((continuous_const.mul (continuous_id.pow _)).sub s.bend.ct).div_const _

theorem tame : Tame (-2) s.U := by
  have t := Tame.arg.sq.scale (1/2)
  obtain ⟨_,b⟩ := t.bound
  refine (b.smaller ?_).tame s.bend.ct
  exact fun x => (abs_of_nonneg (s.nonneg x)).trans_le
    ((s.upper x).trans (le_abs_self _))

theorem tame_V (k) : Tame (-2) (s.V k) :=
  (s.tame.sub ((Tame.const _).mono (by decide))).scale _

theorem area : action s.p s.L i = ∫ x, √(-s.V 1 x) := by
  have j := integral_pull (fun x => √(-(Q s.p i * W s.p s.L i x))) s.rp 0
  simp only [add_zero] at j
  simp only [s.scale_V,one_pow,one_mul, ← mul_neg (s.r^2), Real.sqrt_mul (sq_nonneg _),
    Real.sqrt_sq s.rp.le, integral_const_mul,j]
  rw [mul_inv_cancel_left₀ s.rp.ne']
  rfl

variable {S : ℕ → Sample i}

theorem δ_lim (r : Tendsto (fun n => (S n).r) atTop (𝓝 0)) :
    Tendsto (fun n => (S n).δ) atTop (𝓝 0) := by
  refine squeeze_zero (fun n => (S n).δp.le)
    (g := fun n => 8*(S n).r^2/6) ?_ ?_
  · intro n; exact div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right ((S n).peak.depth_bound _).2 (sq_nonneg _)) (by norm_num)
  · simpa using ((r.pow 2).const_mul 8).div_const 6

theorem D_lim (r : Tendsto (fun n => (S n).r) atTop (𝓝 0)) (x) :
    Tendsto (fun n => (S n).D x) atTop (𝓝 (x^4)) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le ?_ tendsto_const_nhds
    (fun n => (S n).sharp x) fun n => ((S n).bound x).2
  have h := r.mul_const |x|
  simpa using (((h.add ((h.pow 2).const_mul 96)).const_mul 8589934592).mul_const (x^4)).const_sub (x^4)

theorem U_lim (r : Tendsto (fun n => (S n).r) atTop (𝓝 0)) (x) :
    Tendsto (fun n => (S n).U x) atTop (𝓝 (1/2*x^2)) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le ?_ tendsto_const_nhds
    (fun n => (S n).lower x) fun n => (S n).upper x
  simpa using ((δ_lim r).mul_const (x^4)).const_sub (1/2*x^2)

theorem V_lim (r : Tendsto (fun n => (S n).r) atTop (𝓝 0))
    {E} (en : Tendsto (fun n => (S n).e) atTop (𝓝 E)) (k : ℝ) :
    TendstoLocallyUniformly (fun n => (S n).V k)
      (fun x => k^2*(x^2-2*E)) atTop := by
  rw [local_iff]
  intro R ε pos
  have t : Tendsto (fun n => 2*k^2*((S n).δ*R^4 + |(S n).e - E|)) atTop (𝓝 0) := by
    simpa using (((δ_lim r).mul_const (R^4)).add (en.sub_const E).abs).const_mul (2*k^2)
  filter_upwards [t.eventually (eventually_lt_nhds pos)] with n h x hx
  have u : |(S n).U x - 1/2*x^2| ≤ (S n).δ*R^4 := by
    rw [abs_of_nonpos (sub_nonpos.mpr ((S n).upper x))]
    have l : x^4 ≤ R^4 := (le_abs_self _).trans (by rw [abs_pow]; gcongr)
    linarith [(S n).lower x,mul_le_mul_of_nonneg_left l (S n).δp.le]
  rw [Real.dist_eq, V, show ∀ v w : ℝ, 2*k^2*(v-w)-k^2*(x^2-2*E)=
    2*k^2*((v-1/2*x^2)-(w-E)) by intros; ring, abs_mul,
    abs_of_nonneg (by positivity : 0 ≤ 2*k^2)]
  exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left
    ((abs_sub ..).trans (add_le_add_left u _)) (by positivity)) h

/-! ## Asymmetry of the action -/

def disk (x : ℝ) := √(1 - x^2)

theorem rim {R : ℝ} (r : 0 ≤ R) (h : s.e ≤ s.U R) (x : ℝ) (hx : R ≤ |x|) :
    √(-s.V 1 x) = 0 := by
  apply Real.sqrt_eq_zero_of_nonpos
  apply neg_nonpos.mpr
  refine mul_nonneg (by positivity) (sub_nonneg.mpr (h.trans ?_))
  rw [← even_abs s.even x]
  exact s.mono r (abs_nonneg x) hx

theorem rim_lim (r : Tendsto (fun n => (S n).r) atTop (𝓝 0))
    (en : Tendsto (fun n => (S n).e) atTop (𝓝 (1/2))) :
    ∀ᶠ n in atTop, (S n).e ≤ (S n).U (51/50) :=
  ((U_lim r (51/50)).sub en).eventually (eventually_ge_nhds (by norm_num)) |>.mono fun _ g => sub_nonneg.mp g

theorem action_lim (r : Tendsto (fun n => (S n).r) atTop (𝓝 0))
    (en : Tendsto (fun n => (S n).e) atTop (𝓝 (1/2))) :
    Tendsto (fun n => action (S n).p (S n).L i) atTop (𝓝 (∫ x, disk x)) := by
  simp only [area]
  refine tendsto_integral_filter_of_dominated_convergence
    ((Icc (-2) 2).indicator (fun _ => 4)) (Eventually.of_forall fun n =>
      ((S n).tame_V 1).ct.neg.sqrt.aestronglyMeasurable) ?_ ?_ ?_
  · filter_upwards [rim_lim r en] with n h
    refine Eventually.of_forall fun x => ?_
    rw [Real.norm_eq_abs,abs_of_nonneg (Real.sqrt_nonneg _)]
    by_cases j : x ∈ Icc (-2) 2
    · rw [indicator_of_mem j,V]
      exact Real.sqrt_le_iff.mpr ⟨by norm_num, by linarith [(S n).energy.2,(S n).nonneg x]⟩
    · rw [indicator_of_notMem j, (S n).rim (by norm_num) h x
        ((by norm_num : (51:ℝ)/50 ≤ 2).trans (le_of_not_ge (mt abs_le.mp j)))]
  · exact (integrable_indicator_iff measurableSet_Icc).mpr
      (continuous_const.continuousOn.integrableOn_compact isCompact_Icc)
  · refine Eventually.of_forall fun x => ?_
    rw [disk, show 1 - x^2 = -(1^2 * (x^2-2*(1/2))) by ring]
    exact (local_lim (V_lim r en 1) x).neg.sqrt

theorem action_lt (h : s.e ≤ s.U (51/50))
    (b : s.δ ≤ 1/100) (c : s.e + 7/10*s.δ ≤ 1/2) :
    action s.p s.L i < ∫ x, disk x := by
  let q := 1 - 6/5*s.δ
  have p : 0 < q := by unfold q; linarith
  let f x := √(-s.V 1 x)
  let g x := √(q*(1-(√q*x)^2))
  have le (x) : f x ≤ g x := by
    rcases le_total (51/50) |x| with l|l
    · exact (s.rim (by norm_num) h x l).trans_le (Real.sqrt_nonneg _)
    · apply Real.sqrt_le_sqrt
      rw [V,mul_pow, Real.sq_sqrt p.le]
      have x2 : x^2 ≤ (51/50)^2 := by rw [← sq_abs]; gcongr
      have m : q^2 ≤ 1 - 2*s.δ*x^2 := by
        unfold q
        linarith [mul_le_mul_of_nonneg_left b s.δp.le,
          mul_le_mul_of_nonneg_left x2 s.δp.le,s.δp]
      have en : 2*s.e < q := by unfold q; linarith [s.δp]
      linarith [s.lower x,mul_le_mul_of_nonneg_right m (sq_nonneg x)]
  have lt : f 0 < g 0 := by
    simp [f,g,V,s.zero]
    rw [← Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 2)]
    apply Real.sqrt_lt_sqrt (by linarith [s.energy.1])
    unfold q; linarith [s.δp]
  have cf : Continuous f := (s.tame_V 1).ct.neg.sqrt
  have cg : Continuous g := by unfold g; fun_prop
  have j : Integrable g := by
    refine cg.integrable_of_hasCompactSupport
      (.of_support_subset_isCompact (isCompact_Icc (a := -2) (b := 2)) fun x hx => ?_)
    apply abs_le.mp
    by_contra! e
    apply hx
    apply Real.sqrt_eq_zero_of_nonpos
    apply mul_nonpos_of_nonneg_of_nonpos p.le
    rw [mul_pow,Real.sq_sqrt p.le, ← sq_abs]
    have m : 1/2 ≤ q := by unfold q; linarith
    linarith [mul_le_mul m (pow_le_pow_left₀ (by norm_num) e.le 2) (by norm_num) p.le]
  have k := j.mono' cf.aestronglyMeasurable (Eventually.of_forall fun x =>
    (abs_of_nonneg (Real.sqrt_nonneg _)).trans_le (le x))
  have gain : (∫ x, f x) < ∫ x, g x := by
    rw [← sub_pos, ← integral_sub j k]
    exact integral_pos_of_integrable_nonneg_nonzero (cg.sub cf) (j.sub k)
      (fun x => sub_nonneg.mpr (le x)) (sub_pos.mpr lt).ne'
  rw [s.area]
  refine gain.trans_eq ?_
  have d := integral_pull disk (Real.sqrt_pos.mpr p) 0
  simp only [disk,add_zero] at d
  simp only [g,disk,Real.sqrt_mul p.le,integral_const_mul,d]
  exact mul_inv_cancel_left₀ (Real.sqrt_pos.mpr p).ne' _

end Sample

end

open Filter Set Topology

open MeasureTheory

namespace Osc

/-- Limiting potential in the oscillator scaling. -/
def pot (k E x : ℝ) := k^2 * (x^2 - 2*E)

theorem tame (k E) : Tame (-2) (pot k E) :=
  (Tame.arg.sq.sub ((Tame.const _).mono (by decide))).scale _

theorem grows {k : ℝ} (p : 0 < k) (E) : Grows (pot k E) :=
  Grows.scale ⟨1,zero_lt_one,2+2*E,fun x => by
    unfold w; nlinarith [sq_nonneg (|x|-1/2),sq_abs x]⟩ (pow_pos p _)

structure Wave (V y : Line) : Prop where
  hom : Hom V y
  unit : ‖jet y 0‖ = 1
  fleeting : Fleeting y

variable {k E : ℝ} {V y : Line}

theorem Wave.ne (h : Wave V y) : y ≠ 0 := by
  intro e
  have := h.unit
  simp [e] at this

theorem Wave.mass_pos (h : Wave V y) : 0 < mass y :=
  (h.fleeting 1).money_sq_pos h.ne

def gauss (x : ℝ) := Real.exp (-(x^2)/2)

theorem gauss_d (x) : HasDerivAt gauss (-x * gauss x) x := by
  unfold gauss
  convert! ((((hasDerivAt_id' x).fun_pow 2).fun_neg.div_const 2).exp) using 1
  ring

theorem gauss_hom : Hom (pot 1 (1/2)) gauss := by
  refine Bend.of gauss_d fun x => ?_
  convert! (hasDerivAt_id' x).neg.fun_mul (gauss_d x) using 1
  simp only [pot,Pi.neg_apply]
  ring

theorem gauss_fleeting : Fleeting gauss := by
  have b (x) : |gauss x| ≤ 1 := by
    rw [gauss,abs_of_pos (Real.exp_pos _)]
    exact Real.exp_le_one_iff.mpr (by nlinarith)
  exact (grows zero_lt_one _).hom_fleeting gauss_hom ((Cost.of_bounded b).tame gauss_hom.ct)

theorem ground (h : Wave (pot 1 E) y) (nn : ∀ x, 0 ≤ y x) : E = 1/2 := by
  have j := h.hom.exchange gauss_hom
    (Hom.wr_tail h.hom gauss_hom h.fleeting gauss_fleeting (tame ..) (tame ..))
  have p : 0 < money (fun x => y x * gauss x) := by
    obtain ⟨x,g⟩ := Function.ne_iff.mp h.ne
    exact ((h.fleeting 1).mul (gauss_fleeting 1)).money_pos
      (fun _ => mul_nonneg (nn _) (Real.exp_pos _).le)
      (Function.ne_iff.mpr ⟨x, mul_ne_zero g (Real.exp_pos _).ne'⟩)
  have m : 1-2*E = 0 := by
    apply (mul_eq_zero_iff_right p.ne').mp
    rw [← sub_eq_zero.mpr j, ← money_sub, ← money_scale]
    exact money_congr fun x => by unfold pot; ring
  linarith

def B (x : ℝ) := x^3 + (3/2)*x
def C (x : ℝ) := 3*x^2 + (3/2)
def H (k x : ℝ) := 3*x - pot k (1/2) x * B x

theorem Bd (x) : HasDerivAt B (C x) x := by
  simpa [C,B] using!
    ((hasDerivAt_id' x).fun_pow 3).add ((hasDerivAt_id' x).const_mul (3/2))

theorem Cd (x) : HasDerivAt C (6*x) x := by
  convert! (((hasDerivAt_id' x).fun_pow 2).const_mul (3:ℝ)).add_const (3/2) using 1
  ring

theorem Hd (k x) : HasDerivAt (H k) (3 - (k^2*(2*x)*B x + pot k (1/2) x*C x)) x := by
  have p : HasDerivAt (pot k (1/2)) (k^2*(2*x)) x := by
    convert! (((hasDerivAt_id' x).fun_pow 2).sub_const (2*(1/2))).const_mul (k^2) using 1
    ring
  simpa only [mul_one] using! ((hasDerivAt_id' x).const_mul 3).sub (p.mul (Bd x))

theorem virial (h : Wave (pot k (1/2)) y) :
    money (fun x => (3 + 3*k^2 - 8*k^2*x^4) * y x^2) = 0 := by
  let F x := B x * deriv y x ^ 2 - C x * (y x * deriv y x) + H k x * y x ^ 2
  have a : Tame (-3) B := by
    have t : Tame (-3) (fun x => x^3) := by simpa only [pow_succ] using! Tame.arg.sq.mul Tame.arg
    exact t.add ((Tame.arg.scale _).mono (by decide))
  have b : Tame (-2) C := (Tame.arg.sq.scale _).add ((Tame.const _).mono (by decide))
  have c : Tame (-5) (H k) :=
    ((Tame.arg.scale _).mono (by decide)).sub ((tame k _).mul a)
  have d := Hom.fleeting_d h.hom (tame k _) h.fleeting
  have t : Tame 1 F :=
    ((a.mul (d 2).sq).sub (b.mul ((h.fleeting 1).mul (d 2)))).add (c.mul (h.fleeting 3).sq)
  refine t.money_d fun x => ?_
  convert! (((Bd x).fun_mul ((h.hom.sec x).fun_pow 2)).sub
      ((Cd x).fun_mul ((h.hom.d x).fun_mul (h.hom.sec x)))).add
      ((Hd k x).fun_mul ((h.hom.d x).fun_pow 2)) using 1
  unfold H pot B C
  ring

def shift (k : ℝ) := 3/8 + 3/(8*k^2)

theorem fourth (h : Wave (pot k (1/2)) y) (p : 0 < k) :
    money (fun x => x^4 * y x^2) / mass y = shift k := by
  rw [div_eq_iff h.mass_pos.ne']
  apply mul_left_cancel₀ (show (8*k^2) ≠ 0 by positivity)
  rw [← sub_eq_zero, ← neg_zero, ← virial h]
  simp only [shift,mass, ← money_scale, ← money_sub, ← money_neg]
  exact money_congr fun x => by field_simp; ring

theorem normalize (ct : Continuous V) (g : Hom V y) (b : Fleeting y) (ne : y ≠ 0) :
    ∃ z, Wave V z ∧ ∀ x, 0 ≤ y x → 0 ≤ z x := by
  have p := norm_pos_iff.mpr (Hom.no_double ct g ne 0)
  exact ⟨_, ⟨Hom.scale g (‖jet y 0‖⁻¹), by
      rw [g.mul_jet,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr p)]
      exact inv_mul_cancel₀ p.ne', b.scale _⟩, fun _ => mul_nonneg (inv_pos.mpr p).le⟩

variable {i : Hand2}

theorem ground_wave (s : Sample i) :
    ∃ y, Wave (s.V 1) y ∧ ∀ x, 0 ≤ y x := by
  have f := (s.peak.toGround.fleeting i).pull s.rp 0
  simp only [add_zero] at f
  have p (x) := s.peak.pos i (s.r*x)
  obtain ⟨_,g,m⟩ := normalize (s.tame_V 1).ct s.positive_mode f
    (Function.ne_iff.mpr ⟨0,(p 0).ne'⟩)
  exact ⟨_,g,fun x => m x (p x).le⟩

theorem mode_wave (s : Sample i) (bad : Mode s.p s.L i k) : ∃ y, Wave (s.V k) y := by
  obtain ⟨y,g,b,ne⟩ := bad
  have f := b.pull s.rp 0
  simp only [add_zero] at f
  have m : (fun x => y (s.r*x)) ≠ 0 := by
    obtain ⟨x,a⟩ := Function.ne_iff.mp ne
    refine Function.ne_iff.mpr ⟨x/s.r, ?_⟩
    change y _ ≠ 0
    rwa [mul_div_cancel₀ _ s.rp.ne']
  obtain ⟨_,w,-⟩ := normalize (s.tame_V k).ct (s.pull_mode g) f m
  exact ⟨_,w⟩

variable {S : ℕ → Sample i} {Y : ℕ → Line}

/-- Compactness for unit Cauchy-data modes. -/
structure Limit (S : ℕ → Sample i) (Y : ℕ → Line) (k E : ℝ) (y : Line) : Prop where
  kp : 0 < k
  r : Tendsto (fun n => (S n).r) atTop (𝓝 0)
  seq (n) : Wave ((S n).V k) (Y n)
  wave : Wave (pot k E) y
  pt (x) : Tendsto (fun n => Y n x) atTop (𝓝 (y x))
  bd : ∃ C > 0, ∀ᶠ n in atTop, ∀ x, |Y n x| ≤ C

theorem limit (kp : 0 < k) (r : Tendsto (fun n => (S n).r) atTop (𝓝 0))
    (en : Tendsto (fun n => (S n).e) atTop (𝓝 E))
    (w : ∀ n, Wave ((S n).V k) (Y n)) {a}
    (init : Tendsto (fun n => jet (Y n) 0) atTop (𝓝 a)) :
    ∃ y, Limit S Y k E y := by
  obtain ⟨y,g,h⟩ := hom_solve (tame k E).ct 0 a
  rw [← h] at init
  have t := jet_hom_tends (tame k E).ct g (fun n => (w n).hom)
    (Sample.V_lim r en k) init
  have pt (x) : Tendsto (fun n => Y n x) atTop (𝓝 (y x)) := (local_lim t x).fst_nhds
  obtain ⟨B,p,b⟩ := local_bound g.ct_jet 6
  have c := add_pos p zero_lt_one
  have bd : ∀ᶠ n in atTop, ∀ x, |Y n x| ≤ B+1 := by
    filter_upwards [local_iff.mp t 6 1 zero_lt_one,
      (Sample.U_lim r 6).eventually (eventually_gt_nhds (by norm_num : (8:ℝ)<1/2*6^2))]
      with n j v x
    refine Hom.abs_of_core (w n).hom ((w n).fleeting 1) c.le ?_ x
    intro z neg
    have hz : |z| ≤ 6 := by
      by_contra! e
      apply not_lt.mpr neg
      apply mul_pos (by positivity)
      apply sub_pos.mpr
      rw [← even_abs (S n).even z]
      exact (S n).energy.2.trans_lt
        (v.trans_le ((S n).mono (show (0:ℝ) ≤ 6 by norm_num) (abs_nonneg z) e.le))
    have d := dist_triangle (jet (Y n) z) (jet y z) 0
    simp only [dist_zero_right] at d
    exact (norm_fst_le (jet (Y n) z)).trans
      (by linarith [b z hz, j z hz])
  have u : ‖jet y 0‖ = 1 :=
    tendsto_nhds_unique init.norm (tendsto_const_nhds.congr fun n => (w n).unit.symm)
  have m (x) := le_of_tendsto (pt x).abs (bd.mono fun _ j => j x)
  exact ⟨y,kp,r,w, ⟨g,u,
    (grows kp E).hom_fleeting g ((Cost.of_bounded m).tame g.ct)⟩, pt,_,c,bd⟩

theorem extract (kp : 0 < k) (r : Tendsto (fun n => (S n).r) atTop (𝓝 0))
    (en : Tendsto (fun n => (S n).e) atTop (𝓝 E))
    (w : ∀ n, Wave ((S n).V k) (Y n)) :
    ∃ φ : ℕ → ℕ, Tendsto φ atTop atTop ∧ ∃ y, Limit (S ∘ φ) (Y ∘ φ) k E y := by
  have b (n) : jet (Y n) 0 ∈ Metric.closedBall 0 1 := by simp [(w n).unit]
  obtain ⟨a,-,φ,m,t⟩ := (isCompact_closedBall ..).tendsto_subseq b
  have g := m.tendsto_atTop
  exact ⟨φ,g,limit kp (r.comp g) (en.comp g) (fun n => w (φ n)) t⟩

/-- Exact pairing identity. -/
theorem exchange (s : Sample i) {z : Line} (g : Wave (s.V k) z)
    (h : Wave (pot k E) y) (kp : 0 < k) :
    (E-s.e) * money (fun x => z x * y x) =
      s.δ * money (fun x => s.D x * (z x * y x)) := by
  have e := g.hom.exchange h.hom
    (Hom.wr_tail g.hom h.hom g.fleeting h.fleeting (s.tame_V _) (tame ..))
  apply mul_left_cancel₀ (show 2*k^2 ≠ 0 by positivity)
  rw [← sub_eq_zero, ← sub_eq_zero.mpr e]
  simp only [← money_scale, ← money_sub]
  refine money_congr fun x => ?_
  rw [← mul_assoc s.δ,s.exact_gap]
  unfold pot Sample.V
  ring

theorem cash_lim {F : ℕ → Line} {f b : Line} (c : ∀ n, Continuous (F n))
    (d : Continuous f) (ib : Integrable b)
    (bd : ∀ᶠ n in atTop, ∀ x, |F n x| ≤ b x)
    (t : ∀ x, Tendsto (fun n => F n x) atTop (𝓝 (f x))) :
    Tendsto (fun n => money (F n)) atTop (𝓝 (money f)) := by
  have m x := le_of_tendsto (t x).abs (bd.mono fun _ h => h x)
  rw [money_eq d (ib.mono' d.aestronglyMeasurable (Eventually.of_forall m))]
  refine (tendsto_integral_filter_of_dominated_convergence b
    (Eventually.of_forall fun n => (c n).aestronglyMeasurable)
    (bd.mono fun _ h => Eventually.of_forall h) ib (Eventually.of_forall t)).congr' ?_
  exact bd.mono fun n h => (money_eq (c n)
    (ib.mono' (c n).aestronglyMeasurable (Eventually.of_forall h))).symm

def gap (s : Sample i) := (1/2 - s.e)/s.δ

theorem Limit.gap_lim (h : Limit S Y k (1/2) y) :
    Tendsto (gap ∘ S) atTop (𝓝 (shift k)) := by
  obtain ⟨C,-,b⟩ := h.bd
  have j n := (h.seq n).hom.ct.mul h.wave.hom.ct
  have den : Tendsto (fun n => money fun x => Y n x * y x) atTop (𝓝 (mass y)) := by
    refine cash_lim j (h.wave.hom.ct.pow 2)
      ((h.wave.fleeting 2).integrable.abs.const_mul C) ?_ ?_
    · exact b.mono fun n z x => (abs_mul ..).trans_le
        (mul_le_mul_of_nonneg_right (z x) (abs_nonneg _))
    · intro x; rw [sq]; exact (h.pt x).mul_const _
  rw [← fourth h.wave h.kp]
  have quart : Tame (-4) (fun x => x^4) :=
    Tame.arg.sq.sq.change fun x => by ring
  have num := cash_lim (fun n => (S n).ctD.mul (j n))
    (quart.ct.mul (h.wave.hom.ct.pow 2))
    ((quart.mul (h.wave.fleeting 6)).integrable.abs.const_mul C)
    (b.mono fun n z x => by
      have d := (S n).bound x
      simp only [Pi.mul_apply]
      rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg d.1,
        abs_of_nonneg (by positivity : 0 ≤ x^4), mul_left_comm C]
      exact mul_le_mul d.2 (mul_le_mul_of_nonneg_right (z x) (abs_nonneg _))
        (by positivity) (by positivity))
    (fun x => by rw [sq]; exact (Sample.D_lim h.r x).mul ((h.pt x).mul_const _))
  refine (num.div den h.wave.mass_pos.ne').congr' ?_
  filter_upwards [den.eventually (eventually_gt_nhds h.wave.mass_pos)] with n hn
  exact (div_eq_div_iff hn.ne' (S n).δp.ne').mpr
    ((mul_comm ..).trans (exchange (S n) (h.seq n) h.wave h.kp).symm)

theorem experiment (i : Hand2) :
    ∃ S : ℕ → Sample i,
      Tendsto (fun n => (S n).r) atTop (𝓝 0) ∧
      Tendsto (fun n => (S n).e) atTop (𝓝 (1/2)) ∧
      Tendsto (gap ∘ S) atTop (𝓝 (shift 1)) := by
  choose S b using fun n : ℕ => Sample.tiny i (R := 1/(n+1)) (by positivity)
  have r := squeeze_zero (fun n => (S n).rp.le) b tendsto_one_div_add_atTop_nhds_zero_nat
  obtain ⟨E,-,φ,m,en⟩ := isCompact_Icc.tendsto_subseq (fun n => (S n).energy)
  choose Y w p using fun n => ground_wave (S (φ n))
  obtain ⟨ψ,t,y,h⟩ := extract (S := S ∘ φ) zero_lt_one (r.comp m.tendsto_atTop) en w
  have e := ground h.wave fun x =>
    ge_of_tendsto (h.pt x) (Eventually.of_forall fun n => p (ψ n) x)
  subst E
  exact ⟨_,h.r,en.comp t,h.gap_lim⟩

end Osc

open Osc

theorem varies (i : Hand2) (A : ℝ) :
    ∃ p L, Sheet p ∧ Ground p L ∧ action p L i ≠ A := by
  by_contra! bad
  obtain ⟨S,r,en,g⟩ := experiment i
  have eq n := bad _ _ (S n).sheet (S n).peak.toGround
  have t := Sample.action_lim r en
  simp only [eq] at t
  have area := tendsto_nhds_unique t tendsto_const_nhds
  obtain ⟨n,b,d,h⟩ := ((Sample.rim_lim r en).and
    (((Sample.δ_lim r).eventually (eventually_le_nhds (by norm_num : (0:ℝ)<1/100))).and
      (g.eventually (eventually_ge_nhds (by norm_num [shift] : 7/10 < shift 1))))).exists
  have j : 7/10 * (S n).δ ≤ 1/2 - (S n).e := (le_div_iff₀ (S n).δp).mp h
  exact ((S n).action_lt b d (by linarith)).ne ((eq n).trans area.symm)

theorem misses (i : Hand2) {k : ℝ} (p : 1 < k) :
    ∃ p L, Sheet p ∧ Ground p L ∧ ¬Mode p L i k := by
  by_contra! bad
  obtain ⟨S,r,en,g⟩ := experiment i
  choose Y w using fun n => mode_wave (S n) (bad _ _ (S n).sheet (S n).peak.toGround)
  obtain ⟨φ,m,_,h⟩ := extract (zero_lt_one.trans p) r en w
  have lt : shift k < shift 1 := by
    unfold shift
    gcongr
  exact lt.ne (tendsto_nhds_unique h.gap_lim (g.comp m))

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.Radii.Cell
