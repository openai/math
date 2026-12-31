module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.Ch.Tree
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.Ch.Hinge.Hinge
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManCoordsTX

import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.FilterAll
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.Grow
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.RealArith

/-!
# Wave energy at calendar scales

Translate the energy estimate into weighted bounds on jets. In particular,
low-frequency Cauchy data remain low-frequency over a short interval in the
presence of low-frequency residual (`short`).

We also record the elementary linear operations on these estimates.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.Ch.Hinge

set_option autoImplicit false

@[expose] public section

noncomputable section

open SmoothBranching.Extensions
open scoped Extensions.Matrix FilterAll RealArith Ultra.Grow

open _root_.Filter _root_.Set Topology MeasureTheory
open Ultra Param EAlg Bichar
open scoped _root_.ContDiff Matrix Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise

open scoped Tree.Fast FastInstances.Normed
local notation "X" => V 4
local notation "Y" => V 3
local notation "U" => Ten ℂ

sb_fix_matrix

variable {s t : Hy ℝ} {x : Hy Y} {z : Hy X}
  {c : Hy Coeff} {u : Hy CFld}

/-! ## Scale energy -/

section Disk
open WJ Ch.Tree

abbrev KitRig := Rig SymIx

lemma kitRig [Gate.StressAPI] {G : Hy (Set (Mat 4 4))} (sG : Std YY G)
    (hG : Ev (IsCompact G ∧ ∀ a ∈ G, GoodA a)) {D : Hy ℝ} (sD : Std YY D) :
    ∃ R : Hy KitRig, Std YY R ∧ Ev (R.G = G ∧ 1 ≤ R.B ∧ D ≤ R.B) := by
  apply (sG.map₂ sD (fun G D (R : KitRig) => R.G = G ∧ 1 ≤ R.B ∧ D ≤ R.B)).ev_exists.mp
  filter_upwards [hG] with i h
  obtain ⟨R,e,v⟩ := exists_rig (I := SymIx) h.1 (fun a ha =>
    ⟨(h.2 a ha).1, by rw [(h.2 a ha).2]; norm_num⟩)
    (show 0 < max D 1 from zero_lt_one.trans_le (le_max_right ..))
  exact ⟨R,e,by rw [v]; exact ⟨le_max_right .., le_max_left ..⟩⟩

lemma fair_of_jet {c : Coeff} {z : X} {R : KitRig}
    (h : (c z).a ∈ R.G) (h₁ : ContDiffAt ℝ 1 c z)
    (hn : ∀ᶠ y in 𝓝 z, (c y).a 0 0 = -1)
    (hb : jnorm 1 c z ≤ R.B) :
    Fair R c z :=
  ⟨h,h₁,hn,(norm_le_jnorm ..).trans hb, fun i =>
    (norm_pd_le i c z).trans ((fderiv_le_jnorm le_rfl).trans hb)⟩

/-- Time growth with three levels of overhead. -/
def toll (R : KitRig) (n : ℕ) (s t : ℝ) :=
  Real.exp (R.rate * (n+4) * |t-s|)

lemma one_le_toll (R : KitRig) (n : ℕ) (s t : ℝ) : 1 ≤ toll R n s t :=
  let h := zero_lt_one.trans_le R.one_le_rate
  Real.one_le_exp (by positivity)

variable [Scale]

local notation "Alphabet" => Finset (Fin 4)
local notation "Word4" => List (Fin 4)

/-- Energy assumptions on a disk. -/
structure Disk (R : Hy KitRig) (c : Hy Coeff) (u : Hy CFld)
    (s t a b : Hy ℝ) : Prop where
  std : Std YY R
  lower : Ev (1 ≤ R.B)
  outer : Std YY b
  radii : Ev (0 < a ∧ a < b)
  coeff {z : Hy X} :
    Ev (z 0 ∈ uIcc s t ∧ rad (sp z) ≤ b) →
      Ev (Fair R c z) ∧ Typed b0 0 c z
  field {m : Hy ℕ} {z : Hy X} :
    Std YY m → Ev (z 0 ∈ uIcc s t ∧ rad (sp z) ≤ b) →
      Ev (ContDiffAt ℝ m u z)
  edge {r : Hy ℝ} {x : Hy Y} :
    Ev (r ∈ uIcc s t ∧ rad x ∈ Icc a b) →
      Ev ((s ≤ t ∧ ∀ v, (Gate.waveCone (c (tx r x)).a).causal v → 0 ≤ x ⬝ᵥ sp v)
          ∨ u =ᶠ[𝓝 (tx r x)] 0)

namespace Disk

variable [Fact Scale.Ok] {m n : Hy ℕ} {p d : Hy ℝ}
  {R : Hy KitRig} {A : Alphabet}

private def loss := -3 * b0

private lemma small (hm : Std YY m) (hp : Ev (floorRate ≤ p)) :
    Ev ((1 + 2 * hh ^ p * hh ^ loss)^m ≤ 2) := by
  have h₂ := scaleOk.strict_rpow (.const (floorRate + loss)) (.of_forall (by
    norm_num [floorRate, loss, b, b0]))
  have e : Ev (hh ^ p * hh ^ loss = hh ^ (p + loss)) :=
    scaleOk.pos.mono fun h => (Real.rpow_add h ..).symm
  have hl := scaleOk.rpow_le (hp.mono fun h => add_le_add_left h loss)
  refine (Warm.of_isOpen (x := 2 * hh ^ p * hh ^ loss)
    (P := fun v => (1 + v)^m < 2) ⟨0,.const _, .of_forall (by simp), ?_⟩
    (hm.map (fun n (v : ℝ) => (1+v)^n < 2)) (.of_forall (isOpen_lt (by fun_prop) continuous_const))).mono le_of_lt
  simp only [dist_zero_right, Real.norm_eq_abs]
  ugrow [e, hl, h₂, level_le_sub]

private lemma deriv_tame (hm : Std YY m) (h : Ev (Fair R c z)) (hB : Ev (1 ≤ R.B))
    (hc : Typed b0 0 c z) (i : Hy (Fin 4)) :
    Ev (Tame m R.B (hh ^ loss) (pd i c) z) := by
  refine ev_forall.mpr fun w => ev_imp.mpr fun hw => ?_
  by_cases he : Ev (w.length = 0)
  · filter_upwards [h,he] with j h he
    rw [he, List.length_eq_zero_iff.mp he, pow_zero, mul_one]
    exact h.deriv i
  have hv := ((hc.pd i).jet hm).val_pds hw
  have hl := (scaleOk.rpow_lt_rpow ((hm.of_le hw).map (fun j => 0 - b0 - j*b0))
    ((hm.of_le hw).map (fun j => loss*j))).mpr (by
      filter_upwards [ev_not.mpr he] with j hlen
      have h1 : (1:ℝ) ≤ w.length := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hlen
      unfold loss
      have hp : 0 < b0 := by unfold b0; positivity
      rarith [hp,hp*h1])
  have ee : Ev ((hh ^ loss) ^ w.length = hh ^ (loss * w.length)) :=
    scaleOk.pos.mono fun h => by rw [Real.rpow_mul h.le, Real.rpow_natCast]
  ugrow [hv, hl, ee, hB, scaleOk.rpow_pos (loss*w.length)]

variable {a b : Hy ℝ}

private lemma setting (H : Disk R c u s t a b) (hm : Std YY m)
    (hp : Ev (floorRate ≤ p)) (hA : ∀ i, i ≠ 0 → i ∈ A)
    (hz : Ev (z 0 ∈ uIcc s t ∧ rad (sp z) ≤ b)) :
    Ev (Setting R A (hh ^ p) m (hh ^ loss) c u z) := by
  obtain ⟨h,hc⟩ := H.coeff hz
  have hd : Ev (∀ i, Tame m R.B (hh ^ loss) (pd i c) z) :=
    ev_forall.mpr (deriv_tame hm h H.lower hc)
  have hu := H.field (hm.map (·+2)) hz
  simp only [Nat.cast_add, Nat.cast_ofNat] at hu
  exact filter_all _ =>
    ⟨⟨hA, ¡(scaleOk.rpow_pos p), Real.rpow_le_one
        (¡scaleOk.pos).le (¡scaleOk.lt_one).le (floor_pos.le.trans ¡hp),
       ¡(scaleOk.rpow_pos loss), R.bound, ¡(small hm hp),
       ¡(hc.jet hm).cd, (¡h).normalized, (¡h).value, ¡hd⟩,
      (¡h).mem,(¡h).coeff, ¡hu⟩

/-- Source or data energy: word costs sum with one spare power. -/
private lemma sum_le {E : Type} [NormedAddCommGroup E] (f : Hy (Word4 → E))
    (A : Alphabet) (hm : Std YY m) (p d : Hy ℝ) {D : Hy ℝ} (hD : Ev (0 < D))
    (hf : ∀ w : Hy Word4, Ev (w ∈ words A m) →
      ‖f w‖ ≲[sub] hh ^ (d - w.length*p) * D) :
    Ev (sumsq A (hh ^ p) m f ≤ (hh ^ (d-1) * D)^2) := by
  let q : Hy (Word4 → ℝ) := fun w => ((hh ^ p) ^ w.length)^2 * ‖f w‖^2
  obtain ⟨w,hw⟩ := ev_exists.mp (.of_forall ((words A m).exists_max_image q ⟨[],nil_mem⟩))
  have hsum : Ev (sumsq A (hh ^ p) m f ≤ (words A m).card * q w) :=
    hw.mono fun h => by
      simpa only [sumsq,q,Finset.sum_const,nsmul_eq_mul] using (Finset.sum_le_sum h.2)
  suffices ha : Ev ((words A m).card * q w ≤ (hh^(d-1)*D)^2) from
    filter_all _ => (¡hsum).trans ¡ha
  have e : Ev ((hh ^ p) ^ w.length * hh ^ (d-w.length*p) = hh ^ (d-1) * hh) :=
    scaleOk.pos.mono fun h => by
      rw [← Real.rpow_mul_natCast h.le, ← Real.rpow_add h, Real.rpow_sub_one (ne_of_gt h),
        div_mul_cancel₀ _ h.ne']
      congr 1
      ring
  have sc := (hm.map (fun n => ((words A n).card : ℝ))).level_bound.mono level_le_sub
  unfold q
  ugrow [sc, e, hf w (hw.mono (·.1)), scaleOk.strict, scaleOk.rpow_pos (d-1), hD]

/-- Word estimate at a terminal slice. -/
lemma read [Gate.StressAPI]
    (H : Disk R c u s t a b) (hn : Std YY n)
    (hp : Ev (floorRate ≤ p)) (hA : ∀ i, i ≠ 0 → i ∈ A)
    (hi : ∀ y : Hy Y, Ev (rad y ≤ b) →
      ∀ w : Hy Word4, Ev (w ∈ words A (n+3)) →
        ‖j1 (pds w u) (tx s y)‖ ≲[sub] hh ^ (d - w.length*p))
    (hf : ∀ z : Hy X, Ev (z 0 ∈ uIcc s t ∧ rad (sp z) ≤ b) →
      ∀ w : Hy Word4, Ev (w ∈ words A (n+3)) →
        ‖pds w (slate c u) z‖ ≲[sub] hh ^ (d - w.length*p) * toll R n s (z 0))
    {δ : Hy ℝ} (sd : Std YY δ) (pos : Ev (0 < δ)) (hx : Ev (rad x + 2*δ ≤ a))
    {w : Hy Word4} (hw : Ev (w ∈ words A n)) :
    ‖j1 (pds w u) (tx t x)‖ ≲[sub] hh ^ (d-1-(n+3:ℝ)*p) * toll R n s t := by
  have hm := hn.map (·+3)
  have earn : Ev (∀ r, R.amplitude (n+3) (hh ^ (d-1)) |r-s| =
      hh ^ (d-1) * toll R n s r) :=
    .of_forall fun _ => by
      have e : ((n+3:ℕ):ℝ) + 1 = n + 4 := by push_cast; ring
      rw [Rig.amplitude, toll, e]
  have start : Ev (∀ y, rad y ≤ b →
      energy A (hh^p) (n+3) u (tx s y) ≤ (hh^(d-1))^2) := by
    refine ev_forall.mpr fun y => ev_imp.mpr fun hy => ?_
    simpa only [mul_one,energy] using sum_le (fun w => j1 (pds w u) (tx s y)) A hm p d (D := 1)
      (.of_forall one_pos) (by simpa only [mul_one] using hi y hy)
  have thru : Ev (∀ r ∈ uIcc s t, ∀ y, rad y ≤ b →
      Setting R A (hh ^ p) (n+3) (hh ^ loss) c u (tx r y) ∧
      force A (hh ^ p) (n+3) (slate c u) (tx r y) ≤
        (R.amplitude (n+3) (hh ^ (d-1)) |r-s|)^2) := by
    refine ev_forall.mpr fun r => ev_imp.mpr fun hr =>
      ev_forall.mpr fun y => ev_imp.mpr fun hy => ?_
    have hz : Ev ((tx r y) 0 ∈ uIcc s t ∧ rad (sp (tx r y)) ≤ b) := by
      simpa only [tx_zero, sp_tx] using hr.and hy
    refine (H.setting hm hp hA hz).and ?_
    have cost := sum_le (fun w => pds w (slate c u) (tx r y)) A hm p d (D := toll R n s r)
      (.of_forall (Real.exp_pos _)) (hf _ hz)
    filter_upwards [cost, earn] with i cost earn
    rw [earn]
    exact cost
  have hedge : Ev (∀ r ∈ uIcc s t, ∀ y, rad y ∈ Icc a b →
      (s ≤ t ∧ ∀ v, (Gate.waveCone (c (tx r y)).a).causal v → 0 ≤ y ⬝ᵥ sp v)
          ∨ u =ᶠ[𝓝 (tx r y)] 0) :=
    ev_forall.mpr fun _ => ev_imp.mpr fun hr => ev_forall.mpr fun _ =>
      ev_imp.mpr fun hy => H.edge (hr.and hy)
  have hwnd : Ev (Window R A (hh^p) (n+3) (hh^loss) c u s t a b (hh^(d-1))) :=
    filter_all _ =>
      ⟨(¡H.radii).1,(¡H.radii).2,fun _ hr _ hy => ((¡thru) _ hr _ hy).1,
       ¡hedge, ¡start, fun _ hr _ hy => ((¡thru) _ hr _ hy).2⟩
  let M : Hy ℝ := (δ⁻¹ + 1)^3 * 27 * area b * R.D
  have hm : Std YY M := by unfold M; ustd [sd, H.outer, H.std]
  refine Budget.Bound.trans (.of_le (.of_forall (norm_nonneg _)) ?_)
    ((hm.level_bound.mono level_le_sub).mul_left .rfl)
  filter_upwards [hwnd, scaleOk.rpow_pos (d-1), hw, pos, hx, earn, scaleOk.pos]
    with i hwnd h₁ hw pos hx earn h
  refine (hwnd.read h₁ hw pos hx).trans_eq ?_
  rw [earn, Real.rpow_sub h _ ((n+3:ℝ)*p), ← Real.rpow_mul_natCast h.le,
    Nat.cast_add, Nat.cast_ofNat, mul_comm p]
  unfold M
  ring

end Disk
end Disk

/-! ## States on a slice -/

/-- Basic regularity at a time (support condition through all times). -/
structure Lit (t : Hy ℝ) (u : Hy CFld) : Prop where
  supp : Ev (∀ z, 0.35 < ‖sp z‖ → u z = 0)
  cd {m : Hy ℕ} : Std YY m → Ev (∀ x, ContDiffAt ℝ m u (tx t x))

variable {v : Hy CFld}

/-- The field is homogeneous modulo low frequencies. -/
structure Echo [Scale] (c : Hy Coeff) (t : Hy ℝ) (u : Hy CFld) : Prop where
  lit : Lit t u
  low : Low floorRate (sliceAt (slate c u) t)

/-- Cauchy data vanish modulo low frequencies. -/
structure Dim [Scale] (t : Hy ℝ) (u : Hy CFld) : Prop where
  lit : Lit t u
  low : Low floorRate (sliceAt u t)
  vel : Low floorRate (velocity u t)

lemma slice_add (u v : CFld) (t : ℝ) : sliceAt (u + v) t = sliceAt u t + sliceAt v t := rfl

lemma slice_sub (u v : CFld) (t : ℝ) : sliceAt (u - v) t = sliceAt u t - sliceAt v t := rfl

lemma slice_star (u : CFld) (t : ℝ) : sliceAt (star u) t = star (sliceAt u t) := rfl

lemma pd_star {u : CFld} {z : X} (h : DifferentiableAt ℝ u z) (i : Fin 4) :
    pd i (star u) z = star (pd i u z) :=
  pd_clm_comp (starL' ℝ).toContinuousLinearMap h

lemma velocity_neg (u : CFld) (t : ℝ) : velocity (-u) t = -velocity u t := by
  ext x : 1
  exact pd_neg

lemma slate_neg {u : CFld} {z : X} (hu : ContDiffAt ℝ 2 u z) (c : Coeff) :
    slate c (-u) z = -slate c u z := by
  have e := Tree.residual_smul (c := c) (-1) hu
  simp only [neg_smul,one_smul] at e
  exact e

lemma slate_congr {u v : CFld} {z : X} (c : Coeff)
    (he : u =ᶠ[𝓝 z] v) : slate c u z = slate c v z := by
  unfold slate
  rw [WJ.j2_congr he]

lemma germ_out {u : CFld} {r : ℝ} (hu : ∀ z, r < ‖sp z‖ → u z = 0)
    {z : X} (hz : r < ‖sp z‖) : u =ᶠ[𝓝 z] 0 :=
  (continuous_sp.norm.continuousAt.eventually (lt_mem_nhds hz)).mono hu

lemma slate_out {u : CFld} {r : ℝ} (hu : ∀ z, r < ‖sp z‖ → u z = 0)
    (c : Coeff) (z : X) (hz : r < ‖sp z‖) :
    slate c u z = 0 :=
  (slate_congr c (germ_out hu hz)).trans Tree.residual_zero

lemma vel_out {u : CFld} {r : ℝ} (hu : ∀ z, r < ‖sp z‖ → u z = 0)
    (t : ℝ) (x : Y) (hx : r < ‖x‖) : velocity u t x = 0 :=
  (germ_out (z := tx t x) hu (by simpa using hx)).pd_eq.trans pd_zero

namespace Lit

lemma zero : Lit t 0 where
  supp := .of_forall (fun _ _ => rfl)
  cd _ := .of_forall fun _ => contDiffAt_const

variable (hu : Lit t u)
include hu

lemma cd_at {m : Hy ℕ} (hm : Std YY m) (x : Hy Y) :
    Ev (ContDiffAt ℝ m u (tx t x)) :=
  (hu.cd hm).mono (· x)

lemma cd₂ : Ev (∀ x, ContDiffAt ℝ 2 u (tx t x)) := by
  simpa using hu.cd (.const 2)

lemma diff : Ev (∀ x, DifferentiableAt ℝ u (tx t x)) :=
  hu.cd₂.mono fun h x => (h x).differentiableAt (by decide)

lemma add (hv : Lit t v) : Lit t (u+v) where
  supp := by
    filter_upwards [hu.supp, hv.supp] with i hu hv z h
    rw [Pi.add_apply, hu z h, hv z h, add_zero]
  cd hm := filter_all _ => fun x => ((¡(hu.cd hm)) x).add ((¡(hv.cd hm)) x)

lemma neg : Lit t (-u) where
  supp := hu.supp.mono fun h z hz => by rw [Pi.neg_apply, h z hz, neg_zero]
  cd hm := (hu.cd hm).mono fun h x => (h x).neg

protected lemma sub (hv : Lit t v) : Lit t (u-v) := by
  simp only [sub_eq_add_neg]
  exact hu.add hv.neg

protected lemma star : Lit t (star u) where
  supp := hu.supp.mono fun h z hz => by rw [Pi.star_apply, h z hz, star_zero]
  cd hm := (hu.cd hm).mono fun h x =>
    (starL' ℝ).contDiff.contDiffAt.comp _ (h x)

lemma vel_add (hv : Lit t v) : Ev (velocity (u+v) t = velocity u t + velocity v t) :=
  filter_all _ => funext fun x => pd_add ((¡hu.diff) x) ((¡hv.diff) x)

lemma vel_sub (hv : Lit t v) : Ev (velocity (u-v) t = velocity u t - velocity v t) :=
  filter_all _ => funext fun x => pd_sub ((¡hu.diff) x) ((¡hv.diff) x)

lemma vel_star : Ev (velocity (star u) t = star (velocity u t)) :=
  hu.diff.mono fun h => funext fun x => pd_star (h x) _

lemma slate_add (hv : Lit t v) (c : Hy Coeff) :
    Ev (sliceAt (slate c (u+v)) t = sliceAt (slate c u) t + sliceAt (slate c v) t) :=
  filter_all _ => funext fun x => Tree.residual_add ((¡hu.cd₂) x) ((¡hv.cd₂) x)

lemma slate_neg_eq (c : Hy Coeff) :
    Ev (sliceAt (slate c (-u)) t = -sliceAt (slate c u) t) :=
  hu.cd₂.mono fun h => funext fun x => slate_neg (h x) c

lemma slate_sub (hv : Lit t v) (c : Hy Coeff) :
    Ev (sliceAt (slate c (u-v)) t = sliceAt (slate c u) t - sliceAt (slate c v) t) := by
  filter_upwards [hu.slate_add hv.neg c, hv.slate_neg_eq c] with i ha hb
  simp only [sub_eq_add_neg, ha, hb]

lemma slate_star (c : Hy Coeff) :
    Ev (sliceAt (slate c (star u)) t = star (sliceAt (slate c u) t)) :=
  hu.cd₂.mono fun h => funext fun x => Tree.residual_star (h x)

end Lit

variable [Scale]

section
variable [Fact Scale.Ok]

namespace Dim

lemma add (hu : Dim t u) (hv : Dim t v) : Dim t (u+v) :=
  ⟨hu.lit.add hv.lit, hu.low.add hv.low,
    (hu.vel.add hv.vel).congr ((hu.lit.vel_add hv.lit).mono Eq.symm)⟩

protected lemma sub (hu : Dim t u) (hv : Dim t v) : Dim t (u-v) :=
  ⟨hu.lit.sub hv.lit, hu.low.sub hv.low,
    (hu.vel.sub hv.vel).congr ((hu.lit.vel_sub hv.lit).mono Eq.symm)⟩

lemma neg (hu : Dim t u) : Dim t (-u) :=
  ⟨hu.lit.neg, hu.low.neg,
    hu.vel.neg.congr (.of_forall (velocity_neg ..).symm)⟩

protected lemma star (hu : Dim t u) : Dim t (star u) :=
  ⟨hu.lit.star, hu.low.star, hu.vel.star.congr (hu.lit.vel_star.mono Eq.symm)⟩

end Dim

namespace Echo

lemma add (hu : Echo c t u) (hv : Echo c t v) : Echo c t (u+v) :=
  ⟨hu.lit.add hv.lit,
    (hu.low.add hv.low).congr ((hu.lit.slate_add hv.lit c).mono Eq.symm)⟩

protected lemma sub (hu : Echo c t u) (hv : Echo c t v) : Echo c t (u-v) :=
  ⟨hu.lit.sub hv.lit,
    (hu.low.sub hv.low).congr ((hu.lit.slate_sub hv.lit c).mono Eq.symm)⟩

protected lemma star (hu : Echo c t u) : Echo c t (star u) :=
  ⟨hu.lit.star, hu.low.star.congr ((hu.lit.slate_star c).mono Eq.symm)⟩

end Echo
end

section
variable [Fact Scale.Ok] {p : Hy ℝ}

lemma Low.pi {I E A : Type} [Fintype I]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup A] [NormedSpace ℝ A]
    {f : Hy (E → I → A)} (hf : ∀ i : I, Low p (fun x => f x i)) :
    Low p f := by
  have aux (s : Finset I) : ∃ d : Hy ℝ, Std YY d ∧ ∀ i ∈ s, ∀ x : Hy E,
      Typed p d (fun x => f x i) x := by
    classical
    induction s using Finset.induction with
    | empty => exact ⟨_,.const 0, by simp⟩
    | @insert i s _ ih =>
      obtain ⟨d,sd,h⟩ := hf i
      obtain ⟨e,se,g⟩ := ih
      refine ⟨_,sd.map₂ se min,fun j hj x => ?_⟩
      rcases Finset.mem_insert.mp hj with rfl|hj
      · exact (h x).mono_cost (.of_forall (min_le_left ..))
      · exact (g j hj x).mono_cost (.of_forall (min_le_right ..))
  obtain ⟨d,sd,h⟩ := aux Finset.univ
  exact ⟨d,sd,fun x => Typed.pi (fun i => h i (Finset.mem_univ i) x)⟩

lemma low_gradient {u : Hy CFld} (hu : Lit t u) (sp : Std YY p)
    (hf : Low p (sliceAt u t)) (hv : Low p (velocity u t)) :
    Low p (fun x => grad u (tx t x)) := by
  refine Low.pi fun i => ?_
  cases i using Fin.cases with
  | zero => exact hv
  | succ i =>
    exact (hf.pd_low sp i).congr <|
      hu.diff.mono fun h => funext fun x => pd_tx_right (h x) i

end

open WJ

lemma Dim.j1_low [Fact Scale.Ok] (hu : Dim t u) :
    Low floorRate (fun x => j1 u (tx t x)) :=
  hu.low.prodMk (low_gradient hu.lit (.const _) hu.low hu.vel)

lemma dim_of_j1 [Fact Scale.Ok] (hu : Lit t u)
    (h : Low floorRate (fun x => j1 u (tx t x))) : Dim t u :=
  let ⟨d,sd,v⟩ := h
  ⟨hu, ⟨d,sd,fun x => (v x).fst⟩, ⟨d,sd,fun x => (v x).snd.apply 0⟩⟩

omit [Scale] in
lemma Lit.cd_spacetime (hu : Lit (z 0) u) {m : Hy ℕ} (sm : Std YY m) :
    Ev (ContDiffAt ℝ m u z) := by
  simpa using hu.cd_at sm (sp z)

lemma Lit.slate (hu : Lit t u) {C : Hy Studio} (H : Glass C c)
    (ht : Ev (t ∈ Icc C.lo C.hi)) : Lit t (Ch.slate c u) where
  supp := hu.supp.mono fun h => slate_out h c
  cd {m} sm := ev_forall.mpr fun x =>
    filter_all _ => Tree.residual_cd
      (¡((H.typed (z := tx t x) ht).jet sm).cd)
      (by
        have h := ¡(hu.cd_at (sm.map (·+2)) x)
        simpa only [Nat.cast_add,Nat.cast_ofNat] using h)

/-! ## Short time propagation -/

open Ch.Tree

section Short

local notation "W3" => List (Fin 3)
local notation "W4" => List (Fin 4)
private def spatial : Finset (Fin 4) := Finset.univ.erase 0

omit [Scale] in
private lemma lift_word {m : ℕ} {v : W4} (h : v ∈ words spatial m) :
    ∃ w : W3, v = w.map Fin.succ := by
  suffices ∀ v : W4, (∀ i ∈ v, i ∈ spatial) → ∃ w : W3, v = w.map Fin.succ from
    this v (mem_words.mp h).2
  intro l
  induction l with
  | nil => exact fun _ => ⟨[],rfl⟩
  | cons i l ih =>
    intro h
    obtain ⟨w,rfl⟩ := ih (fun j hj => h j (by simp [hj]))
    cases i using Fin.cases with
    | zero => exact False.elim ((Finset.mem_erase.mp (h 0 (by simp))).1 rfl)
    | succ i => exact ⟨i::w,rfl⟩

private lemma from_slice {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : Hy (X → E)} {m : Hy ℕ} {d p : Hy ℝ} (sm : Std YY m)
    (hc : Ev (ContDiffAt ℝ m f z))
    (hf : Typed p d (fun x => f (tx (z 0) x)) (sp z))
    {v : Hy W4} (hv : Ev (v ∈ words spatial m)) :
    ‖pds v f z‖ ≲[sub] hh ^ (d - v.length*p) := by
  obtain ⟨w,hw⟩ := ev_exists.mp (hv.mono lift_word)
  have hl : Ev (w.length ≤ m) := by
    filter_upwards [hw,hv] with i hw hv
    simpa only [hw,List.length_map] using (mem_words.mp hv).1
  refine Budget.Bound.trans (.of_ev_eq ?_) (((hf.jet sm).val_pds hl).trans (.of_ev_eq ?_))
  · filter_upwards [hw,hc,hl] with i hw hc hl
    have hc' : ContDiffAt ℝ w.length f (tx (z 0) (sp z)) := by
      rw [tx_sp]; exact hc.of_le (Nat.cast_le.mpr hl)
    rw [hw, pds_slice hc', tx_sp]
  · filter_upwards [hw] with i hw
    rw [hw,List.length_map]

omit [Scale] in
private lemma Lit.jetcd (hu : Lit t u) {m : Hy ℕ} (sm : Std YY m) (x : Hy Y) :
    Ev (ContDiffAt ℝ m (j1 u) (tx t x)) :=
  (hu.cd_at (sm.map (·+1)) x).mono fun h => WJ.j1_cd h (Nat.cast_succ _).ge

omit [Scale] in
private lemma Lit.swap (hu : Lit t u) {w : Hy W4} (x : Hy Y) (sw : Std YY w.length) :
    Ev (pds w (j1 u) (tx t x) = j1 (pds w u) (tx t x)) := by
  exact (hu.cd_at (sw.map (·+1)) x).mono fun h => pds_j1 (by simpa using h)

omit [Scale] in
private lemma in_radius (x : Y) (hx : ‖x‖ ≤ 0.35) : rad x < 1 :=
  calc
    _ ≤ _ := rad_le x
    _ ≤ 2*0.35 := mul_le_mul (Real.sqrt_le_iff.mpr (by norm_num))
      hx (by positivity) (by norm_num)
    _ < 1 := by norm_num

variable {C : Hy Studio}

private lemma short_disk [Gate.StressAPI] (H : Glass C c)
    (hti : Ev (uIcc s t ⊆ Ioo C.lo C.hi))
    (hu : ∀ r : Hy ℝ, Ev (r ∈ uIcc s t) → Lit r u) :
    ∃ R : Hy KitRig, Disk R c u s t 3 4 := by
  obtain ⟨G,sG,hG⟩ := H.compact
  obtain ⟨b,hb,_,h⟩ := (Budget.level YY).uniform (fun z => z 0 ∈ Icc C.lo C.hi)
    (fun z => jnorm 1 c z) (fun _ => 1) (fun _ => H.low)
  obtain ⟨D,sD,bd⟩ := Budget.ok_level_iff.mp hb
  obtain ⟨R,sR,hR⟩ := kitRig sG (hG.mono fun h => ⟨h.1,h.2.1⟩) sD
  refine ⟨R,sR,hR.mono (·.2.1), .const _, .of_forall (by norm_num), ?_,
    fun sm hz => (hu _ (hz.mono (·.1))).cd_spacetime sm, ?_⟩
  · intro z hz
    have hi := show Ev (z 0 ∈ Ioo C.lo C.hi) from filter_all _ => (¡hti) (¡hz).1
    have hc := H.typed (z := z) (hi.mono fun h => Ioo_subset_Icc_self h)
    refine ⟨?_,hc⟩
    simp only [abs_one,mul_one] at h
    filter_upwards [hi,hG,hR,h,bd,(hc.jet (.const 1)).cd] with i hi hG hR h bd hc
    refine fair_of_jet (hR.1.symm ▸ hG.2.2 z (Ioo_subset_Icc_self hi))
      (by simpa using hc) ?_
      ((le_abs_self _).trans ((h z (Ioo_subset_Icc_self hi)).trans
        ((le_abs_self _).trans (bd.trans hR.2.2))))
    exact ((continuous_apply 0).continuousAt.eventually (isOpen_Ioo.eventually_mem hi)).mono
      fun y hy => (hG.2.1 _ (hG.2.2 y (Ioo_subset_Icc_self hy))).2
  · intro r x h
    filter_upwards [h,(hu r (h.mono (·.1))).supp] with i h supp
    exact .inr (germ_out supp (by
      rw [sp_tx]; exact lt_of_not_ge fun he =>
        not_lt_of_ge ((show (1:ℝ) ≤ 3 by norm_num).trans h.2.1) (in_radius x he)))

private lemma toll_bound {R : Hy KitRig} (sR : Std YY R) (h : Lim (t - s))
    {n : Hy ℕ} (sn : Std YY n) :
    toll R n s t ≲[sub] 1 := by
  obtain ⟨D,sD,b⟩ := Budget.ok_level_iff.mp ((Budget.bound_one _).mp h)
  have st : Std YY (Real.exp (R.rate * (n + 4) * D)) := by
    ustd [sR, sn, sD]
  refine Budget.Bound.trans (.of_le (.of_forall (Real.exp_pos _).le) ?_)
    (st.level_bound.mono level_le_sub)
  exact b.mono fun h =>
    let hp := zero_lt_one.trans_le R.one_le_rate
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left h (by positivity))

/-- Low Cauchy data propagate for limited time. -/
theorem short [Gate.StressAPI] [Fact Scale.Ok] (H : Glass C c)
    (hti : Ev (uIcc s t ⊆ Ioo C.lo C.hi)) (lim : Lim (t - s))
    (hu : ∀ r : Hy ℝ, Ev (r ∈ uIcc s t) → Echo c r u)
    (hi : Dim s u) : Dim t u := by
  have ht := (hu t (.of_forall right_mem_uIcc)).lit
  obtain ⟨R,hD⟩ := short_disk H hti fun r hr => (hu r hr).lit
  obtain ⟨a,sa,ia⟩ := hi.j1_low
  obtain ⟨b,sb,ib⟩ := Low.uniform (uIcc s t) (sliceAt (slate c u))
    (.of_forall floor_pos.le) fun r hr => (hu r hr).low
  let d : Hy ℝ := min a b
  let d' : Hy ℝ := d-1-3*floorRate
  refine dim_of_j1 ht ⟨d',by unfold d' d; ustd [sa,sb],fun x => ?_⟩
  by_cases hx : Ev (‖x‖ ≤ 0.35)
  swap
  · refine Typed.zero.congr ?_
    filter_upwards [ht.supp, ev_not.mpr hx] with i h hx
    filter_upwards [continuous_norm.continuousAt.eventually
      (lt_mem_nhds (not_le.mp hx))] with y hy
    rw [WJ.j1_congr (germ_out h (by simpa using hy))]
    exact Prod.ext rfl (funext fun i => pd_zero)
  intro k sk
  refine Jet.of_pds sk ((ht.jetcd sk x).mono fun h =>
    h.comp (f := tx t) x (contDiffAt_const.tx contDiffAt_id)) ?_
  intro v hv
  let w : Hy W4 := v.map Fin.succ
  have sw : Std YY w.length := by simpa [w] using sk.of_le hv
  have sn := sk.of_le hv
  have hw : Ev (w ∈ words spatial v.length) := .of_forall (by
    intro; simp [mem_words,w,spatial])
  refine Budget.Bound.trans (.of_ev_eq ?_)
    ((hD.read (p := floorRate) (d := d) sn (.of_forall le_rfl)
      (by simp [spatial]) ?_ ?_ (.const 1) (.of_forall one_pos) (x := x) ?_ hw).trans ?_)
  · filter_upwards [ht.swap x sw, ht.jetcd sn x] with i hs hc
    rw [pds_slice hc, ← hs]
  · intro y _ l hl
    have sm := sn.map (·+3)
    have sl := sm.of_le (hl.mono fun h => (mem_words.mp h).1)
    refine Budget.Bound.trans (.of_ev_eq ((hi.lit.swap y sl).mono
      (fun h => congrArg norm h.symm))) (from_slice sm (hi.lit.jetcd sm y) ?_ hl)
    simpa only [tx_zero,sp_tx] using (ia y).mono_cost (b := d) (.of_forall (min_le_left ..))
  · intro z hz l hl
    have hr := hz.mono (·.1)
    have hlit := (hu _ hr).lit.slate H (filter_all _ =>
      Ioo_subset_Icc_self ((¡hti) ¡hr))
    refine (from_slice (sn.map (·+3)) (hlit.cd_spacetime (sn.map (·+3))) ((ib _ hr _).mono_cost
      (b := d) (.of_forall (min_le_right ..))) hl).trans ?_
    have hl : Ev (1 ≤ toll R v.length s (z 0)) := .of_forall (one_le_toll ..)
    ugrow [hl]
  · exact hx.mono fun h => by rarith [in_radius x h]
  · have e : Ev (d-1-(v.length+3:ℝ)*floorRate = d' - v.length*floorRate) :=
      .of_forall (by intro; unfold d'; ring)
    exact Budget.Bound.mul_right (.of_ev_eq (e.mono (fun h => by rw [h])))
      (toll_bound hD.std lim sn)

end Short

/-! ## Differentiation of fields -/

/-- Principal normal derivative operation on jets. -/
def scan : LC SymIx ℝ →L[ℝ] Jet1 U →L[ℝ] U :=
  let f (v : LC SymIx ℝ) (j : Jet1 U) := (-2:ℝ) • ∑ i, v.a 0 i • j.2 i
  bundle₂ f
    (by
      intros
      simp only [f,LC.a,Prod.fst_add, Matrix.add_apply, add_smul,
        Finset.sum_add_distrib,smul_add])
    (by
      intros
      simp only [f,LC.a,Prod.smul_fst, Matrix.smul_apply, smul_eq_mul, mul_smul,
        ← Finset.smul_sum]
      exact smul_comm ..)
    (by intros; simp only [f, Prod.snd_add, Pi.add_apply,smul_add,Finset.sum_add_distrib])
    (by
      intro v d j
      simp only [f,Prod.smul_snd,Pi.smul_apply]
      rw [smul_comm d (-2:ℝ)]
      congr 1
      rw [Finset.smul_sum]
      exact Finset.sum_congr rfl (fun _ _ => smul_comm ..))

omit [Scale] in
lemma readout_eq (c : Coeff) (u : CFld) (z : X) :
    readout c u z = scan (c z) (j1 u z) := rfl

section
variable [Fact Scale.Ok] {p d : Hy ℝ}
  {A B E : Type}
  [NormedAddCommGroup A] [NormedSpace ℝ A]
  [NormedAddCommGroup B] [NormedSpace ℝ B]
  [NormedAddCommGroup E] [NormedSpace ℝ E]

lemma typed_affine {f : Hy (B → E)} {g : Hy (A → B)} {x : Hy A}
    (m : A →L[ℝ] B) (hg : Ev (∀ y, g y - g x = m (y - x)))
    (hf : Typed p d f (g x)) : Typed p d (fun y => f (g y)) x :=
  hf.comp_centered ((Typed.id_sub.map m).congr
    (hg.mono fun h => .of_forall h))

lemma typed_slice {f : Hy (X → E)}
    (hf : Typed p d f (tx t x)) : Typed p d (fun y => f (tx t y)) x :=
  typed_affine ((txCLE 3).toContinuousLinearMap.comp (ContinuousLinearMap.inr ℝ ℝ Y))
    (.of_forall fun y => by
      have h := (txCLE 3).map_sub (t,y) (t,x)
      simp at h
      exact h.symm) hf

lemma typed_j1 (hu : Typed p d u z) (hp : Ev (0 ≤ p)) :
    Typed p (d-p) (j1 u) z :=
  (hu.mono_cost (hp.mono (sub_le_self d))).prodMk (.pi fun i => hu.pd i)

lemma typed_j2 (hu : Typed p d u z) (hp : Ev (0 ≤ p)) :
    Typed p (d-p-p) (j2 u) z :=
  ((typed_j1 hu hp).mono_cost (hp.mono (sub_le_self (d-p)))).prodMk
    (.pi fun i => .pi fun j => (hu.pd j).pd i)

lemma typed_slate (hc : Typed p 0 c z) (hu : Typed p d u z) (hp : Ev (0 ≤ p)) :
    Typed p (d-p-p) (slate c u) z :=
  (hc.bilinear (action _) (typed_j2 hu hp)).congr_cost (.of_forall (zero_add _))

end

/-! ## The working chart

For the internal burst calculus we carry the single prism implicitly.
-/

variable [Fact Scale.Ok]

class Kit [Scale] [Fact Scale.Ok] where
  studio : Hy Studio
  coeffs : Hy Coeff
  medium : Hy Met
  plates : Hy Sym
  high : Hy ℝ
  prism : Prism studio coeffs medium plates high

export Kit (studio coeffs medium plates high prism)

variable [Kit]

lemma floor_le : Ev (floorRate ≤ high) :=
  prism.bounds.mono fun h => floor_lt.le.trans h.1

lemma high_pos : Ev (0 ≤ high) :=
  floor_le.mono (floor_pos.le.trans)

lemma high_std : Std YY high := prism.std

/-- A time with room remaining. -/
def Port (t : Hy ℝ) : Prop := Ev (studio.lo < t ∧ t + studio.step < studio.hi)

structure Trip (s t : Hy ℝ) : Prop where
  start : Port s
  stop : Port t
  dur : Ev (s ≤ t ∧ 2 * (t-s) ≤ studio.step)

/-- Short interval reserved after a step. -/
def ahead (t : Hy ℝ) : Hy (Set ℝ) :=
  Icc t (t + studio.step / 4)

namespace Port

lemma trip (ht : Port t) : Trip t t :=
  ⟨ht,ht,prism.step_pos.mono fun h => by simp [h.le]⟩

lemma ahead_inner (ht : Port t) : Ev (ahead t ⊆ Ioo studio.lo studio.hi) := by
  filter_upwards [ht, prism.step_pos] with i h hp
  rintro r ⟨hl,hr⟩
  exact ⟨h.1.trans_le hl, by rarith [hr,h.2,hp]⟩

end Port

lemma ahead_left (t : Hy ℝ) : Ev (t ∈ ahead t) :=
  prism.step_pos.mono fun h => ⟨le_rfl, by rarith [h]⟩

lemma Port.inner (ht : Port t) : Ev (t ∈ Ioo studio.lo studio.hi) :=
  filter_all _ => (¡ht.ahead_inner) ¡(ahead_left t)

lemma Port.mem (ht : Port t) : Ev (t ∈ Icc studio.lo studio.hi) :=
  ht.inner.mono fun h => Ioo_subset_Icc_self h

namespace Trip

variable (h : Trip s t) {r : Hy ℝ}
include h

lemma le : Ev (s ≤ t) := h.dur.mono (·.1)

lemma middle (hr : Ev (r ∈ Icc s t)) : Port r :=
  filter_all _ =>
    ⟨(¡h.start).1.trans_le (¡hr).1,
      (add_le_add_left (¡hr).2 _).trans_lt (¡h.stop).2⟩

lemma left (hr : Ev (r ∈ Icc s t)) : Trip s r := by
  refine ⟨h.start,h.middle hr,?_⟩
  filter_upwards [h.dur,hr] with i hd hr
  exact ⟨hr.1,by rarith [hr.2,hd.2]⟩

lemma right (hr : Ev (r ∈ Icc s t)) : Trip r t := by
  refine ⟨h.middle hr,h.stop,?_⟩
  filter_upwards [h.dur,hr] with i hd hr
  exact ⟨hr.2,by rarith [hr.1,hd.2]⟩

lemma margin (hr : Ev (r ∈ ahead t)) :
    Ev (∀ q, r ≤ q → q ≤ r + studio.step / 4 → studio.Slot s q) := by
  filter_upwards [h.start,h.dur,hr] with i hs hd hr q hq hrq
  have : q-s ≤ studio.step := by rarith [hd.2,hr.2,hrq]
  exact ⟨hs.1.le, hd.1.trans (hr.1.trans hq), by rarith [this,hs.2], this⟩

lemma ahead_slot (hr : Ev (r ∈ ahead t)) : Ev (studio.Slot s r) :=
  filter_all _ => (¡(h.margin hr)) r le_rfl
    (le_add_of_nonneg_right (div_nonneg (¡prism.step_pos).le (by norm_num)))

lemma slot : Ev (studio.Slot s t) := h.ahead_slot (ahead_left _)

lemma short_dim [Gate.StressAPI] (hu : ∀ r : Hy ℝ, Ev (r ∈ Icc s t) → Echo coeffs r u)
    (hs : Dim s u) : Dim t u := by
  refine short prism.glass ?_ (prism.engine.valid.short h.slot)
    (fun r hr => hu r ?_) hs
  · filter_upwards [h.start.inner,h.stop.inner,h.le] with i hs ht h
    rw [uIcc_of_le h]
    exact fun _ hr => ⟨hs.1.trans_le hr.1, hr.2.trans_lt ht.2⟩
  · filter_upwards [h.le,hr] with i h hr
    rwa [uIcc_of_le h] at hr

end Trip

lemma Port.ahead_dim [Gate.StressAPI] (ht : Port t)
    (hu : ∀ r : Hy ℝ, Ev (r ∈ ahead t) → Echo coeffs r u)
    {s s' : Hy ℝ} (hs : Ev (s ∈ ahead t)) (hs' : Ev (s' ∈ ahead t)) :
    Dim s u → Dim s' u := by
  have hab : Ev (uIcc s s' ⊆ ahead t) :=
    filter_all _ => uIcc_subset_Icc ¡hs ¡hs'
  refine short prism.glass (filter_all _ => (¡hab).trans ¡ht.ahead_inner) ?_
    (fun r hr => hu r (filter_all _ => (¡hab) ¡hr))
  refine Budget.Bound.trans (.of_abs_le ?_) prism.engine.valid.small
  filter_upwards [hs,hs',prism.step_pos] with i h h' hp
  rw [abs_of_pos hp, abs_le]
  exact ⟨by rarith [h'.1,h.2,hp], by rarith [h.1,h'.2,hp]⟩

/-! ## Spatial confinement -/

/-- Appreciably outside a cube. -/
def Past (r : ℝ) (x : Hy Y) : Prop :=
  Ev (r < ‖x‖) ∧ 1 ≲[Budget.level YY] ‖x‖ - r

abbrev Wide := Past 0.15

omit [Scale] [Fact Scale.Ok] [Kit] in
lemma Past.of_le {r R : ℝ} (lt : r < R) (h : Ev (R ≤ ‖x‖)) : Past r x :=
  ⟨h.mono (lt.trans_le),
    (show 1 ≲[Budget.level YY] R-r from by ugrow [sub_pos.mpr lt]).trans
      (.of_le (.of_forall (sub_nonneg.mpr lt.le))
        (h.mono (fun h => sub_le_sub_right h _)))⟩

omit [Scale] [Fact Scale.Ok] [Kit] in
lemma Past.move {r : ℝ} (h : Past r x) {y : Hy Y}
    (e : ‖y - x‖ ≺[Budget.level YY] 1) : Past r y := by
  have e₁ : Ev (0 < ‖x‖ - r ∧ ‖x‖ - r ≤ (‖y‖ - r) + ‖y - x‖) :=
    h.1.mono fun h => ⟨sub_pos.mpr h, by rarith [norm_sub_norm_le x y,norm_sub_rev x y]⟩
  unfold Past
  have h' : ‖y - x‖ ≺[Budget.level YY] ‖x‖ - r := by ugrow [h.2,e]
  refine ⟨?_, by ugrow [e₁,e,h.2]⟩
  have e₂ : Ev (‖y - x‖ < ‖x‖ - r) := by ugrow [h',e₁]
  filter_upwards [e₁,e₂] with i e₁ e₂
  rarith [e₁.2,e₂]

/-- Spatially confined, with coarse frequency bound. -/
structure Firm (f : Hy VecFld) : Prop where
  supp : Ev (∀ x, 0.35 < ‖x‖ → f x = 0)
  fade {x : Hy Y} : Wide x → ‖f x‖ ≺[powb] 1
  low : Low high f

namespace Firm

variable {f g : Hy VecFld} (hf : Firm f)
include hf

lemma congr (he : Ev (f = g)) : Firm g where
  supp := by
    filter_upwards [hf.supp,he] with i hf he
    rwa [← he]
  fade {x} hx := by
    have e : Ev (‖f x‖ = ‖g x‖) := he.mono fun h => by rw [h]
    ugrow [hf.fade hx, e]
  low := hf.low.congr he

lemma add (hg : Firm g) : Firm (f+g) where
  supp := by
    filter_upwards [hf.supp,hg.supp] with i hf hg x hx
    rw [Pi.add_apply,hf x hx,hg x hx,add_zero]
  fade {x} hx := by
    have h : Ev (‖(f+g) x‖ ≤ ‖f x‖ + ‖g x‖) := .of_forall (norm_add_le ..)
    ugrow [hf.fade hx, hg.fade hx, h]
  low := hf.low.add hg.low

lemma neg : Firm (-f) where
  supp := hf.supp.mono fun h x hx => by rw [Pi.neg_apply,h x hx,neg_zero]
  fade hx := by simpa using hf.fade hx
  low := hf.low.neg

protected lemma sub (hg : Firm g) : Firm (f-g) := by
  simp only [sub_eq_add_neg]
  exact hf.add hg.neg

protected lemma star : Firm (star f) where
  supp := hf.supp.mono fun h x hx => by rw [Pi.star_apply,h x hx,star_zero]
  fade hx := by simpa using hf.fade hx
  low := hf.low.star

end Firm

structure Clear (t : Hy ℝ) (u : Hy CFld) : Prop where
  lit : Lit t u
  slice : Firm (sliceAt u t)
  vel : Firm (velocity u t)

lemma Clear.add (hu : Clear t u) (hv : Clear t v) : Clear t (u+v) :=
  ⟨hu.lit.add hv.lit, hu.slice.add hv.slice,
    (hu.vel.add hv.vel).congr ((hu.lit.vel_add hv.lit).mono Eq.symm)⟩

protected lemma Clear.sub (hu : Clear t u) (hv : Clear t v) : Clear t (u-v) :=
  ⟨hu.lit.sub hv.lit, hu.slice.sub hv.slice,
    (hu.vel.sub hv.vel).congr ((hu.lit.vel_sub hv.lit).mono Eq.symm)⟩

/-- Spacetime cost assertion on one slice. -/
structure Exposed (t : Hy ℝ) (u : Hy CFld) : Prop where
  supp : Ev (∀ z, 0.35 < ‖sp z‖ → u z = 0)
  cost : ∃ d : Hy ℝ, Std YY d ∧ ∀ x : Hy Y, Typed high d u (tx t x)

namespace Exposed

variable (hu : Exposed t u)
include hu

lemma lit : Lit t u where
  supp := hu.supp
  cd sm := let ⟨_,_,h⟩ := hu.cost; ev_forall.mpr fun x => ((h x).jet sm).cd

lemma low : Low high (sliceAt u t) :=
  let ⟨_,sd,h⟩ := hu.cost
  ⟨_,sd,fun x => typed_slice (h x)⟩

lemma low_vel : Low high (velocity u t) :=
  let ⟨_,sd,h⟩ := hu.cost
  ⟨_,sd.map₂ high_std _,fun x => typed_slice ((h x).pd 0)⟩

lemma slate (ht : Ev (t ∈ Icc studio.lo studio.hi)) :
    Exposed t (Ch.slate coeffs u) where
  supp := hu.supp.mono fun h => slate_out h coeffs
  cost :=
    let ⟨_,sd,h⟩ := hu.cost
    ⟨_,sd.map₂ high_std (fun d p => d-p-p),fun x => typed_slate
      ((prism.glass.typed (z := tx t x) ht).mono_p
        (floor_le.mono (b0_lt_floor.le.trans))) (h x) high_pos⟩

lemma firm (h : ∀ x : Hy Y, Wide x → ‖u (tx t x)‖ ≺[powb] 1) :
    Firm (sliceAt u t) where
  supp := hu.supp.mono fun h x hx => h (tx t x) (by simpa using hx)
  fade := h _
  low := hu.low

lemma clear (hf : ∀ x : Hy Y, Wide x → ‖u (tx t x)‖ ≺[powb] 1)
    (hv : ∀ x : Hy Y, Wide x → ‖pd 0 u (tx t x)‖ ≺[powb] 1) :
    Clear t u :=
  ⟨hu.lit, hu.firm hf, ⟨hu.supp.mono (fun h => vel_out h t),hv _,hu.low_vel⟩⟩

lemma clear_of_support (h : Ev (∀ z, 0.14 < ‖sp z‖ → u z = 0)) :
    Clear t u := by
  have vanishes {x : Hy Y} (hx : Wide x) :
      Ev (u (tx t x) = 0 ∧ pd 0 u (tx t x) = 0) := by
    filter_upwards [h,hx.1] with i h hx
    have e : 0.14 < ‖x‖ := lt_trans (by norm_num) hx
    exact ⟨h _ (by simpa using e), vel_out h _ _ e⟩
  apply hu.clear
  · intro x hx
    have h : Ev (‖u (tx t x)‖ = 0) := (vanishes hx).mono fun h => norm_eq_zero.mpr h.1
    ugrow [h]
  · intro x hx
    have h : Ev (‖pd 0 u (tx t x)‖ = 0) := (vanishes hx).mono fun h => norm_eq_zero.mpr h.2
    ugrow [h]

lemma echo (ht : Ev (t ∈ Icc studio.lo studio.hi))
    (h : ∀ x : Hy Y, ‖Ch.slate coeffs u (tx t x)‖ ≺[powb] 1) :
    Echo coeffs t u :=
  ⟨hu.lit, (hu.slate ht).low.negligible high_std (.of_forall floor_pos.le) h⟩

end Exposed

lemma Dim.low_readout (hu : Dim t u) (ht : Port t) :
    Low floorRate (sliceAt (readout coeffs u) t) := by
  have h : Low floorRate (fun x => coeffs (tx t x)) :=
    ⟨_, .const 0, fun x => typed_slice ((prism.glass.typed (z := tx t x) ht.mem).mono_p
      (.of_forall b0_lt_floor.le))⟩
  exact h.bilinear hu.j1_low scan

namespace Scene

variable {l r : Hy ℝ} (h : Scene studio high l r u)
include h

lemma port (ht : Ev (t ∈ Icc l r)) : Port t :=
  filter_all _ =>
    ⟨(¡h.inside).1.trans_le (¡ht).1,
      (add_le_add_left (¡ht).2 _).trans_lt (¡h.inside).2⟩

lemma exposed (ht : Ev (t ∈ Icc l r)) : Exposed t u where
  supp := h.supp.mono fun hu z hz => hu z (lt_trans (by norm_num) hz)
  cost := let ⟨_,sd,v⟩ := h.cost; ⟨_,sd,fun _ => v _ ht⟩

lemma clear (ht : Ev (t ∈ Icc l r)) : Clear t u :=
  (h.exposed ht).clear_of_support h.supp

lemma force (ht : Ev (t ∈ Icc l r)) : Clear t (slate coeffs u) :=
  ((h.exposed ht).slate (h.port ht).mem).clear_of_support
    (h.supp.mono fun h => slate_out h coeffs)

end Scene

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.Ch.Hinge
