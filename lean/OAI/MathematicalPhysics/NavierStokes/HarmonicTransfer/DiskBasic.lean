module

public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Meridian.ZonalPotentialAndStream
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Plane
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Meridian.Disk.PolynomialRealization
public import OAI.Analysis.AsymptoticField.MVT
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.PlaneAv
import OAI.Analysis.AsymptoticField.TimeDuringRest


open OAI.Analysis.AsymptoticField.StandardScale OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

open Filter Set
open scoped Topology

namespace HarmonicTransfer.Meridian

open Analysis.AsymptoticField
open scoped FastNormed FastCol FastAv

variable [Scale]

/-! ## Positive units on ordinary scales -/

namespace Disk

variable {a b : 𝓡}

theorem Fat.pos (h : Fat a) : 0 < a := h.1

theorem Fat.limited (h : Fat a) : Limited a := limited_real.mpr h.2.1

theorem Fat.unit (h : Fat a) : 1 ≼ₐ a := h.2.2

theorem Fat.ne (h : Fat a) : a ≠ 0 := h.pos.ne'

theorem fat_iff (ha : Limited a) : Fat a ↔ 0 < residue a := by
  unfold Fat
  rw [unit_iff_residue ha]
  constructor
  · rintro ⟨p, -, n⟩
    exact lt_of_le_of_ne (by simpa using residue_mono limited_zero ha p.le) n.symm
  · intro h
    exact ⟨lt_of_residue_lt limited_zero ha (by simpa), limited_real.mp ha, h.ne'⟩

theorem Fat.residue_pos (h : Fat a) : 0 < residue a := (fat_iff h.limited).mp h

theorem Fat.eventually (h : Fat a) : ∀ᶠ b in aNhd a, Fat b := by
  filter_upwards [h.limited.eventually,
    (tendsto_residue h.limited).eventually (lt_mem_nhds h.residue_pos)]
  exact fun _ hb => (fat_iff hb).mpr

theorem fat_fixed {r : ℝ} (hr : 0 < r) : Fat (fixed r) :=
  (fat_iff (limited_fixed r)).mpr (by simpa)

theorem fat_one : Fat (1 : 𝓡) := (fat_iff limited_one).mpr (by simp)

theorem Fat.mono (ha : Fat a) (hb : Limited b) (h : a ≤ b) : Fat b :=
  (fat_iff hb).mpr (ha.residue_pos.trans_le (residue_mono ha.limited hb h))

theorem Fat.add (ha : Fat a) (hb : Fat b) : Fat (a + b) :=
  ha.mono (ha.limited.add hb.limited) (le_add_of_nonneg_right hb.pos.le)

theorem Fat.mul (ha : Fat a) (hb : Fat b) : Fat (a * b) := by
  rw [fat_iff (ha.limited.mul hb.limited), residue_mul ha.limited hb.limited]
  exact mul_pos ha.residue_pos hb.residue_pos

theorem Fat.pow (ha : Fat a) (n : ℕ) : Fat (a ^ n) := by
  induction n with
  | zero => rw [pow_zero]; exact fat_one
  | succ _ ih => rw [pow_succ]; exact ih.mul ha

theorem Fat.inv (ha : Fat a) : Fat a⁻¹ := by
  rw [fat_iff (limited_inv_of_unit ha.unit), residue_inv ha.limited ha.unit]
  exact inv_pos.mpr ha.residue_pos

theorem Fat.div (ha : Fat a) (hb : Fat b) : Fat (a / b) := by
  rw [div_eq_mul_inv]; exact ha.mul hb.inv

theorem Fat.min (ha : Fat a) (hb : Fat b) : Fat (min a b) :=
  (min_choice a b).elim (fun e => e.symm ▸ ha) (fun e => e.symm ▸ hb)

theorem Fat.between (ha : Fat a) {c : 𝓡} (hc : Limited c) (h : a ≤ b) (h' : b ≤ c) :
    Fat b :=
  ha.mono (hc.mono (by
    rw [cmag_real, cmag_real, abs_of_pos (ha.pos.trans_le h)]
    exact h'.trans (le_abs_self c))) h

theorem fat_num (n : ℕ) [n.AtLeastTwo] : Fat (ofNat(n) : 𝓡) := by
  change Fat (n : 𝓡)
  simpa using fat_fixed (r := n) (by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne n))

lemma fat_two : Fat (2 : 𝓡) := fat_num 2

lemma fat_exp {x : 𝓡} (hx : Limited x) : Fat (cexp x) := by
  refine ⟨cexp_pos hx.exp_ok hx.neg.exp_ok, limited_real.mp hx.cexp, ?_⟩
  have h := cexp_add hx.exp_ok hx.neg.exp_ok
  rw [add_neg_cancel, cexp_zero] at h
  ptrop [h, hx.neg.cexp]

lemma step_range (t : 𝓡) : cstep t ∈ Icc 0 1 := ⟨cstep_nonneg t, cstep_le_one t⟩

lemma slim {s : 𝓡} (h : s ∈ Icc 0 1) : Limited s :=
  limited_zero.uIcc limited_one (Icc_subset_uIcc h)

lemma Fat.mix {x y s : 𝓡} (hx : Fat x) (hy : Fat y) (hs : s ∈ Icc 0 1) :
    Fat ((1 - s) * x + s * y) :=
  (hx.min hy).mono (((limited_one.sub (slim hs)).mul hx.limited).add ((slim hs).mul hy.limited))
    (calc Min.min x y
      _ = (1 - s) * Min.min x y + s * Min.min x y := by ring
      _ ≤ _ := add_le_add
        (mul_le_mul_of_nonneg_left (min_le_left ..) (sub_nonneg.mpr hs.2))
        (mul_le_mul_of_nonneg_left (min_le_right ..) hs.1))

end Disk

section

/-! ## Calculus on limited points -/

variable {X X₀ : Type} [NormedAddCommGroup X] [NormedSpace 𝓡 X]
  [Model X (fun _ => X₀)] [NormedAddCommGroup X₀] [NormedSpace ℝ X₀]
  [ModelNorm X (fun _ => X₀)]
  {Y Y₀ : Type} [NormedAddCommGroup Y] [NormedSpace 𝓡 Y]
  [Model Y (fun _ => Y₀)] [NormedAddCommGroup Y₀] [NormedSpace ℝ Y₀]
  [ModelNorm Y (fun _ => Y₀)]
  {Z Z₀ : Type} [NormedAddCommGroup Z] [NormedSpace 𝓡 Z]
  [Model Z (fun _ => Z₀)] [NormedAddCommGroup Z₀] [NormedSpace ℝ Z₀]
  [ModelNorm Z (fun _ => Z₀)]

namespace Disk

abbrev Av2 (F : X → Y → Z) := AvReg (Function.uncurry F)

namespace Av2

variable {F : X → Y → Z} {a : X} {b : Y}

omit [NormedSpace ℝ Z₀] [ModelNorm Z fun _ => Z₀] in
@[elab_without_expected_type]
lemma lim (h : Av2 F) (ha : Limited a) (hb : Limited b) : Limited (F a b) :=
  (h (ha.prod hb)).limited

variable [FiniteDimensional ℝ X₀] [FiniteDimensional ℝ Y₀] [FiniteDimensional ℝ Z₀]

lemma left (h : Av2 F) (hb : Limited b) : AvReg (fun x => F x b) := by fun_prop

lemma right (h : Av2 F) (ha : Limited a) : AvReg (F a) := by fun_prop

omit [NormedSpace ℝ Z₀] [ModelNorm Z fun _ => Z₀] [FiniteDimensional ℝ X₀] [FiniteDimensional ℝ Y₀]
    [FiniteDimensional ℝ Z₀]

lemma reg₂ (h : Av2 F) (ha : Limited a) (hb : Limited b) :
    RegularAt (Function.uncurry F) (a, b) :=
  h.reg (ha.prod hb)

lemma chain (h : Av2 F) (ha : Limited a) (hb : Limited b) (v : X) (w : Y) :
    fderiv 𝓡 (Function.uncurry F) (a, b) (v, w) =
      fderiv 𝓡 (fun x => F x b) a v + fderiv 𝓡 (F a) b w := by
  have hd := h.reg₂ ha hb
  conv_lhs => rw [show (v, w) = (v, 0) + (0, w) by simp, map_add]
  simp_rw [← dirDerivWithin_univ]
  rw [← hd.dirDerivWithin_left, ← hd.dirDerivWithin_right]
  rfl

end Av2

lemma _root_.OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Asymptotic.Limited.loc
    {x : X} (hx : Limited x) :
    ∀ᶠ y in 𝓝 x, Limited y :=
  nhds_le_aNhd _ hx.eventually

lemma loc_rad {x : Plane} {r : 𝓡} (h : r < rad x) : ∀ᶠ y in 𝓝 x, r < rad y :=
  continuous_rad.continuousAt.eventually (lt_mem_nhds h)

variable {F : 𝓡 → X} {a b : 𝓡}

variable [FiniteDimensional ℝ X₀] [FiniteDimensional ℝ Y₀]

section

omit [FiniteDimensional ℝ X₀]

lemma endpoint_on (hf : AvReg F) (ha : Limited a) (hb : Limited b)
    (hd : ∀ t ∈ uIcc a b, Limited t → deriv F t = 0) : F b = F a := by
  have ht : NearlyInternalOn F (uIcc a b) := hf.regOn.ni.mono fun _ => ha.uIcc hb
  apply ht.eq_of_deriv_zero
  intro t ht
  have lt := ha.uIcc hb ht
  rw [← hd t ht lt]
  exact (hf.reg lt).diff.hasDerivAt.hasDerivWithinAt

lemma endpoint (hf : AvReg F) (ha : Limited a) (hb : Limited b)
    (hd : ∀ t, Limited t → deriv F t = 0) : F b = F a :=
  endpoint_on hf ha hb fun t _ => hd t

lemma der_intervalIntegral_lim (hf : NearlyInternalOn F {t | Limited t})
    (ha : Limited a) (hb : Limited b) :
    deriv (fun t => intervalIntegral a t F) b = F b := by
  have h : OrdConnected {t : 𝓡 | Limited t} :=
    ⟨fun _ hx _ hy _ ht => Limited.uIcc hx hy (Icc_subset_uIcc ht)⟩
  exact ((hasDerivWithinAt_intervalIntegral h hf ha hb).hasDerivAt (Asymptotic.Limited.loc hb)).deriv

lemma der_intervalIntegral (hf : AvReg F) (ha : Limited a) (hb : Limited b) :
    deriv (fun t => intervalIntegral a t F) b = F b :=
  der_intervalIntegral_lim hf.regOn.ni ha hb

end

/-- For `AvReg` goals, discharging numerical Limited conditions. -/
macro "disk_av" : tactic =>
  `(tactic| (
    try unfold Av2
    fun_prop (disch := solve | assumption | simp | intros; ptrop)))

omit [NormedSpace ℝ Y₀] [ModelNorm Y fun _ => Y₀] [FiniteDimensional ℝ Y₀]

omit [FiniteDimensional ℝ X₀] in
lemma der_comp {G : X → Y} (hg : AvReg G) (hf : AvReg F) (ha : Limited a) :
    deriv (fun t => G (F t)) a = fderiv 𝓡 G (F a) (deriv F a) :=
  fderiv_comp_deriv a (hg.reg (hf.limited ha)).diff (hf.reg ha).diff

lemma Av2.der_comp {G : 𝓡 → X → Y} (hg : Av2 G) (hf : AvReg F) (ha : Limited a) :
    deriv (fun t => G t (F t)) a =
      deriv (fun t => G t (F a)) a + fderiv 𝓡 (G a) (F a) (deriv F a) := by
  change deriv (fun t => Function.uncurry G (t, F t)) a = _
  rw [Disk.der_comp hg (AvReg.id.prod hf) ha, show deriv (fun t => (t, F t)) a =
    (1, deriv F a) from ((hasDerivAt_id' a).prodMk (hf.reg ha).diff.hasDerivAt).deriv,
    hg.chain ha (hf.limited ha)]
  rfl

end Disk

/-! ### Derivative rules for `fun_prop` -/

open Disk
variable [FiniteDimensional ℝ X₀] [FiniteDimensional ℝ Y₀] [FiniteDimensional ℝ Z₀]

@[fun_prop] theorem avReg_dirDerivWithin {f : X → Y → Z} {g v : X → Y}
    (hf : AvReg (fun p : X × Y => f p.1 p.2))
    (hg : AvReg g) (hv : AvReg v) :
    AvReg (fun t => dirDerivWithin univ (v t) (f t) (g t)) := by
  change Av2 f at hf
  let k t (s : 𝓡) := f t (g t + s • v t)
  have hk : Av2 k := by unfold k; disk_av
  have h := (hk.cd (limited_zero.prod limited_one)).comp
    (AvReg.id.prod (AvReg.const limited_zero))
  intro t ht
  refine (h ht).congr (ht.eventually.mono fun x hx => ?_)
  exact (hasDerivAt_dirDerivWithin_line ((hf.right hx).reg (hg.limited hx)).diff (v x)).unique
    (hasDerivAt_dirDerivWithin_right (hk.reg₂ hx limited_zero).diff)

@[fun_prop] theorem avReg_fderiv {f : X → Y → Z} {g v : X → Y}
    (hf : AvReg (fun p : X × Y => f p.1 p.2))
    (hg : AvReg g) (hv : AvReg v) :
    AvReg (fun t => fderiv 𝓡 (f t) (g t) (v t)) := by
  simp_rw [← dirDerivWithin_univ]
  disk_av

@[fun_prop] theorem avReg_deriv {f : X → 𝓡 → Z} {g : X → 𝓡}
    (hf : AvReg (fun p : X × 𝓡 => f p.1 p.2))
    (hg : AvReg g) :
    AvReg (fun t => deriv (f t) (g t)) := by
  simp only [deriv, ← dirDerivWithin_univ]
  disk_av

@[fun_prop] theorem avReg_ham {f : X → Plane → 𝓡} {g : X → Plane}
    (hf : AvReg (fun p : X × Plane => f p.1 p.2))
    (hg : AvReg g) :
    AvReg (fun t => ham (f t) (g t)) := by
  simp_rw [ham_dirDerivWithin]
  disk_av

@[fun_prop] theorem avReg_jac {f : X → Plane → Plane} {g : X → Plane}
    (hf : AvReg (fun p : X × Plane => f p.1 p.2))
    (hg : AvReg g) :
    AvReg (fun t => jac (f t) (g t)) := by
  simp_rw [jac, wedge, ← dirDerivWithin_univ]
  disk_av

@[fun_prop] theorem avReg_div2 {f : X → Plane → Plane} {g : X → Plane}
    (hf : AvReg (fun p : X × Plane => f p.1 p.2))
    (hg : AvReg g) :
    AvReg (fun t => div2 (f t) (g t)) := by
  simp_rw [div2, ← dirDerivWithin_univ]
  disk_av

end

namespace Disk

/-! ### Stream potential on the limited plane

We will use this both for disk realization
(exact stream construction for a divergence-free field)
and for estimating discrepancy on a long curve
(potential modulo errors controlled by divergence).
We take regularity of the potential as an assumption since
we need to prove stronger regularity in both applications.
-/

/-- Integration along a vertical then horizontal. -/
def streamPot (V : Plane → Plane) (a : 𝓡) (z : Plane) : 𝓡 :=
  intervalIntegral 0 z.2 (fun t => -(V (a, t)).1) + intervalIntegral a z.1 (fun t => (V (t, z.2)).2)

/-- Potential error form of the planar Poincaré lemma. -/
lemma streamPot_error {V : Plane → Plane} {a z}
    (v : RegularOn V {x | Limited x})
    (p : RegularOn (streamPot V a) {x | Limited x})
    (ha : Limited a) (hz : Limited z) :
    ∃ y, Limited y ∧ V z - ham (streamPot V a) z = (div2 V y * (z.1 - a), 0) := by
  let E x := V x - ham (streamPot V a) x
  have h : RegularOn (ham (streamPot V a)) {x | Limited x} := by
    rw [ham_dirDerivWithin]
    exact (p.cds_univ aopen_limited.isOpen [(0, 1)]).neg.prod
      (p.cds_univ aopen_limited.isOpen [(1, 0)])
  have e : RegularOn E {x | Limited x} := v.sub h

  -- Horizontal error, zero on the vertical edge.
  have hor {x} (hx : Limited x) : (E x).2 = 0 := by
    rcases x with ⟨b, c⟩
    have n := v.ni.snd.comp (NearlyInternalOn.id.prod (.const c)) (fun _ hb => Limited.prod hb hx.snd)
    change (V (b, c)).2 - fderiv 𝓡 _ (b, c) (1, 0) = 0
    rw [← der_horizontal (p.regAt (Asymptotic.Limited.loc hx))]
    simp [streamPot, der_intervalIntegral_lim n ha (show Limited b from hx.fst)]
  have edge : (E (a, z.2)).1 = 0 := by
    have n := v.ni.fst.neg.comp ((NearlyInternalOn.const a).prod .id) (fun _ => Limited.prod ha)
    change _ - -fderiv 𝓡 _ _ (0, 1) = 0
    rw [← der_vertical (p.regAt (Asymptotic.Limited.loc (ha.prod hz.snd)))]
    simp [streamPot, der_intervalIntegral_lim n limited_zero hz.snd]

  -- Horizontal derivative of the error is div V.
  have l := e.fst.comp (RegularOn.id.prod (.const z.2)) (fun _ hb => Limited.prod hb hz.snd)
  obtain ⟨t, ht, m⟩ := (l.ni.mono (fun _ => ha.uIcc hz.fst)).mvt
    (f' := deriv _)
      (fun _ ht => (l.regAt (Asymptotic.Limited.loc (ha.uIcc hz.fst ht))).diff.hasDerivAt)
  have hy := (ha.uIcc hz.fst ht).prod hz.snd
  rw [edge, sub_zero,
    ← div_of_horizontal (e.regAt (Asymptotic.Limited.loc hy))
      ((Asymptotic.Limited.loc hy).mono fun _ => hor),
    div_sub (v.regAt (Asymptotic.Limited.loc hy)) (h.regAt (Asymptotic.Limited.loc hy)),
      div2_ham (p.regAt (Asymptotic.Limited.loc hy)), sub_zero] at m
  exact ⟨_, hy, Prod.ext m (hor hz)⟩

/-! ### The closed unit disk -/

lemma q_nonpos {x} : q x ≤ 0 ↔ x ∈ disk := sub_nonpos

lemma disk_bound {x} (hx : x ∈ disk) : cmag x ≤ 1 :=
  (cmag_le_rad x).trans ((sq_le_sq₀ (rad_nonneg _) zero_le_one).mp (by rwa [sq_rad, one_pow]))

lemma disk_lim {x} (hx : x ∈ disk) : Limited x := limited_unit (disk_bound hx)

@[fun_prop] lemma av_q : AvReg q := by unfold q; disk_av

lemma Sample.disk_mark {D marks} (hd : Sample D marks) {z} (hz : z ∈ marks) : z ∈ disk :=
  q_nonpos.mp (neg_pos.mp (hd.interior _ hz).pos).le

/-! ### Soft division -/

lemma soft_inv {r : 𝓡} (hr : Fat r) :
    ∃ p, AvReg p ∧ ∀ x, r ≤ x → x * p x = 1 := by
  let w := r / 2
  have hw : Fat w := hr.div fat_two
  have hp : w < r := half_lt_self hr.pos
  have hl := hw.limited
  have hi := hw.inv.limited
  have hg : AvReg (ctoe w r) := by
    unfold ctoe cramp
    simp_rw [show r - w = w by unfold w; ring, div_eq_mul_inv]
    disk_av
  refine ⟨_, hg.inv (fun x hx =>
    (hw.mono (hg.limited hx) (ctoe.lower hp _)).unit), fun x hx => ?_⟩
  rw [ctoe.right hp hx]
  exact mul_inv_cancel₀ (hr.pos.trans_le hx).ne'

/-! ### Incorporating the averaging error -/

/-- If we add the pullback of a stream, the velocities in physical chart
coordinates change by the corresponding Hamiltonian velocity. -/
private lemma correct {F : 𝓡 → Plane → Plane} (hf : Av2 F)
    {t x} (ht : Limited t) (hx : Limited x) {c : 𝓡}
    (hj : jac (F t) x = c) (hne : c ≠ 0)
    {S H K : Plane → 𝓡} (hs : DifferentiableAt 𝓡 S x)
    (hh : DifferentiableAt 𝓡 H (F t x)) (hk : DifferentiableAt 𝓡 K (F t x))
    (e : fderiv 𝓡 (Function.uncurry F) (t, x) (1, ham S x) = ham H (F t x)) :
    fderiv 𝓡 (Function.uncurry F) (t, x)
      (1, ham (fun y => S y + K (F t y) / c) x) = ham (fun z => H z + K z) (F t x) := by
  have hd := ((hf.right ht).reg hx).diff
  have dk : DifferentiableAt 𝓡 (fun y => K (F t y) / c) x := by
    simp_rw [div_eq_mul_inv]
    exact (hk.comp x hd).mul_const _
  rw [ham_add hs dk, ham_add hh hk, ← e,
    hf.chain ht hx, hf.chain ht hx, map_add, ham_pull_div hk hd hj hne, add_assoc]

/-- If a polynomial target enacts the disk dynamics, we can
describe the actual effective dynamics of any averaging program for
the target in a moving frame, with an additional small stream term. -/
theorem Enacts.realizes {D marks ε δ} {b} {M : 𝓡 → PolyB b 𝓡}
    (h : Enacts D marks ε δ M) (hδ : Fat δ) (p : Avg.Program b)
    (N : 𝓡) (hN : N ≠ 0) (hp : Avg.Works p N 0 M) :
    ∃ f : Frame, f.Works p D marks N ε δ := by
  obtain ⟨g, hg, h⟩ := h
  let Y t x := x.1 * (N ^ 2 * (p.eff t x - (M t).eval x))
  let J t x := Y t (g.place t x) * (δ ^ 2)⁻¹
  have ha : Av2 g.place := hg.avr_place
  have he : Av2 g.E := hg.avr_E
  have hy : Av2 Y := AvReg.id.snd.fst.mul fun _ hq => hp.error_eff _ hq.snd
  have hj : Av2 J := by have := (hδ.pow 2).inv.limited; unfold J; disk_av
  let f : Frame := ⟨g, J⟩
  refine ⟨f, hg, hj, fun t ht x hx => ?_⟩
  have tx := slim ht
  have xx := disk_lim hx
  let S y := q y ^ 3 * g.E t y
  let K z := Y t z / N ^ 2
  have hs : DifferentiableAt 𝓡 S x :=
    (((av_q.reg xx).pow _).mul ((he.right tx).reg xx)).diff

  have hk : DifferentiableAt 𝓡 K (g.place t x) := by
    simp_rw [K, div_eq_mul_inv]
    exact ((hy.right tx).reg (ha.lim tx xx)).diff.mul_const _
  have e : f.stream N t = fun y => S y + K (g.place t y) / δ ^ 2 := by
    funext y
    change S y + J t y / N ^ 2 = _
    unfold J K
    ring
  have e' : (fun z : Plane => z.1 * p.eff t z) = fun z => (M t).stream z + K z := by
    funext z
    unfold PolyB.stream K Y
    field_simp
    ring
  rw [e, Avg.Program.drift, e']
  exact correct ha tx xx (hg.area _ tx _ xx) (hδ.pow _).ne hs ((M t).diff_stream _)
    hk (h t ht x hx)

end Disk
end HarmonicTransfer.Meridian

end

end OAI.MathematicalPhysics.NavierStokes
