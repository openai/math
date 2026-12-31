module

public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.FoldingLayer.Entry.Packet
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.FoldingLayer.Layer

/-!
# Plane–torus bridge; glide

Lift the packet fields cylindrically to use interpolation, analytic
flow and limit results in the torus frame.

Gliding along the line field for short times (horizontal displacement
equals time) preserves the estimates for cheap functions *even for
variable cheap time*. We prove this directly via converging expansions
whose coefficients are iterated letter derivatives.

## Verticalize registration

Relabel along the common slope. The new horizontal displacement
has to vanish; this determines the glide time uniquely as a small
fixed point.
-/

open OAI.Analysis.AsymptoticField.AnalyticDisc OAI.Analysis.AsymptoticField.ConormalBounds
open OAI.Analysis.AsymptoticField.SeparatedParameters OAI.Analysis.AsymptoticField.Stress
open scoped OAI.Analysis.AsymptoticField.StandardScale OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

noncomputable section

open Set Filter
open scoped Topology

namespace HarmonicTransfer.FoldingLayer.Entry
open Analysis.AsymptoticField Meridian

/-! ## Plane-torus bridge -/

@[expose] public section

section
variable [Scale]

def out : Lab →L[𝓡] Plane :=
  (ContinuousLinearMap.proj 0).prod (ContinuousLinearMap.proj 2)

def insert0 : Plane →L[𝓡] Lab :=
  (ContinuousLinearMap.fst ..).smulRight (asymptoticUnitVec 0) +
    (ContinuousLinearMap.snd ..).smulRight (asymptoticUnitVec 2)

theorem out_ce0 : out (asymptoticUnitVec 0) = dx := rfl
theorem out_ce1 : out (asymptoticUnitVec 1) = 0 := rfl
theorem out_ce2 : out (asymptoticUnitVec 2) = dy := rfl

theorem out_norm (x) : ‖out x‖ ≤ ‖x‖ :=
  max_le (norm_le_pi_norm x 0) (norm_le_pi_norm x 2)

theorem insert0_apply (x) : insert0 x = x.1 • asymptoticUnitVec 0 + x.2 • asymptoticUnitVec 2 := rfl

theorem insert0_norm (x) : ‖insert0 x‖ ≤ ‖x‖ := by
  rw [insert0_apply]
  trop [norm_asymptoticUnitVec_le 0, norm_asymptoticUnitVec_le 2, norm_fst_le x, norm_snd_le x]

theorem out_insert (x) : out (insert0 x) = x := by
  ext <;> simp [insert0_apply, out_ce0, out_ce2]

theorem foot_eq (x) : foot x = xy (out x) := rfl

section
variable {Y : Type} {f : Plane → Y}

/-- Cylindrical lift from the eigenplane. -/
def spun (f : Plane → Y) (x) := f (out x)

theorem spun_insert (f : Plane → Y) (x) : spun f (insert0 x) = f x := by
  rw [spun, out_insert]

theorem Repeats.per (hf : Repeats f) : Per (spun f) := by
  intro x h hh; rw [spun, map_add]; exact hf _ _ hh.1

theorem axis_spun : Axisym (spun f) := by
  intro x θ; rw [spun, map_add, map_smul, out_ce1, smul_zero, add_zero]; rfl

theorem Fixed.even (hf : Fixed f) (x) : spun f (blink x) = spun f x := by
  have h := hf Shift.refl (out x)
  rw [Shift.refl_act] at h
  exact h

variable {Y₀ : ℕ → Type} [Model Y Y₀] [NormedAddCommGroup Y] [NormedSpace 𝓡 Y]

omit [Model Y Y₀] in
theorem Signed.odd (hf : Signed f) (x) : spun f (blink x) = -spun f x := by
  have h := hf Shift.refl (out x)
  rw [Shift.refl_act] at h
  rw [Shift.s_refl, neg_one_smul] at h
  exact h

theorem regular_spun (hf : Regular f) : Regular (spun f) :=
  hf.after (RegularOn.id.clm out)

theorem deriv_spun (hf : Regular f) (x v) :
    fderiv 𝓡 (spun f) x v = dirDerivWithin univ (out v) f (out x) := by
  unfold spun
  rw [fderiv_fun_comp x hf.atPoint.diff out.differentiableAt,
    out.fderiv, dirDerivWithin_univ]
  rfl

theorem vv_spun (hf : Regular f) : vv (spun f) = spun (dirDerivWithin univ dy f) :=
  funext fun x => deriv_spun hf x (asymptoticUnitVec 2)

end

variable [Setting] [Params] {w : Plane → 𝓡}

theorem out_map (x) : CoMap (alf (spun w) fee) (glyphs w) out x where
  reg := RegularAt.id.clm _
  map v hv := by
    unfold cv
    simp only [out.fderiv]
    rcases hv with rfl | rfl | e
    · exact .of_mem ⟨along w, Or.inl rfl, rfl⟩
    · exact .zero
    · simp only [mem_singleton_iff.mp e, map_smul, out_ce2]
      exact .of_mem ⟨_, Or.inr rfl, rfl⟩

theorem insert_map (x) : CoMap (glyphs w) (alf (spun w) fee) insert0 x where
  reg := RegularAt.id.clm _
  map v hv := by
    unfold cv
    simp only [insert0.fderiv]
    rcases hv with rfl | e
    · refine .of_mem ⟨_, leaf_mem, funext fun y => ?_⟩
      dsimp only [Function.comp_apply]
      rw [leaf_eq, spun_insert, insert0_apply]
      simp only [along, one_smul]
    · rw [mem_singleton_iff.mp e]
      refine .of_mem ⟨_, normal_mem, funext fun _ => ?_⟩
      rw [map_smul, insert0_apply]
      simp only [Function.comp_apply, zero_smul, one_smul, zero_add]

variable {Y : Type} {Y₀ : ℕ → Type} [Model Y Y₀] [NormedAddCommGroup Y] [NormedSpace 𝓡 Y]
variable {f : Plane → Y} {A B : ℝ}

/-- Plane equivalent of the torus stock of conormal fields. -/
def Stock (w : Plane → 𝓡) (f : Plane → Y) (A : ℝ) :=
  Con (spun w) fee (spun f) A

variable [ModelVectorSpace Y Y₀]

theorem Cheap.stock (hf : Cheap w f A) (hp : Repeats f) : Stock w f A :=
  ⟨regular_spun hf.reg, hp.per, fun x => (hf.co _).comp (out_map x)⟩

omit [ModelVectorSpace Y Y₀] in
theorem Stock.con (hf : Stock w f A) : Con (spun w) fee (spun f) A := hf

theorem Stock.cheap (hf : Stock w f A) : Cheap w f A := by
  rw [← funext (spun_insert f)]
  exact ⟨hf.con.reg.after (RegularOn.id.clm _), fun x => (hf.con.co _).comp (insert_map x)⟩

theorem Stock.le (hf : Stock w f A) (x) : ‖f x‖ ≤ A := (hf.cheap.co x).le

theorem Stock.fst {g : Plane → Plane} (hg : Stock w g A) :
    Stock w (fun x => (g x).1) A :=
  ⟨hg.con.reg.fst, hg.con.per.map _, fun x => co_fst (hg.con.co x)⟩

theorem Stock.snd {g : Plane → Plane} (hg : Stock w g A) :
    Stock w (fun x => (g x).2) A :=
  ⟨hg.con.reg.snd, hg.con.per.map _, fun x => co_snd (hg.con.co x)⟩

theorem Wash.stock (hw : Wash w) : Stock w w 1 :=
  hw.cheap.stock hw.fixed.repeats

theorem Wash.along_stock (hw : Wash w) : Stock w (along w) 1 :=
  ⟨(RegularOn.const _).prod hw.stock.con.reg, hw.stock.con.per.map _,
    fun x => ((coAt_const (norm_one (α := 𝓡)).le).prodMk (hw.stock.con.co x)).mono
      (max_self _).le⟩

theorem Wash.vert_stock (hw : Wash w) : Stock w (dirDerivWithin univ dy w) 1 :=
  hw.vertical.stock (hw.fixed.cd hw.cheap.reg dy).repeats

omit [Setting] [Params] [ModelVectorSpace Y Y₀] in
theorem cv_spun (hf : Regular f) (w) :
    cv (leaf (spun w)) (spun f) = spun (cv (along w) f) := by
  funext x
  rw [cv, deriv_spun hf, dirDerivWithin_univ]
  rfl

variable [Tour] [FarApart]

theorem Wash.frame (hw : Wash w) : Frame (spun w) fee where
  large := fee_low
  axis := axis_spun
  even := hw.fixed.even
  con := hw.stock
  con_vv := by rw [vv_spun hw.cheap.reg]; exact hw.vert_stock

theorem Stock.along_cv (hf : Stock w f A) (hw : Wash w) :
    Stock w (cv (along w) f) A := by
  rw [Stock, ← cv_spun hf.cheap.reg]
  exact hf.con.cv hw.frame leaf_mem

theorem Stock.interp (hf : Stock w f A) (hw : Wash w) (hb : ∀ x, ‖f x‖ ≤ B) :
    Stock w f B := hf.con.interp hw.frame (fun _ => hb _)

/-- A constant-letter derivative estimate suffices to get the
same estimate in stock. -/
theorem Stock.cd (hf : Stock w f A) (hw : Wash w) {v} (hb : ∀ x, ‖dirDerivWithin univ v f x‖ ≤ B) :
    Stock w (dirDerivWithin univ v f) B := by
  have h := con_const_cv hw.frame
    (hf.con.mono (le_mul_of_one_le_left hf.con.nonneg fee_low))
    (hf.con.vv hw.frame) (insert0 v)
  unfold cv at h
  simp only [deriv_spun hf.cheap.reg, out_insert] at h
  exact h.interp hw.frame (fun _ => hb _)

end

/-! ### Stock of packet fields -/

variable [Scale] [Setting] [Params] {w : Plane → 𝓡} {δ : Plane → Plane}

theorem Small.stock (h : Small w δ) : Stock w δ σ :=
  h.cheap.stock h.signed.repeats

namespace Packet.Good
variable {p : Packet}

theorem stock_a (hp : p.Good w) : Stock w p.a 1 :=
  hp.cheap_a.stock hp.fixed_a.repeats

theorem stock_g (hp : p.Good w) : Stock w p.g 1 :=
  hp.cheap_g.stock hp.fixed_g.repeats

theorem stock_m (hp : p.Good w) : Stock w p.m 1 :=
  hp.cheap_m.stock hp.signed.repeats

theorem stock_e (hp : p.Good w) : Stock w p.e (scalePowerNorm (-0.95)) :=
  hp.cheap_e.stock hp.exact.fixed.repeats

end Packet.Good

variable [Tour] [FarApart]

theorem Small.stock_dirDerivWithin (h : Small w δ) (hw : Wash w) {v} (hv : ‖v‖ ≤ 1) :
    Stock w (dirDerivWithin univ v δ) σ := h.stock.cd hw (h.dirDerivWithin_bound hv)

end

/-! ## Verticalization -/

variable [Scale] [Setting] [Params] {w : Plane → 𝓡} {δ : Plane → Plane}
variable [Tour] [FarApart]

section
/-! ### Short flow -/

def glide (w : Plane → 𝓡) (x : Plane) (t : 𝓡) :=
  out (coFlow (leaf (spun w)) t (insert0 x))

def motion (w : Plane → 𝓡) (x : Plane) (t : 𝓡) :=
  glide w x t - x

def times : Set 𝓡 := {t | ‖t‖ ≤ σ}

variable {t s : 𝓡}

section
omit [Params] [FarApart]

theorem times_zero : 0 ∈ times := by simpa [times] using σ_pos.le

theorem times_lt (ht : t ∈ times) : ‖t‖ < 1 := lt_of_le_of_lt ht Tour.σ_lt

theorem times_open : IsOpen times := by
  simpa [Metric.closedBall, times] using IsUltrametricDist.isOpen_closedBall (0 : 𝓡) σ_pos.ne'

end

section
omit [Setting] [Params] [FarApart] [Tour]
@[simp] theorem glide_zero (w x) : glide w x 0 = x := by rw [glide, coFlow_zero, out_insert]
@[simp] theorem motion_zero (w x) : motion w x 0 = 0 := by rw [motion, glide_zero, sub_self]
end

namespace Wash
variable (hw : Wash w)
include hw

theorem glide_reg (x) : RegularOn (glide w x) times :=
  (hw.frame.chart.reg_time leaf_mem (mem_univ (insert0 x)) Tour.σ_lt).clm out

theorem glide_deriv (x) (ht : t ∈ times) :
    HasDerivAt (glide w x) (along w (glide w x t)) t :=
  out.hasFDerivAt.comp_hasDerivAt _ (hw.frame.chart.deriv leaf_mem (mem_univ _) (times_lt ht))

theorem motion_reg (x) : RegularOn (motion w x) times :=
  (hw.glide_reg x).sub (RegularOn.const _)

theorem motion_le (x) (ht : ‖t‖ < 1) : ‖motion w x t‖ ≤ ‖t‖ := by
  have h := (out_norm _).trans
    (hw.frame.chart.norm_move leaf_mem (mem_univ (insert0 x)) ht)
  rw [map_sub, out_insert, mul_one] at h; exact h

theorem motion_lip (ht : t ∈ times) (x y) :
    ‖motion w x t - motion w y t‖ ≤ σ * ‖x - y‖ := by
  have h := (out_norm _).trans (hw.frame.chart.lip_move leaf_mem
    (mem_univ (insert0 x)) (mem_univ (insert0 y)) (times_lt ht))
  rw [map_sub, map_sub, map_sub, out_insert, out_insert, ← map_sub insert0] at h
  exact h.trans (mul_le_mul ht (insert0_norm _) (norm_nonneg _) σ_pos.le)

theorem disc_motion (x) : Disc (motion w x) :=
  ((hw.frame.chart.disc_flow leaf_mem (fun _ _ => (hw.frame.fields leaf_mem).co _)
    (mem_univ _)).map out).sub (Disc.const _)

theorem motion_time (x) (ht : t ∈ times) (hs : s ∈ times) :
    ‖motion w x t - motion w x s‖ ≤ ‖t - s‖ := by
  simpa only [mul_one] using
    ((hw.disc_motion x).bdisc (fun _ h => (hw.motion_le x h).trans h.le)).norm_sub_le
      (times_lt ht) (times_lt hs)

theorem motion_deriv (x) (ht : t ∈ times) :
    HasDerivAt (motion w x) (along w (glide w x t)) t :=
  (hw.glide_deriv x ht).sub_const x

theorem motion_fst (x) (ht : t ∈ times) : (motion w x t).1 = t := by
  have d s (hs : s ∈ times) : HasDerivAt (fun s => (motion w x s).1) 1 s :=
    (hw.motion_deriv x hs).fst
  have k : uIcc 0 t ⊆ times := fun _ h => (dc_norm_step h).trans ht
  have h := (((hw.motion_reg x).fst.sub RegularOn.id).ni.mono k).eq_of_deriv_zero
    (fun s hs => sub_self (1 : 𝓡) ▸ ((d s (k hs)).sub (hasDerivAt_id s)).hasDerivWithinAt)
  simpa [sub_eq_zero] using h

theorem glide_shift (d : Shift) (x) (ht : t ∈ times) :
    glide w (d.act x) (d.s * t) = d.act (glide w x t) := by
  have h := times_lt ht
  let L := d.s • ContinuousLinearMap.id 𝓡 Lab
  have map y : out (L y + insert0 d.k) = d.act (out y) := by
    change out (d.s • y + _) = _
    rw [map_add, map_smul, out_insert, Shift.act]
  have eq : insert0 (d.act x) = L (insert0 x) + insert0 d.k := by
    rw [Shift.act, map_add, map_smul]; rfl
  rw [glide, eq, hw.frame.chart.affine leaf_mem L _ d.s, map, ← mul_assoc, d.mul_s, one_mul, glide]
  · intro y
    change _ = d.s • d.s • leaf (spun w) y
    rw [smul_smul, d.mul_s, one_smul]
    rw [leaf_eq, leaf_eq, spun, map, hw.fixed]; rfl
  · rwa [norm_mul, d.norm_s, one_mul]
  · rwa [← mul_assoc, d.mul_s, one_mul]

theorem motion_shift (d : Shift) (x) (ht : t ∈ times) :
    motion w (d.act x) (d.s * t) = d.s • motion w x t := by
  rw [motion, hw.glide_shift d x ht, d.act_sub]; rfl

theorem motion_bound (x y) (ht : t ∈ times) (hs : s ∈ times) :
    ‖motion w x t - motion w y s‖ ≤ max (σ * ‖x - y‖) ‖t - s‖ := by
  exact um_via (motion w y t) ((hw.motion_lip ht x y).trans (le_max_left ..))
    ((hw.motion_time y ht hs).trans (le_max_right ..))

end Wash

end

/-! ### Variable-time pullback -/

section
variable {Y : Type} {Y₀ : ℕ → Type} [Model Y Y₀] [NormedAddCommGroup Y] [NormedSpace 𝓡 Y]
variable {f : Plane → Y} {A B : ℝ}
variable [ModelVectorSpace Y Y₀]

theorem stock_geo {g : ℕ → Plane → Y} (hw : Wash w)
    (hg : ∀ n, Stock w (g n) A)
    (he : ∀ n x, ‖f x - g n x‖ ≤ σ ^ n * B) :
    Stock w f A := by
  refine (con_limit hw.frame hg (Metric.tendstoUniformlyOn_iff.mpr ?_)).1
  intro ε hε
  have h := (tendsto_pow_atTop_nhds_zero_of_lt_one σ_pos.le Tour.σ_lt).mul_const B
  rw [zero_mul] at h
  filter_upwards [h.eventually (gt_mem_nhds hε)] with n hn
  intro x _
  rw [dist_eq_norm]
  exact (he n _).trans_lt hn

/-- Driven by a stock field along trajectories. Stable under
differentiation in time. -/
structure Driven (w : Plane → 𝓡) (h : Plane → 𝓡 → Y) (A : ℝ) : Prop where
  reg x : RegularOn (h x) times
  norm (x) {t} (ht : t ∈ times) : ‖h x t‖ ≤ A
  init : Stock w (fun x => h x 0) A
  rate : ∃ g, Stock w g A ∧ ∀ x, ∀ t ∈ times, HasDerivAt (h x) (g (glide w x t)) t

variable {h : Plane → 𝓡 → Y}

theorem driven_glide (hw : Wash w) (hf : Stock w f A)
    (e : ∀ x, ∀ t ∈ times, h x t = f (glide w x t)) : Driven w h A where
  reg x := (hf.cheap.reg.after (hw.glide_reg x)).congr fun _ => e x _
  norm x _ ht := by rw [e _ _ ht]; exact hf.le _
  init := by simpa only [fun x => e x _ times_zero, glide_zero]
  rate := by
    refine ⟨_, hf.along_cv hw, fun x t ht => ?_⟩
    exact (hf.cheap.reg.atPoint.diff.hasFDerivAt.comp_hasDerivAt _
      (hw.glide_deriv x ht)).congr_of_eventuallyEq
        ((times_open.eventually_mem ht).mono (e x))

theorem Driven.all (hh : Driven w h A) (hw : Wash w) (n) :
    Driven w (fun x => cds univ (List.replicate n 1) (h x)) A := by
  induction n with
  | zero => exact hh
  | succ n ih =>
    obtain ⟨_, hg, hd⟩ := ih.rate
    rw [List.replicate_succ]
    refine driven_glide hw hg fun x t ht => ?_
    rw [cds_cons, dirDerivWithin_univ, fderiv_apply_one_eq_deriv]
    exact (hd x t ht).deriv

variable {u : Plane → 𝓡}

omit [FarApart] in
theorem Stock.factor (hu : Stock w u σ) (k : ℕ) :
    Stock w (fun x => u x ^ k / k.factorial) 1 := by
  have p : Stock w (fun x => u x ^ k) 1 := by
    induction k with
    | zero => simp only [pow_zero]; exact Con.const norm_one.le
    | succ k ih =>
      simp only [pow_succ]
      exact (ih.con.mul hu.con).mono ((one_mul _).trans_le Tour.σ_lt.le)
  simp only [div_eq_mul_inv]
  exact (p.con.mul_const _).mono (by rw [norm_inv, norm_natCast_col k.factorial_ne_zero,
    inv_one, mul_one])

theorem Driven.stock (hh : Driven w h A) (hw : Wash w) (hu : Stock w u σ) :
    Stock w (fun x => h x (u x)) A := by
  have ha := hh.init.con.nonneg
  let d k x := cds univ (List.replicate k 1) (h x)
  let sum n x := ∑ k ∈ Finset.range n, (u x ^ k / k.factorial) • d k x 0
  refine stock_geo (g := sum) (B := A) hw (fun n => ?_) (fun n x => ?_)
  · change Con (spun w) fee (fun y => ∑ k ∈ Finset.range n,
      (u (out y) ^ k / k.factorial) • d k (out y) 0) A
    exact Con.sum ha fun k _ =>
      ((hu.factor k).con.smul (hh.all hw k).init.con).mono (one_mul _).le
  · have seg t (ht : t ∈ uIcc 0 (u x)) : 0 + t • (1 : 𝓡) ∈ times := by
      rw [smul_eq_mul, mul_one, zero_add]; exact (dc_norm_step ht).trans (hu.le x)
    have e := (hh.reg x).taylor_le_open times_open n seg (fun t ht =>
      (hh.all hw n).norm x (seg t ht))
    rw [smul_eq_mul, mul_one, zero_add] at e
    exact e.trans (mul_le_mul_of_nonneg_right (pow_le_pow_left₀
      (norm_nonneg _) (hu.le x) _) ha)

theorem Stock.glide_pull (hf : Stock w f A) (hw : Wash w) (hu : Stock w u σ) :
    Stock w (fun x => f (glide w x (u x))) A :=
  (driven_glide hw hf (fun _ _ _ => rfl)).stock hw hu

theorem Wash.motion_stock (hw : Wash w) (hu : Stock w u σ) :
    Stock w (fun x => motion w x (u x)) σ := by
  have h : Driven w (motion w) 1 :=
    ⟨hw.motion_reg, fun x _ ht => (hw.motion_le x (times_lt ht)).trans (times_lt ht).le,
      by simp only [motion_zero]; exact Con.zero.mono zero_le_one,
      _, hw.along_stock, fun x _ => hw.motion_deriv x⟩
  exact (h.stock hw hu).interp hw fun x =>
    (hw.motion_le x (times_lt (hu.le x))).trans (hu.le x)

theorem disc_glide_pull (hw : Wash w) {g : 𝓡 → Plane → Y}
    (hg : ∀ z, ‖z‖ < 1 → Stock w (g z) A) (hd : ∀ x, Disc fun z => g z x)
    {s : 𝓡 → 𝓡} (hs : Disc s) (hb : ∀ z, ‖z‖ < 1 → ‖s z‖ < 1) (x) :
    Disc fun z => g z (glide w x (s z)) := by
  have : CompleteSpace Y := ModelVectorSpace.complete
  have : IsUltrametricDist Y := ModelVectorSpace.ultraDist
  suffices b : BDisc (fun z => g z (glide w x (s z))) A from fun _ => b.tate
  refine BDisc.diag (g := fun z t => g z (glide w x (s t))) (fun _ _ =>
    (hd _).bdisc (fun z hz => (hg z hz).le _)) fun z hz => ?_
  have d : Disc (fun t => g z (glide w x t)) :=
    (hg z hz).con.disc hw.frame leaf_mem (insert0 x)
  exact (d.compose_open hs hb).bdisc fun _ _ => (hg z hz).le _

end

/-! ### Glide fixed point -/

def call (w : Plane → 𝓡) (δ : Plane → Plane) (x) (t) :=
  -(δ (glide w x t)).1

def dial (w : Plane → 𝓡) (δ : Plane → Plane) (n : ℕ) (x) :=
  (call w δ x)^[n] 0

def answer (w : Plane → 𝓡) (δ : Plane → Plane) (x) :=
  limUnder atTop (fun n => dial w δ n x)

namespace Small
variable (h : Small w δ) (hw : Wash w)
include h

omit [Tour] [FarApart] in
theorem call_mem (x t) : call w δ x t ∈ times := by
  change ‖-_‖ ≤ σ
  rw [norm_neg]
  exact h.stock.fst.le _

include hw

variable {t s : 𝓡}

theorem call_bound (x y) (ht : t ∈ times) (hs : s ∈ times) :
    ‖call w δ x t - call w δ y s‖ ≤ σ * max ‖x - y‖ ‖t - s‖ := by
  rw [call, call, ← neg_sub', norm_neg]
  refine ((norm_fst_le _).trans (h.lip _ _)).trans ?_
  rw [show glide w x t - glide w y s = motion w x t - motion w y s + (x - y) by
    unfold motion; abel]
  trop [hw.motion_bound x y ht hs, Tour.σ_lt, σ_pos]

theorem contract (x) (ht : t ∈ times) (hs : s ∈ times) :
    ‖call w δ x t - call w δ x s‖ ≤ σ * ‖t - s‖ := by
  simpa only [sub_self, norm_zero, max_eq_right (norm_nonneg _)] using h.call_bound hw x x ht hs

theorem answer_spec (x) : call w δ x (answer w δ x) = answer w δ x ∧
    Tendsto (fun n => dial w δ n x) atTop (𝓝 (answer w δ x)) := by
  have c : IsClosed times := isClosed_le continuous_norm continuous_const
  obtain ⟨t, _, e, ht⟩ := exists_fix_norm c.isComplete times_zero
    (fun t _ => h.call_mem x t) Tour.σ_lt (fun _ ht _ hs => h.contract hw x ht hs)
  rw [show answer w δ x = t from ht.limUnder_eq]
  exact ⟨e, ht⟩

theorem answer_eq (x) : call w δ x (answer w δ x) = answer w δ x := (h.answer_spec hw x).1

theorem answer_mem (x) : answer w δ x ∈ times := by
  rw [← h.answer_eq hw]; exact h.call_mem ..

theorem answer_lip (x) {y} (e : call w δ y t = t) :
    ‖answer w δ x - t‖ ≤ σ * ‖x - y‖ := by
  have ht : t ∈ times := by rw [← e]; exact h.call_mem ..
  have b := h.call_bound hw x y (h.answer_mem hw x) ht
  rw [h.answer_eq hw, e] at b
  trop [b, Tour.σ_lt, σ_pos]

theorem answer_unique {x} (e : call w δ x t = t) : answer w δ x = t := by
  simpa [sub_eq_zero] using h.answer_lip hw x e

theorem answer_clear {x} (hx : mark x < 90) : answer w δ x = 0 := by
  apply h.answer_unique hw
  rw [call, glide_zero, h.clear hx, Prod.fst_zero, neg_zero]

theorem answer_shift (d : Shift) (x) :
    answer w δ (d.act x) = d.s * answer w δ x := by
  apply h.answer_unique hw
  rw [call, hw.glide_shift d x (h.answer_mem hw x), h.signed d, Prod.smul_fst,
    smul_eq_mul, ← mul_neg]
  exact congrArg _ (h.answer_eq hw x)

theorem dial_stock (n) : Stock w (dial w δ n) σ := by
  induction n with
  | zero => exact Con.zero.mono σ_pos.le
  | succ n ih =>
    unfold dial
    simp only [Function.iterate_succ_apply']
    exact (h.stock.glide_pull hw ih).fst.con.neg

theorem dial_mem (n x) : dial w δ n x ∈ times := (h.dial_stock hw n).le x

theorem dial_error (n x) : ‖answer w δ x - dial w δ n x‖ ≤ σ ^ n * σ := by
  induction n with
  | zero =>
    rw [pow_zero, one_mul, dial, Function.iterate_zero_apply, sub_zero]
    exact h.answer_mem hw x
  | succ n ih =>
    rw [dial, Function.iterate_succ_apply', pow_succ', mul_assoc, ← h.answer_eq hw]
    exact (h.contract hw x (h.answer_mem hw x) (h.dial_mem hw n x)).trans
      (mul_le_mul_of_nonneg_left ih σ_pos.le)

theorem answer_stock : Stock w (answer w δ) σ :=
  stock_geo hw (h.dial_stock hw) (h.dial_error hw)

end Small

theorem disc_answer (hw : Wash w) {D : 𝓡 → Plane → Plane}
    (hs : ∀ z, ‖z‖ < 1 → Small w (D z)) (hd : ∀ x, Disc fun z => D z x)
    (x) : Disc fun z => answer w (D z) x := by
  refine Disc.of_tendsto ?_ fun z hz => ((hs z hz).answer_spec hw x).2
  intro n
  induction n with
  | zero => exact Disc.const _
  | succ n ih =>
    unfold dial
    simp only [Function.iterate_succ_apply']
    exact (disc_glide_pull hw (fun z hz => (hs z hz).stock) hd ih
      (fun z hz => times_lt ((hs z hz).dial_mem hw n x)) x).fst.neg

/-! ### Slip, relabel and preservation of plots -/

def tilt (w : Plane → 𝓡) (δ : Plane → Plane) (x) :=
  motion w x (answer w δ x)

omit [Tour] [FarApart] [Params] [Setting] in
theorem layer_tilt (w δ x) : layer (tilt w δ) x = glide w x (answer w δ x) := by
  rw [layer, tilt, motion, add_sub_cancel]

theorem tilt_small (hw : Wash w) (h : Small w δ) :
    Small w (tilt w δ) where
  cheap := (hw.motion_stock (h.answer_stock hw)).cheap
  lip x y := (hw.motion_bound x y (h.answer_mem hw x) (h.answer_mem hw y)).trans
    (max_le le_rfl (h.answer_lip hw x (h.answer_eq hw y)))
  signed d x := by
    rw [tilt, h.answer_shift hw]
    exact hw.motion_shift d x (h.answer_mem hw x)
  clear hx := by rw [tilt, h.answer_clear hw hx, motion_zero]

theorem tilt_slip (hw : Wash w) (h : Small w δ) :
    Slip w (tilt w δ) where
  small := tilt_small hw h
  pull hf hr := by
    simp only [layer_tilt]
    exact ((hf.stock hr).glide_pull hw (h.answer_stock hw)).cheap
  cd {v} hv := by
    rw [funext ((tilt_small hw h).dirDerivWithin_layer v)]
    refine Stock.cheap ?_
    exact (Con.const hv).add_same
      (((tilt_small hw h).stock_dirDerivWithin hw hv).con.mono Tour.σ_lt.le)

namespace Packet

/-- Press the packet upright: registration becomes vertical. -/
public def press (w : Plane → 𝓡) (p : Packet) :=
  p.relabel (tilt w p.δ)

@[expose] public def Upright (p : Packet) := ∀ x, (p.δ x).1 = 0

variable {p : Packet}

public theorem press_good (hw : Wash w) (hp : p.Good w) : (p.press w).Good w :=
  hp.relabel (tilt_slip hw hp.small)

public theorem press_rep (hw : Wash w) (hp : p.Good w) {f : Raw} (hf : p.Represents f) :
    (p.press w).Represents f :=
  hf.relabel hp (tilt_small hw hp.small)

public theorem press_upright (hw : Wash w) (hp : p.Good w) : (p.press w).Upright := by
  intro x
  dsimp only [press, relabel, Prod.fst_add]
  rw [layer_tilt, tilt, hw.motion_fst x (hp.small.answer_mem hw x)]
  exact eq_neg_iff_add_eq_zero.mp (hp.small.answer_eq hw x).symm

omit [Setting] [Params] [Tour] [FarApart] in
theorem disc_wedge {f g : 𝓡 → Plane} (hf : Disc f) (hg : Disc g) :
    Disc fun z => wedge (f z) (g z) :=
  (hf.fst.mul hg.snd).sub (hf.snd.mul hg.fst)

public theorem press_plot (hw : Wash w) {q : 𝓡 → Packet}
    (hq : ∀ z, ‖z‖ < 1 → (q z).Good w) (hd : Plot q) :
    Plot (fun z => (q z).press w) := by
  have a := disc_answer hw (fun z hz => (hq z hz).small) hd.δ
  have b x z hz := times_lt ((hq z hz).small.answer_mem hw x)
  have d x : Disc fun z => tilt w (q z).δ x :=
    (hw.disc_motion x).compose_open (a x) (b x)
  have j x v : Disc fun z => dirDerivWithin univ v (layer (tilt w (q z).δ)) x :=
    Disc.cd (Eventually.of_forall fun y => (Disc.const y).add (d y)) (fun z hz =>
      (tilt_small hw (hq z hz).small).regular.atPoint) v
  constructor <;> intro x <;> simp only
    [press, relabel, back, reweight, jac_dirDerivWithin, layer_tilt]
  · exact (d x).add (disc_glide_pull hw (fun z hz => (hq z hz).small.stock)
      hd.δ (a x) (b x) x)
  · exact disc_glide_pull hw (fun z hz => (hq z hz).stock_a) hd.a (a x) (b x) x
  · exact disc_glide_pull hw (fun z hz => (hq z hz).stock_g) hd.g (a x) (b x) x
  · have m := disc_glide_pull hw (fun z hz => (hq z hz).stock_m) hd.m (a x) (b x) x
    exact (disc_wedge m (j x dy)).prodMk (disc_wedge (j x dx) m)
  · exact (disc_glide_pull hw (fun z hz => (hq z hz).stock_e) hd.e (a x) (b x) x).mul
      (disc_wedge (j x dx) (j x dy))

end Packet
end HarmonicTransfer.FoldingLayer.Entry

end

end OAI.MathematicalPhysics.NavierStokes
