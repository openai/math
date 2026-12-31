module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.StatDWaveWindow
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.D.Wave.Person
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.Peers
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.Waver
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.StatOptics
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.SymbolAPI

/-!
# The half-wave construction

Putting together the frame and its estimates. Also realization of
the link: accuracy of the intertwining at symbol level, and the
elliptic supplement for a solver.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.D.Wave

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false
set_option maxHeartbeats 20000

noncomputable section

section
open scoped VacuumCollapse.Extensions.Matrix

open Matrix EAlg Render Micro Ultra Filter
open scoped Topology ContDiff Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise

sb_fix_matrix

local notation "T" => V 4
local notation "X" => V 3
local notation "M" => Mat 10 10

section

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-! ## Support and periodicity -/

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
theorem wrap_per (f : T → X → E) :
    Repeats (fun t z => f (yAt (t,z)) z.2) := by
  intro ξ y k
  simp only [yAt, tx_sp, Cyl.wrap_grid]

namespace Veil

protected theorem imprint (c : Chart) (p : ℝ) : Veil c p (imprint c p) :=
  ⟨wrap_per _, fun _ _ h =>
    ann_mono one_pos (by norm_num) (band_mem one_pos (right_ne_zero_of_mul h))⟩

protected theorem taper (c : Chart) (p : ℝ) : Veil c p (taper c p) :=
  ⟨wrap_per (fun y ξ => ribbon c p ξ * c.cut (1/2) (3/4) y), fun _ _ h =>
    ann_mono (a := 4) (by norm_num) (by norm_num)
      (band_mem (by norm_num) (left_ne_zero_of_mul h))⟩

theorem weight {c : Chart} {p : ℝ} {w : Sym ℝ} (hw : Veil c p w) (f : T → X → E) :
    Veil c p (fun t z => w t z • f (yAt (t,z)) z.2) where
  per ξ y k := congrArg₂ (· • ·) (hw.per ξ y k) (wrap_per f ξ y k)
  supp _ _ h := hw.supp _ _ (fun he => h (by rw [he,zero_smul]))

theorem bake (s : Scene) (f : Grain → E) :
    Veil s.c s.p (s.bake f) :=
  (Veil.taper ..).weight (fun y ξ => f (s.build y (s.p⁻¹ • ξ)))

protected theorem tint (c : Chart) (p : ℝ) (f : T → X → E) :
    Veil c p (tint c p f) :=
  (Veil.imprint ..).weight (fun y ξ => f y (p⁻¹ • ξ))

protected theorem fee (c : Chart) (p : ℝ) (m : MassSym) :
    Veil c p (fee c p m) :=
  let g := (Veil.tint c p m).map cx (map_zero _)
  g

protected theorem phase (c : Chart) (p : ℝ) (g : Tensor) (j : ℤ) :
    Veil c p (phase c p g j) where
  per ξ y k := by simp only [phase, Chart.ham, tx_sp, Cyl.wrap_grid]
  supp _ _ h :=
    ann_mono (a := 4) (by norm_num) (by norm_num)
      (band_mem (by norm_num) (left_ne_zero_of_mul h))

end Veil

/-! ## Smooth, fast and probe tests -/

section

variable [Freq] [Later] {s : Hy Scene} {b : Budget} {q r : Hy ℝ} {u : Hy Tensor}

namespace Climate

variable (h : Climate s b q u)

omit [Later]

def point (z : Hy Phase) (w : Hy Tensor) (hr : r ≐[b] s.c.D * q)
    (h : Climate s b q u) : Shot where
  b := b
  c := s.c
  p := s.p
  q := q
  r := r
  z := z
  qlo := h.lower
  sep := h.sep
  nD := h.valid.dPos.mono ne_of_gt
  time := hr
  d := s.d
  j := s.j
  m := s.m
  u := u
  w := w

theorem cal (z : Hy Phase) (w : Hy Tensor) (hf : ‖z.2.2‖ ≐[b] s.p)
    (ha : Ev (Shot.Agree s u w)) (hr : r ≐[b] s.c.D * q) :
    (h.point z w hr).Cal :=
  ⟨h,hf,ha⟩

theorem entered (z : Hy Phase) (hf : ‖z.2.2‖ ≐[b] s.p)
    (hr : r ≐[b] s.c.D * q) :
    (h.point z (enter s.c s.j u) hr).Cal := by
  apply h.cal z _ hf
  refine h.works.mono fun hw y hy => ?_
  rw [enter,Chart.pull_apply,hw.cut_one enter_width hy, one_smul]

end Climate

namespace Live

variable (h : Live s)
include h

omit [Later] in
theorem temper (hb : sharp ≤ b) (hs : b ≤ subpow) (hc : CNice b 1 s.p⁻¹ u) :
    Climate s b 1 u :=
  ⟨hb,hs,.of_forall le_rfl,by fgrow [hs,h.high.large],h,hc⟩

omit [Later] in
theorem calm (hb : sharp ≤ b) (hs : b ≤ subpow) : Climate s b 1 0 :=
  h.temper hb hs ⟨.of_forall rfl,fun _ _ => .zero⟩

theorem mild : Climate s subpow 1 0 := h.calm sharp_le le_rfl

theorem cleanFee (hb : sharp ≤ b) (hs : b ≤ subpow) :
    Clean s.c s.p b 1 (fee s.c s.p s.m) := by
  refine Focused.clean (b := h.base) ?_ hs (.of_forall (fun [_] => Veil.fee ..))
  intro β z hlo hhi hf
  have g := ((h.calm (hb.trans hlo) hhi).entered z hf
    (r := s.c.D) (by fgrow [])).fee
  exact g

def quiet (z : Hy Phase) : Shot :=
  h.mild.point z 0 (r := 1) (by fgrow [h.valid.dSub])

theorem cal (z : Hy Phase) (hf : ‖z.2.2‖ ≐ₛ s.p) :
    (h.quiet z).Cal :=
  h.mild.cal z 0 hf (.of_forall (fun _ _ => rfl)) _

theorem tape : Narrow s.c s.p 1 1 s.tape :=
  .make h.valid h.high (.of_forall (fun [_] => Veil.taper ..))
    fun t z hf => (h.cal (t,z) hf).tape

protected theorem stamp : Narrow s.c s.p 1 1 (imprint s.c s.p) :=
  .make h.valid h.high (.of_forall (fun [_] => Veil.imprint ..))
    fun t z hf => (h.cal (t,z) hf).imprint

theorem bake {f : Grain → E} (hf : Crop f) :
    Narrow s.c s.p 1 1 (s.bake f) :=
  .make h.valid h.high (.of_forall (Veil.bake ..))
    fun t z g => (h.cal (t,z) g).bake hf

theorem scope {y : Hy T} {ξ : Hy X} (hy : Ev (y ∈ s.c.zone 1)) (hf : ‖ξ‖ ≐ₛ 1) :
    Scope s subpow 1 0 (fun _ : Phase => y) (fun _ => ξ) where
  toClimate := h.mild
  zone := hy
  natural := by simp only [sub_self]; exact .zero
  xi := .const hf.1
  freq := hf

end Live

end

/-! ## Uniformity -/

namespace Mirror

theorem bake (e : Mirror) (f : Grain → E) :
    e.s.bake f = e.next.bake f := by
  funext t z
  change e.s.tape t z • f _ = e.s.tape t z • f _
  by_cases h : e.s.tape t z = 0
  · rw [h,zero_smul,zero_smul]
  · rw [Scene.grain,(e.same Scene.tape_width (right_ne_zero_of_mul h)).1]
    rfl

protected theorem fee (e : Mirror) :
    fee e.s.c e.s.p e.s.m = fee e.next.c e.next.p e.next.m := by
  funext t z
  refine congrArg (fun b => Matrix.map b Complex.ofReal) ?_
  let y := yAt (t,z)
  change stamp e.s.c e.s.p y z.2 • e.s.m y _ = stamp e.s.c e.s.p y z.2 • e.m y _
  by_cases h : stamp e.s.c e.s.p y z.2 = 0
  · rw [h,zero_smul,zero_smul]
  · rw [(e.same stamp_width (left_ne_zero_of_mul h)).2]
    rfl

end Mirror

section
variable [Freq]

theorem twinRoot {a b : Hy ℝ} (h : Twins a b)
    (ha : Ev (1 ≤ a)) (hb : Ev (0 ≤ b)) :
    Twins (Real.sqrt a) (Real.sqrt b) := by
  have ha0 := ha.mono (zero_le_one.trans ·)
  have hd : Real.sqrt a - Real.sqrt b ≲ a - b :=
    .of_abs_le (by
      filter_upwards [ha,ha0,hb] with _ ha ha0 hb
      have hp : 1 ≤ |Real.sqrt a + Real.sqrt b| :=
        (le_add_of_le_of_nonneg (Real.one_le_sqrt.mpr ha) (Real.sqrt_nonneg _)).trans (le_abs_self _)
      calc
        _ ≤ _ := le_mul_of_one_le_left (abs_nonneg _) hp
        _ = _ := by rw [← abs_mul, ← sq_sub_sq, Real.sq_sqrt ha0, Real.sq_sqrt hb])
  exact .of_real (by fgrow [ha0,h.val]) (by fgrow [hd,h.tiny])

theorem twinExp {a b : Hy ℝ} (h : Twins a b)
    (ha : Real.exp a ≲[poly] 1) : Twins (Real.exp a) (Real.exp b) := by
  have hd : Real.exp (b-a) - 1 ≲ 2*(b-a) :=
    .of_abs_le (by
      filter_upwards [h.symm.tiny.strict.lt] with _ g
      rw [abs_mul, abs_of_pos (by norm_num : (0:ℝ)<2)]
      exact Real.abs_exp_sub_one_le (by simpa using g.le))
  have he : Ev (Real.exp a - Real.exp b = -(Real.exp a * (Real.exp (b-a) - 1))) :=
    .of_forall (by intro; rw [mul_sub, ← Real.exp_add, add_sub_cancel]; ring)
  exact .of_real ha (by fgrow [hd,h.symm.tiny,ha,he])

theorem tinyApply {x y : Hy T} (g : Twins x y) (hx : 1 ≲[poly] rad x)
    {f : Hy (T → E)} (hf : CNice poly 1 1 f) :
    Tiny (dist (f x) (f y)) := by
  refine g.near.image_jet fun z hz => ?_
  have hg : Twins x z := ⟨g.fst,hz.of_eq (.of_forall (dist_comm ..))⟩
  have rz : 1 ≲[poly] rad z := by fgrow [hx,hg.rad.tiny]
  have hn := rz.nz (.of_forall one_ne_zero)
  exact NiceAt.one_iff.mp ((hf.niceAt (hn.mono fun e => rad_eq_zero.not.mp e)).mono_freq
    (hn.mono fun e => div_ne_zero one_ne_zero e) (by fgrow [rz]))

namespace Warp

variable [Later] (e : Warp)

theorem waver : Chart.Waver e.s.c e.next.c :=
  .of_diffs e.base.valid
    (@Chart.Valid.works _ e.dial.idx (@Ready.valid e.dial.idx _ _ _ _ e.revised)) e.b e.duration.tiny

section
omit [Later]

theorem sameP : e.next.p ≐ₛ e.s.p := by
  fgrow [e.p.tiny,e.base.high.large,subpow_le_poly]

theorem freq' {ξ : Hy X} {a : ℝ} (ha : 0 < a) (h : Ev (ξ ∈ ann e.next.c e.next.p a)) :
    ‖ξ‖ ≐ₛ e.s.p := by
  have t : ‖ξ‖ ≐ₛ e.next.p := by
    rw [e.subpow_eq]
    exact @freq_of_ann e.dial.idx e.dial.later _ _ _ _ _
      (@Ready.valid e.dial.idx _ _ _ _ e.revised) (@Ready.high e.dial.idx _ _ _ _ e.revised) ha h
  fgrow [t,e.sameP]

theorem mh' : Huge 0 e.next.c.m :=
  @Chart.Valid.mHuge e.dial.idx _ (@Ready.valid e.dial.idx _ _ _ _ e.revised)

theorem pos' : Ev (0 < e.next.p) :=
  @High.pos e.dial.idx _ (@Ready.high e.dial.idx _ _ _ _ e.revised)

end

theorem buffer : Twins e.s.c.buffer e.next.c.buffer := by
  have m : Twins e.s.c.m e.next.c.m := .of_real
    (by fgrow [e.base.valid.mSize,sharp_le,subpow_le_poly]) e.m
  have ha := e.base.valid.mHuge.one_lt.mono le_of_lt
  have ha' := ha.mono fun h => one_le_mul_of_one_le_of_one_le h (Real.one_le_sqrt.mpr h)
  have hb := e.mh'.pos.mono le_of_lt
  exact twinExp (e.duration.div
    (twinRoot (m.mul (twinRoot m ha hb)) ha' (hb.mono fun h => mul_nonneg h (Real.sqrt_nonneg _)))
    (by fgrow [ha'])) (e.base.valid.buffer_sub.1.mono subpow_le_poly)

theorem banded {ξ : Hy X} (hg : ‖ξ‖ ≐ₛ e.s.p) {a : ℝ} (ha : 0 < a) :
    Twins (band e.s.c e.s.p a ξ) (band e.next.c e.next.p a ξ) := by
  have hr : Tame (rad ξ) :=
    have h : Ev (‖ξ‖ ≤ rad ξ ∧ rad ξ ≤ Real.sqrt 3 * ‖ξ‖) :=
      .of_forall ⟨norm_le_rad _,rad_le _⟩
    by fgrow [h,hg,e.base.high.tame,subpow_le_poly]
  have rn := (hr.2.nz (.of_forall one_ne_zero)).mono fun h =>
    lt_of_le_of_ne (rad_nonneg _) (Ne.symm h)
  have b := ((Twins.std a).mul e.buffer).inv
    (by fgrow [ha,e.base.valid.buffer_sub,subpow_le_poly])
  have r := (Twins.refl (show ‖rad ξ‖ ≲[poly] 1 by fgrow [hr])).div e.p e.base.high.tame.2
  have two := Twins.std (2:ℝ)
  refine (((two.sub (two.mul (b.div r ?_))).transition).mul
      (two.sub (two.mul (b.mul r))).transition).congr ?_ ?_
  · fgrow [hr,e.base.high.tame]
  · exact (rn.and e.base.high.pos).mono fun h => ite_eq_right (div_pos h.1 h.2).not_ge
  · exact (rn.and e.pos').mono fun h => ite_eq_right (div_pos h.1 h.2).not_ge

omit [Later] in
def Active (y : Hy T) (ξ : Hy X) : Prop :=
  Ev (y ∈ e.s.c.zone 1) ∧ ‖ξ‖ ≐ₛ e.s.p

variable {y : Hy T} {ξ : Hy X}

theorem off (hy : Twins y y) (h : ¬ e.Active y ξ)
    {a b k : ℝ} (hw : Chart.Width a b) (hb : b < 1) (hk : 0 < k) :
    Ev (band e.s.c e.s.p k ξ * e.s.c.cut a b y = 0) ∧
    Ev (band e.next.c e.next.p k ξ * e.next.c.cut a b y = 0) := by
  constructor
  · by_contra hn
    have nz := ev_not.mpr hn
    exact h ⟨(e.waver.works.and nz).mono
        (fun g => g.1.cut_zone hw (right_ne_zero_of_mul g.2)),
      freq_of_ann e.base.valid e.base.high hk
        (nz.mono fun g => band_mem hk (left_ne_zero_of_mul g))⟩
  · by_contra hn
    have nz := ev_not.mpr hn
    exact h ⟨e.waver.symm.zone hy hb
      ((e.waver.works'.and nz).mono fun g => g.1.cut_mem hw (right_ne_zero_of_mul g.2)),
      e.freq' hk (nz.mono fun g => band_mem hk (left_ne_zero_of_mul g))⟩

omit [Later] in
theorem wrapped (t : Hy ℝ) (z : Hy (PS 3)) :
    Twins (yAt (t,z)) (yAt (t,z)) := by
  refine .refl (.of_le (.of_forall (norm_nonneg _)) (.of_forall ?_))
  exact (Cyl.norm_wrap _).trans (by norm_num)

structure Matched (a b : Hy (Sym ℝ)) : Prop where
  on {t : Hy ℝ} {z : Hy (PS 3)} : e.Active (yAt (t,z)) z.2 → Twins (a t z) (b t z)
  out {t : Hy ℝ} {z : Hy (PS 3)} :
    ¬ e.Active (yAt (t,z)) z.2 → Ev (a t z = 0) ∧ Ev (b t z = 0)

theorem tape : e.Matched e.s.tape e.next.tape where
  on h := (e.banded h.2 (by norm_num : (0:ℝ) < 4)).mul (e.waver.cut (wrapped ..) ..)
  out h := e.off (wrapped ..) h Scene.tape_width (by norm_num) (by norm_num)

theorem stamp : e.Matched (imprint e.s.c e.s.p) (imprint e.next.c e.next.p) where
  on h := (e.waver.cut (wrapped ..) ..).mul (e.banded h.2 one_pos)
  out h :=
    have g := e.off (wrapped ..) h stamp_width (by norm_num) one_pos
    ⟨g.1.mono (fun x => (mul_comm ..).trans x), g.2.mono (fun x => (mul_comm ..).trans x)⟩

section
omit [Later]
variable {e} {a b : Hy (Sym ℝ)}

theorem Matched.blur (h : e.Matched a b) : Blur a b := by
  intro t z
  by_cases g : e.Active (yAt (t,z)) z.2
  · exact h.on g
  · exact (Twins.std (0:ℝ)).congr (h.out g).1 (h.out g).2

theorem Matched.wrap (h : e.Matched a b)
    (f g : Hy (T → X → E))
    (hfg : ∀ {y : Hy T} {ξ : Hy X}, Twins y y → e.Active y ξ → Twins (f y ξ) (g y ξ)) :
    Blur (fun t z => a t z • f (yAt (t,z)) z.2)
      (fun t z => b t z • g (yAt (t,z)) z.2) := by
  intro t z
  by_cases hg : e.Active (yAt (t,z)) z.2
  · exact (h.on hg).smul (hfg (wrapped ..) hg)
  · exact (Twins.std (0:E)).congr
      ((h.out hg).1.mono fun x => by simp only [x,zero_smul])
      ((h.out hg).2.mono fun x => by simp only [x,zero_smul])

theorem Active.norm (h : e.Active y ξ) : ‖e.s.p⁻¹ • ξ‖ ≐ₛ 1 := by
  simp only [norm_smul]
  fgrow [h.2,e.base.high.pos]

end

theorem glint (hy : Twins y y) (h : e.Active y ξ) :
    Glint (e.s.build y (e.s.p⁻¹ • ξ)) (e.next.build y (e.next.p⁻¹ • ξ)) :=
  ⟨e.row h.1, hy,
    e.ε.smul (.refl (by fgrow [h.2,e.base.high.tame,subpow_le_poly])), e.ε,
    e.waver.rho hy, e.waver.tau (hy.apply 0), e.waver.b_inv,
    fun i j => ((e.waver.J hy).apply i).apply j⟩

theorem bake {f : Grain → E} (hf : Crop f) : Blur (e.s.bake f) (e.next.bake f) :=
  e.tape.wrap (fun y ξ => f (e.s.build y (e.s.p⁻¹ • ξ)))
    (fun y ξ => f (e.next.build y (e.next.p⁻¹ • ξ))) fun hy h =>
    have g := e.base.scope h.1 h.norm
    ⟨by fgrow [(hf.jet g).val,subpow_le_poly], hf.edit g (e.glint hy h)⟩

protected theorem fee :
    Blur (fee e.s.c e.s.p e.s.m) (fee e.next.c e.next.p e.next.m) := by
  have g := e.stamp.wrap (fun y ξ => e.s.m y (e.s.p⁻¹ • ξ))
    (fun y ξ => e.next.m y (e.next.p⁻¹ • ξ)) fun _ h =>
    have g := e.base.scope h.1 h.norm
    ⟨by fgrow [(g.mass g.xi g.freq).val,subpow_le_poly],e.funds h.1 h.2⟩
  have v := g.map cx
  exact v

end Warp

end

section

variable [f : Freq] [Later]

omit [Later] in
theorem rate_pair {c c' : Hy Chart} (h : Chart.Waver c c') (i : Ix) :
    Twins (c.rate i) (c'.rate i) := by
  unfold Chart.rate
  split
  · exact h.d.inv h.lower_d
  · exact .std _

def Edit.warp (e : Edit) : Warp where
  s := e.s
  dial := ⟨f,inferInstance⟩
  next := e.next
  base := e.base
  revised := e.revised
  poly_eq := rfl
  subpow_eq := rfl
  p := Twins.refl (by fgrow [e.base.high.tame])
  ε := Twins.refl (by fgrow [e.base.high.tame])
  b := Tiny.of_zero (.of_forall (sub_self _))
  duration := Twins.refl (by fgrow [e.base.valid.dSub,subpow_le_poly])
  rate i := rate_pair (.of_diffs e.base.valid e.revised.valid.works
    (.of_zero (.of_forall (sub_self _))) (.of_zero (.of_forall (sub_self _)))) i
  m := Tiny.of_zero (.of_forall (sub_self _))
  row _ := e.nudge.row e.base.bg e.revised.bg _
  funds hy hf := e.funds hy (by simp only [norm_smul]; fgrow [hf,e.base.high.pos])

theorem row_glide {c c' : Hy Chart} (hc : Chart.Valid c) (h : Chart.Waver c c')
    (j : Hy ℤ) {d : Hy Core} (hd : Background d)
    {y : Hy T} (hy : Ev (y ∈ c.zone 1)) :
    Tiny (dist (d.row (c.phys j y)) (d.row (c'.phys j y))) := by
  have g : Twins y y := Twins.refl (.of_le (.of_forall (norm_nonneg _))
    ((h.works.and hy).mono fun g => by
      rw [← g.1.wrap_eq g.2]
      exact (Cyl.norm_wrap _).trans (by norm_num)))
  have a := (h.symm.r (g.apply 0) j).symm.smul (h.base g)
  simp only [one_smul] at a
  have m := sharp_le.trans subpow_le_poly
  have t := tinyApply a ((hc.rho_bound hy).2.mono m)
    ((hd.row.mono_budget m).rescale (r := c.R j (y 0)) (.of_forall (Chart.R_pos ..)))
  refine t.of_eq (.of_forall fun [_] => ?_)
  rw [Chart.phys_eq, Chart.phys_eq, smul_smul, mul_div_cancel₀ _ (c.R_pos ..).ne']

end

theorem swapTiny [Freq] {a b : Hy ℝ} (h : Tiny (a-b)) : Tiny (b-a) := by
  have : Ev (b-a = -(a-b)) := .of_forall (neg_sub ..).symm
  fgrow [h,this]

theorem Crop.stock {f : Grain → E} (hf : Crop f) : Stock f :=
  Brew.start (fun _ => rfl) (fun e => e.bake f)
    (fun _ h => h.bake hf) (fun e => e.bake hf)

def ticketFee (s : Scene) : Synth :=
  (s.p⁻¹ ^ 2) • sMap (dot feed) (fee s.c s.p s.m)

theorem Live.ticket [Freq] [Later] {s : Hy Scene} (h : Live s) :
    Narrow s.c s.p 1 ((s.p ^ 2)⁻¹) (ticketFee s) := by
  have g := h.cleanFee sharp_le le_rfl
  exact ((g.toNarrow.map (dot feed)).scale (.refl (s.p⁻¹ ^ 2))).mono (by fgrow [])

theorem ticketBare (s : Scene) : ticketFee s.bare = 0 := by
  simp only [ticketFee, Scene.bare,fee_zero,map_zero,smul_zero]

theorem srcBrew : Brew (fun s w => (s.palette w).src) := by
  refine Brew.constant (a := ticketFee) ?_ ?_ ?_ ?_
  · intro e
    rw [ticketFee, ticketFee,e.fee]
    rfl
  · exact fun s h => h.ticket.mono (by fgrow [h.high.lower])
  · intro _ _ s h
    simp only [ticketBare,sub_zero]
    exact h.ticket
  · intro _ _ e
    simp only [ticketFee,sq]
    exact (e.fee.map (dot feed)).scale (e.ε.mul e.ε)

theorem pantry [PolarBase] : Pantry where
  cut := Brew.start (fun _ => rfl) (fun _ => rfl)
    (fun _ h => h.stamp) (fun e => e.stamp.blur)
  tape := Brew.start (fun _ => rfl) (fun _ => rfl)
    (fun _ h => h.tape) (fun e => e.tape.blur)
  src := srcBrew
  basic := Crop.basic.stock
  slope := Crop.slope.stock
  shift := Crop.shift.stock
  dir := Crop.dir.stock
  factor i r := (Crop.factor i r).stock
  body := Crop.body.stock
  body₂ := Crop.body₂.stock
  body₃ := Crop.body₃.stock
  Q i := (Crop.Q i).stock
  damp := Crop.damp.stock
  move := Crop.move.stock

theorem brewed [PolarBase] : kiln.Brewed :=
  pantry.kiln

section

variable [Freq] [Later] {s : Hy Scene} {b : Budget} {u : Hy Tensor}

theorem fine_enter {c : Hy Chart} {p q : Hy ℝ} (hc : Chart.Valid c) (hp : High p)
    (hq : Scale q) (hs : q ≺ₛ p)
    (hu : CNice subpow q p⁻¹ u) (j : Hy ℤ) :
    Fine p q p⁻¹ (enter c j u) where
  scale := hq
  gap := hs
  tame := by fgrow [hp.tame]
  small := .refl _
  nice := by
    simpa only [Chart.film_pull] using!
      (hc.film_good j enter_width).pull_nice le_rfl hq.lower hu
  per := .of_forall fun [_] => enter_per c j u

namespace Live

variable (h : Live s)
include h

private theorem constant (v : Ten ℝ) : ∃ u : Hy Tensor,
    Climate s subpow 1 u ∧ Ev (Shot.Agree s u (fun _ => s.p⁻¹ • v)) := by
  classical
  refine ⟨fun x => if x = 0 then 0 else s.p⁻¹ • v,
    h.temper sharp_le le_rfl ⟨.of_forall (ite_eq_left rfl), fun x hx => ?_⟩,?_⟩
  · refine (AllJetAt.const (c := s.p⁻¹ • v)
      (by simp only [norm_smul]; fgrow [])).congr (hx.mono fun hx => ?_)
    have g : ∀ᶠ y in 𝓝 0, x + (rad x / 1) • y ≠ 0 :=
      (show ContinuousAt (fun y => x + (rad x / 1) • y) 0 by fun_prop).eventually_ne (y := 0)
        (by simpa)
    exact g.mono fun _ h => ite_eq_right h
  · exact h.valid.works.mono fun hw _ hy =>
      (ite_eq_right (hw.phys_ne (hw.zone_mono (by norm_num) hy) _)).symm

variable [PolarBase] [Gravity.API] [Gravity.StressAPI] (l : ℕ)

theorem tested : Tested h.base (kiln.freq l s) where
  zero z hz := ⟨_, ((h.cal z hz).tests.output l).2⟩
  probes z hz j := by
    obtain ⟨u,hc,he⟩ := h.constant (Pi.single j 1)
    have g := ((hc.cal z _ hz he (r := 1) (by fgrow [h.valid.dSub])).tests.output l).2
    exact ⟨_,g⟩

theorem law : Law s.c s.p s.d s.j s.m (kiln.frame l s) where
  fee _ := h.cleanFee
  generateF := (brewed.gen l h).1
  generateJ := (brewed.gen l h).2
  response hg := brewed.response l h (h.tested l) hg
  smooth b u hb hs hu := by
    have gf := fine_enter h.valid h.high Scale.one h.high.large (hu.mono_budget hs) s.j
    have r := brewed.response l h (h.tested l) gf
    refine ⟨Focused.left (b := h.base) ?_ hs
      (.of_forall (fun [_] => Veil.phase _ _ _ _)) r.F.veil,
      Focused.bright (b := h.base) ?_ hs
        (.of_forall (fun [_] => Veil.tint _ _ _)) r.J.veil⟩
    · intro β z hlo hhi hz
      have g := ((h.temper (hb.trans hlo) hhi (hu.mono_budget hlo)).entered z hz
        (r := s.c.D) (by fgrow [])).tests
      exact g.left l (.refl _)
    · intro β z hlo hhi hz
      have g := ((h.temper (hb.trans hlo) hhi (hu.mono_budget hlo)).entered z hz
        (r := s.c.D) (by fgrow [])).tests
      exact g.bright l (.refl _)

end Live
end

/-! ## Fixing the iteration count and realizing the frame -/

def turns : ℕ := Nat.ceil (580 / gap)

private theorem count : gap * ((turns + 2 : ℕ) : ℝ) ≥ 580 := by
  rw [mul_comm, ge_iff_le, ← div_le_iff₀ (by norm_num [gap] : 0 < gap)]
  exact (Nat.le_ceil _).trans (Nat.cast_le.mpr (Nat.le_add_right _ _))

section
variable [Freq] {p q : Hy ℝ}

theorem gain (hp : High p) (hq : Ev (1 ≤ q)) (hs : Ev (q ≤ knee p)) :
    (q/p) ^ (turns+2) ≲ₛ (p ^ 580)⁻¹ := by
  have h1 : Ev (1 ≤ p) := by fgrow [hp.large,hp.pos]
  refine .of_le ((hq.and hp.pos).mono fun a =>
    pow_nonneg (div_nonneg (zero_le_one.trans a.1) a.2.le) _) ?_
  filter_upwards [h1,hq,hs] with _ h1 hq hs
  have hp := zero_lt_one.trans_le h1
  calc
    _ ≤ (knee p / p) ^ (turns + 2) :=
      pow_le_pow_left₀ (div_nonneg (zero_le_one.trans hq) hp.le)
        (div_le_div_of_nonneg_right hs hp.le) _
    _ = p ^ (-(gap * ((turns + 2 : ℕ) : ℝ))) := by
      rw [knee, ← Real.rpow_sub_one hp.ne', ← Real.rpow_mul_natCast hp.le,
        show 1-gap-1 = -gap by ring, neg_mul]
    _ ≤ p ^ (- (580 : ℝ)) :=
      Real.rpow_le_rpow_of_exponent_le h1 (neg_le_neg count)
    _ = _ := by rw [Real.rpow_neg hp.le, Real.rpow_ofNat]

theorem knee_one (hp : High p) : Ev (1 ≤ knee p) :=
  (show Ev (1 ≤ p) by fgrow [hp.large,hp.pos]).mono fun g =>
    Real.one_le_rpow g (by norm_num [gap])

end

def cast (s : Scene) : Frame := kiln.frame turns s

end

section

@[instance_reducible] public def makeData : Data where
  make c p d j m := cast ⟨c,p,d,j,m⟩

variable [PolarBase] [Gravity.API] [Gravity.StressAPI]

attribute [local instance] makeData

public theorem makeAPI : @API makeData where
  poly := by
    obtain ⟨n,h⟩ := brewed.poly turns
    exact ⟨n, fun _ _ _ _ _ => h _⟩
  scroll c p d j k m := brewed.mirror turns (Scene.echo ⟨c,p,d,j,m⟩ k)
  law {_ _ c p d m} h j := Live.law (s := ⟨c,p,d,j,m⟩) h turns
  nudge {_ _ c p q R d d' m m' w w'} h h' hf hf' hn hm he j t := by
    let e : Alter :=
      ⟨Edit.warp ⟨⟨c,p,d,j,m⟩, d',m',h,h',hn,hm⟩, q,q,R,R,w,w',hf,hf',he⟩
    have g := brewed.edit turns e
    exact ⟨g.1.fuzz t, g.2.fuzz t, e.fee.fuzz t⟩

omit [Gravity.API] [Gravity.StressAPI] in
public theorem makeHingeAPI : @HingeAPI makeData where
  local_frame {c} hc p {j d _ m _} hd hm :=
    brewed.mirror turns (Scene.matching ⟨c,p,d,j,m⟩ hc hd hm)
  mass {_ _ c p d m} h j := brewed.mass turns (s := ⟨c,p,d,j,m⟩) h
  fuzz {g f _ lg c c' d q q' R R' w w'} h h' hw hw' hn hb hd hm he j t := by
    have pe := Peers.of_tiny hn
    have wa := Chart.Waver.of_diffs h.valid
      (@Chart.Valid.works _ g (@Ready.valid g _ _ _ _ h')) (swapTiny hb) (swapTiny hd)
    have hp : Twins f.N g.N := .of_real h.high.tame.1 (swapTiny hn)
    let v : Warp :=
      ⟨⟨c,f.N,d,j,0⟩, ⟨g,lg⟩, ⟨c',g.N,d,j,0⟩, h,h',pe.poly_eq,pe.subpow_eq,
       hp,hp.inv h.high.tame.2,wa.b.tiny,wa.d,rate_pair wa, swapTiny hm,
       row_glide h.valid wa j h.bg, fun _ _ => tinyRefl 0⟩
    have a := brewed.edit turns ⟨v,q,q',R,R',w,w',hw,hw',he⟩
    exact ⟨a.1.fuzz t, a.2.fuzz t⟩

variable [Freq] [Later] {s : Hy Scene} {q : Hy ℝ} {u : Hy Tensor}

theorem Climate.linked (h : Climate s subpow q u) (hq : Ev (q ≤ knee s.p)) :
    Linked s.c s.p q (guide s.c s.p s.d s.j u)
      ((cast s).U (enter s.c s.j u))
      ((cast s).F (enter s.c s.j u))
      (fee s.c s.p s.m) where
  mask := h.mask
  C := h.C
  Q := h.Q
  error := by
    have hg := gain h.high h.one hq
    refine ⟨_,hg,fun t x ξ hm => ?_⟩
    have hf : ‖ξ‖ ≐ₛ s.p := by fgrow [hm,h.valid.mid_subpow]
    exact (((h.entered (t,x,ξ) hf ⟨.refl _,.refl _⟩).pass turns hm).good.mono hg).slice

end

/-! ## The elliptic supplement -/

section

namespace Scene

variable (s : Scene)

def moment (y ξ : T) : T := s.c.J y *ᵥ s.c.step (s.p⁻¹ • ξ)

def rimPoint (y ξ : T) : Point 4 := s.bgPt y (s.moment y ξ)

def part (y ξ : T) : Rim.Part := splitOff (s.rimPoint y ξ)

def masked : PS 4 → Rim.Part := fun z =>
  let y := Cyl.wrap z.1
  (band s.c s.p 1 z.2 * s.c.cut (2/10) (25/100) y) • s.part y z.2

def spoke : Spoke where
  E z := cx (s.masked z).2.1
  V z := s.c.D • cx (s.masked z).2.2
  share z := pad s.c z.1 * (s.masked z).1

def head (z : PS 4) : Square ℝ :=
  let y := Cyl.wrap z.1
  Chief.K (s.A 0 (s.c.phys s.j y)) (s.c.rho y) (s.moment y z.2)

def leftover (y : T) : Square ℂ :=
  panel s.p s.d 0 (s.c.phys s.j y) -
    cx (Chief.top (s.A 0 (s.c.phys s.j y))) -
    ih s.p • cx (s.c.tau (y 0) • chartQ s.c y 0)

def scrap (z : PS 4) : Square ℂ :=
  pad s.c z.1 • s.leftover (Cyl.wrap z.1)

def path : Synth := sMap cx (plane s.c s.p s.d s.j s.d.g)

abbrev route := guide s.c s.p s.d s.j 0

theorem moment_form (y ξ : T) :
    s.moment y ξ =
      tx (s.c.D⁻¹ * (s.p⁻¹ • ξ) 0 - Wave.shift s.c y (sp (s.p⁻¹ • ξ)))
        (s.c.B⁻¹ • sp (s.p⁻¹ • ξ)) := by
  rw [moment, ← Chart.stretch_eq, stretch_tx, Chart.J_mulVec]
  rfl

theorem P_eq (z : PS 4) :
    s.route.P s.p z.1 z.2 =
      s.scrap z + pad s.c z.1 • cx (s.head z) := by
  rw [route,guide_P,scrap,← smul_add]
  simp only [chartC,leftover,head,moment,momentum_K,map_add]
  congr 1
  abel

def primary (y ξ : T) : Lift ℝ :=
  Chief.J (s.d.g (s.c.phys s.j y)) (s.d.block (s.c.phys s.j y)) (s.c.rho y) (sp (s.moment y ξ))

theorem path_eq (y ξ : T) :
    asJoint s.path (y,ξ) =
      stamp s.c s.p (Cyl.wrap y) (sp ξ) • cx (s.primary (Cyl.wrap y) ξ) := by
  simp only [path,asJoint,sMap_apply,plane,tint,tx_sp,Chief.polarJet_eq,map_smul,
    primary,moment_form,sp_tx,sp_smul]

def pays (z : PS 4) : Prop :=
  (pad s.c z.1 • cx (s.head z)) * s.spoke.E z +
    s.route.Q 0 z.1 * asJoint s.path z * s.spoke.V z =
    s.spoke.share z • feed

theorem back_eq (J : Synth) (z : PS 4) (h : s.pays z) :
    s.route.back s.p J s.spoke z =
      s.scrap z * s.spoke.E z +
      s.route.Q 0 z.1 * asJoint (J - s.path) z * s.spoke.V z := by
  unfold pays at h
  rw [Guide.back,P_eq, ← h,Matrix.add_mul]
  simp only [asJoint, Pi.sub_apply, Matrix.mul_sub, Matrix.sub_mul]
  abel

theorem pays_off (z : PS 4) (hz : pad s.c z.1 = 0) : s.pays z := by
  simp only [pays,route,guide_Q,spoke,hz,zero_smul,Matrix.zero_mul,zero_mul,add_zero]

theorem mask_width : Chart.Width (2/10) (25/100) := by constructor <;> norm_num

theorem pays_on [PolarBase] (v ξ : T) (hc : s.c.Works)
    (hm : s.masked (v,ξ) = s.part (Cyl.wrap v) ξ)
    (hk : s.rimPoint (Cyl.wrap v) ξ ∈ domain 4)
    (hf : stamp s.c s.p (Cyl.wrap v) (sp ξ) = 1 ∨ (s.part (Cyl.wrap v) ξ).2.2 = 0) :
    s.pays (v,ξ) := by
  let y := Cyl.wrap v
  let a := s.part y ξ
  let Q := Chief.Q (s.c.rho y)
  have h :
      s.head (v,ξ) * a.2.1 + Q * s.primary y ξ * a.2.2 = a.1 • feed := by
    simp only [head,A,met,add_zero]
    exact Rim.fits_part hk.1.1 hk.2
  have e : cx Q * asJoint s.path (v,ξ) * cx a.2.2 =
      cx Q * cx (s.primary y ξ) * cx a.2.2 := by
    rcases hf with hf|hf
    · rw [path_eq,hf,one_smul]
    · have hz : a.2.2 = 0 := hf
      rw [hz,map_zero,Matrix.mul_zero,Matrix.mul_zero]
  simp only [pays,spoke,hm,route,guide_Q,chartQ_time,Chart.rate,ite_eq_left,
    Matrix.smul_mul,Matrix.mul_smul]
  have d := congrArg cx h
  simp only [map_add,cx_mul,map_smul,cx_feed] at d
  rw [smul_comm s.c.D (pad _ _), smul_inv_smul₀ hc.dPos.ne', ← smul_add, e, d, mul_smul]

theorem moment_neg (y ξ : T) : s.moment y (-ξ) = -s.moment y ξ := by
  simp only [moment, ← Chart.stretch_eq, smul_neg, map_neg,mulVec_neg]

theorem share_split [PolarBase] (v ξ : T)
    (hm : s.masked (v,ξ) = s.part (Cyl.wrap v) ξ)
    (hn : s.masked (v,-ξ) = s.part (Cyl.wrap v) (-ξ))
    (hk : s.rimPoint (Cyl.wrap v) ξ ∈ domain 4) :
    s.spoke.share (v,ξ) + s.spoke.share (v,-ξ) = pad s.c v := by
  have he : (s.part (Cyl.wrap v) ξ).1 + (s.part (Cyl.wrap v) (-ξ)).1 = 1 := by
    simp only [part,rimPoint,moment_neg]
    exact Rim.split_part hk.1.1 hk.1.2 hk.2
  simp only [spoke,hm,hn,← mul_add,he,mul_one]

end Scene

theorem Mirror.spoke (e : Mirror) : e.s.spoke = e.next.spoke := by
  have h : e.s.masked = e.next.masked := by
    funext z
    simp only [Scene.masked]
    by_cases hon : e.s.c.cut (2/10) (25/100) (Cyl.wrap z.1) = 0
    · simp only [next,hon,mul_zero,zero_smul]
    · have r := (e.same Scene.mask_width hon).1
      have rg := congrArg RowArg.g0 r
      have rb := congrArg RowArg.b0 r
      simp only [Core.row_g0,Core.row_b0] at rg rb
      simp only [Scene.part,Scene.rimPoint,Scene.bgPt,rg,rb]
      rfl
  rw [Scene.spoke, Scene.spoke,h]
  rfl

variable {b : Budget}

theorem txSize (b : Budget) (x : Hy T) : ‖x 0‖ + ‖sp x‖ ≐[b] ‖x‖ := by
  have ht : Ev (‖x 0‖ ≤ ‖x‖) := .of_forall (norm_le_pi_norm x _)
  have hs : Ev (‖sp x‖ ≤ ‖x‖) := .of_forall (norm_sp_le x)
  have hm : Ev (‖x‖ ≤ ‖x 0‖ + ‖sp x‖) := by
    apply Eventually.of_forall
    intro
    have h := norm_tx (x 0) (sp x)
    rw [tx_sp] at h
    exact h.trans_le (max_le (le_add_of_nonneg_right (norm_nonneg _))
      (le_add_of_nonneg_left (norm_nonneg _)))
  fgrow [ht,hs,hm]

theorem momentEstimate {c : Hy Chart} {y : Hy T}
    (hB : c.B ≐[b] 1) (hD : c.D ≐[b] 1) (hy : ‖y‖ ≲[b] 1)
    (x : Hy T) :
    ‖tx (c.D⁻¹ * x 0 - shift c y (sp x)) (c.B⁻¹ • sp x)‖ ≐[b] ‖x‖ := by
  have hk : ‖sp y ⬝ᵥ sp x‖ ≲[b] 1 * ‖sp x‖ :=
    by
      have h := Pay.map (finite₂ (dotProductBilin ℝ ℝ)) (Pay.map (spCLM 3) hy)
      have g := Pay.app (x := sp x) h (.refl _)
      exact g
  have t : c.tau (y 0) ≲[b] 1 := by
    have : Ev (|c.tau (y 0)| ≤ 1) := .of_forall (c.abs_tau_lt _).le
    fgrow [this]
  have h := txSize b (tx (c.D⁻¹ * x 0 - shift c y (sp x)) (c.B⁻¹ • sp x))
  simp only [tx_zero,sp_tx,norm_smul] at h
  unfold shift at *
  fgrow [txSize b x,h,hk,t,hB,hD]

namespace Live

variable [Freq] [Later] {s : Hy Scene} {y ξ : Hy T} (h : Live s)
include h

omit [Later] in
theorem located (hb : Chart.mid s.c ≤ b) (hs : b ≤ subpow) (hy : Ev (y ∈ s.c.zone 1))
    (hf : ‖ξ‖ ≐[b] s.p) :
    Located b (s.rimPoint y ξ) := by
  have hl := (Chart.sharp_le_mid s.c).trans hb
  have d : s.c.D ≐[b] 1 := by
    fgrow [h.valid.dMid,hb,h.valid.d_inv_bound,hl,h.valid.dPos]
  have g : ‖s.moment y ξ‖ ≐[b] 1 := by
    simp only [Scene.moment_form]
    have a := momentEstimate (y := y) (by fgrow [h.valid.bSize,hl]) d
      (by fgrow [h.valid.zone_bound hy,hl]) (s.p⁻¹ • ξ)
    simp only [norm_smul] at a
    fgrow [hf,h.high.pos,a]
  exact (h.calm hl hs).located hy g

theorem vertical (hy : Ev (y ∈ s.c.zone 1))
    (hf : ‖ξ‖ ≐[Chart.mid s.c] s.p)
    (hk : ¬ ‖sp ξ‖ ≐[Chart.mid s.c] s.p) :
    Ev ((s.part y ξ).2.2 = 0) := by
  have hd : ‖sp ξ‖ ≺[Chart.mid s.c] s.p := by
    have a : Ev (‖sp ξ‖ ≤ ‖ξ‖) := .of_forall (norm_sp_le _)
    fgrow [hf,hk,a]
  have l := h.located le_rfl h.valid.mid_subpow hy hf
  refine (l.vertical ?_).mono fun hh => hh.self_of_nhds
  change ‖sp (s.moment y ξ)‖ ≺[Chart.mid s.c] 1
  simp only [Scene.moment_form,sp_tx,sp_smul,norm_smul]
  fgrow [hd,h.high.pos,h.valid.bSize,Chart.sharp_le_mid s.c]

theorem part_vel {v : Hy T} (hf : ‖ξ‖ ≐[Chart.mid s.c] s.p)
    (hv : Ev (s.spoke.V (v,ξ) ≠ 0)) :
    ‖sp ξ‖ ≐[Chart.mid s.c] s.p := by
  simp only [Scene.spoke,Scene.masked,Prod.smul_snd,map_smul] at hv
  have hy : Ev (Cyl.wrap v ∈ s.c.zone 1) := by
    filter_upwards [hv,h.valid.works] with _ hv hc
    exact hc.cut_zone Scene.mask_width (fun e => hv (by rw [e,mul_zero,zero_smul,smul_zero]))
  by_contra hn
  obtain ⟨_,ht,hv⟩ := ((h.vertical hy hf hn).and hv).exists
  exact hv (by rw [ht,map_zero,smul_zero,smul_zero])

theorem pays_share [PolarBase] (v : Hy T) (hf : ‖ξ‖ ≐[Chart.mid s.c] s.p) :
    Ev (s.pays (v,ξ) ∧ s.spoke.share (v,ξ) + s.spoke.share (v,-ξ) = pad s.c v) := by
  by_cases hp : Ev (pad s.c v = 0)
  · exact hp.mono fun hp => ⟨s.pays_off _ hp,
      by simp only [Scene.spoke,hp,zero_mul,add_zero]⟩
  have hz {a : ℝ} (ha : 11/100 ≤ a) : Ev (Cyl.wrap v ∈ s.c.zone a) :=
    (h.valid.works.and (ev_not.mpr hp)).mono fun g =>
      g.1.zone_mono ha (g.1.cut_mem pad_width g.2)
  have hy := hz (a := 1) (by norm_num)
  have l := h.located le_rfl h.valid.mid_subpow hy hf
  have m {x : Hy T} (hx : ‖x‖ ≐[Chart.mid s.c] s.p) :
      Ev (s.masked (v,x) = s.part (Cyl.wrap v) x) := by
    filter_upwards [h.valid.works,hz (a := 2/10) (by norm_num),
      ann_of_mid h.valid h.high (a := 1/2) (by norm_num) hx] with _ hc hy ha
    simp only [Scene.masked,hc.cut_one Scene.mask_width hy,band_one one_pos ha,mul_one,one_smul]
  have k : Ev (Wave.stamp s.c s.p (Cyl.wrap v) (sp ξ) = 1 ∨ (s.part (Cyl.wrap v) ξ).2.2 = 0) := by
    by_cases hk : ‖sp ξ‖ ≐[Chart.mid s.c] s.p
    · filter_upwards [h.valid.works,hz (a := 3/10) (by norm_num),
        ann_of_mid h.valid h.high (a := 1/2) (by norm_num) hk] with _ hc hz hf
        using .inl (stamp_one hc hz hf)
    exact (h.vertical hy hf hk).mono Or.inr
  filter_upwards [l.mem,m hf,m (x := -ξ) (by simpa only [norm_neg]),k,h.valid.works]
    with _ hk hm hn hf hw using
      ⟨s.pays_on _ _ hw hm hk hf,s.share_split _ _ hm hn hk⟩

theorem pays_here [PolarBase] (v : Hy T) (hf : ‖ξ‖ ≐[Chart.mid s.c] s.p) :
    Ev (∀ᶠ z in 𝓝 (v,ξ), s.pays z) := by
  have hn : Ev (0 < ‖ξ‖) := by fgrow [hf,h.high.pos]
  have hu : Ev (∀ z : PS 4, ‖ξ‖ / 2 < ‖z.2‖ → ‖z.2‖ < ‖ξ‖ * 2 → s.pays z) :=
    ev_forall.mpr fun z => ev_imp.mpr fun a => ev_imp.mpr fun b =>
      (h.pays_share z.1 (ξ := z.2) (by fgrow [hf,a,b])).mono fun h => h.1
  filter_upwards [hu,hn] with _ hu hn
  have f := (continuous_snd.norm.tendsto (v,ξ)).eventually
    (Ioo_mem_nhds (half_lt_self hn) (lt_mul_of_one_lt_right hn one_lt_two))
  exact f.mono fun z g => hu z g.1 g.2

theorem part [PolarBase] {Y F : Hy (PS 4 → T)} (w : Window s subpow 1 0 Y)
    (hf : AllJetAt subpow 1 (fun z => s.p⁻¹ • F z) 0) (hn : ‖F 0‖ ≐ₛ s.p) :
    AllJetAt subpow 1 (fun z => s.part (Y z) (F z)) 0 := by
  have k := hf.map (spCLM 3)
  have m : AllJetAt subpow 1 (fun z => s.moment (Y z) (F z)) 0 := by
    simp only [Scene.moment_form]
    have t := (hf.apply 0).scale_one (a := s.c.D⁻¹) (by fgrow [h.valid.dSub])
    have a := k.scale_one (a := s.c.B⁻¹) (by fgrow [h.valid.bSize,sharp_le])
    exact ((t.sub (w.shift k)).prodMk a).map (txCLE _).toContinuousLinearMap
  exact (w.bgPt m).comp_left
    (h.located h.valid.mid_subpow le_rfl w.zone hn).splitOff_jet

theorem passage (v : Hy T) : Passage s subpow 1 0 (fun z : PS 4 => v + z.1) := by
  apply h.mild.uniform
  simp only [Prod.fst_zero,add_zero,add_sub_cancel_left,inv_one]
  exact (AllJetAt.id (.const _)).fst

theorem pad (v ξ : Hy T) :
    GoodAt subpow s.p 1 1 (fun z => Wave.pad s.c z.1) v ξ := by
  simpa only [GoodAt,inv_one,one_smul] using (h.passage v).pad

omit [Later] [Freq] h in
theorem mask_off (ha : ¬ Ev (ξ ∈ ann s.c s.p 1)) (v : Hy T) :
    Ev (s.masked =ᶠ[𝓝 (v,ξ)] 0) := by
  filter_upwards [ev_not.mpr ha] with _ ha
  filter_upwards [continuous_snd.continuousAt.eventually
    ((ann_closed ..).isOpen_compl.mem_nhds ha)] with z hz
  simp only [Scene.masked,
    show band s.c s.p 1 z.2 = 0 from by_contra fun hn => hz (band_mem one_pos hn),
    zero_mul,zero_smul,Pi.zero_apply]

variable [PolarBase]

theorem masked : CompactBand s.p 1 1 s.masked where
  per := .of_forall fun [_] _ _ _ => by simp only [Scene.masked,Cyl.wrap_grid]
  supp {v ξ} hv := by
    apply freq_of_ann h.valid h.high one_pos
    by_contra hn
    obtain ⟨_,hv,e⟩ := (hv.and (mask_off hn v)).exists
    exact hv e.self_of_nhds
  good v ξ := by
    by_cases ha : Ev (ξ ∈ ann s.c s.p 1)
    swap
    · exact GoodAt.zero.congr (mask_off ha v)
    let F : Hy (PS 4 → T) := fun z => ξ + s.p • z.2
    have g := freq_of_ann h.valid h.high one_pos ha
    have hn : ‖s.p⁻¹ • ξ‖ ≐ₛ 1 := by simp only [norm_smul]; fgrow [g,h.high.pos]
    have hf : AllJetAt subpow 1 (fun z => s.p⁻¹ • F z) 0 := by
      refine ((AllJetAt.const hn.1).add ((AllJetAt.id (.const _)).snd)).congr
        (h.high.pos.mono fun hp => .of_forall fun z => ?_)
      simp only [F,smul_add,inv_smul_smul₀ hp.ne']
    simp only [GoodAt,inv_one,one_smul,Scene.masked]
    let w : Hy (PS 4 → T) := fun z => v + z.1
    by_cases hz : Ev (Cyl.wrap (w 0) ∈ s.c.zone (25/100))
    · have c := (h.passage v).zone (by norm_num) hz
      exact ((h.mild.band (ξ := F) hf (by simpa [F]) 1).times_one
        (c.cut Scene.mask_width)).weight_one (h.part c hf (by simpa [F]))
    · refine AllJetAt.zero.congr (((h.passage v).off Scene.mask_width hz).mono
        fun e => e.mono fun z he => ?_)
      simp only [he,mul_zero,zero_smul]

open ContinuousLinearMap

theorem E : CompactBand s.p 1 1 s.spoke.E :=
  let g := h.masked.map (cx.comp ((fst ..).comp (snd ..)))
  g

theorem Vcost : CompactBand s.p 1 1 s.spoke.V :=
  let g := ((h.masked.map (cx.comp ((snd ..).comp (snd ..)))).const_smul
    (v := s.c.D) (B := 1) (by fgrow [h.valid.dSub])).mono (B := 1) (by fgrow [])
  g

theorem share : CompactBand s.p 1 1 s.spoke.share where
  per := .of_forall fun [_] _ _ _ => by simp only [Scene.spoke,Wave.pad,Scene.masked,Cyl.wrap_grid]
  good v ξ :=
    ((h.pad v ξ).smul ((h.masked.good v ξ).map (fst ..))).mono (by fgrow [])
  supp {x _} hv := h.masked.supp (x := x) (hv.mono fun hv hz => hv (by
    simp only [Scene.spoke,hz,Prod.fst_zero,mul_zero]))

variable [Gravity.API] [Gravity.StressAPI]

omit [PolarBase] in
theorem scrap (v ξ : Hy T) : GoodAt subpow s.p 1 s.p⁻¹ s.scrap v ξ := by
  simp only [GoodAt,inv_one,one_smul,Scene.scrap]
  apply (h.passage v).padded
  intro w
  exact (w.error.mono (by fgrow [])).sub
    ((jet_ih _ (w.damp.map cx)).mono (by fgrow []))

omit [PolarBase] [Gravity.API] [Gravity.StressAPI] in
theorem Q (v ξ : Hy T) : GoodAt subpow s.p 1 1 (fun z => s.route.Q 0 z.1) v ξ := by
  simpa only [GoodAt,inv_one,one_smul] using! (h.passage v).Q 0

theorem next :
    Narrow s.c s.p 1 s.p⁻¹ ((cast s).U 0 - s.path) := by
  have g := ((h.law turns).base sharp_le le_rfl).2.lower.toNarrow
  refine (g.map (dot (spin (-Complex.I)))).congr (.of_forall ?_)
  intro
  funext t z
  simp only [sMap_apply, dot_apply, Matrix.mul_sub, ← strip_eq, ← paint_cx, strip_paint]
  rfl

theorem turns : Turns s.c s.p s.route ((cast s).U 0) s.spoke where
  E := h.E
  V := h.Vcost
  share := h.share
  freq _ _ := h.part_vel
  sym v _ hf := (h.pays_share v hf).mono fun a => a.2
  error v ξ hf := by
    have j : GoodAt subpow s.p 1 s.p⁻¹ (asJoint ((cast s).U 0 - s.path)) v ξ :=
      good_asJoint.mpr (h.next.good (v 0) (sp v,sp ξ))
    have a := (h.scrap v ξ).mat_mul (h.E.good v ξ)
    have b := ((h.Q v ξ).mat_mul j).mat_mul (h.Vcost.good v ξ)
    exact ((a.add (b.mono (by fgrow []))).mono (by fgrow [])).congr
      ((h.pays_here v hf).mono fun he => he.mono fun _ g => s.back_eq _ _ g)

end Live

namespace Edit

variable [Freq] [Later] [PolarBase] (e : Edit)

theorem part {y ξ : Hy T} (hy : Ev (y ∈ e.s.c.zone 1)) (hf : ‖ξ‖ ≐ₛ e.s.p) :
    Twins (e.s.part y ξ) (e.next.part y ξ) := by
  have l := e.base.located e.base.valid.mid_subpow le_rfl hy hf
  change Twins (splitOff (e.s.rimPoint y ξ)) (splitOff (e.next.rimPoint y ξ))
  exact ⟨by fgrow [l.splitOff_jet.val,subpow_le_poly],
    l.splitOff_booth.image (e.bgPt y (e.s.moment y ξ))⟩

theorem masked (z : Hy (PS 4)) : Twins (e.s.masked z) (e.next.masked z) := by
  let b : Hy ℝ := band e.s.c e.s.p 1 z.2
  let a : Hy ℝ := e.s.c.cut (2/10) (25/100) (Cyl.wrap z.1)
  have ha : Ev (0 ≤ a ∧ a ≤ 1) := .of_forall fun [_] => ⟨e.s.c.cut_nonneg .., e.s.c.cut_le_one ..⟩
  have hb : Ev (0 ≤ b ∧ b ≤ 1) := .of_forall fun [_] => band_range ..
  change Twins ((b*a) • _) ((b*a) • _)
  by_cases he : Ev (b*a=0)
  · refine (Twins.std (0 : Rim.Part)).congr (he.mono fun he => ?_) (he.mono fun he => ?_) <;>
      rw [he,zero_smul]
  have hg := ev_not.mpr he
  refine (Twins.refl (by fgrow [ha,hb])).smul (e.part ?_ ?_)
  · exact (e.base.valid.works.and hg).mono fun g =>
      g.1.cut_zone Scene.mask_width (right_ne_zero_of_mul g.2)
  · exact freq_of_ann e.base.valid e.base.high one_pos
      (hg.mono fun g => band_mem one_pos (left_ne_zero_of_mul g))

open ContinuousLinearMap in
theorem spokes :
    e.s.spoke.E ≋ e.next.spoke.E ∧ e.s.spoke.V ≋ e.next.spoke.V := by
  have hd : Twins e.s.c.D e.s.c.D := .refl (by fgrow [e.base.valid.dSub,subpow_le_poly])
  constructor
  · intro z
    have g : Twins (e.s.spoke.E z) (e.next.spoke.E z) := by
      have t := (e.masked z).map (cx.comp ((fst ..).comp (snd ..)))
      exact t
    exact g.near
  · intro z
    have g : Twins (e.s.spoke.V z) (e.next.spoke.V z) := by
      have t := hd.smul ((e.masked z).map (cx.comp ((snd ..).comp (snd ..))))
      exact t
    exact g.near

end Edit
end

section

attribute [local instance] makeData

section
variable [Freq] {c : Hy Chart} {p : Hy ℝ} {d : Hy Core}

private theorem basic (hc : Chart.Valid c) (hp : High p) (hd : Background d) (j : Hy ℤ) :
    Live ⟨c,p,d,j,0⟩ :=
  ⟨hc,hp,hd,.zero⟩

private theorem free : FundsNear c 0 0 :=
  fun _ _ => tinyRefl _

end

public theorem makeLink [PolarBase] [Gravity.API] [Gravity.StressAPI] : @Link makeData where
  launch {_ _ c d m w} h hw j := by
    have t : Climate ⟨c,Freq.N,d,j,m⟩ subpow (knee Freq.N) w :=
      ⟨sharp_le,le_rfl,knee_one h.high,by
        change knee Freq.N ≲ₛ Freq.N
        have g : 0 < gap := by norm_num [gap]
        have a : Ev (1 ≤ Freq.N) := by fgrow [h.high.pos,h.high.large]
        exact .of_le (knee_high.pos.mono le_of_lt)
          (a.mono fun hn => by
            simpa only [knee,Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hn
              (show 1-gap ≤ 1 from sub_le_self _ g.le)),
        h,hw⟩
    exact t.linked (.of_forall le_rfl)
  base hc hp hd j := by
    have g := (basic hc hp hd j).mild.linked (knee_one hp)
    simp only [map_zero,fee_zero] at g
    exact g
  wheel :=
    ⟨fun c p d j => Scene.spoke ⟨c,p,d,j,0⟩,
      fun c p d j k => (Scene.echo ⟨c,p,d,j,0⟩ k).spoke,
      fun {c} hc p {d _ j} hd => (Scene.matching ⟨c,p,d,j,0⟩ hc hd (fun _ _ => rfl)).spoke,
      fun hc hp hd j => (basic hc hp hd j).turns,
      fun hc hp hd hd' hn j => Edit.spokes
        ⟨_,_,0,basic hc hp hd j,basic hc hp hd' j,hn,free⟩⟩

end

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.Stat.D.Wave.makeData SmoothBranching.Stat.D.Wave.makeAPI
  SmoothBranching.Stat.D.Wave.makeLink SmoothBranching.Stat.D.Wave.makeHingeAPI

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.D.Wave
