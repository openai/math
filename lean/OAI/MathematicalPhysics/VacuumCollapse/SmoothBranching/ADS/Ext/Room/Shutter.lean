module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.UniformZ.BRawRegular
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Plate.Core
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Hall.RSiloHall

/-!
# Shutters

Scalar weights (for splicing data on the far side) and some
tools for giving them width, including in the full Cartesian
system with no chart restrictions. Cf. ADS "Renewal of compact
equations", where the footprint and interpolation have to leave
a sharp exterior.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Room.Shutter

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section

noncomputable section

open ZoomCalc

variable [Zoom]

abbrev Site := K × (Fin 4 → K)

/-- Density of a shutter mask. -/
structure Grey (w : ℝ) (m : Site → K) : Prop where
  width : UniformZ w m
  bounds : ∀ s, m s ∈ Set.Icc (0 : K) 1

variable {w w' : ℝ} {m n : Site → K}

theorem Grey.mono (h : Grey w m) (le : w ≤ w') : Grey w' m :=
  ⟨h.width.mono' le, h.bounds⟩

theorem Grey.price (h : Grey w m) (s : Site) : Price 0 (m s) :=
  Price.one.of_le (h.bounds s).1 (h.bounds s).2

theorem Grey.mul (hm : Grey w m) (hn : Grey w n) :
    Grey w (fun s => m s * n s) :=
  ⟨hm.width.mul' hn.width, fun s =>
    let a := hm.bounds s
    let b := hn.bounds s
    ⟨mul_nonneg a.1 b.1, (mul_le_of_le_one_left b.1 a.2).trans b.2⟩⟩

theorem Grey.flip (h : Grey w m) : Grey w (fun s => 1 - m s) :=
  ⟨(UniformZ.const 1).sub' h.width, fun s =>
    ⟨sub_nonneg.mpr (h.bounds s).2, sub_le_self _ (h.bounds s).1⟩⟩

theorem Grey.of_ramp (f : Site → K)
    (h : UniformZ w (fun s => K.smoothTransition (f s))) :
    Grey w (fun s => K.smoothTransition (f s)) :=
  ⟨h, fun _ => ⟨K.smoothTransition.nonneg _, K.smoothTransition.le_one _⟩⟩

theorem Grey.ramp [ArcTheory] [ElemTheory] (h : UniformZ w m) (hp : Price 0 m) :
    Grey w (fun s => K.smoothTransition (m s)) :=
  .of_ramp _ (UniformZ.smoothTransition.comp_price h hp)

def dim (m : Site → K) (H : Plate.Family K) : Plate.Family K :=
  fun v z => m (v,z.1) * H v z

theorem Grey.dim {H : Plate.Family K} (hm : Grey w m) (h : Plate.Joint w H) :
    Plate.Joint w (dim m H) where
  nonneg := h.nonneg
  conic v z hz _ hr := by
    unfold Shutter.dim
    rw [h.conic v hz hr]
    exact mul_left_comm _ _ _
  hol x hx := by
    let p := (x.1,x.2.1)
    exact ((hm.width.hol p).comp (U := disc w x) (Hol.id.fst.pair Hol.id.snd.fst)
      (fun _ hy => let a := mem_disc.mp hy; a.fst.pair a.snd.fst)).mul (h.hol x hx)
  lifts :=
    (hm.width.lifts.comp (LiftsOn.id.fst.pair LiftsOn.id.snd.fst) (fun _ _ => trivial)).mul h.lifts
  paid v z hz := zero_add (-w) ▸ (hm.price _).mul (h.paid v z hz)

/-! ## A radial cut -/

def cap (a b r : K) : K :=
  K.smoothTransition ((b^2 - r^2) / (b^2 - a^2))

variable {a b r : K}

theorem cap_on (hab : a < b) (hr : 0 ≤ r) (h : r ≤ a) : cap a b r = 1 := by
  apply K.smoothTransition.one_of_one_le
  exact (le_div_iff₀ (sub_pos.mpr (pow_lt_pow_left₀ hab (hr.trans h) (by decide)))).mpr (by
    rw [one_mul]; gcongr)

theorem cap_off (ha : 0 ≤ a) (hab : a < b) (h : b ≤ r) : cap a b r = 0 :=
  have hb : 0 ≤ b := ha.trans hab.le
  K.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg
    (sub_nonpos.mpr (pow_le_pow_left₀ hb h 2))
    (sub_nonneg.mpr (pow_le_pow_left₀ ha hab.le 2)))

section
variable {n : ℕ} (ι : Fin n → Fin 4)

private def proj (x : Site) : K :=
  K.sqrt (∑ i, x.2 (ι i) * x.2 (ι i))

private theorem square (x : Site) : proj ι x ^ 2 = ∑ i, x.2 (ι i) * x.2 (ι i) :=
  K.sq_sqrt (Finset.sum_nonneg (fun _ _ => mul_self_nonneg _))

private theorem coord (x : Site) (i : Fin n) : |x.2 (ι i)| ≤ proj ι x := by
  apply le_of_sq_le_sq _ (show 0 ≤ proj ι x from K.sqrt_nonneg _)
  rw [sq_abs, square, sq]
  exact Finset.single_le_sum (fun j _ => mul_self_nonneg (x.2 (ι j))) (Finset.mem_univ i)

private theorem sq_near (hw : 0 ≤ w) {x y : Site} (hx : Price 0 (proj ι x))
    (hy : y ∈ disc w x) :
    High w (proj ι y ^ 2 - proj ι x ^ 2) := by
  rw [square, square, ← Finset.sum_sub_distrib]
  refine High.sum fun i _ => ?_
  let X := x.2 (ι i)
  let Y := y.2 (ι i)
  change High w (Y * Y - X * X)
  have px : Price 0 X := hx.of_abs_le ((coord ι x i).trans (le_abs_self _))
  have d : High w (Y - X) := (mem_disc.mp hy).snd.apply (ι i)
  have py : Price 0 Y := by simpa only [sub_add_cancel] using ((d.mono hw).price.add px)
  rw [show _ - X * X = (Y-X) * (Y+X) from by ring]
  exact add_zero w ▸ d.mul_price (py.add px)

private theorem sq_uniform : UniformZ w (fun x => proj ι x ^ 2) := by
  simp_rw [square]
  exact UniformZ.sum' (fun i _ =>
    (UniformZ.id.snd.apply (ι i)).mul' (UniformZ.id.snd.apply (ι i)))

private theorem grey_cap [ElemTheory] (hw : 0 ≤ w) (ha : 0 ≤ a) (hab : a < b)
    (hb : ExactPrice 0 b) (hgap : Low w (b-a)) :
    Grey w (fun x => cap a b (proj ι x)) := by
  let g := fun x => (b^2 - proj ι x ^ 2) / (b^2 - a^2)
  have ug : UniformZ w g := by
    unfold g; simp_rw [div_eq_mul_inv]
    exact ((UniformZ.const _).sub' (sq_uniform ι)).mul' (.const _)
  have low : Low w (b^2 - a^2) := by
    have h := hb.low.of_abs_le (b := b+a) (by
      rw [abs_of_nonneg (ha.trans hab.le)]
      exact (le_add_of_nonneg_right ha).trans (le_abs_self _))
    rw [show _ - a^2 = (b-a)*(b+a) from by ring]
    exact add_zero w ▸ hgap.mul h
  apply Grey.of_ramp g
  refine { lifts := ug.lifts.smoothTransition, hol := ?_ }
  intro x
  by_cases h : ∀ y ∈ disc w x, b ≤ proj ι y
  · exact (Hol.const 0).congr (fun y hy => (cap_off ha hab (h y hy)).symm)
  push Not at h
  obtain ⟨z,hz,h⟩ := h
  rw [← disc_eq hz]
  refine (hol_smoothTransition (g z)).comp (ug.hol z) (fun y hy => ?_)
  have hz' : Price 0 (proj ι z) := hb.price.of_le (K.sqrt_nonneg _) h.le
  rw [mem_disc]; unfold g; rw [← sub_div, sub_sub_sub_cancel_left]
  simpa using (sq_near ι hw hz' hy).sub_symm.div low
end

def radial (a b : K) : Site → K := fun z => cap a b (Hall.radius z.2)

/-- Radius orthogonal to the axis. -/
def ringRadius (x : Fin 4 → K) : K := K.sqrt (x 1 ^ 2 + x 2 ^ 2)

def tubular (a b : K) : Site → K := fun z => cap a b (ringRadius z.2)

theorem grey_radial [ElemTheory] (hw : 0 ≤ w) (ha : 0 ≤ a) (hab : a < b)
    (hb : ExactPrice 0 b) (hgap : Low w (b-a)) : Grey w (radial a b) :=
  grey_cap Fin.succ hw ha hab hb hgap

theorem grey_tubular [ElemTheory] (hw : 0 ≤ w) (ha : 0 ≤ a) (hab : a < b)
    (hb : ExactPrice 0 b) (hgap : Low w (b-a)) : Grey w (tubular a b) := by
  have h := grey_cap ![1,2] hw ha hab hb hgap
  unfold tubular ringRadius
  simpa [sq, proj, Fin.sum_univ_two] using h

variable {h : Hall K}

/-- Cut near a quiet threshold. -/
def low (h : Hall K) : Site → K :=
  radial (3 + 0.112 * h.s) (3 + 0.113 * h.s)

/-- Strip cut for presentation at age zero. -/
def polar (h : Hall K) : Site → K :=
  fun z => (1 - low h z) * tubular 0.15 0.19 z

/-- Taper just outside the region of comparison. -/
def taper (X : K) : Site → K :=
  radial (7 + 0.5 / X) (7 + 1 / X)

variable {X : K} {z : Site}

theorem taper_on (hX : 0 < X) (hz : Hall.radius z.2 ≤ 7 + 0.5 / X) :
    taper X z = 1 :=
  cap_on (by gcongr; norm_num) (K.sqrt_nonneg _) hz

theorem taper_off (hX : 0 < X) (hz : 7 + 1 / X ≤ Hall.radius z.2) :
    taper X z = 0 :=
  cap_off (by positivity) (by gcongr; norm_num) hz

theorem low_on (hs : 0 < h.s) (hz : h.R z.2 ≤ 0.112) : low h z = 1 :=
  cap_on (by gcongr; norm_num) (K.sqrt_nonneg _)
    (sub_le_iff_le_add'.mp ((div_le_iff₀ hs).mp hz))

theorem low_off (hs : 0 < h.s) (hz : 0.113 ≤ h.R z.2) : low h z = 0 :=
  cap_off (by positivity) (by gcongr; norm_num)
    (le_sub_iff_add_le'.mp ((le_div_iff₀ hs).mp hz))

theorem polar_low (hs : 0 < h.s) (hz : h.R z.2 ≤ 0.112) : polar h z = 0 := by
  rw [polar, low_on hs hz, sub_self, zero_mul]

theorem polar_on (hs : 0 < h.s) (hz : 0.113 ≤ h.R z.2)
    (ha : ringRadius z.2 ≤ 0.15) : polar h z = 1 := by
  rw [polar, low_off hs hz, sub_zero, one_mul]
  exact cap_on (by norm_num) (K.sqrt_nonneg _) ha

theorem polar_off (hs : 0 < h.s)
    (ha : 0.07 * Hall.radius z.2 ≤ ringRadius z.2) : polar h z = 0 := by
  rcases le_or_gt (h.R z.2) 0.112 with r | r
  · exact polar_low hs r
  have a : 0.19 ≤ ringRadius z.2 := by linarith [(lt_div_iff₀ hs).mp r]
  rw [polar, tubular, cap_off (by norm_num) (by norm_num) a, mul_zero]

private theorem exact_small (ha : 1 / 10000 ≤ a) (ha' : a ≤ 10) : ExactPrice 0 a :=
  have l : Low 0 ((1 : K) / 10000) :=
    (ExactPrice.one.low.div (Price.ofNat _) (by norm_num)).mono (by norm_num)
  have n : 0 ≤ 1 / (10000 : K) := by norm_num
  ⟨(Price.ofNat _).of_le (n.trans ha) ha', l.of_abs_le
    ((abs_of_nonneg n).trans_le (ha.trans (le_abs_self _)))⟩

variable [ElemTheory]

theorem grey_low (hw : 0 ≤ w) (hs : 0 < h.s) (hs' : h.s ≤ 1) (hsw : Low w h.s) :
    Grey w (low h) := by
  refine grey_radial hw (by positivity) (by gcongr; norm_num)
    (exact_small (by linarith) (by linarith)) ?_
  rw [show 3 + _ - _ = h.s * (1/1000) from by ring]
  exact add_zero w ▸ hsw.mul (exact_small (by norm_num) (by norm_num)).low

theorem grey_polar (hw : 0 ≤ w) (hs : 0 < h.s) (hs' : h.s ≤ 1) (hsw : Low w h.s) :
    Grey w (polar h) :=
  (grey_low hw hs hs' hsw).flip.mul
    (grey_tubular hw (by norm_num) (by norm_num) (exact_small (by norm_num) (by norm_num))
      ((exact_small (by norm_num) (by norm_num)).low.mono hw))

theorem grey_taper (hw : 0 ≤ w) (hX : 1 ≤ X) (hx : Price (-w) X) :
    Grey w (taper X) := by
  have pos := zero_lt_one.trans_le hX
  refine grey_radial hw (by positivity) (by gcongr; norm_num) ?_ ?_
  · exact exact_small (le_add_of_le_of_nonneg (by norm_num) (by positivity))
      ((add_le_add le_rfl ((div_le_one pos).mpr hX)).trans (by norm_num))
  · rw [show _ - (7 + _) = 0.5 / X from by ring]
    exact (exact_small (by norm_num) (by norm_num)).low.div hx pos.ne' |>.mono (by simp)

section
omit [ElemTheory]

/-- Cut to outer data. -/
def top (h : Hall K) : Site → K :=
  fun x => 1 - radial (3 + 0.239 * h.s) (3 + 0.2395 * h.s) x

theorem top_on (hs : 0 < h.s) (hz : 0.2395 ≤ h.R z.2) : top h z = 1 :=
  sub_eq_self.mpr (cap_off (by positivity) (by gcongr; norm_num)
    (le_sub_iff_add_le'.mp ((le_div_iff₀ hs).mp hz)))

theorem top_off (hs : 0 < h.s) (hz : h.R z.2 ≤ 0.239) : top h z = 0 :=
  sub_eq_zero.mpr (cap_on (by gcongr; norm_num) (K.sqrt_nonneg _)
    (sub_le_iff_le_add'.mp ((div_le_iff₀ hs).mp hz))).symm

end

theorem grey_top (hw : 0 ≤ w) (hs : 0 < h.s) (hs' : h.s ≤ 1) (hsw : Low w h.s) :
    Grey w (top h) := by
  unfold top; apply Grey.flip
  refine grey_radial hw (by positivity) (by gcongr; norm_num)
    (exact_small (by linarith) (by linarith)) ?_
  rw [show 3 + _ - _ = h.s * 0.0005 from by ring]
  exact add_zero w ▸ hsw.mul (exact_small (by norm_num) (by norm_num)).low

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Room.Shutter
