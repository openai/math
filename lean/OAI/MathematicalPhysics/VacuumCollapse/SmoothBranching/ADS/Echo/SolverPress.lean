module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.EE.Field
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Lab.Sync
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.FG.WaveWBaseActionCorrect
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Echo.SolverDrift

/-!
# Taylor coefficients and collar correction on palettes

* `Family.Face.lay`: extend a packet (tangential coefficient) to the
  appropriate radial power on the collar, with cutoff extension.
  Uniform for the family palette. `Face.insert` for insertion
  of symmetric packets in metric correction, and
  `Family.Signal.lay` for lifting signals.
* `Family.Bulk.coef`: coefficient `n` of the tangential block at
  the wall, losing `2*n*k`. Proved iteratively by smooth division.
  In particular `Plan.Bulk.coef_price`. And `Family.Metric.mom`,
  `dmom`, `drive`, `Variation.dDrive` for momentum and drive on the
  wall.
* `InRegister.snap`: naturality of the correction in phase. Includes
  compatibility in the stamped tangential derivatives.
* `dsnap_linear`: linearity at smooth variations.
* `clean_snap`, `cleanVar_dsnap`: the correction works (only
  `FitG` and `FitH` needed; on any shell). `drive_snap`, `dDrive_dsnap`.
  Palette estimates for the correction itself are separate.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Echo

set_option autoImplicit false

@[expose] public section
noncomputable section

open ZoomCalc Wave Wave.Lab
open scoped Matrix

variable [Request] [Design] [Block]

/-! ## Band factors -/

def pole (x : KV 4) : KV 3 := (brim x).2.1

def height (x : KV 4) : K := Collar.yOf (space x)

theorem height_eq (x) : height x = Collar.invRad (krad (space x)) := by
  change Collar.invRad (K.sqrt |space x ⬝ᵥ space x|) = _
  rw [abs_of_nonneg (by rw [← krad_sq]; positivity), ← krad_sq, K.sqrt_sq (krad_nonneg _)]

structure BandFactor (f : KV 4 → K) : Prop where
  reg : RegularZ 0 f band
  price (x) : x ∈ kThick 0 band → Price 0 (f x)

theorem put_cyl (x : KCyl) : Collar.put x.1 x.2.1 = kCylMap x := by
  funext i
  fin_cases i <;> rfl

namespace BandFactor

variable {f g : KV 4 → K}

theorem const {c} (h : Price 0 c) : BandFactor (fun _ => c) :=
  ⟨.const c, fun _ _ => h⟩

theorem one : BandFactor (fun _ => 1) := const Price.one

theorem add (h : BandFactor f) (j : BandFactor g) :
    BandFactor (fun x => f x + g x) :=
  ⟨h.reg.add j.reg, fun _ hx => (h.price _ hx).add (j.price _ hx)⟩

theorem sub (h : BandFactor f) (j : BandFactor g) :
    BandFactor (fun x => f x - g x) :=
  ⟨h.reg.sub j.reg, fun _ hx => (h.price _ hx).sub (j.price _ hx)⟩

theorem mul (h : BandFactor f) (j : BandFactor g) :
    BandFactor (fun x => f x * g x) :=
  ⟨h.reg.mul j.reg, fun _ hx => ((h.price _ hx).mul (j.price _ hx)).mono (by simp)⟩

theorem sq (h : BandFactor f) : BandFactor (fun x => f x ^ 2) := by
  simp only [pow_two]; exact h.mul h

theorem sum {ι : Type} {s : Finset ι} {k : ι → KV 4 → K}
    (h : ∀ i ∈ s, BandFactor (k i)) : BandFactor (fun x => ∑ i ∈ s, k i x) :=
  ⟨.sum (fun _ hi => (h _ hi).reg),
    fun _ hx => Price.sum fun _ hi => (h _ hi).price _ hx⟩

theorem inv [ArcTheory] (h : BandFactor f) (m : ∀ x ∈ kThick 0 band, Low 0 (f x)) :
    BandFactor (fun x => (f x)⁻¹) :=
  ⟨h.reg.inv (fun _ hx => ⟨h.price _ hx, m _ hx⟩),
    fun _ hx => ((m _ hx).inv).mono (by simp)⟩

theorem inv_ge [ArcTheory] (h : BandFactor f) (m : ∀ x, 1 ≤ f x) :
    BandFactor (fun x => (f x)⁻¹) :=
  h.inv (fun x _ => ExactPrice.one.low.of_abs_le
    (by rw [abs_one]; exact (m x).trans (le_abs_self _)))

theorem low_rad [KmanTheory] {x} (hx : x ∈ kThick 0 band) :
    Low 0 (krad (space x)) := by
  obtain ⟨y,hy,hxy⟩ := hx
  have hl : Low 0 (1/8 : K) := by
    simpa only [sub_zero] using ExactPrice.one.low.div (Price.ofNat 8) (by norm_num : (8 : K) ≠ 0)
  have h : High 0 (kZ x - kZ y) := tightZ_kZ.mapsTo le_rfl y hy.1 hxy
  have hz : kZ x ≤ 7/8 := by
    have m := h.abs_lt hl
    rw [abs_of_pos (by norm_num : (0:K) < 1/8), abs_lt] at m
    nlinarith only [hy.2,m.2]
  have nn := krad_nonneg (space x)
  apply hl.of_abs_le
  rw [abs_of_nonneg nn, abs_of_pos (by norm_num : (0:K) < 1/8)]
  change 2 / (1 + space x ⬝ᵥ space x) - 1 ≤ _ at hz
  rw [← krad_sq, sub_le_iff_le_add, div_le_iff₀ (by positivity)] at hz
  nlinarith only [nn,hz]

variable [Loom] [PaletteTheory]

theorem bulk {X R : Type} [Reps X R] {F : Family X}
    (h : BandFactor f) (hp : F.Valid) (stat : ∀ {x y}, space x = space y → f x = f y) :
    F.Bulk 0 (fun _ _ x => apron x * f x) := by
  refine hp.unit_apron ⟨fun _ _ _ _ _ => rfl, fun _ _ _ _ _ _ => stat ?_⟩
    h.reg (fun _ hx => h.price _ (subset_kThick hx))
  exact (Collar.tail_put ..).trans (Collar.tail_put ..).symm

theorem vec (i) : BandFactor (fun x => pole x i) :=
  ⟨(tightZ_brim.snd.regularZ le_rfl).ksph_val.apply i,
    fun x _ => KSph.price_iff.mp (KSph.price_zero (brim x).2) i⟩

theorem proj (i j) : BandFactor (fun x => Collar.proj (pole x) i j) :=
  (const ((Price.one (A := KMat 3 3)) i j)).sub ((vec i).mul (vec j))

theorem rad : BandFactor (fun x => krad (space x)) := by
  have e (x) : space x ⬝ᵥ pole x = krad (space x) :=
    calc
      _ = (krad (space x) • pole x) ⬝ᵥ pole x :=
        congrArg (· ⬝ᵥ pole x) (KSph.krad_smul_toSph _).symm
      _ = _ := by
        rw [smul_dotProduct, show pole x ⬝ᵥ pole x = 1 from (brim x).2.2, smul_eq_mul, mul_one]
  have hb : band ⊆ kTube := fun _ h => h.1
  simp only [← e]
  refine sum fun i _ => mul ?_ (vec i)
  exact ⟨(Fixture.spatial.regular.mono hb).apply i,
    fun _ hx => Fixture.spatial.price _ (kThick_mono hb hx) i⟩

variable [ArcTheory]

theorem y : BandFactor height := by
  change BandFactor (fun x => height x)
  simp only [height_eq, Collar.invRad, div_eq_mul_inv]
  exact ((const (Price.ofNat 2)).mul (one.sub rad)).mul
    ((one.add rad).inv_ge (fun _ => le_add_of_nonneg_right (krad_nonneg _)))

theorem co_inv : BandFactor (fun x => (Collar.co (height x))⁻¹) := by
  apply inv_ge _ (fun _ => le_add_of_nonneg_right (by positivity))
  simp only [div_eq_mul_inv]
  exact one.add (y.sq.mul (const (Price.one.of_le (by norm_num) (by norm_num))))

theorem slope_inv : BandFactor (fun x => (Collar.slope (height x))⁻¹) := by
  simp only [Collar.slope, inv_div]
  simp only [div_eq_mul_inv, inv_neg]
  exact ((const (Price.ofNat 2)).add y).sq.mul
    (const (Price.one.of_le (by norm_num) (by norm_num)).neg)

omit [Loom] [PaletteTheory] [ArcTheory] in
theorem rad_y (x) : Collar.rad (height x) = krad (space x) := by
  let r := krad (space x)
  have hr : 0 < 1 + r := by have := krad_nonneg (space x); unfold r; positivity
  have e : 2 + Collar.invRad r = 4 / (1+r) := by unfold Collar.invRad; field_simp; ring
  rw [height_eq]
  change Collar.rad (Collar.invRad r) = r
  rw [Collar.rad,e,Collar.invRad]
  field_simp; ring

theorem inv_frame [KmanTheory] (i j) :
    BandFactor (fun x => Collar.invFrame (height x) (pole x) i j) := by
  cases i using Fin.cases <;> cases j using Fin.cases <;>
    simp only [Collar.invFrame, rad_y, Collar.block_zero, Collar.block_succ,
      Collar.put_zero, Collar.put_succ]
  · exact const Price.zero
  · exact slope_inv.mul (vec _)
  · exact vec _
  · exact (rad.inv fun _ hx => low_rad hx).mul (proj _ _)

end BandFactor

variable [Loom] {X R : Type} [Reps X R] {F : Family X} {p : ℝ}

abbrev Packet := WField (KMat 4 4)

def layout (s : Strip) (n : ℕ) (b : Packet) : LabTen := fun θ x =>
  (s.fringe x * height x ^ n) • FG.unpack (height x) (pole x) (b θ (brim x))

namespace Family

variable [PaletteTheory] [ArcTheory]

theorem Valid.bulk_co_inv (hp : F.Valid) :
    F.Bulk 0 (fun _ _ x => apron x * (Collar.co (height x))⁻¹) :=
  BandFactor.co_inv.bulk hp (fun h => by rw [height, height, h])

variable [PhasePaletteTheory] [KmanTheory]

theorem Face.layout {b : X → Packet} (h : F.Face p b) (hp : F.Valid) (n) :
    F.Bulk p (fun a => Echo.layout (F.strip a) n (b a)) := by
  have A : F.Bulk 0 (fun _ _ x => apron x • Collar.invFrame (height x) (pole x)) := by
    exact .matrix fun i j => (BandFactor.inv_frame i j).bulk hp
      (fun e => by simp only [height,pole,Echo.brim,e])
  have y := BandFactor.y.bulk hp (fun e => by rw [height, height, e])
  refine ((y.pow_zero_price hp n).lsmul
    ((hp.bulk_co_inv.pow_zero_price hp 2).lsmul
      ((A.transp.lmul (h.brim hp) hp).rmul A hp) hp) hp).congr hp ?_
  intro a ha θ x _
  rw [Echo.layout]
  by_cases e : (F.strip a).fringe x = 0
  · simp only [e,zero_smul,zero_mul,Matrix.mul_zero,smul_zero]
  rw [(hp.plan a ha).strip.apron_one e, one_mul, one_mul, one_smul, Matrix.mul_smul,
    Matrix.smul_mul, smul_comm ((Collar.co _)⁻¹ ^ 2), smul_smul, mul_comm (_ ^ n), inv_pow]
  rfl

theorem Face.lay {b : X → WallTen} (h : F.Face p b) (hp : F.Valid) (n) :
    F.Bulk p (fun a => Echo.lay (F.strip a) n (b a)) := by
  refine layout (b := fun a θ x => Collar.block 0 0 0 (b a θ x)) (.matrix fun i j => ?_) hp n
  cases i using Fin.cases <;> cases j using Fin.cases <;>
    simp only [Collar.block_zero, Collar.block_succ, Collar.put_zero, Collar.put_succ]
  · exact .zero
  · exact .zero
  · exact .zero
  · exact h.entry _ _

end Family

/-! ## Iterated division -/

def impression (n : ℕ) (g : LabTen) : Packet := fun θ x =>
  FG.packCoef n (g θ) x.1 x.2.1

def husk (s : Strip) (g : LabTen) : LabTen :=
  g - layout s 0 (impression 0 g)

def pare (s : Strip) (g : LabTen) : LabTen := fun θ x =>
  (apron x * (Collar.co (height x))⁻¹) • FG.stripM 1 (husk s g θ) x

open Cal Filter

variable {s : Strip} {k : ℝ}

omit [Loom] in
theorem box_smul (y : K) (w) (c : K) (m : KMat 4 4) :
    FG.box y w (c • m) = c • FG.box y w m := by
  rw [FG.box, Matrix.mul_smul, Matrix.smul_mul, smul_comm]
  rfl

variable [ZoomTheory] [Collar.Theory]

section

omit [Loom]

theorem height_pt {y : K} (hy : |y| < 2) (t) (w : KS2) :
    height (Collar.pt y t w.1) = y := by
  change Collar.yOf (Collar.tail (Collar.put t _)) = y
  rw [Collar.tail_put, Collar.yOf_pt hy w.2]

theorem brim_pt {y : K} (hy : |y| < 2) (t) (w : KS2) :
    brim (Collar.pt y t w.1) = (t,w) := by
  let x := Collar.pt y t w.1
  have h : krad (space x) • (brim x).2.1 = Collar.rad y • w.1 :=
    (KSph.krad_smul_toSph _).trans (Collar.tail_put ..)
  rw [← BandFactor.rad_y x, height_pt hy] at h
  exact Prod.ext rfl (Subtype.ext (smul_right_injective _ (Collar.rad_pos hy).ne' h))

theorem Strip.OK.fringe_pt (hs : s.OK k) (t) (w : KS2) :
    ∀ᶠ y in hoodAt 0, s.fringe (Collar.pt y t w.1) = 1 := by
  have h : ∀ᶠ y in hoodAt (0 : K), High (k + 1.2) y := by
    rw [hoodAt_zoom]
    exact (eventually_high_nhdsZ _).mono fun y hy => by rwa [sub_zero] at hy
  filter_upwards [FG.abs_eventually FG.zero_abs, h] with y hy h
  apply (hs.collar_of_high _).fringe_eq_one
  change High _ (Collar.z _)
  rw [FG.z_pt_eq hy w.2]
  have p : Price 0 (Collar.co y)⁻¹ :=
    Price.one.of_le (inv_nonneg.mpr (Collar.co_pos y).le)
      (inv_le_one_of_one_le₀ (le_add_of_nonneg_right (by positivity)))
  simpa only [add_zero] using h.mul_price p

end

theorem layout_pt {y} (hy : |y| < 2) (t) (w : KS2) (hf : s.fringe (Collar.pt y t w.1) = 1)
    (n b θ) :
    layout s n b θ (Collar.pt y t w.1) = y ^ n • FG.unpack y w.1 (b θ (t,w)) := by
  rw [layout,hf,one_mul,height_pt hy,pole,brim_pt hy]

theorem husk_put (s g θ t) (w : KS2) :
    husk s g θ (Collar.put t w.1) = 0 := by
  have hf : s.fringe (Collar.pt 0 t w.1) = 1 := by
    rw [FG.pt_zero]
    exact (s.collar_of_kZ_zero (FG.z_put w.2)).fringe_eq_one
  simp only [husk, Pi.sub_apply, ← FG.pt_zero]
  rw [layout_pt FG.zero_abs t w hf, pow_zero, one_smul, impression,
    FG.packCoef_zero, FG.pack_box, FG.unpack_box FG.zero_abs w.2, sub_self]

theorem pack_layout (hs : s.OK k) (n b θ t) (w : KS2) :
    ∀ᶠ y in hoodAt 0, FG.pack (layout s n b θ) y t w.1 = y ^ n • b θ (t,w) := by
  filter_upwards [FG.abs_eventually FG.zero_abs, hs.fringe_pt t w] with y hy hf
  rw [FG.pack_box, layout_pt hy t w hf, box_smul, FG.box_unpack hy w.2]

theorem even_pt (hs : s.OK k) (g θ t) (w : KS2) :
    ∀ᶠ y in hoodAt 0,
      husk s g θ (Collar.pt y t w.1) = y • pare s g θ (Collar.pt y t w.1) := by
  filter_upwards [FG.abs_eventually FG.zero_abs, hs.fringe_pt t w] with y hy hf
  by_cases h : y = 0
  · rw [h,FG.pt_zero,husk_put,zero_smul]
  have hz : Collar.z (Collar.pt y t w.1) ≠ 0 := by
    rw [FG.z_pt_eq hy w.2]
    exact mul_ne_zero h (inv_ne_zero (Collar.co_pos y).ne')
  rw [pare, hs.apron_one (hf.trans_ne one_ne_zero), one_mul, height_pt hy,
    FG.stripM_of_ne hz, pow_one, smul_smul, ← FG.z_pt_eq hy w.2, smul_inv_smul₀ hz]

theorem impression_succ (hs : s.OK k) {g θ t} (w : KS2)
    (h : niceM (pare s g θ) (Collar.put t w.1)) (n) :
    impression n (pare s g) θ (t,w) = impression (n+1) g θ (t,w) := by
  let b := impression 0 g θ (t,w)
  let f := fun y => FG.pack (pare s g θ) y t w.1
  have e : (fun y => b + y ^ 1 • f y) =ᶠ[hoodAt 0] (fun y => FG.pack (g θ) y t w.1) := by
    filter_upwards [pack_layout hs 0 (impression 0 g) θ t w, even_pt hs g θ t w] with y h1 h2
    rw [pow_zero, one_smul] at h1
    dsimp only [f,b]
    rw [pow_one, FG.pack_box, ← box_smul, ← h2, ← FG.pack_box]
    change _ + FG.pack (g θ - layout s 0 (impression 0 g) θ) _ _ _ = _
    rw [FG.pack_sub,h1,add_sub_cancel]
  have hf : niceAtM f 0 := FG.nice_pack_zero h
  have hb := niceAtM.const (t := (0 : K)) b
  have hh := hf.smul (niceAt.id.pow 1)
  change coeffM n f 0 = coeffM _ (fun y => FG.pack (g θ) y t w.1) 0
  rw [← coeffM_congr (hb.add hh) e, coeffM_add hb hh, coeffM_pow_smul hf,
    coeffM_succ_const, zero_add, ite_eq_left (by omega), Nat.add_sub_cancel]

namespace Family

variable [PaletteTheory] [PhasePaletteTheory] {g : X → LabTen}

section

omit [ZoomTheory] [Collar.Theory]

theorem Valid.face_frame (hp : F.Valid) :
    F.Face 0 (fun _ _ x => Collar.frame 0 x.2.1) := by
  have h : Collar.slope (0 : K) = -1 := by norm_num [Collar.slope]
  refine .matrix fun i j => ?_
  cases i using Fin.cases <;> cases j using Fin.cases <;>
    simp only [Collar.frame, h, FG.rad_zero, one_smul, neg_smul,
      Collar.block_zero, Collar.block_succ, Collar.put_zero, Collar.put_succ]
  · exact .zero
  · exact hp.face_n.apply _
  · exact (hp.face_n.apply _).neg
  · exact hp.face_proj.entry _ _

theorem Bulk.impression_zero (h : F.Bulk p g) (hp : F.Valid) :
    F.Face p (fun a => Echo.impression 0 (g a)) := by
  change F.Face _ (fun a θ x => _)
  simp only [Echo.impression,FG.packCoef_zero,FG.pack,FG.co_zero,one_pow,one_smul,FG.pt_zero]
  have he (m : KMat 4 4) : m.map (algebraMap K K) = m := rfl
  simp only [he, put_cyl]
  exact (hp.face_frame.transp.lmul (h.wall hp) hp).rmul hp.face_frame hp

end

variable [ArcTheory] [KmanTheory]

theorem Bulk.pare (h : F.Bulk p g) (hp : F.Valid) :
    F.Bulk (p - 2*F.k) (fun a => Echo.pare (F.strip a) (g a)) := by
  have d : F.Bulk p (fun a => husk (F.strip a) (g a)) :=
    h.sub ((h.impression_zero hp).layout hp 0)
  refine hp.bulk_co_inv.lsmul (matrix fun i j => ?_) hp
  rw [show 2*F.k = 2*(1 : ℕ)*F.k by simp]
  apply (d.entry i j).strip hp
  intro a _ θ t w n hn
  rw [Nat.lt_one_iff.mp hn, FG.rayCoef_zero, husk_put]
  rfl

theorem Bulk.impression (h : F.Bulk p g) (hp : F.Valid) (n : ℕ) :
    F.Face (p - 2*n*F.k) (fun a => Echo.impression n (g a)) := by
  induction n generalizing p g with
  | zero =>
    rw [Nat.cast_zero,mul_zero,zero_mul,sub_zero]
    exact h.impression_zero hp
  | succ n ih =>
    rw [Nat.cast_succ, show p - 2*(n+1:ℝ)*F.k = p - 2*F.k - 2*n*F.k by ring]
    refine (ih (h.pare hp)).congr hp ?_
    intro a ha θ ⟨t,w⟩
    refine impression_succ (hp.plan a ha).strip w (niceM_zoom.mpr ?_) n
    apply hol_of_smoothT ((h.pare hp).bulk a ha).smoothT
    exact (kTube_iff _).mpr (FG.z_put w.2).ge

/-- Each coefficient of the tangential block. -/
theorem Bulk.coef (h : F.Bulk p g) (hp : F.Valid) (n : ℕ) :
    F.Face (p - 2*n*F.k) (fun a => Lab.coef n (g a)) :=
  .matrix (fun i j => (h.impression hp n).entry i.succ j.succ)

theorem Bulk.wallMetric (h : F.Bulk p g) (hp : F.Valid) :
    F.Face p (fun a => Lab.coef 0 (g a)) := by
  simpa only [Nat.cast_zero,mul_zero,zero_mul,sub_zero] using h.coef hp 0

theorem Bulk.cubic (h : F.Bulk p g) (hp : F.Valid) :
    F.Face (p - 6*F.k) (fun a => Lab.coef 3 (g a)) := by
  convert h.coef hp 3 using 1
  norm_num

end Family

theorem Plan.Bulk.coef_price [PaletteTheory] [PhasePaletteTheory] [ArcTheory] [KmanTheory]
    {P : Plan} {g : LabTen} (h : P.Bulk k g) (hp : P.Valid k) (hw : PriceT p g) (n : ℕ) :
    Price (p - 2*n*k) (Lab.coef n g) :=
  (Family.face_singleton.mp
    ((Family.bulk_singleton.mpr ⟨h,hw⟩).coef (Family.valid_singleton.mpr hp) n)).2

/-! ## Momentum and drive -/

namespace Family

open Ext

variable {q w : ℝ}

section

omit [ZoomTheory] [Collar.Theory]

variable [PhasePaletteTheory] {A B : X → WallTen}

theorem Face.trace (h : F.Face p A) :
    F.Face p (fun a θ x => (A a θ x).trace) :=
  sum fun i _ => h.entry i i

theorem Valid.half (hp : F.Valid) : F.Face 0 (fun _ _ _ => (2:K)⁻¹) :=
  Face.const hp (Price.one.of_le (by norm_num) (by norm_num))

theorem Face.contract (h : F.Face p A) (j : F.Face q B) (hp : F.Valid) :
    F.Face (p+q) (fun a θ x => EE.pair (A a θ x) (B a θ x)) :=
  sum fun i _ => sum fun k _ => (h.entry i k).mul (j.entry i k) hp

theorem Face.lcontract (h : F.Face 0 A) (j : F.Face q B) (hp : F.Valid) :
    F.Face q (fun a θ x => EE.pair (A a θ x) (B a θ x)) := by
  simpa only [zero_add] using h.contract j hp

theorem Face.rcontract (h : F.Face p A) (j : F.Face 0 B) (hp : F.Valid) :
    F.Face p (fun a θ x => EE.pair (A a θ x) (B a θ x)) := by
  simpa only [add_zero] using h.contract j hp

variable [PaletteTheory]

theorem Face.odd (h : F.Face p A) (hp : F.Valid) :
    F.Face p (fun a => Lab.oddW (A a)) :=
  hp.half.lsmul (h.sub (h.shift_time hp K.sin_pi)) hp

theorem Face.angular (h : F.Face p A) (hp : F.Valid) :
    F.Face p (fun a θ x => atf x.2.1 (A a θ x)) := by
  have b := (hp.face_proj.lmul (hp.half.lsmul (h.add h.transp) hp) hp).rmul hp.face_proj hp
  have e (w : KV 3) : ATF.tang (algebraMap K K ∘ w) = Collar.proj w := rfl
  simp only [atf, e, div_eq_mul_inv]
  exact b.sub ((b.trace.rmul hp.half hp).rsmul hp.face_proj hp)

/-- Controlled positive root density and inverse for a wall matrix. -/
structure Seal (F : Family X) (γ : X → WallTen) : Prop where
  mat : F.Face 0 γ
  inv : F.Face 0 (fun a θ x => (γ a θ x)⁻¹)
  vol : F.Face 0 (fun a θ x => rt (γ a θ x).det)

variable {γ : X → WallTen}

theorem Valid.seal (hp : F.Valid) (hw : 0 < w)
    (h : F.Face w (fun a θ x => γ a θ x - Collar.tang 0 x.2.1)) :
    F.Seal γ := by
  have m := hp.face_tang.via (h.mono hw.le)
  have v := m.volume hp hw h.price
  exact ⟨m, v.1, v.2⟩

omit [PaletteTheory]

theorem Seal.raised (s : F.Seal γ) (h : F.Face p B) (hp : F.Valid) :
    F.Face p (fun a θ x =>
      let u := (γ a θ x)⁻¹
      EE.raise u (B a θ x) - EE.pair u (B a θ x) • u) :=
  ((s.inv.lmul h hp).rmul s.inv hp).sub ((s.inv.lcontract h hp).rsmul s.inv hp)

theorem Seal.density (s : F.Seal γ) (h : F.Face p B) (hp : F.Valid) :
    F.Face p (fun a θ x => wallDensity (γ a θ x) (B a θ x)) :=
  s.vol.lsmul (s.raised h hp) hp

theorem Seal.d_density {D : X → WallTen}
    (s : F.Seal γ) (hb : F.Face 0 B) (hp : F.Valid) (h : F.Face p A) (j : F.Face p D) :
    F.Face p (fun a θ x => dWallDensity (γ a θ x) (B a θ x) (A a θ x) (D a θ x)) := by
  have t : F.Face 0 (fun _ _ _ => (EE.half : K)) := by
    rw [EE.half,map_inv₀,map_ofNat]; exact hp.half
  have dv := (t.lmul s.vol hp).lmul (s.inv.lcontract h hp) hp
  have du := ((s.inv.lmul h hp).rmul s.inv hp).neg
  have both := ((du.rmul hb hp).rmul s.inv hp).add
    ((s.inv.rmul hb hp).lmul du hp)
  exact ((s.density j hp).add (dv.rsmul (s.raised hb hp) hp)).add
    (s.vol.lsmul ((both.sub ((du.rcontract hb hp).rsmul s.inv hp)).sub
      ((s.inv.lcontract hb hp).lsmul du hp)) hp)

end

end Family

theorem coef3_bg (σ : Speed) : Lab.coef 3 (bgT σ) = 0 := by
  -- Parity, as in FG.packCoef_base_odd.
  funext θ x
  let g := bgT σ θ
  let w := x.2.1
  change FG.tg (FG.packCoef 3 g x.1 w) = 0
  suffices FG.packCoef 3 g x.1 w = 0 by rw [this]; rfl
  ext i j
  let f := fun y => FG.pack g y x.1 w i j
  have hf : niceAt f 0 := FG.nice_pack_zero (Collar.nice_shift _ _ _) i j
  have ep {y} (hy : |y| < 2) : FG.pack g y x.1 w =
      Collar.border ((wCo σ x.2)ᵀ * Collar.tang y w * wCo σ x.2) :=
    Collar.col_shift hy x.2.2 ..
  have he : coeff 3 f 0 = coeff 3 (fun y => f (-y)) 0 := by
    refine coeff_congr hf ((FG.abs_eventually FG.zero_abs).mono fun y hy => ?_) _
    dsimp only [f]
    rw [ep hy, ep (show |-y| < 2 by rwa [abs_neg]), Collar.tang_neg]
  rw [coeff_flip (f := f) (by simpa only [neg_zero] using hf),
    (by decide : Odd 3).neg_one_pow, neg_zero, neg_one_mul] at he
  exact neg_eq_self.mp he.symm

omit [Loom] in
theorem coef0_kBg (t) (w : KS2) : FG.coef 0 kBg t w.1 = Collar.tang 0 w.1 := by
  have e : FG.pack kBg 0 t w.1 = Collar.border (Collar.tang 0 w.1) :=
    Collar.col_metric FG.zero_abs w.2 t
  rw [FG.coef_tg,FG.packCoef_zero,e]
  ext i j
  change Collar.block 1 0 0 (Collar.tang 0 w.1) i.succ j.succ = _
  rw [Collar.block_succ, Collar.put_succ]

omit [ZoomTheory] [Collar.Theory] in
theorem ReadyG.niceWall {σ g} (h : ReadyG s σ g) (θ t) (w : KS2) :
    niceM (g θ) (Collar.put t w.1) :=
  niceM_zoom.mpr (hol_of_smoothT h.smoothTube θ ((kTube_iff _).mpr (FG.z_put w.2).ge))

namespace Family

variable [PaletteTheory] [PhasePaletteTheory] [ArcTheory] [KmanTheory]
variable {σ : X → Speed} {w q : ℝ} {g u : X → LabTen}

theorem Metric.cubic (hg : F.Metric σ w g) (hp : F.Valid) :
    F.Face (w - 6*F.k) (fun a => Lab.coef 3 (g a)) := by
  refine (hg.bulk.cubic hp).congr hp ?_
  intro a ha θ x
  have e := FG.coef_sub ((hg.ready a ha).niceWall θ x.1 x.2)
    (j := bgT (σ a) θ) (Collar.nice_shift _ _ _) 3
  exact e.trans (by change _ - Lab.coef 3 (bgT (σ a)) θ x = _
                    rw [coef3_bg, Pi.zero_apply, Pi.zero_apply, sub_zero]
                    rfl)

theorem Metric.seal (hg : F.Metric σ w g) (hp : F.Valid)
    (hs : F.Item w σ) (hw : 0 < w) :
    F.Seal (fun a => Lab.coef 0 (g a)) := by
  apply hp.seal hw
  refine ((hg.perturb hp hs hw.le).wallMetric hp).congr hp ?_
  intro a ha θ x
  rw [← coef0_kBg x.1]
  exact FG.coef_sub ((hg.ready a ha).niceWall θ x.1 x.2)
    (j := kBg) (Collar.nice_g _) 0

variable [DetuneTheory]

theorem Variation.dDrive (h : F.Variation σ p u) (hp : F.Valid)
    (hs : F.Item q σ) (hq : 0 < q) :
    F.Signal p (fun a => Lab.dDrive (σ a) (u a)) where
  signal a ha := DetuneTheory.dDrive_signal (h.ready a ha).toFitH
  face := (h.bulk.wallMetric hp).inert hp hs hq

namespace Metric

variable [LinearTheory] (hg : F.Metric σ w g) (hp : F.Valid) (hs : F.Item q σ) (hq : 0 < q)

include hg hp hs hq

theorem drive : F.Signal w (fun a => Lab.drive (σ a) (g a)) where
  signal a ha := DetuneTheory.drive_signal (hg.ready a ha).toFitG
  face := by
    refine (hg.diff.dDrive hp hs hq).face.congr hp ?_
    intro a ha θ x
    change Lab.dDrive (σ a) (g a - bgT (σ a)) θ x = _
    rw [← drive_sub, bg_drive (hg.ready a ha).pos, sub_zero]

variable (hw : 0 < w)

include hw

theorem inert_seal : F.Seal (fun a => Lab.dDrive (σ a) (g a)) :=
  hp.seal hw (hg.drive hp hs hq).face

theorem mom : F.Signal (w - 6*F.k) (fun a => Lab.mom (σ a) (g a)) where
  signal a ha := DetuneTheory.mom_signal (hg.ready a ha).toFitG
  face := (((hg.inert_seal hp hs hq hw).density
    ((hg.cubic hp).inert hp hs hq) hp).angular hp).odd hp

omit hw

theorem dmom (hw6 : 6*F.k ≤ w) (h : F.Variation σ p u) :
    F.Signal (p - 6*F.k) (fun a => Lab.dmom (σ a) (g a) (u a)) where
  signal a ha := DetuneTheory.dmom_signal (hg.ready a ha).toFitG (h.ready a ha).toFitH
  face :=
    have hk : 0 < 6*F.k := mul_pos (by norm_num) (echo_cost hp.lower)
    let s := hg.inert_seal hp hs hq (hk.trans_le hw6)
    ((s.d_density (((hg.cubic hp).inert hp hs hq).mono (sub_nonneg.mpr hw6)) hp
      ((h.dDrive hp hs hq).face.mono (sub_le_self _ hk.le))
      ((h.bulk.cubic hp).inert hp hs hq)).angular hp).odd hp

end Metric
end Family

/-! ## Wall extension -/

omit [ZoomTheory] [Collar.Theory] in
theorem lay_ktx (s n b θ t v) :
    lay s n b θ (ktx t v) =
      (s.fringe (ktx t v) * Collar.invRad (krad v) ^ n) •
        FG.lay (Collar.invRad (krad v)) (KSph.toSph v).1 (b θ (t, KSph.toSph v)) := by
  have e : space (ktx t v) = v := Collar.tail_put ..
  unfold lay
  rw [← height, height_eq, brim, e]
  rfl

section

omit [ZoomTheory] [Collar.Theory] [Loom]

theorem Strip.fringe_ktx (s : Strip) (t v) :
    s.fringe (ktx t v) = K.smoothTransition
      (1 - ((Collar.factor v - 1) / s.L (t - K.pi / 2) / mon 1.2)^2) := by
  change K.smoothTransition (1 - ((Collar.factor (Collar.tail
    (Collar.put t v)) - 1) / _ / _)^2) = _
  rw [Collar.tail_put]
  rfl

theorem Strip.OK.fringe_axis (hs : s.OK k) (t) : s.fringe (ktx t 0) = 0 := by
  by_contra h
  have hz : kZ (ktx t 0) = 1 := by
    change Collar.factor (Collar.tail (Collar.put t 0)) - 1 = 1
    rw [Collar.tail_put,Collar.factor,dotProduct_zero]
    norm_num
  exact ExactPrice.one.low (hz ▸ (hs.fringe_depth h).high (by unfold Jj; positivity))

theorem Strip.OK.fringe_pi (hs : s.OK k) (t v) :
    s.fringe (ktx (t + K.pi) v) = s.fringe (ktx t v) := by
  have h := hs.lip (t + K.pi - K.pi / 2) (t - K.pi / 2)
  rw [sub_sub_sub_cancel_right, add_sub_cancel_left, K.sin_pi, abs_zero, mul_zero] at h
  rw [Strip.fringe_ktx, Strip.fringe_ktx,
    sub_eq_zero.mp (abs_eq_zero.mp (h.antisymm (abs_nonneg _)))]

theorem mirror_block (a : K) (b c d) :
    mirDisk * Collar.block a b c d * mirDisk = Collar.block a (-b) (-c) d := by
  ext i j
  rw [mirDisk, Matrix.mul_diagonal, Matrix.diagonal_mul]
  cases i using Fin.cases <;> cases j using Fin.cases <;>
    simp [Collar.block_succ, Collar.put_succ]

theorem mirror_invFrame (y : K) (w) :
    Collar.invFrame y (-w) = mirDisk * Collar.invFrame y w * mirDisk := by
  simp only [Collar.invFrame, mirror_block, smul_neg, Collar.proj, Collar.nn,
    Matrix.neg_vecMulVec, Matrix.vecMulVec_neg, neg_neg]

theorem mirror_lay (y : K) (w) (B : KMat 3 3) :
    FG.lay y (-w) B = mirDisk * FG.lay y w B * mirDisk := by
  have e (m : KMat 4 4) : m.map (algebraMap K K) = m := rfl
  have t : mirDiskᵀ = mirDisk := Matrix.diagonal_transpose _
  simp only [FG.lay, FG.unpack, e, mirror_invFrame, Matrix.transpose_mul, t,
    Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_assoc]
  rw [← Matrix.mul_assoc mirDisk (Collar.block 0 0 0 B),
    ← Matrix.mul_assoc (mirDisk * Collar.block 0 0 0 B), mirror_block, neg_zero]

theorem symm_lay (y : K) (w) {B : KMat 3 3} (h : B.IsSymm) :
    (FG.lay y w B).IsSymm := by
  simp only [FG.lay, FG.unpack, Matrix.IsSymm, Matrix.transpose_smul,
    Matrix.transpose_mul, Collar.block_transpose, h.eq, Matrix.transpose_transpose,
    Matrix.mul_assoc]

end

theorem radial_lay_pt (s n b θ) {y : K} (hy : |y| < 2) (t) (w : KS2) :
    FG.RadialVar (lay s n b θ) (Collar.pt y t w.1) := by
  apply (FG.radialVar_pack hy w.2).mpr
  intro i
  simp only [FG.pack_box, lay, show Collar.yOf (space _) = y from height_pt hy t w, brim_pt hy, box_smul,
    FG.lay, FG.box_unpack hy w.2, Matrix.smul_apply]
  cases i using Fin.cases <;>
    simp only [Collar.block_zero, Collar.block_succ, Collar.put_zero,
      Pi.zero_apply, smul_zero]

theorem radial_lay (s n b θ x) :
    FG.RadialVar (lay s n b θ) x := by
  by_cases h : Collar.tail x = 0
  · have e : algebraMap K K ∘ Collar.put 0 (Collar.tail x) = 0 := by
      rw [h]
      funext i
      cases i using Fin.cases
      · rfl
      · rw [Function.comp_apply, Collar.put_succ]; rfl
    rw [FG.RadialVar,e,Matrix.mulVec_zero]
  · rw [← FG.pt_tail (x := x)]
    exact radial_lay_pt s n b θ (Collar.abs_yOf_lt h) (x 0) ⟨_, Collar.dot_unit h⟩

theorem coef_lay (hs : s.OK k) (m n b) :
    Lab.coef m (lay s n b) = if n = m then b else 0 := by
  funext θ x
  let A : Packet := fun θ x => Collar.block 0 0 0 (b θ x)
  have h : niceAtM (fun _ : K => A θ x) 0 := .const _
  have e := coeffM_congr (h.smul (niceAt.id.pow n))
    ((pack_layout hs n A θ x.1 x.2).mono fun _ h => h.symm) m
  change FG.tg (FG.packCoef m (layout s n A θ) x.1 x.2.1) = _
  rw [FG.packCoef, ← e, coeffM_pow_smul h]
  rcases lt_trichotomy n m with hlt | rfl | hlt
  · obtain ⟨l,hl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.sub_pos_of_lt hlt).ne'
    rw [ite_eq_left hlt.le,hl,coeffM_succ_const,ite_eq_right hlt.ne]
    rfl
  · rw [ite_eq_left le_rfl,Nat.sub_self,coeffM_zero,ite_eq_left rfl]
    ext i j
    change Collar.block 0 0 0 (b θ x) i.succ j.succ = _
    rw [Collar.block_succ, Collar.put_succ]
  · rw [ite_eq_right hlt.not_ge, ite_eq_right hlt.ne']
    rfl

structure Letter (b : WallTen) : Prop where
  symm (θ x) : (b θ x).IsSymm
  deck : DeckW b
  invt : InvtW b

namespace Letter

variable {b : WallTen}

omit [ZoomTheory] [Collar.Theory] in
theorem readyF (h : Letter b) (hs : s.OK k) (n) : ReadyF (lay s n b) where
  symm _ _ _ := (symm_lay _ _ (h.symm _ _)).smul _
  deck θ t v _ := by rw [lay_ktx, lay_ktx, hs.fringe_pi, h.deck]
  invt θ t v _ := by
    by_cases e : v = 0
    · rw [e,neg_zero,lay_out (hs.fringe_axis _),Matrix.mul_zero,Matrix.zero_mul]
    have en : KSph.toSph (-v) = -KSph.toSph v := by
      apply Subtype.ext
      apply smul_right_injective _ (mt krad_eq_zero.mp e)
      change krad v • (KSph.toSph (-v)).1 = krad v • (-(KSph.toSph v).1)
      rw [smul_neg, KSph.krad_smul_toSph, ← krad_neg, KSph.krad_smul_toSph]
    rw [lay_ktx, lay_ktx, krad_neg, en, h.invt, Matrix.mul_smul, Matrix.smul_mul, ← mirror_lay,
      Strip.fringe_ktx, Strip.fringe_ktx, Collar.factor, neg_dotProduct, dotProduct_neg, neg_neg]
    rfl

theorem readyH {σ : Speed} {n}
    (h : Letter b) (hs : s.OK k) (hp : 0 < 1 + σ.d0) (hn : n ≠ 1)
    (hm : SmoothT (lay s n b) kTube)
    (ha : ATFW (dDrive σ (lay s n b))) (ho : OddW (dDrive σ (lay s n b))) :
    ReadyH s σ (lay s n b) where
  toSmoothT := Trim.shell_full.symm ▸ hm
  radii := ⟨le_rfl,zero_lt_one⟩
  pos := hp
  symm θ x hx := (h.readyF hs n).symm θ x (Trim.shell_full ▸ hx)
  deck := Trim.shell_full.symm ▸ (h.readyF hs n).deck
  invt := Trim.shell_full.symm ▸ (h.readyF hs n).invt
  radial := ⟨1/2, by constructor <;> norm_num, fun _ _ _ => radial_lay ..⟩
  coef1 := by rw [coef_lay hs, ite_eq_right hn]
  atf := ha
  odd := ho
  radialCollar _ _ _ _ := radial_lay ..

end Letter

theorem drive_lay_pos (hs : s.OK k) (σ) {n} (hn : n ≠ 0) (b) :
    dDrive σ (lay s n b) = 0 := by
  rw [dDrive, coef_lay hs, ite_eq_right hn]
  funext θ x
  simp [inert]

omit [ZoomTheory] [Collar.Theory] in
theorem inert_zero_speed (b) : inert 0 b = b := by
  have e (w) : wCo 0 w = 1 := by
    have h : Collar.spin 0 w.1 = 0 := by
      funext i
      simp [Collar.spin]
    change Collar.wtilt 0 0 w.1 = _
    rw [Collar.wtilt,h,zero_smul,sub_zero,Matrix.zero_vecMulVec,add_zero]
  funext θ x
  simp [inert,e]

theorem drive_lay_start (hs : s.OK k) (b) :
    dDrive 0 (lay s 0 b) = b := by
  rw [dDrive,coef_lay hs,ite_eq_left rfl,inert_zero_speed]

namespace Family

variable [PaletteTheory] [PhasePaletteTheory] [ArcTheory] [KmanTheory]
variable {b : X → WallTen}

theorem Face.insert {σ : X → Speed} (h : F.Face p b) (hp : F.Valid)
    (hs : ∀ a ∈ F.dom, 0 < 1 + (σ a).d0)
    (hl : ∀ a ∈ F.dom, Letter (b a)) {n} (hn : 1 < n) :
    F.Variation σ p (fun a => Echo.lay (F.strip a) n (b a)) := by
  refine ⟨fun a ha => ?_, h.lay hp n⟩
  have ok := (hp.plan a ha).strip
  apply (hl a ha).readyH ok (hs a ha) hn.ne' ((h.lay hp n).bulk a ha).smoothT <;>
    rw [drive_lay_pos ok _ (by omega)]
  · intro _ _
    simp
  · intro _ _ _
    simp

theorem Signal.lay (h : F.Signal p b) (hp : F.Valid) :
    F.Variation 0 p (fun a => Echo.lay (F.strip a) 0 (b a)) := by
  refine ⟨fun a ha => ?_, h.face.lay hp 0⟩
  have ok := (hp.plan a ha).strip
  have s := h.signal a ha
  have l : Letter (b a) := ⟨fun _ _ => (s.atf _ _).1, s.deck, s.invt⟩
  have pos : 0 < 1 + (0 : Speed).d0 := by change 0 < (1:K) + 0; norm_num
  apply l.readyH ok pos (by decide) ((h.face.lay hp 0).bulk a ha).smoothT <;>
    rw [drive_lay_start ok]
  · exact s.atf
  · exact s.odd

end Family

/-! ## Synchronizing the jet correction

Comparison of coefficients on any pair of orbits suffices. In
the Schouten term, we only access wall values at unit directions,
even though the wall arguments are nominally ambient vectors.
-/

omit [ZoomTheory] [Collar.Theory] in
theorem coef_stamp (n) (ν : Phase) (g : LabTen) (θ t v) :
    FG.coef n (Lab.stamp ν g θ) t v =
      FG.coef n (g (θ + t • ν)) t v := rfl

def InRegister (r : Phase → Phase → Prop) (g j : LabTen) : Prop :=
  ∀ n : ℕ, AgreeW r (Lab.coef n g) (Lab.coef n j)

namespace InRegister

variable {r : Phase → Phase → Prop} {σ τ : Speed} {g j u v : LabTen} {θ φ : Phase}
variable (h : InRegister r g j) (hr : Relation σ τ r)

omit [ZoomTheory] [Collar.Theory] in
private theorem flow_sub (hr : Relation σ τ r) (he : r θ φ) (t : K) :
    r (θ - t • σ.ν) (φ - t • τ.ν) := by
  simpa only [sub_eq_add_neg, neg_smul] using hr.flow he (-t)

omit [Loom] [ZoomTheory] [Collar.Theory] in
private theorem turn_zero : Collar.turn (0 : KV 3) = 0 := by
  have e : Collar.radius (0 : KV 3) = 0 := by
    rw [Collar.radius,dotProduct_zero]
    change K.sqrt |(0 : K)| = 0
    rw [abs_zero, K.sqrt_zero]
  simp [Collar.turn, Collar.nn, Collar.unit, e]

include h hr

section

omit [ZoomTheory] [Collar.Theory]

theorem coef (he : r θ φ) (n t) (w : KS2) :
    FG.coef n (Lab.stamp σ.ν g θ) t w.1 = FG.coef n (Lab.stamp τ.ν j φ) t w.1 :=
  congrFun (h n (hr.flow he t)) (t,w)

theorem wall (he : r θ φ) (t) (w : KS2) :
    FG.wall (Lab.stamp σ.ν g θ) t w.1 = FG.wall (Lab.stamp τ.ν j φ) t w.1 := by
  simpa only [FG.coef_zero] using h.coef hr he 0 t w

theorem fix3 : AgreeW r (Echo.fix3 σ.ν g) (Echo.fix3 τ.ν j) := by
  intro θ φ he
  funext x
  rw [Echo.fix3, Echo.fix3, FG.fix3, FG.fix3,
    h.wall hr (flow_sub hr he x.1), h.coef hr (flow_sub hr he x.1)]

theorem dFix3 (hb : InRegister r u v) :
    AgreeW r (Echo.dFix3 σ.ν g u) (Echo.dFix3 τ.ν j v) := by
  intro θ φ he
  funext x
  have e := flow_sub hr he x.1
  simp only [Echo.dFix3, FG.dFix3, h.wall hr e, h.coef hr e, hb.wall hr e, hb.coef hr e]

end

theorem patch (he : r θ φ) (t) :
    FG.patch (FG.wall (Lab.stamp σ.ν g θ)) t =
    FG.patch (FG.wall (Lab.stamp τ.ν j φ)) t := by
  funext x
  by_cases e : x = 0
  · subst x
    simp [FG.patch, turn_zero]
  · have m (s) := h.wall hr he s ⟨_, Collar.dot_unit e⟩
    simp only at m
    simp only [FG.patch,m]

theorem fix2 : AgreeW r (Echo.fix2 σ.ν g) (Echo.fix2 τ.ν j) := by
  intro θ φ he
  funext x
  have e := flow_sub hr he x.1
  simp only [Echo.fix2,FG.fix2,FG.target,h.patch hr e,h.coef hr e]

theorem dFix2 (hb : InRegister r u v) :
    AgreeW r (Echo.dFix2 σ.ν g u) (Echo.dFix2 τ.ν j v) := by
  intro θ φ he
  funext x
  have e := flow_sub hr he x.1
  simp only [Echo.dFix2,FG.dFix2,FG.dTarget,h.patch hr e,hb.patch hr e,hb.coef hr e]

theorem snap {U} (he : AgreeT r g j U) (s) :
    AgreeT r (Echo.snap s σ g) (Echo.snap s τ j) U := by
  intro θ φ e x hx
  simp only [Echo.snap, Pi.add_apply, he e hx, lay, h.fix2 hr e, h.fix3 hr e]

theorem dsnap (hb : InRegister r u v) {U} (he : AgreeT r u v U) (s) :
    AgreeT r (Echo.dsnap s σ g u) (Echo.dsnap s τ j v) U := by
  intro θ φ e x hx
  simp only [Echo.dsnap, Pi.add_apply, he e hx, lay, h.dFix2 hr hb e, h.dFix3 hr hb e]

end InRegister

/-! ## Linearity of the correction -/

section

open Ext Collar

omit [Loom]

variable {A B C : FG.Disk K K} {t : K} {w : KV 3}

section

omit [ZoomTheory] [Collar.Theory]

theorem wall_add :
    FG.wall (B+C) t w = FG.wall B t w + FG.wall C t w := by
  change FG.tg (FG.pack _ _ _ _) = _
  rw [FG.pack_add]
  rfl

theorem wall_smul (c : K) : FG.wall (c • B) t w = c • FG.wall B t w := by
  change FG.tg (FG.pack _ _ _ _) = _
  rw [FG.pack_smul]
  rfl

theorem patch_add : FG.patch (FG.wall (B+C)) t =
    fun v => FG.patch (FG.wall B) t v + FG.patch (FG.wall C) t v := by
  funext v
  simp only [FG.patch,wall_add,Matrix.mul_add,Matrix.add_mul]

theorem patch_smul (c : K) : FG.patch (FG.wall (c • B)) t =
    fun v => c • FG.patch (FG.wall B) t v := by
  funext v
  simp only [FG.patch,wall_smul,Matrix.mul_smul,Matrix.smul_mul]

end

theorem fix_add (hw : w ⬝ᵥ w = 1)
    (hb : niceM B (put t w)) (hc : niceM C (put t w)) :
    FG.dFix2 A (B+C) t w = FG.dFix2 A B t w + FG.dFix2 A C t w ∧
    FG.dFix3 A (B+C) t w = FG.dFix3 A B t w + FG.dFix3 A C t w := by
  constructor
  · have pb := (FG.nice_patch hw (FG.nice_wall hb)).space
    have pc := (FG.nice_patch hw (FG.nice_wall hc)).space
    simp only [FG.dFix2,FG.dTarget,patch_add,FG.dNegSch,
      (EE.Spot.linRicci_linear _).add pb pc, (EE.Spot.linScalar_linear _).add pb pc,
      FG.coef_add hb hc, add_div, add_smul, smul_add]
    abel
  · simp only [FG.dFix3,wall_add,FG.coef_add hb hc,
      (EE.linInv_linear _).map_add, EE.pair_add, EE.add_pair, neg_add,
      add_div, add_smul, smul_add]
    abel

theorem fix_smul (hw : w ⬝ᵥ w = 1) (hb : niceM B (put t w)) (c : K) :
    FG.dFix2 A (c • B) t w = c • FG.dFix2 A B t w ∧
    FG.dFix3 A (c • B) t w = c • FG.dFix3 A B t w := by
  constructor
  · have pb := (FG.nice_patch hw (FG.nice_wall hb)).space
    simp only [FG.dFix2,FG.dTarget,patch_smul,FG.dNegSch,
      (EE.Spot.linRicci_linear _).smul _ pb, (EE.Spot.linScalar_linear _).smul _ pb,
      FG.coef_smul hb, smul_eq_mul, smul_sub, smul_add, smul_neg]
    rw [mul_div_assoc, mul_smul, smul_comm (_ / _) c]
  · simp only [FG.dFix3,wall_smul,FG.coef_smul hb,
      (EE.linInv_linear _).map_smul, EE.pair_smul, EE.smul_pair, smul_add]
    rw [← mul_add, ← mul_neg, mul_div_assoc, mul_smul, smul_comm (_ / _) c]

end

section

omit [ZoomTheory] [Collar.Theory]

theorem lay_linear (s n) : IsLinearMap K (lay s n) where
  map_add b c := by
    have e (m j : KMat 3 3) :
        Collar.block 0 0 0 (m+j) = Collar.block 0 0 0 m + Collar.block 0 0 0 j := by
      ext i l
      cases i using Fin.cases <;> cases l using Fin.cases <;>
        simp [Collar.block_succ, Collar.put_succ]
    funext θ x
    simp only [lay,Pi.add_apply,FG.lay,e,FG.unpack,Matrix.mul_add,Matrix.add_mul,smul_add]
  map_smul c b := by
    have e (m : KMat 3 3) : Collar.block 0 0 0 (c • m) = c • Collar.block 0 0 0 m := by
      ext i l
      cases i using Fin.cases <;> cases l using Fin.cases <;>
        simp [Collar.block_succ, Collar.put_succ]
    funext θ x
    simp only [lay,Pi.smul_apply,FG.lay,e,FG.unpack,Matrix.mul_smul,Matrix.smul_mul]
    rw [smul_comm (_⁻¹) c, smul_comm (_ * _) c]

/-- The phase stays close when stamping. -/
theorem shift_phase_close (θ : Phase) {ν : Phase} {p q : ℝ}
    (h : Price q ν) {x y : KV 4} (hy : High (max p (p-q)) (y-x)) :
    High p ((θ + y 0 • ν) - (θ + x 0 • ν)) := by
  have e : High (p-q) (y 0 - x 0) := by
    obtain ⟨_,lt,hy⟩ := hy
    exact (hy 0).high ((le_max_right ..).trans_lt lt)
  rw [add_sub_add_left_eq_sub, ← sub_smul]
  simpa only [sub_add_cancel] using e.smul_price h

theorem hol_stamp {B T : Type} [Reps B T] [Arcs B] {g : TField B} {U}
    (h : SmoothT g U) {ν} (hv : Price 0 ν) (θ) {x} (hx : x ∈ U) : HolAt (Lab.stamp ν g θ) x := by
  obtain ⟨p,hp⟩ := h.smooth
  refine ⟨max p (p-0), fun _ ha hm => hp.hol (θ + x 0 • ν, x) ⟨trivial,hx⟩
    ((ArcModule.add (.const θ) (ArcModule.smul (ha.apply 0) (.const ν))).pair ha) ?_⟩
  intro _ ht
  have hy : High _ (_ - x) := hm ht
  exact mem_kBall_prod.mpr ⟨shift_phase_close θ hv hy, hy.mono (le_max_left ..)⟩

theorem nice_stamp {g : LabTen} {U}
    (h : SmoothT g U) {ν} (hv : Price 0 ν) (θ) {x} (hx : x ∈ U) : niceM (Lab.stamp ν g θ) x :=
  niceM_zoom.mpr (hol_stamp h hv θ hx)

end

/-- Linearity in the variation; no condition on the base tensor is
required. The smoothness assumption is only needed at the wall. -/
theorem dsnap_linear {U} (hu : ∀ t (w : KS2), Collar.put t w.1 ∈ U) (s) (σ : Speed) (g) (hv : Price 0 σ.ν) :
    LinearHere (fun u => SmoothT u U) (dsnap s σ g) where
  contains_zero := SmoothT.zero
  contains_neg h := h.neg
  add {u v} h j := by
    have e (θ : Phase) (x : KCyl) :
        dFix2 σ.ν g (u+v) θ x = (dFix2 σ.ν g u + dFix2 σ.ν g v) θ x ∧
        dFix3 σ.ν g (u+v) θ x = (dFix3 σ.ν g u + dFix3 σ.ν g v) θ x :=
      fix_add x.2.2 (nice_stamp h hv (θ - x.1 • σ.ν) (hu x.1 x.2))
        (nice_stamp j hv (θ - x.1 • σ.ν) (hu x.1 x.2))
    simp only [dsnap,funext (fun θ => funext fun x => (e θ x).1),
      funext (fun θ => funext fun x => (e θ x).2), (lay_linear s _).map_add]
    abel
  smul {u} h c := by
    have e (θ : Phase) (x : KCyl) :
        dFix2 σ.ν g (c • u) θ x = (c • dFix2 σ.ν g u) θ x ∧
        dFix3 σ.ν g (c • u) θ x = (c • dFix3 σ.ν g u) θ x :=
      fix_smul x.2.2 (nice_stamp h hv (θ - x.1 • σ.ν) (hu x.1 x.2)) c
    simp only [dsnap,funext (fun θ => funext fun x => (e θ x).1),
      funext (fun θ => funext fun x => (e θ x).2), (lay_linear s _).map_smul, smul_add]

theorem dsnap_linear_tube (s) (σ : Speed) (g) (hv : Price 0 σ.ν) :
    LinearHere (fun u => SmoothT u kTube) (dsnap s σ g) :=
  dsnap_linear (fun _ w => (kTube_iff _).mpr (FG.z_put w.2).ge) s σ g hv

/-! ## Clean jets -/

open Collar

variable {l : K}

omit [ZoomTheory] [Collar.Theory] [Loom] in
theorem put_shell (hl : l ≤ 1) (t) (w : KS2) : put t w.1 ∈ shell l 1 := by
  have e : krad w.1 = 1 :=
    (sq_eq_sq₀ (krad_nonneg _) zero_le_one).mp (by rw [krad_sq,w.2,one_pow])
  change krad (tail _) ∈ Set.Icc l 1
  rw [tail_put,e]
  exact ⟨hl,le_rfl⟩

omit [Loom] [Collar.Theory] in
theorem side_shell (hl : l ∈ Set.Ico 0 1) (t) (w : KS2) :
    ∀ᶠ x in FG.side (put t w.1), x ∈ shell l 1 := by
  have h : nice (fun x => tail x ⬝ᵥ tail x - l^2) (put t w.1) :=
    (nice_sum (f := fun x i => tail x i * tail x i)
      fun i => (nice_proj i.succ).mul (nice_proj i.succ)).sub (nice_const _)
  have e := h.eventually_pos (by
    rw [tail_put,w.2,sub_pos]
    exact (sq_lt_one_iff_abs_lt_one _).mpr (by rw [abs_of_nonneg hl.1]; exact hl.2))
  filter_upwards [e.filter_mono FG.side_le, FG.side_pos] with x hx hz
  have h0 : x ∈ shell 0 1 := Trim.shell_full.symm ▸ (kTube_iff _).mpr hz.le
  exact ⟨(sq_le_sq₀ hl.1 (krad_nonneg _)).mp (by rw [krad_sq]; exact (sub_pos.mp hx).le), h0.2⟩

variable {σ : Speed} {ν : Phase} {g u : LabTen}

omit [Collar.Theory] in
theorem side_stamp (h : FitG σ l g) (hv : Price 0 ν) (θ t) (w : KS2) :
    FG.MetricSide (Lab.stamp ν g θ) (put t w.1) where
  nice := nice_stamp h.toSmoothT hv θ (put_shell h.radii.2.le t w)
  symm := (side_shell h.radii t w).mono (fun _ hx => h.symm _ _ hx)
  det_ne := h.det _ _ (put_shell h.radii.2.le t w)

theorem radial3_stamp (h : FitG σ l g) (hv : Price 0 ν) (θ t) (w : KS2) :
    FG.Radial3 (Lab.stamp ν g θ) t w.1 := by
  obtain ⟨m,hm,hg⟩ := h.radial
  exact FG.radial3_side w.2 (side_stamp h hv θ t w).nice
    ((side_shell (l := m) ⟨h.radii.1.trans hm.1.le,hm.2⟩ t w).mono (fun _ hx => hg _ _ hx))

theorem wall_ne_stamp (h : FitG σ l g) (hv : Price 0 ν) (θ t) (w : KS2) :
    (FG.wall (Lab.stamp ν g θ) t w.1).det ≠ 0 :=
  (side_stamp h hv θ t w).wall_ne w.2 (radial3_stamp h hv θ t w)

/-- Two coefficients inserted. -/
def imprint (s : Strip) (g : LabTen) (b d : WallTen) : LabTen :=
  g + lay s 2 b + lay s 3 d

theorem nice_pack_lay (hs : s.OK k) (n b θ t) (w : KS2) :
    niceAtM (fun y => FG.pack (lay s n b θ) y t w.1) 0 := by
  have h := pack_layout hs n (fun θ x => Collar.block 0 0 0 (b θ x)) θ t w
  apply ((niceAtM.const _).smul (niceAt.id.pow n)).congr
  exact h.mono fun _ h => h.symm

theorem coef_imprint (hs : s.OK k) (hl : l ≤ 1) (hg : SmoothT g (shell l 1)) (b d n) :
    Lab.coef n (imprint s g b d) =
      Lab.coef n g + (if 2 = n then b else 0) + (if 3 = n then d else 0) := by
  rw [← coef_lay hs, ← coef_lay hs]
  funext θ x
  let t := x.1
  let w := x.2
  have h := FG.nice_pack_zero
    (niceM_zoom.mpr (hol_of_smoothT hg θ (put_shell hl t w)))
  have j := nice_pack_lay hs 2 b θ t w
  have r := nice_pack_lay hs 3 d θ t w
  change FG.tg (FG.packCoef n (g θ + lay s 2 b θ + lay s 3 d θ) t w.1) = _
  simp only [FG.packCoef, FG.pack_add]
  rw [coeffM_add (h.add j) r, coeffM_add h j]
  rfl

omit [ZoomTheory] [Collar.Theory] in
theorem stamp_wallCoef (n) (ν) (g : LabTen) (θ t) (w : KS2) :
    FG.coef n (Lab.stamp ν g θ) t w.1 = Lab.coef n g (θ + t • ν) (t,w) :=
  coef_stamp n ν g θ t w.1

theorem wall_imprint (hs : s.OK k) (hl : l ≤ 1) (hg : SmoothT g (shell l 1))
    (b d ν θ t) (w : KS2) :
    FG.wall (Lab.stamp ν g θ) t w.1 =
      FG.wall (Lab.stamp ν (imprint s g b d) θ) t w.1 := by
  rw [← FG.coef_zero, ← FG.coef_zero]
  rw [stamp_wallCoef,stamp_wallCoef]
  rw [coef_imprint hs hl hg, ite_eq_right (by decide), ite_eq_right (by decide), add_zero, add_zero]

theorem at_imprint (hs : s.OK k) (hl : l ≤ 1) (hg : SmoothT g (shell l 1))
    (n b d ν θ t) (w : KS2) :
    FG.coef n (Lab.stamp ν (imprint s g b d) θ) t w.1 =
      Lab.coef n g (θ + t • ν) (t,w) +
      (if 2 = n then b else 0) (θ + t • ν) (t,w) +
      (if 3 = n then d else 0) (θ + t • ν) (t,w) := by
  rw [stamp_wallCoef,coef_imprint hs hl hg]
  rfl

theorem snap_corrects (hs : s.OK k) (h : FitG σ l g) (θ t) (w : KS2) :
    FG.Corrects (Lab.stamp σ.ν g θ)
      (Lab.stamp σ.ν (snap s σ g) θ) t w.1 := by
  have a := at_imprint hs h.radii.2.le h.toSmoothT
  let b := fix2 σ.ν g
  let d := fix3 σ.ν g
  change FG.Corrects _ (Lab.stamp σ.ν (imprint s g b d) θ) _ _
  refine ⟨.of_forall (fun t v hv => wall_imprint hs h.radii.2.le h.toSmoothT b d σ.ν θ t
    ⟨v,hv⟩), ?_, ?_, ?_⟩
  · rw [a,h.coef1]; simp
  · rw [a,stamp_wallCoef,ite_eq_left rfl,ite_eq_right (by decide), Pi.zero_apply, Pi.zero_apply, add_zero]
    simp only [b,fix2,add_sub_cancel_right]
  · rw [a,stamp_wallCoef,ite_eq_right (by decide),ite_eq_left rfl,Pi.zero_apply,Pi.zero_apply,add_zero]
    simp only [d,fix3,add_sub_cancel_right]

theorem dsnap_corrects (hs : s.OK k) (h : FitH σ l u) (θ t) (w : KS2) :
    FG.CorrectsVar (Lab.stamp σ.ν g θ) (Lab.stamp σ.ν u θ)
      (Lab.stamp σ.ν (dsnap s σ g u) θ) t w.1 := by
  have a := at_imprint hs h.radii.2.le h.toSmoothT
  let b := dFix2 σ.ν g u
  let d := dFix3 σ.ν g u
  change FG.CorrectsVar _ _ (Lab.stamp σ.ν (imprint s u b d) θ) _ _
  refine ⟨.of_forall (fun t v hv => wall_imprint hs h.radii.2.le h.toSmoothT b d σ.ν θ t
    ⟨v,hv⟩), ?_, ?_, ?_⟩
  · rw [a,h.coef1]; simp
  · rw [a,stamp_wallCoef,ite_eq_left rfl,ite_eq_right (by decide), Pi.zero_apply, Pi.zero_apply, add_zero]
    simp only [b,dFix2,add_sub_cancel_right]
  · rw [a,stamp_wallCoef,ite_eq_right (by decide),ite_eq_left rfl,Pi.zero_apply,Pi.zero_apply,add_zero]
    simp only [d,dFix3,add_sub_cancel_right]

theorem drive_snap (hs : s.OK k) (h : FitG σ l g) :
    drive σ (snap s σ g) = drive σ g := by
  have e : Lab.coef 0 (snap s σ g) = Lab.coef 0 g := by
    simpa [imprint,snap] using coef_imprint hs h.radii.2.le h.toSmoothT (fix2 σ.ν g) (fix3 σ.ν g) 0
  unfold drive dDrive
  rw [e]

theorem dDrive_dsnap (hs : s.OK k) (h : FitH σ l u) (g) :
    dDrive σ (dsnap s σ g u) = dDrive σ u := by
  have e : Lab.coef 0 (dsnap s σ g u) = Lab.coef 0 u := by
    simpa [imprint,dsnap] using coef_imprint hs h.radii.2.le h.toSmoothT (dFix2 σ.ν g u) (dFix3 σ.ν g u) 0
  rw [dDrive,e]
  rfl

theorem clean_snap (hs : s.OK k) (h : FitG σ l g) (hv : Price 0 σ.ν) :
    Clean σ.ν (snap s σ g) :=
  fun θ t w => (snap_corrects hs h θ t w).clean w.2
    (side_stamp h hv θ t w).toSymSide (wall_ne_stamp h hv θ t w)

theorem cleanVar_dsnap (hs : s.OK k) (h : FitG σ l g) (hv : Price 0 σ.ν)
    (j : FitH σ l u) :
    CleanVar σ.ν (snap s σ g) (dsnap s σ g u) :=
  fun θ t w => (dsnap_corrects hs j θ t w).cleanVar (snap_corrects hs h θ t w) w.2
    (side_stamp h hv θ t w).toSymSide (wall_ne_stamp h hv θ t w)
    (nice_stamp j.toSmoothT hv θ (put_shell j.radii.2.le t w))

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Echo
