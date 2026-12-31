module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.WStable.Fan.Nest
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WavePackAPITubeAlgebra
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Pack.APISpin
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WaveWStableLocalIris
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseArcMore

/-!
# The seam and coherent states

Basis geometry for the fan. Two directions: Home tubes give coherent
support near the ruling plane; conversely for axial waves this coherent
support forces polar support (by momentum constraints), then tube
membership by restriction to the polar seam.

Finally, given coherent support in a foot-scale neighborhood of one
yaw orbit, show the seam profile has coherent support localized to the
foot scale (any two points differ by only a subpower). Thus oscillator
radii in its overlap will be resolved up to subpowers.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.WStable.Fan.Frame

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section

noncomputable section

/-!
## Polar seam profiles and fixture kinematics

Geometry and exact kinematics on one ray of the fan. Wrapping uses
membrane radiation coordinates (for the Low analysis); at high normals
we use profiles on a polar seam in spinor space directly. Both identify
axial tubes unitarily up to constants with two helicity profiles on Y.
With latitude parity, only one profile remains.
-/

section

open WGeo Pack Mem ZoomCalc
open scoped ComplexConjugate

open KSpin WGeo.PoseTheory
open WGeo.Prime (pose)
open WGeo.Pose (beta f)
open scoped FastAdd
local notation "p⋆" => (1-a₀)

set_option linter.unusedSectionVars false
variable [Request] [Design] [Book] [Block] [Loom] [Prime] [Through]
variable [PoseTheory] [PrimeLaws]

variable [GenericTheory] [IntegrationTheory] [ElemTheory] [ArcTheory]
  [LinChangeTheory] [KIPTheory] [RotateTheory] [PhaseTheory]

open WGeo.Prime (stem)
open WGeo.Pose (omega clr)
variable {i j : Side} {s t r : ℝ} {k L : K} {b : Bool} {x y u v : Rad}
variable [Kinematics] [TubeTheory] [PolarTheory]

structure Scale (s : ℝ) : Prop where
  lo : 0 ≤ s
  hi : s ≤ 0.95

theorem Scale.lt (h : Scale s) : s < p⋆ := h.hi.trans_lt ((by norm_num : (0.95:ℝ) < 0.999).trans p_bounds.1)
theorem Scale.zero : Scale 0 := ⟨le_rfl, by norm_num⟩
theorem Scale.top : Scale 0.95 := ⟨by norm_num, le_rfl⟩

theorem freq_eq (i k) : beta i * (row i k).F 0 = freq i k :=
  mul_div_cancel₀ _ (beta_price i).ne_zero

theorem freq_int (i) (hk : GoodK k) : IntK (freq i k) := (omega_int i).add hk.1

theorem g_eq (i k) : g i k / plume^2 = freq i k :=
  mul_div_cancel_left₀ _ plank_pos.ne'

theorem wind (i k) : integralZ circleZ (fun _ => g i k) / plume^2 = freq i k := by
  rw [circleZ_const, g_eq]

theorem fCost (i) (hk : GoodK k) : ExactPrice (-2*p⋆) ((row i k).F 0) := by
  zprice [F_price i hk, center_price i, p_bounds.1]

theorem row_good (hs : Scale s) (i) (hk : GoodK k) : RowGood (p⋆+s) (row i k) where
  time := tau_price i
  positive _ := F_pos i hk
  upper := by zprice [fCost i hk, hs.lo]
  lower := by zprice [fCost i hk, hs.lt]
  sizeF _ := by
    change ExactPrice 0 ((row i k).F 0 / _)
    zprice [fCost i hk]
  sizeG _ := by
    change Price 0 (freq i k / _)
    rw [← freq_eq]
    zprice [fCost i hk, beta_price i]
  oscF _ := by simp only [row, sub_self]; exact Price.zero
  oscG _ := by simp only [row, sub_self]; exact Price.zero
  periodF _ _ _ := rfl
  periodG _ _ _ := rfl

theorem tuned (hs : Scale s) (i) (hk : GoodK k) :
    Tuned (row i k) (p⋆+s) p⋆ p⋆ plume (line i) (fun _ => g i k) where
  row := row_good hs i hk
  valid := ⟨tau_price i, beta_price i⟩
  frame := rfl
  time := rfl
  scale := plume_price
  freq := fCost i hk
  ribbon := ⟨by unfold PeriodicAngle; intros; rfl, LiftsOn.const _, fun _ => Hol.const _⟩
  wind := by rw [Wind, wind]; exact freq_int i hk
  lip _ := by rw [difZ_const, zero_div]; exact Price.zero
  closeF _ := by
    rw [g_eq, ← freq_eq]; simp only [row, line, sub_self]; exact Price.zero
  closeG _ := by rw [g_eq]; simp only [row, sub_self]; exact Price.zero

theorem polar_az (t x E φ z) :
    polar 1 (rspin (KS3.az t) x) (E,φ,z) = polar 1 x (E,φ-t,z) := by
  simp only [polar,rspin,polarPt,spin_one]
  rw [← KS3.az_neg, (kOrth_spin _).free.smul, spin_az_lonSp, sub_eq_add_neg]

abbrev Home (s : ℝ) (i : Side) (k : K) (x : Rad) := Tube (p⋆+s) (row i k) x

theorem Home.az (hx : Home s i k x) (t : K) : Home s i k (rspin (KS3.az t) x) where
  ess := ⟨(rspin_laws _).soft hx.ess.1,(rspin_laws _).helic hx.ess.2⟩
  support E φ z h := by
    change polar 1 _ _ ≠ 0 at h
    rw [polar_az] at h
    exact hx.support E (φ-t) z h
  hol X := by
    let d : Polar := (0,t,0)
    refine ((Hol.const (KC.phase (-(freq i k * t)))).smul'
      ((hx.hol (X-d)).comp (Hol.id.sub (.const d)) ?_)).congr ?_
    · rintro y hy
      change High _ (((y.1-_) - (X.1-_)) / _) ∧ High _ ((y.2-_)-(X.2-_))
      simpa only [Set.mem_ofPred_eq, sub_sub_sub_cancel_right] using hy
    rintro ⟨E,φ,z⟩ _
    change _ • (KC.phase (-_ * (E-0) - freq i k * (φ-t)) •
      polar 1 x (E-0,φ-t,z-0)) =
      KC.phase (-_ * E - freq i k * φ) • polar 1 _ _
    rw [polar_az, sub_zero, sub_zero, smul_smul, ← KC.phase_add, mul_sub]
    congr 2
    abel

theorem Home.rf (hx : Home s i k x) (hs : Scale s) (hk : GoodK k) :
    Home s i k (rf x) :=
  Home.az (hx.rflip (row_good hs i hk)) _

abbrev Chords := Fin 2 → Y → KC

variable {a d : Y → KC}

theorem cut_eq : (CutWeb (p⋆+s) p⋆ p⋆ : Mem.Pattern KC → Prop) = Web (p⋆+s) s s := by
  unfold CutWeb
  rw [add_sub_cancel_left, show p⋆+s + p⋆ - 2*p⋆ = s by ring]

theorem constant (ha : Band s a) : CutWeb (p⋆+s) p⋆ p⋆ (fun _ => a) := by
  rw [cut_eq]
  refine ⟨by unfold PeriodicAngle; intros; rfl,
    ha.lifts.comp (.snd .id) (fun _ _ => trivial), ?_, fun _ => ha.support⟩
  exact fun _ y => (ha.hol y).comp (.snd .id) (fun _ h => h.2)

theorem slice {A : Mem.Pattern KC} (h : CutWeb (p⋆+s) p⋆ p⋆ A) (ψ : K) : Band s (A ψ) := by
  rw [cut_eq] at h
  refine ⟨h.lifts.comp (.pair (.const ψ) .id) (fun _ _ => trivial), h.support ψ, ?_⟩
  exact fun y => (h.hol ψ y).comp (.pair (.const ψ) .id)
    (fun _ h => ⟨by change High _ (ψ-ψ); rw [sub_self]; exact High.zero, h⟩)

theorem pairTune (hs : Scale s) (i) (hk : GoodK k) :
    TunedPair (row i k) (p⋆+s) p⋆ p⋆ plume (line i) (fun _ _ => g i k) :=
  fun _ => tuned hs i hk

def spool (i : Side) (k : K) : Rad →ₗ[KC] Sheets :=
  (line i).recoverLinear plume (fun _ _ => g i k)

def axial (m : K) (x : Rad) : Prop :=
  ∀ t, KC.phase (t*m) • rspin (KS3.az t) x = x

section
variable (hs : Scale s) (hk : GoodK k)
include hs hk

theorem spool_web (hx : Home s i k x) (e) :
    CutWeb (p⋆+s) p⋆ p⋆ (spool i k x e) :=
  (tuned hs i hk).unpackOne_web e hx

theorem spool_eq (hx : Home s i k x) :
    (line i).render plume (fun _ _ => g i k) (spool i k x) = x :=
  (pairTune hs i hk).render_recover hx

theorem spool_ext (hx : Home s i k x) (hy : Home s i k y)
    (eq : spool i k x = spool i k y) : x = y :=
  (spool_eq hs hk hx).symm.trans ((congrArg _ eq).trans (spool_eq hs hk hy))

theorem spool_az (hx : Home s i k x) (t e ψ y) :
    spool i k (rspin (KS3.az t) x) e ψ y =
      KC.phase ((-t) * freq i k) * spool i k x e (ψ-t) y := by
  have h := (tuned hs i hk).spin e t hx
  rw [wind, show (line i).frm = 1 from rfl, one_mul, inv_one, mul_one] at h
  exact congrFun (congrFun h ψ) y

theorem spool_shift (hx : Home s i k x) (t e ψ) :
    spool i k (KC.phase (t * freq i k) • rspin (KS3.az t) x) e ψ = spool i k x e (ψ-t) := by
  funext y
  simp only [map_smul, Pi.smul_apply, smul_eq_mul, spool_az hs hk hx]
  rw [← mul_assoc, ← KC.phase_add, neg_mul, add_neg_cancel, KC.phase_zero, one_mul]

theorem spool_ax (hx : Home s i k x) :
    axial (freq i k) x ↔ ∀ e ψ, spool i k x e ψ = spool i k x e 0 := by
  constructor
  · intro h e ψ
    simpa only [h ψ, sub_self] using spool_shift hs hk hx ψ e ψ
  · intro h t
    apply spool_ext hs hk (Tube.locus.smul (Home.az hx t) _) hx
    funext e ψ
    rw [spool_shift hs hk hx]
    exact (h _ _).trans (h _ _).symm

theorem spool_flip (hx : Home s i k x) (e ψ y) :
    spool i k (rflip x) e ψ y =
      KC.phase (K.pi * freq i k) * spool i k x e.rev (ψ+K.pi) (yflip y) := by
  have h := (tuned hs i hk).flip e hx
  rw [wind] at h
  exact congrFun (congrFun h ψ) y

theorem spool_rf (hx : Home s i k x) (e ψ y) :
    spool i k (rf x) e ψ y = spool i k x e.rev ψ (yflip y) := by
  rw [rf, spool_az hs hk (hx.rflip (row_good hs i hk)), spool_flip hs hk hx,
    ← mul_assoc, ← KC.phase_add, neg_mul, neg_add_cancel, KC.phase_zero, one_mul, sub_add_cancel]

end

theorem flip_flip (y) : yflip (yflip y) = y := by
  funext j; fin_cases j <;> simp [yflip]

theorem orth_flip : KOrth yflip := by
  intro y z
  simp [yflip, pairZ_pi, Fin.sum_univ_two]

theorem shade_self (b) : shade b * shade b = 1 := by cases b <;> simp [shade]

def duplex (b : Bool) (c : K) (a : Y → KC) : Chords :=
  ![c • a, c • shade b • (a ∘ yflip)]

variable {c : K}

theorem duplex_band (ha : Band s a) (b c e) : Band s (duplex b c a e) := by
  fin_cases e
  · exact ha.const_smul c
  · exact ((orth_flip.band_comp ha).const_smul (shade b)).const_smul c

theorem duplex_ip (ha : SoftZ a) (hd : SoftZ d) (b c) :
    ∑ e, kip2 (duplex b c a e) (duplex b c d e) = (2*c^2) • kip2 a d := by
  simp only [Fin.sum_univ_two, duplex, Matrix.cons_val_zero, Matrix.cons_val_one,
    kip2_real_left, kip2_real_right, orth_flip.kip2_comp ha hd, smul_smul]
  rw [mul_mul_mul_comm c _ c, shade_self, mul_one, ← add_smul, ← two_mul, sq]

theorem duplex_flip (b c a e y) :
    duplex b c a e.rev (yflip y) = shade b • duplex b c a e y := by
  fin_cases e
  · change c • shade b • a (yflip (yflip y)) = shade b • c • a y
    rw [flip_flip, smul_comm]
  · change c • a (yflip y) = shade b • c • shade b • a (yflip y)
    rw [smul_comm _ c, smul_smul (shade b), shade_self, one_smul]

theorem duplex_form {A : Chords} (hc : c ≠ 0)
    (h : ∀ e y, A e.rev (yflip y) = shade b • A e y) :
    duplex b c (c⁻¹ • A 0) = A := by
  let a := c⁻¹ • A 0
  have h₀ : duplex b c a 0 = A 0 := smul_inv_smul₀ hc _
  funext e; fin_cases e
  · exact h₀
  · change duplex b c a (Fin.rev 0) = A (Fin.rev 0)
    funext y
    rw [← flip_flip y, duplex_flip, h, h₀]

theorem Home.ksmul (hx : Home s i k x) (c : K) : Home s i k (c • x) := by
  rw [← IsScalarTower.algebraMap_smul KC c x]
  exact Tube.locus.smul hx _

def single (i : Side) (k : K) (e : Fin 2) (a : Y → KC) :=
  (line i).packOne plume e (fun _ => g i k) (fun _ => a)

section
variable (hs : Scale s) (hk : GoodK k)
include hs hk

theorem single_home (ha : Band s a) (i e) : Home s i k (single i k e a) :=
  (tuned hs i hk).packOne_tube _ (constant ha)

theorem spool_single (ha : Band s a) (i e f ψ) :
    spool i k (single i k e a) f ψ = if f = e then a else 0 := by
  let A : Sheets := fun f => if f = e then fun _ => a else 0
  have h : (line i).render plume (fun _ _ => g i k) A = single i k e a := by
    rw [Line.render, Finset.sum_eq_single_of_mem e (Finset.mem_univ _)]
    · simp [A, single]
    intro _ _ ne
    simp [A, ne, Line.packOne_zero]
  have hh : spool i k (single i k e a) = A := by
    rw [← h]
    apply (pairTune hs i hk).recover_render
    intro j; dsimp [A]; split
    · exact constant ha
    · exact constant PhaseBand.zero
  rw [hh]; dsimp [A]; split <;> rfl

theorem flip_single (ha : Band s a) (i) :
    rf (single i k 0 a) = single i k 1 (a ∘ yflip) := by
  have d := orth_flip.band_comp ha
  have h := single_home hs hk ha i 0
  apply spool_ext hs hk (h.rf hs hk) (single_home hs hk d _ _)
  funext e ψ y
  rw [spool_rf hs hk h, spool_single hs hk ha, spool_single hs hk d]
  fin_cases e <;> rfl

theorem wrap_home (ha : Band s a) (i b) : Home s i k (wrap i k b a) :=
  let h := single_home hs hk ha i 0
  Home.ksmul (Tube.locus.add h ((h.rf hs hk).ksmul (shade b))) _

local notation "C₀" => (K.sqrt 2)⁻¹

theorem wrap_split (ha : Band s a) (i b) :
    wrap i k b a = C₀ • (single i k 0 a + shade b • single i k 1 (a ∘ yflip)) := by
  rw [← flip_single hs hk ha]; rfl

theorem spool_wrap (ha : Band s a) (i b e ψ) :
    spool i k (wrap i k b a) e ψ = duplex b C₀ a e := by
  simp only [wrap_split hs hk ha, LinearMap.map_smul_of_tower, map_add,
    Pi.smul_apply, Pi.add_apply, spool_single hs hk ha,
    spool_single hs hk (orth_flip.band_comp ha)]
  fin_cases e <;> simp [duplex]

theorem fit_wrap (ha : Band s a) (i b) : Fit s i k b (wrap i k b a) := by
  have h := wrap_home hs hk ha i b
  refine ⟨h, (spool_ax hs hk h).mpr (by intros; simp only [spool_wrap hs hk ha]), ?_⟩
  apply spool_ext hs hk (h.rf hs hk) (h.ksmul _)
  funext e ψ y
  simp only [spool_rf hs hk h, LinearMap.map_smul_of_tower, Pi.smul_apply, spool_wrap hs hk ha]
  exact duplex_flip ..

theorem fit_iff : Fit s i k b x ↔ ∃ a, Band s a ∧ x = wrap i k b a := by
  refine ⟨?_, by rintro ⟨_,ha,rfl⟩; exact fit_wrap hs hk ha _ _⟩
  intro hx
  let A := fun e => spool i k x e 0
  let a := C₀⁻¹ • A 0
  have ha : Band s a := (slice (spool_web hs hk hx.tube 0) 0).const_smul C₀⁻¹
  have h : duplex b C₀ a = A := by
    apply duplex_form (by zprice [])
    intro e y
    have eq := spool_rf hs hk hx.tube e 0 y
    rw [hx.parity, LinearMap.map_smul_of_tower] at eq
    exact eq.symm
  refine ⟨a, ha, spool_ext hs hk hx.tube (wrap_home hs hk ha i b) ?_⟩
  funext e ψ
  rw [spool_wrap hs hk ha, h]
  exact (spool_ax hs hk hx.tube).mp hx.axial _ _

theorem kip_wrap (ha : Band s a) (hd : Band s d) (i b) :
    kip2 (wrap i k b a) (wrap i k b d) = plank • kip2 a d := by
  have x := wrap_home hs hk ha i b
  have y := wrap_home hs hk hd i b
  have h := (pairTune hs i hk).render_kip2 (spool_web hs hk x) (spool_web hs hk y)
  simp only [spool_eq hs hk x, spool_eq hs hk y,
    spool_wrap hs hk ha, spool_wrap hs hk hd, circleZ_const] at h
  rw [h, duplex_ip ha.softZ hd.softZ, inv_pow, K.sq_sqrt (by norm_num),
    mul_inv_cancel₀ (by norm_num), one_smul]
  rfl

end

end

/-!
## Polar-seam profiles
-/

section

open WGeo Pack Mem ZoomCalc
open scoped ComplexConjugate

open KSpin WGeo.PoseTheory
open WGeo.Prime (pose)
open WGeo.Pose (beta f)
open scoped FastAdd
local notation "p⋆" => (1-a₀)

set_option linter.unusedSectionVars false
variable [Request] [Design] [Book] [Block] [Loom] [Prime] [Through]
variable [PoseTheory] [PrimeLaws]

variable [GenericTheory] [IntegrationTheory] [ElemTheory] [ArcTheory]
  [LinChangeTheory] [KIPTheory] [RotateTheory] [PhaseTheory]

variable [Kinematics] [TubeTheory] [PolarTheory]
open WGeo.Prime (stem)
open WGeo.Pose (omega clr)
variable {i j : Side} {s t r : ℝ} {k L : K} {b : Bool} {x y u v : Rad}

variable {a d : Y → KC} {A D : Chords}

variable {E φ z : K} {n m : Y}

def off (i : Side) (k E : K) : K := plume * (E - (row i k).F 0)
def normals (i : Side) (k E z : K) : Y := arr2 (off i k E) (z / plume)
def height (i : Side) (k : K) (n : Y) : K := n 0 / plume + (row i k).F 0
def lat (n : Y) : K := n 1 * plume
def base (i : Side) (k : K) (n : Y) : Polar := (height i k n,0,lat n)

theorem height_normals (i k E z) : height i k (normals i k E z) = E := by
  simp [height,normals,off,mul_div_cancel_left₀ _ plume_pos.ne']

theorem lat_normals (i k E z) : lat (normals i k E z) = z := div_mul_cancel₀ _ plume_pos.ne'

theorem normals_height (i k n) : normals i k (height i k n) (lat n) = n := by
  funext e
  fin_cases e <;> simp [normals,height,off,lat,plume_pos.ne']

  exact mul_div_cancel₀ _ plume_pos.ne'

theorem price_y : Price s n ↔ Price s (n 0) ∧ Price s (n 1) := Fin.forall_fin_two

theorem normals_cost (hk : GoodK k) :
    Price (-s) (normals i k E z) ↔ Price (-(p⋆+s)) (E - (row i k).F 0) ∧
      Price (-(p⋆+s)) ((row i k).F 0 * z) := by
  rw [price_y]
  simp [normals, off]
  constructor <;> rintro ⟨a,b⟩ <;> constructor <;> zprice [a,b,fCost i hk,plume_price]

theorem high_normals (hk : GoodK k) {E' z' : K} :
    High s (normals i k E z - normals i k E' z') ↔
    High (p⋆+s) ((E-E') / (row i k).F 0) ∧ High (p⋆+s) (z-z') := by
  rw [high_pi_iff, Fin.forall_fin_two]
  simp [normals,off, ← mul_sub, ← sub_div]
  constructor <;> rintro ⟨a,b⟩ <;> constructor <;> zprice [a,b,plume_price,fCost i hk]

theorem high_height (i) (hk : GoodK k) (h : High s (n-m)) :
    High (p⋆+s) ((height i k n - height i k m) / (row i k).F 0) ∧
      High (p⋆+s) (lat n-lat m) :=
  (high_normals hk).mp (by rwa [normals_height,normals_height])

theorem hol_normals (i k) {S : Set Polar} : Hol (fun p => normals i k p.1 p.2.2) S := by
  rw [hol_pi_iff,Fin.forall_fin_two]
  simp only [normals,off,div_eq_mul_inv]
  exact ⟨.mul (.const _) (.sub (.fst .id) (.const _)), .mul (.snd (.snd .id)) (.const _)⟩

theorem hol_base (i k) {S : Set Y} : Hol (base i k) S := by
  unfold base height lat
  simp only [div_eq_mul_inv]
  have h := hol_pi_iff.mp (Hol.id (U := S))
  exact .pair (.add (.mul (h _) (.const _)) (.const _)) (.pair (.const _) (.mul (h _) (.const _)))

/-- Reconstruction of polar film from its seam, inserting carrier. -/
def stripes (i : Side) (k : K) (A : Chords) : Film :=
  fun p e => KC.phase ((line i).τ * p.1 + freq i k * p.2.1) * A e (normals i k p.1 p.2.2)

section
variable {T R : Type} [Reps T R] {S : Set T} {q : T → K}

theorem lifts_stripes (i) (lq : LiftsOn q S) {a : T → Chords} {p : T → Polar}
    (lp : LiftsOn p S)
    (la : ∀ (e) (n : T → Y), LiftsOn n S → LiftsOn (fun t => a t e (n t)) S) :
    LiftsOn (fun t => stripes i (q t) (a t) (p t)) S := by
  have lf := (LiftsOn.const (omega i)).add lq
  refine .pi fun e => .mul (.phase (.add (.mul (.const _) lp.fst) (.mul lf lp.snd.fst)))
    (la e _ (.pi ?_))
  rw [Fin.forall_fin_two]
  simp [normals, row, off, div_eq_mul_inv]
  exact ⟨.mul (.const _) (.sub lp.fst (.mul lf (.const _))), lp.snd.snd.mul (.const _)⟩

end

theorem stripes_tube (i) (hk : GoodK k) (ha : ∀ e, Band s (A e)) :
    PolarTube (p⋆+s) (row i k) (stripes i k A) where
  lifts := lifts_stripes _ (.const _) .id (fun e _ l => (ha e).lifts.comp l (fun _ _ => trivial))
  periodic E φ z j hj := by
    funext e
    simp only [stripes,KC.phase_add,PeriodicAngle.phase_mul (freq_int i hk) φ hj]
  support E φ z h := by
    apply (normals_cost (i := i) (E := E) hk).mp
    by_contra p
    apply h
    funext e
    have eq : A e (normals i k E z) = 0 := by
      by_contra ne
      exact p ((ha e).support _ ne)
    simp [stripes, eq]
  hol p := by
    refine hol_pi_iff.mpr fun e => (((ha e).hol (normals i k p.1 p.2.2)).comp (hol_normals i k)
      (fun _ h => (high_normals hk).mpr ⟨h.1,h.2.snd⟩)).congr ?_
    intro y _
    simp only [row, stripes, Pi.smul_apply, smul_eq_mul]
    rw [← mul_assoc, ← KC.phase_add, neg_mul, ← neg_add', neg_add_cancel, KC.phase_zero, one_mul]

def seam (i : Side) (k : K) (x : Rad) : Chords :=
  fun e n => KC.phase (- (line i).τ * height i k n) * polar 1 x (base i k n) e

theorem stripes_seam (ax : axial (freq i k) x) :
    stripes i k (seam i k x) = polar 1 x := by
  funext ⟨E,φ,z⟩ e
  have h := congrArg (fun x => polar 1 x (E,φ,z) e) (ax φ)
  simp only [polar_smul, Pi.smul_apply, polar_az, sub_self, smul_eq_mul] at h
  simp only [stripes,seam,base,height_normals,lat_normals]
  rw [← mul_assoc, ← KC.phase_add, neg_mul, add_right_comm, add_neg_cancel, zero_add, mul_comm _ φ]
  exact h

theorem lifts_seam (i k) (hx : SoftZ x) (e) : Lifts (seam i k x e) := by
  have id : Lifts (fun n : Y => n) := .id
  have h : Lifts (height i k) := by
    unfold height
    simp only [div_eq_mul_inv]
    exact .add (.mul (id.apply _) (.const _)) (.const _)
  have l : Lifts (base i k) :=
    h.pair (.pair (.const _) (.mul (id.apply _) (.const _)))
  have l' : Lifts (fun n => polarPt 1 (base i k n)) :=
    lifts_polarPt.comp (.pair (.const 1) l) (fun _ _ => trivial)
  have lp : Lifts (fun n => polar 1 x (base i k n)) :=
    .smul (.sqrt (.mul (.const _) h)) (hx.lifts.comp l' (fun _ _ => trivial))
  exact .mul (.phase (.mul (.const _) h)) (lp.apply _)

theorem seam_band (hk : GoodK k) (hx : Home s i k x) (e) :
    Band s (seam i k x e) where
  lifts := lifts_seam _ _ hx.ess.1 _
  support n h := by
    have ne : polar 1 x (base i k n) ≠ 0 := by intro hh; apply h; simp [seam,hh]
    rw [← normals_height i k n, normals_cost hk]
    exact hx.support _ _ _ ne
  hol n := by
    refine ((hol_pi_iff.mp ((hx.hol (base i k n)).comp (hol_base i k) ?_)) e).congr ?_
    · intro m hm
      have h := high_height i hk (n := m) (m := n) hm
      exact ⟨h.1, high_prod_iff.mpr ⟨by change High _ (0-0:K); rw [sub_zero]; exact High.zero,h.2⟩⟩
    · intro m _
      simp only [base,mul_zero,sub_zero]; rfl

theorem home_seam (hk : GoodK k) (hx : ess x) (ax : axial (freq i k) x)
    (ha : ∀ e, Band s (seam i k x e)) : Home s i k x :=
  let h := stripes_seam ax ▸ stripes_tube i hk ha
  ⟨hx,h.support,h.hol⟩

def stitch (i : Side) (k : K) (A : Chords) : Rad := unpolar 1 (stripes i k A)

structure Shawl (s : ℝ) (i : Side) (k : K) (x : Rad) : Prop where
  home : Home s i k x
  ax : axial (freq i k) x

theorem shawl_fit (hx : Fit s i k b x) : Shawl s i k x := ⟨hx.tube,hx.axial⟩

section
variable (hs : Scale s) (hk : GoodK k)
include hs hk

theorem polar_ext (hx : Home s i k x) (hy : Home s i k y)
    (eq : polar 1 x = polar 1 y) : x = y :=
  let g := (row_good hs i hk).tubeRules
  (g.unpolar_polar hx).symm.trans ((congrArg _ eq).trans (g.unpolar_polar hy))

theorem stitch_polar (ha : ∀ e, Band s (A e)) (i) :
    polar 1 (stitch i k A) = stripes i k A :=
  (row_good hs i hk).tubeRules.polar_unpolar (stripes_tube i hk ha)

theorem stitch_seam (hx : Shawl s i k x) : stitch i k (seam i k x) = x := by
  rw [stitch,stripes_seam hx.ax]
  exact (row_good hs i hk).tubeRules.unpolar_polar hx.home

theorem seam_ext (hx : Shawl s i k x) (hy : Shawl s i k y)
    (eq : seam i k x = seam i k y) : x = y :=
  (stitch_seam hs hk hx).symm.trans ((congrArg _ eq).trans (stitch_seam hs hk hy))

theorem shawl_stitch (ha : ∀ e, Band s (A e)) (i) :
    Shawl s i k (stitch i k A) := by
  have h : Home s i k (stitch i k A) :=
    (stripes_tube i hk ha).unpolar (row_good hs i hk)
  refine ⟨h, fun t => polar_ext hs hk (Tube.locus.smul (h.az t) _) h ?_⟩
  funext ⟨E,φ,z⟩ e
  rw [polar_smul,Pi.smul_apply,polar_az,stitch_polar hs hk ha]
  simp only [stripes,Pi.smul_apply,smul_eq_mul]
  rw [← mul_assoc, ← KC.phase_add,mul_sub,mul_comm t]
  congr 2
  abel

theorem seam_stitch (ha : ∀ e, Band s (A e)) (i) :
    seam i k (stitch i k A) = A := by
  funext e n
  simp only [seam,stitch_polar hs hk ha,stripes,base,normals_height,mul_zero,add_zero]
  rw [← mul_assoc, ← KC.phase_add,neg_mul,neg_add_cancel,KC.phase_zero,one_mul]

end

theorem polar_flip (x E φ z e) :
    polar 1 (rflip x) (E,φ,z) e = polar 1 x (E,φ-K.pi,-z) e.rev := by
  simp only [polar,Pi.smul_apply,rflip,polarPt,spin_one,kOrth_antip.free.smul,antip_lonSp]

theorem axial.rf {m} (h : axial m x) : axial m (rf x) := by
  intro t
  have e : rspin (KS3.az t) (Fan.rf x) = Fan.rf (rspin (KS3.az t) x) := by
    rw [Fan.rf,Fan.rf,rflip_rspin,← rspin_mul,← rspin_mul,← KS3.az_add,← KS3.az_add,add_comm]
  rw [e, ← rf_smul,h]

theorem Shawl.rf (hx : Shawl s i k x) (hs : Scale s) (hk : GoodK k) :
    Shawl s i k (rf x) := ⟨hx.home.rf hs hk, hx.ax.rf⟩

theorem seam_rf (hs : Scale s) (hk : GoodK k) (hx : Home s i k x) (e n) :
    seam i k (rf x) e n = seam i k x e.rev (yflip n) := by
  have h := (hx.polar (row_good hs i hk)).periodic (height i k n) 0 (-lat n) IntK.one.neg
  rw [mul_neg_one,two_mul,neg_add,← add_assoc,← sub_eq_add_neg,← sub_eq_add_neg] at h
  change polar 1 _ _ = _ at h
  have hlat : lat (yflip n) = -lat n := neg_mul _ _
  rw [seam,seam,base,base,hlat,rf,polar_az,polar_flip,h]
  rfl

def seamLinear (i : Side) (k : K) : Rad →ₗ[KC] Chords where
  toFun := seam i k
  map_add' := by intros; funext e n; simp [seam,polar,smul_add,mul_add]
  map_smul' := by
    intro c x; funext e n
    rw [seam,polar_smul]
    exact mul_left_comm _ c _

theorem seam_add (i k x y) : seam i k (x+y) = seam i k x + seam i k y :=
  (seamLinear i k).map_add _ _

theorem seam_smul (i k) (c : KC) (x) : seam i k (c • x) = c • seam i k x :=
  (seamLinear i k).map_smul _ _

theorem seam_k (i k) (c : K) (x) : seam i k (c • x) = c • seam i k x :=
  (seamLinear i k).map_smul_of_tower _ _

theorem Shawl.smul (hx : Shawl s i k x) (c : KC) : Shawl s i k (c • x) := by
  refine ⟨Tube.locus.smul hx.home _, ?_⟩
  intro t
  change _ • c • rspin _ x = _
  rw [smul_comm,hx.ax]

theorem Shawl.ksmul (hx : Shawl s i k x) (c : K) : Shawl s i k (c • x) :=
  (IsScalarTower.algebraMap_smul KC c x) ▸ hx.smul _

theorem Shawl.add (hx : Shawl s i k x) (hy : Shawl s i k y) : Shawl s i k (x+y) := by
  refine ⟨Tube.locus.add hx.home hy.home, ?_⟩
  intro t
  change _ • (rspin _ x + rspin _ y) = _
  rw [smul_add,hx.ax,hy.ax]

def gain : K := (K.sqrt (4*K.pi))⁻¹

theorem gain_ne : gain ≠ 0 := by unfold gain; exact inv_ne_zero (K.sqrt_pos.mpr (mul_pos (by norm_num) K.pi_pos)).ne'

def sendY (i : Side) (k : K) (b : Bool) (a : Y → KC) : Rad :=
  stitch i k (duplex b gain a)

def unspool (i : Side) (k : K) (x : Rad) : Y → KC :=
  gain⁻¹ • seam i k x 0

theorem unspool_band (hk : GoodK k) (hx : Home s i k x) : Band s (unspool i k x) :=
  (seam_band hk hx 0).const_smul gain⁻¹

section
variable (hs : Scale s) (hk : GoodK k)
include hs hk

theorem seam_send (ha : Band s a) (i b) :
    seam i k (sendY i k b a) = duplex b gain a :=
  seam_stitch hs hk (duplex_band ha b gain) i

theorem fit_send (ha : Band s a) (i b) : Fit s i k b (sendY i k b a) := by
  have h : Shawl s i k (sendY i k b a) := shawl_stitch hs hk (duplex_band ha b gain) i
  refine ⟨h.home,h.ax,seam_ext hs hk (h.rf hs hk) (h.ksmul _) ?_⟩
  funext e n
  rw [seam_rf hs hk h.home,seam_k,seam_send hs hk ha]
  exact duplex_flip ..

theorem seam_fit (hx : Fit s i k b x) : seam i k x = duplex b gain (unspool i k x) := by
  refine (duplex_form gain_ne (A := seam i k x) ?_).symm
  intro e n
  rw [← seam_rf hs hk hx.tube,hx.parity,seam_k]; rfl

theorem unspool_send (ha : Band s a) (i b) : unspool i k (sendY i k b a) = a := by
  rw [unspool,seam_send hs hk ha]
  exact inv_smul_smul₀ gain_ne _

theorem send_unspool (hx : Fit s i k b x) : sendY i k b (unspool i k x) = x := by
  rw [sendY, ← seam_fit hs hk hx, stitch_seam hs hk (shawl_fit hx)]

end

private theorem scaleIntegral {f : K → KC} (hf : IntegrableZ f volumeZ) {c : K} (hc : 0 < c) :
    (∫ᶻ x, f (c*x)) = c⁻¹ • integralZ volumeZ f := by
  rw [← volumeZ_scale hf hc.ne', abs_of_pos hc,
    show Nat.card (Cart.Index K) = 1 by change Nat.card Unit = 1; simp, pow_one, inv_smul_smul₀ hc.ne']
  rfl

private theorem swapIndex :
    Cart.Reindex (fun p : K × K => arr2 p.2 p.1) := by
  refine ⟨⟨fun ⟨i,u⟩ => if i = 0 then Sum.inr u else Sum.inl u,
    fun s => s.elim (fun u => ⟨1,u⟩) (fun u => ⟨0,u⟩), ?_, ?_⟩, ?_⟩
  · rintro ⟨i,u⟩; fin_cases i <;> rfl
  · rintro (u|u) <;> rfl
  · rintro _ ⟨i,u⟩; fin_cases i <;> rfl

private theorem familyK {α B : Type} [Zero B] {f : α → K → B} {U : Set α}
    (h : ∀ a ∈ U, ∀ x, f a x ≠ 0 → Price s x) :
    SupportFamilyZ f U volumeZ.set := by
  rw [volumeZ_set]
  let b := mon (s-1)
  refine ⟨(boxZ (-b) b).set, MeasureZ.Finite.compact_set, Set.subset_univ _, ?_⟩
  intro a ha x _ ne
  have p : 0 < b := mon_pos _
  rw [boxZ_set_k, Set.uIcc_of_le (neg_le_self p.le), Set.mem_Icc, ← abs_le]
  zprice +sign [h a ha x ne,p, show ExactPrice (s-1) b from .mon _]

private theorem integralNormals (hs : Scale s) (i k) {f : Y → KC} (l : Lifts f)
    (p : ∀ n, f n ≠ 0 → Price (-s) n) :
    (∫ᶻ z in -1..1, ∫ᶻ E, f (normals i k E z)) = integralZ volumeZ f := by
  let F (y x : K) := f (arr2 x y)
  have lf : Lifts (Function.uncurry F) := by
    refine LiftsOn.post (f := fun p : K × K => arr2 p.2 p.1) (.pi ?_) l
    intro e; fin_cases e
    · exact LiftsOn.id.snd
    · exact LiftsOn.id.fst
  have pf : ∀ y x, F y x ≠ 0 → Price (-s) x ∧ Price (-s) y := by
    intro y x h
    exact price_y.mp (p _ h)
  let G (y : K) := integralZ volumeZ (F y)
  have lg : Lifts G := LiftsOn.integralZ (lf.mono (Set.subset_univ _))
    (familyK fun y _ x h => (pf y x h).1)
  have pg : ∀ y, G y ≠ 0 → Price (-s) y := by
    intro y h
    by_contra ne
    have eq : F y = fun _ => 0 := by funext x; by_contra b; exact ne (pf y _ b).2
    apply h
    unfold G; rw [eq,integralZ_zero]
  have inner (z : K) :
      (∫ᶻ E, f (normals i k E z)) = plume⁻¹ • G (plume⁻¹*z) := by
    let y := plume⁻¹*z
    have ly : Lifts (F y) := ((LiftsOn.const y).pair .id).post lf
    have ll : Lifts (fun E => F y (plume*E)) := ((LiftsOn.const plume).mul .id).post ly
    simp only [normals, off, div_eq_mul_inv, mul_comm z, sub_eq_add_neg]
    refine (volumeZ_translate _ (ll.integrable_volumeZ ?_)).trans
      (scaleIntegral (ly.integrable_volumeZ ⟨_,fun x h => (pf _ _ h).1⟩) plume_pos)
    exact ⟨-s-p⋆, fun x h => by zprice [(pf _ _ h).1,plume_price]⟩
  simp only [inner,integralZ_smul]
  rw [← volumeZ_eq_boxZ (((LiftsOn.const _).mul .id).post lg),
    scaleIntegral (lg.integrable_volumeZ ⟨_,pg⟩) (inv_pos.mpr plume_pos),
    inv_inv, inv_smul_smul₀ plume_pos.ne']
  · refine (volumeZ_prod (lf.integrable_volumeZ ⟨-s, ?_⟩)).symm.trans
      (volumeZ_reindex swapIndex (l.integrable_volumeZ ⟨_,p⟩))
    intro z h
    exact (pf _ _ h).symm
  · intro; change (-1:K) ≤ 1; norm_num
  · intro z hz
    rw [boxZ_set_k,Set.uIcc_of_le (by norm_num),Set.mem_Icc,← abs_le]
    zprice +sign [pg _ hz,plume_price,hs.lt]

theorem stripes_ip (hs : Scale s) (ha : ∀ e, Band s (A e)) (hd : ∀ e, Band s (D e)) (i k) :
    filmIP (stripes i k A) (stripes i k D) = (2*K.pi) • ∑ e, kip2 (A e) (D e) := by
  let a : Y → Hel := fun y e => A e y
  let d : Y → Hel := fun y e => D e y
  have eq (p : Polar) : kip (stripes i k A p) (stripes i k D p) =
      kip (a (normals i k p.1 p.2.2)) (d (normals i k p.1 p.2.2)) := by
    let c := KC.phase ((line i).τ * p.1 + freq i k * p.2.1)
    let n := normals i k p.1 p.2.2
    change kip (c • a n) (c • d n) = _
    rw [kip_smul_left,kip_smul_right,← mul_assoc]
    unfold c
    rw [KC.conj_phase,← KC.phase_add,neg_add_cancel,KC.phase_zero,one_mul]
  have la : Lifts a := .pi fun e => (ha e).lifts
  have ld : Lifts d := .pi fun e => (hd e).lifts
  simp only [filmIP,eq]
  rw [integralZ_const,boxZ_mass_k,sub_zero,integralNormals hs i k (la.kip ld)]
  · exact congrArg _ (kip2_pi a d)
  · intro n h
    by_contra ne
    have ea : a n = 0 := by funext e; by_contra he; exact ne ((ha e).support _ he)
    rw [ea, kip_zero_left] at h; contradiction

section
variable (hs : Scale s) (hk : GoodK k)
include hs hk

theorem shawl_ip (hx : Shawl s i k x) (hy : Shawl s i k y) :
    kip2 x y = (2*K.pi) • ∑ e, kip2 (seam i k x e) (seam i k y e) := by
  rw [← filmIP_polar 1 (hx.home.rad (row_good hs i hk)).nice
    (hy.home.rad (row_good hs i hk)).nice,
    ← stripes_seam hx.ax, ← stripes_seam hy.ax]
  exact stripes_ip hs (seam_band hk hx.home) (seam_band hk hy.home) _ _

theorem fit_ip (hx : Fit s i k b x) (hy : Fit s i k b y) :
    kip2 x y = kip2 (unspool i k x) (unspool i k y) := by
  have h : 0 < 4*K.pi := mul_pos (by norm_num) K.pi_pos
  rw [shawl_ip hs hk (shawl_fit hx) (shawl_fit hy), seam_fit hs hk hx,
    seam_fit hs hk hy, duplex_ip (unspool_band hk hx.tube).softZ
      (unspool_band hk hy.tube).softZ,
    smul_smul,gain,inv_pow,K.sq_sqrt h.le,← mul_assoc,
    show 2*K.pi*2 = 4*K.pi by ring, mul_inv_cancel₀ h.ne',one_smul]

end

section
variable {T R : Type} [Reps T R] {S : Set T} {q : T → K}
variable (hs : Scale s) (lq : LiftsOn q S) (hq : ∀ t ∈ S, GoodK (q t))
include hs lq hq

omit lq in
theorem lifts_of_polar {x : T → Rad} (hx : ∀ t ∈ S, Home s i (q t) (x t))
    (l : LiftPacket (fun t => polar 1 (x t)) S) : LiftPacket x S := by
  apply (lifts_radiation_iff (fun t h => row_good hs i (hq t h)) ⟨_,fun _ _ => le_rfl⟩
    (LiftsOn.const 1) hx).mp
  change LiftPacket (fun t => radiation 1 (x t)) S
  unfold LiftPacket Function.uncurry radiation
  refine (LiftsOn.const _).smul (LiftsOn.integralZ ?_ (familyK (s := -2*p⋆) ?_))
  · unfold Function.uncurry
    refine LiftsOn.smul (.phase (.neg (.mul (.fst (.snd (.fst .id))) (.snd .id)))) ?_
    exact l.comp (.pair (.fst (.fst .id)) (.pair (.snd .id) (.snd (.snd (.fst .id)))))
      (fun _ h => h.1)
  · intro p hp E ne
    have ps : Price (-(p⋆+s)) (E - (row i (q p.1)).F 0) := by
      apply ((hx p.1 hp).support E p.2.2.1 p.2.2.2 ?_).1
      exact right_ne_zero_of_smul ne
    zprice [ps,hs.lt,fCost i (hq p.1 hp)]

theorem lifts_send {f : T → Y → KC} (lf : LiftPacket f S) (hf : ∀ t ∈ S, Band s (f t))
    (i b) : LiftPacket (fun t => sendY i (q t) b (f t)) S := by
  refine lifts_of_polar hs hq (fun t h => (fit_send hs (hq t h) (hf t h) i b).tube) ?_
  have l : LiftPacket (fun t => stripes i (q t) (duplex b gain (f t))) S := by
    exact lifts_stripes i (lq.comp (.fst .id) (fun _ h => h)) (.snd .id)
      (fun e n ln => by
        fin_cases e
        · exact (LiftsOn.const gain).smul (lf.comp (.pair (.fst .id) ln) (fun _ h => h))
        · exact (LiftsOn.const gain).smul ((LiftsOn.const (shade b)).smul
            (lf.comp (.pair (.fst .id) (orth_flip.free.lifts ln)) (fun _ h => h))))
  refine l.congr ?_
  intro p h
  exact (congrFun (stitch_polar hs (hq p.1 h) (duplex_band (hf p.1 h) b gain) i) p.2).symm

end

end

/-!
## Plane momentum characterizations
-/

section

open WGeo Pack Mem ZoomCalc
open scoped ComplexConjugate

open KSpin WGeo.PoseTheory
open WGeo.Prime (pose)
open WGeo.Pose (beta f)
open scoped FastAdd
local notation "p⋆" => (1-a₀)

set_option linter.unusedSectionVars false
variable [Request] [Design] [Book] [Block] [Loom] [Prime] [Through]
variable [PoseTheory] [PrimeLaws]

variable [GenericTheory] [IntegrationTheory] [ElemTheory] [ArcTheory]
  [LinChangeTheory] [KIPTheory] [RotateTheory] [PhaseTheory]

variable [Kinematics] [TubeTheory] [PolarTheory]
open WGeo.Prime (stem)
open WGeo.Pose (omega clr)
variable {i j : Side} {s t r : ℝ} {k L : K} {b : Bool} {x y u v : Rad}

variable {a d : Y → KC} {A D : Chords}

variable [FourierTheory]

section
variable {X R : Type} [AddCommGroup X] [Module K X] [Prices X] [Arcs X] [Cart X]
  [Reps X R] [AddCommGroup R] [Module ℝ R] [RepsCart X R]
variable {B S : Type} [AddCommGroup B] [Module K B] [Prices B] [Arcs B] [Cart B]
  [Reps B S] [AddCommGroup S] [Module ℝ S] [RepsCart B S]
  [Module KC B] [IsScalarTower K KC B] [UnitaryCart B]
variable {f : X → B} {Z : X × X} {v w z : X}

abbrev Slow (s : ℝ) (f : X → B) (z v : X) :=
  Hol (fun u => KC.phase (-pairZ v u) • f u) (disc s z)

theorem Slow.move (h : Slow s f z v) (p : Price (-s) (w-v)) : Slow s f z w := by
  have g : Hol (fun u => KC.phase (-pairZ (w-v) u)) (disc s z) := by
    refine (hol_phase (-pairZ (w-v) z)).comp ((Hol.id.linear (pairZLinear _)).neg) ?_
    intro u hu
    change High 0 (-pairZ (w-v) u - _)
    rw [neg_sub_neg,← pairZ_sub_right]
    simpa using p.pairZ_high (High.sub_symm hu)
  refine (g.smul' h).congr ?_
  intro u _
  dsimp only; rw [smul_smul,← KC.phase_add,← neg_add,pairZ_sub_left,sub_add_cancel]

theorem eye_freq (hs : 0 ≤ s) (hf : SoftZ f) (h : eye f Z ≠ 0)
    (l : ∀ z, Price 0 (z-Z.1) → Slow s f z v) : Price (-s) (Z.2-v) := by
  let g := fun u => conj (KC.phase (-pairZ Z.2 u) * seed Z u) • KC.phase (-pairZ v u) • f u
  obtain ⟨p,hp⟩ := hf
  have bg : PhaseBand p s g := by
    refine ⟨?_,fun z ne => hp.support z (right_ne_zero_of_smul (right_ne_zero_of_smul ne)),?_⟩
    · exact .csmul (.conj (.mul (.phase (.neg (.pairZ (.const _) .id)))
        (soft_seed Z).lifts)) (.csmul (.phase (.neg (.pairZ (.const _) .id))) hp.lifts)
    intro z
    by_cases near : Price 0 (z-Z.1)
    · exact ((hol_seed hs (Z := Z) (v := Z.2) (by rw [sub_self]; exact Price.zero) z).linear
        (starLinearEquiv K (A := KC)).toLinearMap).smul' (l z near)
    refine (Hol.const 0).congr ?_
    intro u hu
    have hz : seed Z u = 0 := by
      by_contra nz
      exact near (((High.price hu).mono hs).sub_symm.sub_trans (seed_price nz))
    simp [g,hz]
  apply bg.fourierZ.support
  have e (u) : KC.phase (-pairZ (Z.2-v) u) • g u = conj (seed Z u) • f u := by
    unfold g
    rw [smul_comm (conj _) _,smul_smul,← KC.phase_add,← neg_add,pairZ_sub_left,sub_add_cancel,
      smul_smul,map_mul,KC.conj_phase,neg_neg,← mul_assoc,← KC.phase_add,
      neg_add_cancel,KC.phase_zero,one_mul]
  simp only [fourierZ_apply,e]
  exact smul_ne_zero (fourierScale_pos X).ne' h

end

variable {z w : Sp} {Z W : Zond}

theorem slim_slow (hs : Scale s) (hx : SoftZ x) (sl : Slim s i x) (z) :
    Slow s x z (plane i z) := by
  refine hol_demod hs.lo hx ?_
  intro W ne near
  rw [← face] at ne
  rw [← sub_add_sub_cancel W.2 (plane i W.1), ← (free_plane i).sub]
  exact (sl _ ne).2.add (((free_plane i).price near.sub_symm).mono (neg_nonpos.mpr hs.lo))

theorem slim_primal (hx : SoftZ x) (sl : Slim s i x) (ne : x z ≠ 0) : Price (-p⋆) z := by
  obtain ⟨Z,h,p⟩ := eye_of_primal hx ne
  rw [← face] at h
  zprice [p,(sl _ h).1.fst,p_bounds.1]

theorem quarter_phase (α z) : quarter (phase α z) = phase α (quarter z) := quarter_spC _ _

theorem quarter_yaw (φ α z) : quarter (yaw φ α z) = yaw φ α (quarter z) := by
  simp only [yaw,spindle,quarter_phase,(orth_quarter).free.add,(orth_quarter).free.smul]

theorem plane_yaw (i φ α z) : plane i (yaw φ α z) = yaw φ α (plane i z) := by
  simp only [plane, quarter_yaw, (orth_yaw φ α).free.add, (orth_yaw φ α).free.smul]

theorem lon_quarter (φ) :
    lonSp (φ+K.pi) 0 = quarter (lonSp φ 0) := by
  rw [← spin_az_lonSp,spindle,K.cos_pi_div_two,K.sin_pi_div_two,zero_smul,zero_add,one_smul]

theorem pair_dot (z w : Sp) : pairZ z w = z ⬝ᵥ w := by simp [pairZ_pi,dotProduct]

theorem local_home (hs : Scale s) (hk : GoodK k) (hx : Home s i k x) (hz : x z ≠ 0) :
    (∃ φ α, Price (-s) (z - locus i k φ α)) ∧
    ∀ w, Price s (w-z) → Slow s x w (plane i z) := by
  obtain ⟨φ,α,h⟩ := (row_good hs i hk).tubeRules.local_momentum (fCost i hk) hx hz
  simp only [show (row i k).r = 1 from rfl, spin_one,
    show p⋆+s-p⋆ = s by ring, show p⋆-(p⋆+s) = -s by ring,
    ← pair_dot, lon_quarter, ← quarter_phase] at h
  have eq : (row i k).G φ / (row i k).F φ = beta i :=
    (div_eq_iff (F_pos i hk).ne').mpr (freq_eq i k).symm
  have c : Price (-s) (z - locus i k φ α) := h.1
  refine ⟨⟨φ,α,c⟩, fun w p => Slow.move (v := plane i (locus i k φ α)) ?_ ?_⟩
  · rw [eq] at h
    rw [plane,locus,orth_quarter.free.smul,smul_smul (beta i / 2),
      ← mul_assoc,div_mul_cancel₀ _ (by norm_num : (2:K) ≠ 0)]
    exact h.2 w p
  · rw [← (free_plane _).sub]
    exact (free_plane i).price c

theorem eye_home (hs : Scale s) (hk : GoodK k) (hx : Home s i k x) (hz : view x Z ≠ 0) :
    (∃ φ α, Price (-s) (Z.1 - locus i k φ α)) ∧ Price (-s) (defect i Z) ∧ Price (-p⋆) Z := by
  rw [face] at hz
  obtain ⟨z,ne,n⟩ := primal_of_eye hz
  obtain ⟨φ,α,c⟩ := (local_home hs hk hx ne).1
  have d : Price (-s) (Z.2 - plane i Z.1) := by
    refine eye_freq hs.lo hx.ess.1 hz (fun w pw => ?_)
    by_cases ex : ∃ u ∈ disc s w, x u ≠ 0
    · obtain ⟨u,p,nu⟩ := ex
      have q := High.price p
      refine Slow.move ((local_home hs hk hx nu).2 w q.sub_symm) ?_
      rw [← (free_plane _).sub]
      exact (free_plane _).price (((q.mono hs.lo).sub_trans pw).sub_symm.mono (neg_nonpos.mpr hs.lo))
    refine (Hol.const 0).congr ?_
    push Not at ex
    intro u p
    simp [ex u p]
  have m := (n.sub_symm.mono (neg_nonpos.mpr hs.lo)).sub_trans c
  have pc : Price (-p⋆) Z.1 := by
    zprice [locus_sub i hk φ α,locus_price i φ α,m,p_bounds.1,hs.lt]
  exact ⟨⟨φ,α,m⟩,d,⟨pc,by zprice [d,(free_plane i).price pc,hs.lt]⟩⟩

private theorem phase_bound {F : K → K} {d : K}
    (h : Hol (fun t => KC.phase (F t)) (disc s 0)) (df : HasDifZ F 0 1 d) :
    Price (-s) d := by
  have p := h.price_difZ_disc (p := 0) (fun t _ => by zprice []) mem_disc_self Price.one
  rw [df.phase.difZ] at p
  zprice [p]

theorem moment (hs : Scale s) (hz : Price (-p⋆) z) (hw : Price (-p⋆) w)
    (h : Slow s x z (plane i z)) {e} (ne : x z e ≠ 0) {m : K}
    (rot : ∀ t : K, x (t.cos • z + t.sin • w) e = KC.phase (t*m) * x z e) :
    Price (-(p⋆+s)) (m - pairZ (plane i z) w) := by
  let R (t : K) := t.cos • z + t.sin • w
  have ge : 0 ≤ p⋆+s := add_nonneg ((by norm_num : (0:ℝ) ≤ 0.999).trans p_bounds.1.le) hs.lo
  have g : Hol R (disc 0 0) :=
    ((hol_cos _).smul (.const _)).add ((hol_sin _).smul (.const _))
  have d : HasDifZ R 0 1 w := by
    simpa using ((HasDifZ.id (x := (0:K)) (v := 1)).cos.smul (.const z)).add
      (HasDifZ.id.sin.smul (.const w))
  have near : Set.MapsTo R (disc (p⋆+s) 0) (disc s z) := by
    intro t ht
    change High _ (t-0) at ht
    rw [sub_zero] at ht
    change High s (t.cos • z + t.sin • w - z)
    rw [add_sub_right_comm, show t.cos • z - z = (t.cos - 1) • z by rw [sub_smul,one_smul]]
    have hc : |t.cos-1| ≤ |t| := by simpa using K.abs_cos_sub_cos_le t 0
    zprice +sign [hz,hw,ht,hc,K.abs_sin_le_abs t]
  have a := hol_pi_iff.mp (h.comp (g.mono (fun _ t => High.mono t ge)) near) e
  apply phase_bound (F := fun t => t*m - pairZ (plane i z) (R t))
  · refine (a.mul (.const (x z e)⁻¹)).congr ?_
    intro t _
    change (KC.phase _ * x _ e) * _ = _
    unfold R
    rw [rot,← mul_assoc _ (KC.phase (t*m)),mul_assoc,mul_inv_cancel₀ ne,mul_one,
      ← KC.phase_add,neg_add_eq_sub]
  · have dm : HasDifZ (fun t => t*m) 0 1 m := by
      simpa using (HasDifZ.id (x := (0:K)) (v := 1)).mul (.const m)
    exact dm.sub (d.linear (pairZLinear (plane i z)))

theorem axial.rotate {m} (h : axial m x) (t z) :
    x (spin (KS3.az t) z) = KC.phase (t*m) • x z := by
  have e := congrFun (h t) (spin (KS3.az t) z)
  rw [Pi.smul_apply,rspin,spin_inv_spin] at e
  exact e.symm

theorem rotor_moment (hs : Scale s) (hx : SoftZ x) (sl : Slim s i x)
    (ne : x z ≠ 0) {m} (ax : axial m x) :
    Price (-(p⋆+s)) (m - beta i * erg z) := by
  obtain ⟨e,ne'⟩ := Function.ne_iff.mp ne
  have p := slim_primal hx sl ne
  have q := moment hs p (orth_quarter.free.price p) (slim_slow hs hx sl z)
    ne' (m := 2*m) fun t => by
      have e1 := congrFun (ax.rotate (2*t) z) e
      rw [spindle,mul_comm 2 t,mul_div_cancel_right₀ _ (by norm_num : (2:K) ≠ 0),mul_assoc] at e1
      exact e1
  rw [plane,pairZ_add_left,pairZ_smul_left,pair_quarter,mul_zero,zero_add,
    pairZ_smul_left,orth_quarter,pair_dot] at q
  unfold erg
  rw [show m - beta i * (z ⬝ᵥ z / 4) = (2*m-beta i / 2 * (z ⬝ᵥ z))/2 by ring]
  zprice [q]

abbrev iy := spC KC.I
abbrev iq := iy ∘ quarter

def tilt (z : Sp) := pairZ (iq z) z / 4

theorem orth_iy : KOrth iy := kOrth_spC (by simp)
theorem orth_iq : KOrth iq := orth_iy.comp orth_quarter

theorem phase_iy (t z) : phase t z = t.cos • z + t.sin • iy z := by
  have h : KC.phase t = t.cos + t.sin * KC.I := by ext <;> simp
  rw [phase_eq_spC,h,add_spC,mul_spC,ofK_spC,ofK_spC]

theorem skew_iy (z w) : pairZ (iy z) w = -pairZ z (iy w) := by
  simp [iy,pairZ_spIP,spIP_spC_left,spIP_spC_right]

theorem pair_iy (z) : pairZ (iy z) z = 0 := by
  rw [pair_dot,spC_I_dot,spIP_self,KC.ofK_im]

theorem tilt_moment (hs : Scale s) (hx : ess x) (sl : Slim s i x) (ne : x z ≠ 0) :
    Price (-(p⋆+s)) (tilt z) := by
  obtain ⟨e,ne'⟩ := Function.ne_iff.mp ne
  have p := slim_primal hx.1 sl ne
  have q := moment hs p (orth_iy.free.price p) (slim_slow hs hx.1 sl z)
    ne' (m := winding e) fun t => by rw [← phase_iy,hx.2,mul_comm _ t]
  have h : Price 0 (winding e) := by unfold winding; fin_cases e <;> simp <;> zprice []
  rw [plane,pairZ_add_left,pairZ_smul_left,pairZ_comm z,pair_iy,mul_zero,zero_add,
    pairZ_smul_left, ← neg_neg (pairZ (quarter z) _), ← skew_iy] at q
  change Price _ (pairZ (iy (quarter z)) z / 4)
  zprice [q,h,p_bounds.1,hs.lo,beta_price i]

def clip (v : K) := min 1 (max (-1) v)

theorem unit_pt (v) :
    ∃ g h : K, lonSp 0 v = arr4 g 0 0 h ∧ 2*g*h = clip v := by
  let g := K.sqrt ((1+K.sqrt (1-(clip v)^2))/2)
  have gp : 0 < g := K.sqrt_pos.mpr (div_pos
    (add_pos_of_pos_of_nonneg zero_lt_one (K.sqrt_nonneg _)) (by norm_num))
  exact ⟨g, clip v / (2*g), by simp [lonSp,g,clip],
    mul_div_cancel₀ _ (mul_pos (by norm_num) gp).ne'⟩

theorem iq_plane (g h) : iq (arr4 g 0 0 h) = arr4 h 0 0 g := by
  apply asSpin_injective
  rw [iq,iy,Function.comp_apply,asSpin_spC,spin_quarter]
  funext j; fin_cases j <;> ext <;> simp [asSpin]

def patch (E v : K) := polarPt 1 (E,0,v)

theorem patch_form (E v) : patch E v = (2*E.sqrt) • lonSp 0 v := by
  simp only [patch,polarPt,spin_one]

theorem patch_flat (E v E' v') : pairZ (quarter (patch E v)) (patch E' v') = 0 := by
  obtain ⟨_,_,h,_⟩ := unit_pt v
  obtain ⟨_,_,h',_⟩ := unit_pt v'
  rw [patch_form,patch_form,h,h',orth_quarter.free.smul,pairZ_smul_left,pairZ_smul_right]
  simp [quarter,pair_dot,dotProduct,Fin.sum_univ_four]

variable {E ν : K}
theorem patch_erg (hp : 0 < E) (ν) : erg (patch E ν) = E :=
  (erg_polarPt _ _).trans (max_eq_left hp.le)

theorem patch_tilt (hp : 0 < E) (ν) : tilt (patch E ν) = E * clip ν := by
  obtain ⟨g,h,q,r⟩ := unit_pt ν
  rw [tilt,patch_form,q,orth_iq.free.smul,pairZ_smul_left,pairZ_smul_right,iq_plane]
  simp [pair_dot,dotProduct,Fin.sum_univ_four]
  conv_rhs => rw [← r, ← K.sq_sqrt hp.le]
  ring

theorem clip_lt (h : |clip ν| < 1) : clip ν = ν := by
  obtain ⟨h₁,h₂⟩ := abs_lt.mp h
  have g : max (-1) ν < 1 := (min_lt_iff.mp h₂).resolve_left (lt_irrefl _)
  rw [clip,min_eq_right g.le] at *
  exact max_eq_right ((lt_max_iff.mp h₁).resolve_left (lt_irrefl _)).le

variable {n m : Y}

def pt (i : Side) (k : K) (n : Y) : Sp := patch (height i k n) (lat n)

theorem seam_eval (i k x e n) : seam i k x e n =
    KC.phase (- (line i).τ * height i k n) *
      (K.sqrt (4*K.pi*height i k n) • x (pt i k n) e) := rfl

theorem seam_ne {e} (ne : seam i k x e n ≠ 0) :
    x (pt i k n) ≠ 0 ∧ 0 < height i k n := by
  rw [seam_eval] at ne
  have h := right_ne_zero_of_mul ne
  exact ⟨fun hz => (right_ne_zero_of_smul h) (congrFun hz e),
    pos_of_mul_pos_right (K.sqrt_pos.mp
      ((K.sqrt_nonneg _).lt_of_ne (left_ne_zero_of_smul h).symm))
      (mul_pos (by norm_num) K.pi_pos).le⟩

theorem seam_support (hs : Scale s) (hk : GoodK k) (hx : ess x) (sl : Slim s i x)
    (ax : axial (freq i k) x) {e} (ne : seam i k x e n ≠ 0) : Price (-s) n := by
  obtain ⟨nz,p⟩ := seam_ne ne
  have a := rotor_moment hs hx.1 sl nz ax
  have d := tilt_moment hs hx sl nz
  rw [pt,patch_tilt p] at d
  rw [pt,patch_erg p,← freq_eq,← mul_sub] at a
  have pc : ExactPrice (-2*p⋆) (height i k n) := by
    zprice [hs.lt,fCost i hk,beta_price i,a]
  rw [clip_lt (by zprice +sign [pc,d,hs.lt])] at d
  rw [← normals_height i k n,normals_cost hk]
  constructor
  · zprice [beta_price i,a]
  · zprice [pc,d,fCost i hk]

/-- Polar regular regime. -/
structure Room (i : Side) (k : K) (n : Y) : Prop where
  pos : 0 < height i k n
  sz : ExactPrice (-2*p⋆) (height i k n)
  ph : High 0 (lat n)

theorem room (hs : Scale s) (hk : GoodK k) (p : Price (-s) n) (i) : Room i k n := by
  rw [← normals_height i k n,normals_cost hk] at p
  constructor <;> zprice +sign [hs.lt,fCost i hk,p.1,p.2,F_pos i hk]

theorem price_height (p : Price t (n-m)) (i k) :
    Price (t-p⋆) (height i k n-height i k m) := by
  rw [height,height,add_sub_add_right_eq_sub,← sub_div]
  have h : Price t (n 0-m 0) := p _
  zprice [plume_price,h]

theorem price_lat (p : Price t (n-m)) : Price (t+p⋆) (lat n-lat m) := by
  rw [lat,lat,← sub_mul]
  exact (show Price t (n 1-m 1) from p _).mul plume_price.price

namespace Room

variable (h : Room i k n)
include h

theorem shift (p : High (-p⋆) (m-n)) : Room i k m := by
  obtain ⟨_,q,t⟩ := p
  constructor <;> zprice +sign [h.pos,h.sz,h.ph,price_height t i k,price_lat t,q]

theorem move (p : Price 0 (m-n)) : Room i k m :=
  h.shift (by zprice [p,p_bounds.1])

theorem lt : |lat n| < 1 := by zprice +sign [h.ph]

theorem erg : erg (pt i k n) = height i k n := patch_erg h.pos _

theorem tilt : tilt (pt i k n) = height i k n * lat n := by
  obtain ⟨a,b⟩ := abs_lt.mp h.lt
  rw [pt,patch_tilt h.pos,clip,max_eq_right a.le,min_eq_right b.le]

theorem cap : ExactPrice 0 (1-(lat n)^2) := by zprice [h.ph]

omit h in
theorem price_lon (ν) : Price 0 (lonSp 0 ν) := by
  have e : knorm (lonSp 0 ν) ^ 2 = 1 := by rw [knorm_sq,pair_dot,dot_lonSp]
  rw [← price_knorm_iff]
  zprice [e]

theorem pt_price (g : Room i k m) (p : Price t (n-m)) :
    Price t (pt i k n - pt i k m) := by
  have diff : Price t ((height i k n).sqrt - (height i k m).sqrt) := by
    have eq := sq_sub_sq (height i k n).sqrt (height i k m).sqrt
    rw [K.sq_sqrt h.pos.le,K.sq_sqrt g.pos.le] at eq
    zprice +sign [eq,price_height p i k,h.sz,h.pos,g.sz,g.pos]
  have lon := price_sub_lonSp (φ := 0) (φ' := 0) h.lt h.cap
    (by rw [sub_self]; exact Price.zero) (price_lat p)
  rw [pt,pt,patch_form,patch_form,← sub_add_sub_cancel _
      ((2*(height i k n).sqrt) • lonSp 0 (lat m)),
    ← smul_sub,← sub_smul,← mul_sub]
  exact Price.add (by zprice [h.sz,h.pos,lon]) (by zprice [diff,price_lon (lat m)])

theorem inDisc (hs : 0 ≤ s) (p : m ∈ disc s n) : Room i k m :=
  h.move ((High.price p).mono hs)

theorem pt_disc (hs : 0 ≤ s) : Set.MapsTo (pt i k) (disc s n) (disc s (pt i k n)) := by
  intro m p
  have g := h.inDisc hs p
  obtain ⟨t,b,q⟩ := p
  exact ⟨t,b,g.pt_price h q⟩

theorem root (hs : -p⋆ ≤ s) {c : K} (p : ExactPrice 0 c) :
    Hol (fun m => K.sqrt (c*height i k m)) (disc s n) := by
  intro f a g
  have p0 (t) (ht : t ∈ delta) : ExactPrice (-2*p⋆) (c*height i k (f t)) := by
    zprice [p,(h.shift (High.mono (g ht) hs)).sz]
  have H : Hol (height i k) (disc s n) := (hol_base i k).fst
  exact ((Arc.const c).mul (H a g)).sqrt (p0 0 zero_mem_delta).low
    (fun t ht => (p0 t ht).price.sub (p0 0 zero_mem_delta).price)

theorem pt_hol (hs : -p⋆ ≤ s) : Hol (pt i k) (disc s n) := by
  have r := h.root hs (c := 1) (by zprice [])
  simp only [one_mul] at r
  rw [show pt i k = fun m => _ from funext fun m => patch_form _ _]
  refine ((Hol.const _).mul r).smul ?_
  intro f a g
  exact arc_lonSp (.const _) ((hol_base i k).snd.snd a g)
    (fun _ _ => by rw [sub_self]; exact High.zero)
    (fun _ ht => (h.shift (High.mono (g ht) hs)).lt) (fun _ ht => (h.shift (High.mono (g ht) hs)).cap)

theorem restrict (hs : 0 ≤ s) {ζ : Sp} (slow : Slow s x (pt i k n) ζ)
    {P : Y → K}
    (hp : Hol (fun m => KC.phase (pairZ ζ (pt i k m) -
        (line i).τ * height i k m - P m)) (disc s n)) (e) :
    Hol (fun m => KC.phase (-P m) * seam i k x e m) (disc s n) := by
  have hi : -p⋆ ≤ s := by linarith [p_bounds.1]
  have a := hol_pi_iff.mp (slow.comp (h.pt_hol hi) (h.pt_disc hs)) e
  refine (hp.mul ((h.root hi (c := 4*K.pi) ?_).smul a)).congr ?_
  · zprice []
  intro m _
  dsimp only [Pi.smul_apply]
  rw [seam_eval, smul_comm, smul_eq_mul, ← mul_assoc, ← KC.phase_add,
    ← mul_assoc (KC.phase (-_)), ← KC.phase_add]
  congr 2
  rw [neg_mul]; abel

end Room

theorem plane_error (h : Room i k n) (p : High 0 (m-n)) :
    High 0 (pairZ (plane i (pt i k n)) (pt i k m-pt i k n)
      - (line i).τ * (height i k m-height i k n)) := by
  have g := h.move p.price
  let z := pt i k n
  let d := pt i k m-z
  have q : High 0 d := h.pt_disc (s := 0) le_rfl p
  have f : pairZ (quarter z) d = 0 := by
    dsimp [d,z,pt]; rw [pairZ_sub_right,patch_flat,patch_flat,sub_zero]
  rw [plane,pairZ_add_left,pairZ_smul_left,pairZ_smul_left,f,mul_zero,add_zero,
    ← g.erg, ← h.erg]
  change High 0 (_ * pairZ z d - _ * (erg (pt i k m)-erg z))
  rw [show pt i k m = d+z from (sub_add_cancel _ _).symm]
  convert show High 0 (- (line i).τ * (pairZ d d / 4)) by zprice [tau_price i,q.price.pairZ_high q] using 1
  rw [erg_eq,erg_eq,pairZ_add_left,pairZ_add_right,pairZ_add_right,pairZ_comm d z]
  ring

theorem shawl_slim (hs : Scale s) (hk : GoodK k) (hx : ess x)
    (sl : Slim s i x) (ax : axial (freq i k) x) : Shawl s i k x := by
  refine ⟨home_seam hk hx ax (fun e => ⟨lifts_seam _ _ hx.1 _,
    fun _ => seam_support hs hk hx sl ax,?_⟩),ax⟩
  intro n
  by_cases r : Price (-s) n
  · have h := room hs hk r i
    have g := h.restrict hs.lo (slim_slow hs hx.1 sl _) (P := fun _ => 0)
    simp only [sub_zero,neg_zero,KC.phase_zero,one_mul] at g
    refine g ((hol_phase (pairZ (plane i (pt i k n)) (pt i k n) -
      (line i).τ * height i k n)).comp
        (((h.pt_hol (by linarith [hs.lo,p_bounds.1])).linear (pairZLinear _)).sub
          (.mul (.const _) ((hol_base i k).fst))) ?_) e
    intro m p
    change High _ (pairZ _ _ - _ * height i k m - (_ - _))
    rw [sub_sub_sub_comm,← pairZ_sub_right,← mul_sub]
    exact plane_error h (High.mono p hs.lo)
  · refine (Hol.const 0).congr ?_
    intro m p
    symm
    by_contra ne
    have q := seam_support hs hk hx sl ax ne
    apply r
    rw [← sub_sub_cancel m n]
    exact q.sub ((High.price p).mono (neg_le_self hs.lo))

end

/-!
## Common normals from yaw
-/

open WGeo Pack Mem ZoomCalc
open scoped ComplexConjugate

open KSpin WGeo.PoseTheory
open WGeo.Prime (pose)
open WGeo.Pose (beta f)
open scoped FastAdd
local notation "p⋆" => (1-a₀)

set_option linter.unusedSectionVars false
variable [Request] [Design] [Book] [Block] [Loom] [Prime] [Through]
variable [PoseTheory] [PrimeLaws]

variable [GenericTheory] [IntegrationTheory] [ElemTheory] [ArcTheory]
  [LinChangeTheory] [KIPTheory] [RotateTheory] [PhaseTheory]

variable [Kinematics] [TubeTheory] [PolarTheory]
open WGeo.Prime (stem)
open WGeo.Pose (omega clr)
variable {i j : Side} {s t r : ℝ} {k L : K} {b : Bool} {x y u v : Rad}

variable {a d : Y → KC} {A D : Chords}

variable [FourierTheory] {n m : Y} {φ α : K} {z w : Sp}

theorem erg_yaw (φ α z) : erg (yaw φ α z) = erg z := by
  rw [erg_eq,erg_eq,orth_yaw]

theorem iy_yaw (φ α z) : iy (yaw φ α z) = yaw φ α (iy z) := by
  simp only [yaw,iy,spin_spC,phase_eq_spC,← mul_spC]
  rw [mul_comm]

theorem tilt_yaw (φ α z) : tilt (yaw φ α z) = tilt z := by
  simp only [tilt,iq,Function.comp_apply,quarter_yaw,iy_yaw]
  rw [orth_yaw]

namespace Room

variable (h : Room i k n)
include h

theorem price : ExactPrice (-p⋆) (pt i k n) := by
  have e : knorm (pt i k n)^2 = 4 * height i k n := by
    rw [knorm_sq,← h.erg,erg_eq]; ring
  refine ⟨price_knorm_iff.mp ?_,low_knorm_iff.mp ?_⟩ <;> zprice [e,h.sz]

theorem tilt_small : High (-2*p⋆) (Frame.tilt (pt i k n)) := by
  rw [h.tilt]; zprice [h.sz,h.ph]

omit h in
private theorem quad {J : Sp → Sp} (j : KOrth J)
    (p : Price (-p⋆) z) (q : Price (-p⋆) w) (d : Price 0 (z-w)) :
    Price (-p⋆) (pairZ (J z) z / 4 - pairZ (J w) w / 4) := by
  rw [← sub_div,← sub_add_sub_cancel _ (pairZ (J w) z),← pairZ_sub_left,
    ← j.free.sub,← pairZ_sub_right]
  zprice [(j.free.price d).pairZ p,(j.free.price q).pairZ d]

theorem near (g : Room i k m) (d : Price 0 (pt i k m - yaw φ α (pt i k n))) :
    Price 0 (m-n) := by
  have p := g.price.price
  have q := (orth_yaw φ α).free.price h.price.price
  have a : Price (-p⋆) (height i k m-height i k n) := by
    rw [← g.erg,← h.erg,← erg_yaw φ α (pt i k n),erg_eq,erg_eq]
    exact quad (J := id) (fun _ _ => rfl) p q d
  have b : Price (-p⋆) (Frame.tilt (pt i k m)-Frame.tilt (pt i k n)) := by
    rw [← tilt_yaw φ α (pt i k n)]
    exact quad orth_iq p q d
  rw [g.tilt,h.tilt,← sub_add_sub_cancel _ (height i k n * lat m),
    ← sub_mul,← mul_sub,lat,lat,← sub_mul] at b
  refine price_y.mpr ⟨?_, ?_⟩
  · rw [height,height,add_sub_add_right_eq_sub,← sub_div] at a
    rw [Pi.sub_apply]; zprice [a,plume_price]
  · have c := g.ph; unfold lat at c
    rw [Pi.sub_apply]; zprice [a,b,c,h.sz,plume_price]

end Room

theorem yaw_diff (φ α z) :
    yaw φ α z - z =
      spC (KC.phase α * K.cos (φ/2) - 1) z +
      spC (KC.phase α * K.sin (φ/2)) (quarter z) := by
  rw [yaw,spindle,phase_eq_spC,spC_add,sub_eq_add_neg _ (1:KC),
    add_spC,mul_spC,mul_spC,ofK_spC,ofK_spC,neg_spC,one_spC]
  abel

private theorem limited (sz : ExactPrice (-2*p⋆) (erg z)) (pz : Price (-p⋆) z)
    (h : High (-2*p⋆) (tilt z)) {a b : KC} (d : Price 0 (spC a z + spC b (quarter z))) :
    Price p⋆ a ∧ Price p⋆ b := by
  have s : ExactPrice (-2*p⋆) (spIP z z) := by
    rw [spIP_self]
    unfold erg at sz
    zprice [sz]
  have q : High (-2*p⋆) (spIP (quarter z) z) := by
    rw [tilt,pair_dot,iq,iy,Function.comp_apply,spC_I_dot] at h
    have r : (spIP (quarter z) z).re = 0 := by rw [← pairZ_spIP,pairZ_comm,pair_quarter]
    zprice [h,r]
  have u := free_spIP.price pz d
  have v := free_spIP.price (orth_quarter.free.price pz) d
  rw [spIP_add_right,spIP_spC_right,spIP_spC_right] at u v
  rw [quarter_skew z (quarter z),quarter_twice,spIP_neg_right,neg_neg] at v
  rw [← conj_spIP (quarter z) z] at u
  constructor <;> zprice [u,v,s,q]

theorem Room.limit (h : Room i k n) (d : Price 0 (yaw φ α (pt i k n)-pt i k n))
    (p : Price (-p⋆) z) : Price 0 (yaw φ α z - z) := by
  rw [yaw_diff] at d ⊢
  obtain ⟨a,b⟩ := limited (by rw [h.erg]; exact h.sz) h.price.price h.tilt_small d
  simpa using (free_spC.price a p).add (free_spC.price b (orth_quarter.free.price p))

def Brush (Z W : Zond) := ∃ φ α, Price 0 (Z.1-yaw φ α W.1) ∧ Price 0 (Z.2-yaw φ α W.2)

variable {Z W V : Zond}

theorem Brush.near (h : Price 0 (Z-W)) : Brush Z W :=
  ⟨0,0,by rw [yaw_zero]; exact h.fst,by rw [yaw_zero]; exact h.snd⟩

theorem Brush.trans (h : Brush Z W) (d : Brush W V) : Brush Z V := by
  obtain ⟨φ,α,a,b⟩ := h
  obtain ⟨ψ,θ,c,e⟩ := d
  have g := (orth_yaw φ α).free
  refine ⟨φ+ψ,α+θ,?_,?_⟩
  · rw [yaw_add]; exact a.sub_trans (by rw [← g.sub]; exact g.price c)
  · rw [yaw_add]; exact b.sub_trans (by rw [← g.sub]; exact g.price e)

theorem Brush.symm (h : Brush Z W) : Brush W Z := by
  obtain ⟨φ,α,a,b⟩ := h
  have g := (orth_yaw (-φ) (-α)).free
  have p := g.price a.sub_symm
  have q := g.price b.sub_symm
  rw [g.sub,yaw_erase] at p q
  exact ⟨_,_,p,q⟩

private theorem dual_y (L : Y →ₗ[K] K) : ∃ v, ∀ n, pairZ v n = L n := by
  refine ⟨arr2 (L (arr2 1 0)) (L (arr2 0 1)), fun n => ?_⟩
  have h : n 0 • arr2 (1:K) 0 + n 1 • arr2 (0:K) 1 = n := by
    funext e; fin_cases e <;> simp
  conv_rhs => rw [← h,map_add,map_smul,map_smul]
  simp [pairZ_pi,Fin.sum_univ_two,mul_comm]

def pullPhase (i k z m) := pairZ z (pt i k m) - (line i).τ * height i k m

theorem Room.slope (h : Room i k n) (p : Price (-p⋆) z) :
    ∃ v : Y, ∀ m, Price 0 (m-n) →
      Hol (fun l => KC.phase (pullPhase i k z l - pairZ v l)) (disc 0 m) := by
  let F := pullPhase i k z
  have a : Hol F (disc (-p⋆) n) := ((h.pt_hol le_rfl).linear (pairZLinear z)).sub
    (.mul (.const _) ((hol_base i k).fst))
  have q : ∀ l ∈ disc (-p⋆) n, Price (-2*p⋆) (F l) := by
    intro l pl
    have g := h.shift pl
    unfold F pullPhase
    zprice [p.pairZ g.price.price,g.sz,tau_price i]
  have t : HolAt F n := ⟨_,a⟩
  obtain ⟨v,r⟩ := dual_y t.difZLinear
  refine ⟨v, fun m d => ?_⟩
  have near : m ∈ disc (-p⋆) n := d.high (by linarith [p_bounds.1])
  have sub : disc 0 m ⊆ disc (-p⋆) n :=
    fun _ e => (High.mono e (by linarith [p_bounds.1] : -p⋆ ≤ 0)).sub_trans near
  refine (hol_phase (F m-pairZ v m)).comp
    ((a.mono sub).sub (Hol.id.linear (pairZLinear v))) ?_
  intro l hl
  change High 0 (F l - pairZ v l - _)
  rw [sub_sub_sub_comm,← pairZ_sub_right,r]
  obtain ⟨u,b,c⟩ := hl
  exact (a.price_secant_disc q near (sub ⟨u,b,c⟩) b.le d c).high (by linarith)

/-- A shawl with coherent support near a specified yaw orbit. -/
structure Perched (i : Side) (k : K) (Z : Zond) (x : Rad) : Prop where
  home : Home 0.95 i k x
  brush : ∀ W, eye x W ≠ 0 → Brush W Z

theorem Perched.move (h : Perched i k Z x) (d : Brush Z W) : Perched i k W x :=
  ⟨h.home,fun _ ne => (h.brush _ ne).trans d⟩

theorem perch_here (hk : GoodK k) (h : Perched i k Z x) {e} (ne : seam i k x e n ≠ 0) :
    Room i k n ∧ ∃ z, Brush (pt i k n,z) Z ∧ Price (-p⋆) z := by
  refine ⟨room Scale.top hk ((seam_band hk h.home e).support _ ne) _,?_⟩
  obtain ⟨W,a,b⟩ := eye_of_primal h.home.ess.1 (seam_ne ne).1
  have c : Price 0 ((pt i k n,W.2)-W) :=
    ⟨b,by change Price _ (W.2-W.2); rw [sub_self]; exact Price.zero⟩
  exact ⟨_, (Brush.near c).trans (h.brush _ a),
    (eye_home Scale.top hk h.home (Z := W) (by rwa [face])).2.2.snd⟩

theorem perch_center (hk : GoodK k) (g : Room i k n) (p : Price (-p⋆) z) :
    ∃ v : Y, ∀ {x}, Perched i k (pt i k n,z) x → ∀ e P, eye (seam i k x e) P ≠ 0 →
      Price 0 (P-(n,v)) := by
  obtain ⟨v,r⟩ := g.slope p
  refine ⟨v,?_⟩
  intro x h e P ne
  have q : Price 0 (P.1 - n) := by
    obtain ⟨m,a,b⟩ := primal_of_eye ne
    obtain ⟨g',w,⟨φ,α,c,_⟩,_⟩ := perch_here hk h a
    exact b.sub_symm.sub_trans (g.near g' c)
  refine ⟨q,?_⟩
  change Price 0 (P.2-v)
  rw [← neg_zero]
  refine eye_freq le_rfl (seam_band hk h.home e).softZ ne (fun m d => ?_)
  have a := d.sub_trans q
  have b := g.move a
  refine b.restrict le_rfl ?_ (P := pairZ v) (r _ a) e
  refine hol_demod le_rfl h.home.ess.1 ?_
  intro W nW near
  obtain ⟨φ,α,c,d⟩ := h.brush W nW
  have j := (near.sub_trans c).sub_symm.sub_trans (b.pt_price g a)
  rw [neg_zero]
  exact d.sub_trans (g.limit j p)

theorem perch_close (hk : GoodK k) (hx : Perched i k Z x) (hy : Perched i k Z y)
    {e f P Q} (a : eye (seam i k x e) P ≠ 0) (d : eye (seam i k y f) Q ≠ 0) :
    Price 0 (P-Q) := by
  obtain ⟨n,r,_⟩ := primal_of_eye a
  obtain ⟨g,z,b,p⟩ := perch_here hk hx r
  obtain ⟨v,h⟩ := perch_center hk g p
  exact (h (hx.move b.symm) _ _ a).sub_trans (h (hy.move b.symm) _ _ d).sub_symm

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.WStable.Fan.Frame
