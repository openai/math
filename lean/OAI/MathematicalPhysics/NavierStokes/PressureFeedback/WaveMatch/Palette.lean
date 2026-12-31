module

public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.WaveMatch.LoadingInCellCoordinates
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.WaveMatch.LinearSaturation
public import OAI.Analysis.AsymptoticField.NearlyInternalMeasure.IBP

/-!
# Thread generation by packets

* Envelopes (real): width `R.r` plus leaf continuation. Closed under
  averages by Tail motion, also strict shifts of size < `R.r` by Taylor.
* Lattice per cell of allowed phases. Real generators: envelopes and
  envelopes times the real part of a packet undulating on a single phase.
  Products land in the linear saturation.
* Fast packets: average at a short scale tested using shifts, average at a
  longer scale vanishes by nonstationary phase.
  Thus the saturation is a thread.
-/

open OAI.Analysis.AsymptoticField.AnalyticDisc
open OAI.Analysis.AsymptoticField.NearlyInternalMeasure
open OAI.Analysis.AsymptoticField.PlanarIsometry OAI.Analysis.AsymptoticField.SpatialIntegral
open OAI.MathematicalPhysics.NavierStokes.VorticityPreparation
open scoped OAI.Analysis.AsymptoticField.Hyperfinite OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace PressureFeedback.WaveMatch

open LaunchDepth Analysis.AsymptoticField Asymptotic.Wind Set Filter Function
open scoped Topology FastCol

variable [Scale]

variable {R : Room} {f g : AsymptoticVector3 → 𝓡} {r s : ℝ}

/-! ## Envelopes -/

lemma width_mul (hf : LaunchDepth.HasWidth f r) (hg : LaunchDepth.HasWidth g r) :
    LaunchDepth.HasWidth (fun p => f p * g p) r := by
  obtain ⟨h, M, hf⟩ := hf
  obtain ⟨k, N, hg⟩ := hg
  exact ⟨h.mul k, M * N, fun _ hp _ hv => (hf hp hv).mul (hg hp hv)⟩

lemma width_mono (hf : LaunchDepth.HasWidth f r) (le : s ≤ r) : LaunchDepth.HasWidth f s := by
  obtain ⟨h, M, hf⟩ := hf
  exact ⟨h, M, fun _ hp _ hv => hf hp (le_trans hv le)⟩

/-- Envelope for modulating arbitrary packets. -/
structure Env (R : Room) (f : AsymptoticVector3 → 𝓡) : Prop where
  width : LaunchDepth.HasWidth f R.r
  leaf : R.leaf.On f

namespace Env

variable {v : AsymptoticVector3}

lemma slow (hf : LaunchDepth.HasWidth f 1) : Env R f :=
  ⟨width_mono hf R.r1, Polar.on_slow R.leaf hf⟩

lemma const (c) : Env R (fun _ => c) :=
  slow ⟨NearlyInternalOn.const c, ‖c‖, fun _ _ _ _ => BDisc.const c⟩

lemma mul (hf : Env R f) (hg : Env R g) : Env R (fun p => f p * g p) :=
  ⟨width_mul hf.width hg.width, fun p => (hf.leaf p).mul (hg.leaf p)⟩

lemma pane (hf : Env R f) (w : Pane) : Env R (w.avg f) ∧ w.Wide f := by
  obtain ⟨n, _, d⟩ := hf.width
  obtain ⟨hl, hd⟩ := Polar.average_leaf R.leaf n
    (fun _ => d.norm_le (.univ_norm R.rp) trivial) hf.leaf
    w.ne w.small w.side w.window
  exact ⟨⟨w.avg_width hf.width R.r1, hl⟩, fun p _ hv => (hd (mem_univ p) hv).disc⟩

lemma derivative (hf : Env R f) (hv : ‖v‖ ≤ R.r) : Env R (dirDerivWithin univ v f) := by
  refine ⟨?_, Polar.on_dirDerivWithin R.leaf R.rp hf.width hf.leaf v⟩
  obtain ⟨h, M, d⟩ := hf.width
  unfold dirDerivWithin
  simp only [fderivWithin_univ]
  exact ⟨d.ni_fderiv_apply (.univ_norm R.rp) h hv, M, d.fderiv_apply (.univ_norm R.rp) hv⟩

private lemma coeff (hf : Env R f) (hv : ‖v‖ ≤ R.r) (n) :
    (Polar.makeThread R.leaf).has (fun p => dcoeff (fun t : 𝓡 => f (p + t • v)) n) := by
  induction n generalizing f with
  | zero => simp only [dcoeff_zero, zero_smul, add_zero]; exact hf.leaf
  | succ n ih =>
    let S := (Polar.makeThread R.leaf).shade
    apply S.congr (S.const_mul ((n + 1 : 𝓡)⁻¹) (ih (hf.derivative hv)))
    intro p
    obtain ⟨_, d⟩ := hf.width.2
    exact ((d (mem_univ p) hv).dcoeff_line
      (fun x => d.differentiableAt (.univ_norm R.rp) (mem_univ x)) n).symm

lemma shift (hf : Env R f) (hv : ‖v‖ < R.r) : Env R (fun p => f (p + v)) := by
  obtain ⟨h, M, d⟩ := hf.width
  refine ⟨⟨by fun_prop, M, ?_⟩, ?_⟩
  · intro p _ w hw
    simp_rw [add_right_comm p _ v]
    exact d trivial hw
  · obtain ⟨a, w, e, ha, hw⟩ := NormSurj.normalize 𝓡 R.rp v
    rw [e]
    exact (Polar.makeThread R.leaf).shade.of_dcoeff
      (fun p => d (mem_univ p) hw) (hf.coeff hw) (ha.trans_lt ((div_lt_one R.rp).mpr hv))

end Env

variable {M F : ℝ} {C D : Cell R} {ψ φ : AsymptoticVector3 → 𝓡} {a b : AsymptoticVector3 → 𝓒}

lemma width_cre {f : AsymptoticVector3 → 𝓒}
    (hf : NearlyInternal f ∧ ∃ A, DiscMap 𝓡 univ {v | ‖v‖ ≤ r} f A) :
    LaunchDepth.HasWidth (fun p => cre (f p)) r := by
  obtain ⟨h, A, d⟩ := hf
  exact ⟨h.cre, ‖cre‖ * A, fun _ hp _ hv => (d hp hv).map cre⟩

lemma Cell.Velvet.envelope (ha : C.Velvet a) : Env R (fun p => cre (C.fold a p)) :=
  ⟨width_cre ha.width, fun p => (ha.leaf p).map cre⟩

/-! ## Rails and generators -/

/-- Acceptable lattice of modulations on a cell:
closed under + and −; each phase slow or fast. `M` is a uniform
ceiling for all horizontal frequencies of the latter type. -/
def Cell.Good (C : Cell R) (M : ℝ) (Z : Set (AsymptoticVector3 → 𝓡)) : Prop :=
  (∀ ψ ∈ Z, ∀ φ ∈ Z, ψ + φ ∈ Z) ∧ (∀ ψ ∈ Z, -ψ ∈ Z) ∧
  ∀ ψ ∈ Z, C.PitchBound ψ R.H (R.d ^ 2) ∨ ∃ F ≤ M, C.Fast ψ F

/-- A choice of compatible modulations at each cell. -/
structure Rails (R : Room) (M : ℝ) where
  Z : Cell R → Set (AsymptoticVector3 → 𝓡)
  good (C : Cell R) : C.Good M (Z C)

def Room.width (R : Room) (M : ℝ) := (R.d * max R.H M)⁻¹

lemma Room.width_pos (R : Room) (M) : 0 < R.width M :=
  inv_pos.mpr (mul_pos R.dpos (R.Hpos.trans_le (le_max_left ..)))

lemma Room.width_le (R : Room) (M) : R.width M ≤ R.r :=
  inv_anti₀ (mul_pos R.dpos R.Hpos)
    (mul_le_mul_of_nonneg_left (le_max_left ..) R.dpos.le)

lemma Cell.Fast.cost (h : C.Fast ψ F) (le : F ≤ M) :
    R.width M ≤ (R.d * F)⁻¹ :=
  inv_anti₀ (mul_pos R.dpos (R.Hpos.trans h.high))
    (mul_le_mul_of_nonneg_left (le.trans (le_max_right ..)) R.dpos.le)

namespace Rails

/-- Envelopes and products of an envelope with the real part of a fast packet. -/
inductive Gen (L : Rails R M) : Palette
| env {f : _} : Env R f → Gen L f
| fast {f : _} {C : Cell R} {ψ : _} {a : _} {F : _} :
    Env R f → ψ ∈ L.Z C → C.Velvet a → F ≤ M → C.Fast ψ F →
    Gen L (fun p => f p * cre (C.packet ψ a p))

abbrev sat (L : Rails R M) := Sat L.Gen

variable (L : Rails R M)

lemma env (hf : Env R f) : L.sat f :=
  .gen (.env hf)

lemma const (c) : L.sat (fun _ => c) := L.env (Env.const c)

lemma packet (hf : Env R f) (h : ψ ∈ L.Z C) (v : C.Velvet a) :
    L.Gen (fun p => f p * cre (C.packet ψ a p)) := by
  rcases (L.good C).2.2 _ h with s | ⟨_, le, s⟩
  · exact .env (hf.mul (Cell.slow s v).envelope)
  · exact .fast hf h v le s

/-- Real part of any packet is admitted. -/
lemma play (h : ψ ∈ L.Z C) (v : C.Velvet a) :
    L.sat (fun p => cre (C.packet ψ a p)) :=
  (Sat.gen (L.packet (Env.const 1) h v)).congr fun _ => one_mul _

-- Multiply before taking real parts, and handle different cells by disjointness.
lemma play_times (hf : Env R f) (s : ψ ∈ L.Z C) (t : φ ∈ L.Z D)
    (u : C.Velvet a) (v : D.Velvet b) :
    L.sat (fun p => f p * cre (C.packet ψ a p * D.packet φ b p)) := by
  by_cases e : C = D
  · subst D
    simp_rw [Cell.times]
    exact Sat.gen (L.packet hf ((L.good _).1 _ s _ t) (u.times v.ni v.rig))
  refine (L.const 0).congr fun p => ?_
  by_cases hp : p ∈ C.spindle
  · have no : p ∉ D.spindle := fun h => e (Cell.eq_spindle hp h)
    simp [Cell.pzero no]
  · simp [Cell.pzero hp]

private lemma mul_cre (x y : 𝓒) (a b : 𝓡) :
    (2⁻¹ * (a * b)) * cre (x * y) + (2⁻¹ * (a * b)) * cre (x * star y) =
      (a * cre x) * (b * cre y) := by
  rw [cre_mul, cre_mul, cre_star, cim_star]
  ring

lemma mul_gen (hf : L.Gen f) (hg : L.Gen g) :
    L.sat (fun p => f p * g p) := by
  cases hf <;> cases hg
  · exact L.env (Env.mul ‹_› ‹_›)
  · rename_i hf _ _ _ _ _ hg t v _ _
    exact (Sat.gen (L.packet (hf.mul hg) t v)).congr fun _ => mul_assoc ..
  · rename_i hf s u _ _ hg
    exact (Sat.gen (L.packet (hf.mul hg) s u)).congr fun _ => mul_right_comm ..
  rename_i hf s u _ _ _ D _ _ _ hg t v _ _
  have h := (Env.const 2⁻¹).mul (hf.mul hg)
  refine ((L.play_times h s t u v).add
    (L.play_times h s ((L.good D).2.1 _ t) u v.star)).congr fun _ => ?_
  rw [← Cell.star_packet, mul_cre]

lemma base : Base L.Gen (R.width M) where
  pos := R.width_pos M
  width hf := by
    cases hf with
    | env hf => exact width_mono hf.width (R.width_le _)
    | fast hf _ v le k =>
      exact width_mul (width_mono hf.width (R.width_le _))
        (width_mono (width_cre (k.width v)) (k.cost le))
  const c := .env (Env.const c)
  mul := L.mul_gen

lemma slide (hf : Env R f) (s : ψ ∈ L.Z C) (u : C.Velvet a) (k : C.Fast ψ F)
    {v : AsymptoticVector3} (hv : ‖v‖ ≤ (R.d * F)⁻¹) :
    L.sat (fun p => f (p + v) * cre (C.packet ψ a (p + v))) := by
  obtain ⟨_, hb, e⟩ := k.shift u hv
  exact (Sat.gen (L.packet (hf.shift (hv.trans_lt k.gap)) s hb)).congr
    fun p => by rw [← e]

end Rails

/-! ## Silencing fast packets under a wide horizontal average

On the 2D window integration domain, composing with the beam
`d ↦ p + mk3 (w.r • d) w.s`. Average a modulated complex
amplitude of width `r`, carrier cost `N`, across the window.
Test integration by parts in directions corresponding to physical
horizontal steps of size `s ≤ min r ‖w.r‖`. Then the phase budget
is `N*s`; if this exceeds 1, we get exact zero.
-/

namespace Pane

variable (w : Pane)

abbrev Square := 𝓡 × 𝓡

def pair : Square →L[𝓡] AsymptoticVector2 :=
  (ContinuousLinearEquiv.finTwoArrow 𝓡 𝓡).symm

def axis (z : 𝓡) : Fin 2 → Square := ![(z, 0), (0, z)]

lemma pair_axis (z i) : pair (axis z i) = z • asymptoticUnitVec i := by
  ext j
  change ![(axis z i).1, (axis z i).2] j = _
  fin_cases i <;> fin_cases j <;> simp [axis, asymptoticUnitVec]

/-- Window beam, writing `p` for the point **after** vertical displacement. -/
def ray : Square →L[𝓡] AsymptoticVector3 := inj2.comp (w.r • pair)

def beam (p : AsymptoticVector3) (y : Square) := p + w.ray y

lemma ray_axis (z i) :
    w.ray (axis (z / w.r) i) = inj2 (z • asymptoticUnitVec i) := by
  change inj2 (w.r • pair _) = _
  rw [pair_axis, smul_smul, mul_div_cancel₀ z w.ne]

lemma beam_regular (p) : Regular (w.beam p) :=
  (RegularOn.const _).add (RegularOn.id.clm w.ray)

lemma ray_maps (z) : MapsTo w.ray (range (axis (z / w.r))) {v | ‖v‖ ≤ ‖z‖} := by
  rintro _ ⟨i, rfl⟩
  rw [mem_ofPred_eq, w.ray_axis, norm_inj2, norm_smul]
  rw [norm_asymptoticUnitVec, mul_one]

lemma dirDerivWithin_beam (hf : Regular f) (z i p y) :
    dirDerivWithin univ (axis (z / w.r) i) (fun x => f (w.beam p x)) y =
      z * hor (cgrad univ f (w.beam p y)) i := by
  have d v : dirDerivWithin univ v (w.beam p) y = w.ray v := by
    unfold beam
    rw [dirDerivWithin_const_add, RegularOn.id.gcdr.dirDerivWithin_clm, dirDerivWithin_id_univ]
  rw [hf.gcdr.dirDerivWithin_comp (w.beam_regular p).gcdr (mapsTo_univ ..), d,
    w.ray_axis, Cell.hor_dir]
  simp [asymptoticUnitVec]

def ball : Set Square := {y | ‖pair y‖ ≤ 1}

lemma free (I : CIvl) (hl : 1 < ‖I.lo‖) (hu : 1 < ‖I.hi‖) (z i) :
    (I.vol.prod I.vol).FreeDir ball (axis z i) := by
  have t : I.vol.FreeDir {x | ‖x‖ ≤ 1} z :=
    CMeasure.FreeDir.interval hl.not_ge hu.not_ge
  fin_cases i
  · exact t.left fun x hx => (norm_le_pi_norm (pair x) 0).trans hx
  · exact t.right fun x hx => (norm_le_pi_norm (pair x) 1).trans hx

lemma weight_regular (d : AsymptoticVector2) : Regular (fun y => w.k (d, pair y)) :=
  (w.window.disc.regOn (DiscRegion.univ_norm zero_lt_one) w.window.ni).comp
    ((RegularOn.const d).prod (RegularOn.id.clm pair)) (mapsTo_univ ..)

lemma weight_jet (d : AsymptoticVector2) {z : 𝓡} (hz : ‖z‖ ≤ ‖w.r‖) (y) :
    JetBound (range (axis (z / w.r))) (fun y => w.k (d, pair y)) y w.B := by
  let L := (ContinuousLinearMap.inr 𝓡 AsymptoticVector2 AsymptoticVector2).comp pair
  have m : MapsTo L (range (axis (z / w.r))) {v | ‖v‖ ≤ 1} := by
    rintro _ ⟨i, rfl⟩
    change ‖((0 : AsymptoticVector2), pair _)‖ ≤ 1
    rw [Prod.norm_def, norm_zero, pair_axis, norm_smul, norm_asymptoticUnitVec, mul_one, norm_div]
    exact max_le zero_le_one (div_le_one_of_le₀ hz (norm_nonneg _))
  have e x : (d, pair x) = (d, 0) + L x := by ext <;> simp [L]
  simp_rw [e]
  exact JetBound.comp_affine _ _
    (w.window.disc.cjet (DiscRegion.univ_norm zero_lt_one) w.window.ni trivial) m

def face (a : AsymptoticVector3 → 𝓒) d p y :=
  w.k (d, pair y) • a (w.beam p y)

variable {N A : ℝ} {S : Set AsymptoticVector3}

lemma face_source {d p y} (hy : w.face a d p y ≠ 0) : w.beam p y ∈ support a :=
  fun h => hy (by rw [face, h, smul_zero])

/-- IBP applied on the square. All tests are at the chosen physical step
size `s`; amplitudes have bounded jets there (uniform in derivative order),
carrier phase satisfies a horizontal frequency lower bound matching
the jet budget for its variation. -/
lemma dead (I : CIvl) (hl : 1 < ‖I.lo‖) (hu : 1 < ‖I.hi‖)
    (n : NearlyInternal a) (j : DiscMap 𝓡 univ {v | ‖v‖ ≤ r} a A)
    (carrier : Cell.Carrier r N S ψ) (supp : support a ⊆ S)
    (size : s ∈ Ioc 0 r) (side : s ≤ ‖w.r‖) (large : 1 < N * s)
    (d p) :
    (I.vol.prod I.vol).intC (fun y => w.face a d p y * wave (ψ (w.beam p y))) = 0 := by
  obtain ⟨z, rfl⟩ := NormSurj.exists_eq (K := 𝓡) size.1
  have rp := size.1.trans_le size.2
  have reg : Regular (fun y => ψ (w.beam p y)) :=
    carrier.reg.comp (w.beam_regular p) (mapsTo_univ ..)
  have amp : Regular (w.face a d p) := (w.weight_regular d).smul
    ((j.regOn (DiscRegion.univ_norm rp) n).comp (w.beam_regular p) (mapsTo_univ ..))
  have closed : IsClosed ball := isClosed_le pair.continuous.norm continuous_const
  by_contra ne
  suffices h : ∃ y, w.face a d p y ≠ 0 ∧ ∀ i,
      ‖dirDerivWithin univ (axis (z / w.r) i) (fun y => ψ (w.beam p y)) y‖ < N * ‖z‖ by
    obtain ⟨y, hy, dy⟩ := h
    have low := carrier.lower (supp (w.face_source hy))
    have Np : 0 < N := pos_of_mul_pos_left (zero_lt_one.trans large) size.1.le
    apply low.not_gt
    rw [pi_norm_lt_iff Np]
    intro i
    apply lt_of_mul_lt_mul_left (a := ‖z‖) _ size.1.le
    have h := dy i
    rw [w.dirDerivWithin_beam carrier.reg, norm_mul, mul_comm N] at h
    exact h
  refine CMeasure.stationary (A := w.B * A)
    reg amp closed (free I hl hu (z / w.r)) ?_ ?_ large ?_ ne
  · intro y hy
    change ‖pair y‖ ≤ 1
    by_contra! big
    exact hy (by rw [face, w.window.cut _ _ big, zero_smul])
  · intro y _
    exact (w.weight_jet d side y).smul
      (JetBound.comp_affine p w.ray (j.cjet (DiscRegion.univ_norm rp) n trivial)
        (fun _ h => le_trans (w.ray_maps z h) size.2))
  · intro y hy i j
    have c := carrier.jet (supp (w.face_source hy)) _ size
    have h := (c.comp_affine (x := y) p w.ray (w.ray_maps z)).cd (mem_range_self j)
    have eq v c : dirDerivWithin univ v (fun x => ψ (p + w.ray x) - c) =
        dirDerivWithin univ v (fun x => ψ (w.beam p x)) :=
      funext fun _ => dirDerivWithin_sub_const _ _ _
    rw [eq] at h
    exact h.cd (mem_range_self i)

lemma square_cube {t} (ht : 0 ≤ t) {g : AsymptoticVector2 → 𝓡} (n : NearlyInternal g) :
    let I : CIvl := ⟨-t, t, neg_le_self ht⟩
    cubeIntegral t g = (I.vol.prod I.vol).intR (fun y => g (pair y)) := by
  intro I
  have h : NearlyInternalOn (fun y => g (pair y)) (I.set ×ˢ I.set) :=
    n.after ((RegularOn.id.clm pair).ni)
  have k : NearlyInternalOn (fun x => I.vol.intR (fun y => g (pair (x, y)))) I.set :=
    NearlyInternalOn.intR (f := fun y => g (pair y)) h
  rw [CMeasure.intR_prod, I.intR_eq k]
  refine intervalIntegral_congr fun x hx => ?_
  rw [uIcc_of_le (neg_le_self ht)] at hx
  have l : NearlyInternalOn (fun y => g (pair (x, y))) I.set := h.holdLeft hx
  rw [I.intR_eq l]
  exact intervalIntegral_congr fun _ _ => congrArg g (by ext i; fin_cases i <;> rfl)

lemma zero (nf : NearlyInternal f) (val : ∀ x, f x = cre (a x * wave (ψ x)))
    (n : NearlyInternal a) (j : DiscMap 𝓡 univ {v | ‖v‖ ≤ r} a A)
    (carrier : Cell.Carrier r N S ψ) (supp : support a ⊆ S)
    (size : s ∈ Ioc 0 r) (side : s ≤ ‖w.r‖) (large : 1 < N * s) :
    w.avg f = fun _ => 0 := by
  funext x
  obtain ⟨t, ht', ht⟩ := ((eventually_lt_norm 1).and (eventually_ge_atTop 0)).exists
  rw [w.cube_setup ht ht' x nf, square_cube ht (w.space nf x).1]
  let p := x + mk3 0 w.s
  have e y : w.kernel f x (pair y) =
      cre (w.face a (hor x) p y * wave (ψ (w.beam p y))) := by
    have b : w.beam p y = x + mk3 (w.r • pair y) w.s := by
      change x + _ + inj2 (w.r • pair y) = _
      rw [add_assoc, inj2_apply, ← mk3_add, zero_add, add_zero]
    rw [kernel, face, b, val, smul_mul_assoc, map_smul, smul_eq_mul]
  simp_rw [e]
  rw [← CMeasure.cre_intC, w.dead _ _ ht' n j carrier supp size side large, map_zero]
  simpa using ht'

/-- A fast packet times an envelope; the average past its wavelength is zero. -/
lemma wide (hf : Env R f) (u : C.Velvet a) (k : C.Fast ψ F)
    (big : (R.d * F)⁻¹ < ‖w.r‖) :
    w.avg (fun p => f p * cre (C.packet ψ a p)) = fun _ => 0 := by
  obtain ⟨φ, hφ, e⟩ := k.carrier u
  obtain ⟨n, A, h⟩ := u.width
  obtain ⟨nf, B, j⟩ := hf.width
  have pos := mul_pos R.dpos (R.Hpos.trans k.high)
  have high := lt_min big k.gap
  refine w.zero (nf.mul (k.width u).1.cre) ?_ (nf.smul n) (A := B * A)
    (fun _ hp _ hv => (j hp hv).smul (h hp hv)) hφ ?_
    ⟨(inv_pos.mpr pos).trans high, min_le_right ..⟩ (min_le_left ..) ?_
  · intro x
    rw [e, smul_mul_assoc, map_smul, smul_eq_mul]
  · intro _ nz hx
    exact nz (by simp only [hx, smul_zero])
  · exact (inv_lt_iff_one_lt_mul₀' pos).mp high

end Pane

/-- Verify the thread generation criterion `Kit`, splitting into short- and
long-scale averaging for each fast packet individually. -/
lemma Rails.kit (L : Rails R M) : Kit L.Gen (R.width M) where
  toBase := L.base
  slow h := L.env (Env.slow h)
  shift h hv := by
    cases h with
    | env hf => exact L.env (hf.shift (hv.trans_le (R.width_le _)))
    | fast hf s u le k => exact L.slide hf s u k (hv.le.trans (k.cost le))
  pane w := by
    intro _ h
    cases h with
    | env hf =>
      obtain ⟨ha, hv⟩ := hf.pane w
      exact ⟨L.env ha, hv⟩
    | @fast f C ψ a F hf s u le k =>
      rcases le_or_gt ‖w.r‖ (R.d * F)⁻¹ with small | big
      · exact ⟨w.sat L.base (fun _ h => L.env (Env.slow h)) (.gen (.fast hf s u le k))
          (fun _ hv => L.slide hf s u k (hv.trans small)),
          w.wide_of_width (width_mul (width_mono hf.width k.gap.le) (width_cre (k.width u)))
            (k.gap.le.trans R.r1) small⟩
      · unfold Pane.Wide
        rw [w.wide hf u k big]
        exact ⟨L.const 0, fun _ _ _ => Disc.const 0⟩

end PressureFeedback.WaveMatch

end

end OAI.MathematicalPhysics.NavierStokes
