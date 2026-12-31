module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.Slab.Bill.Scale
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.EE.Field

/-!
# The forms in isotropic coordinates

A calculation of both variations of the Hamiltonian for static, conformally
flat data and perturbations of them. We write

* γ = w⁴ σ, σ the identity at the background
* N = n/w
* A = w n
* T = −4(dw ⊗ dn + dn ⊗ dw)
* c = 2 Λ w⁵ n

A useful exact identity is that the potential at zero cosmological constant
is **symmetric bilinear** in w and n. Here we rewrite the potential once,
then calculate the two variations along lines, getting a joint set of formulas
for use in

* verifying the static solutions
* the model constraints
* positivity of the energy in both limits.

This file is pointwise; further simplifications by parts in the next files.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.Slab.Bill

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open scoped Extensions.Matrix Calculator TensorRing.Gen
open Filter Topology
open Cal (SmoothNear)
open scoped ContDiff Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise
sb_fix_matrix

namespace Iso

abbrev Jt (E : Type) := E × (I3 → E)
abbrev Scalar := Jt ℝ

def scale (w : Scalar) (v : Jt M3) : Jt M3 :=
  (w.1^4 • v.1, fun i => (4 * w.1^3 * w.2 i) • v.1 + w.1^4 • v.2 i)

def castNet (w : Scalar) (v : Jt M3) (p : M3) (n : Scalar) (Y : Jt X3) : Net :=
  (((scale w v).1,(scale w v).2,p), (n.1/w.1, Y.1),
    fun i => (n.2 i / w.1 - n.1/w.1 * (w.2 i/w.1), Y.2 i))

def idJet : Jt M3 := (1,0)

/-- Background jet for second variations. -/
def start (w n : Scalar) : Net := castNet w idJet 0 n 0

structure Sym (v : Jt M3) : Prop where
  val : v.1.IsSymm
  diff (i) : (v.2 i).IsSymm

def A (w n : Scalar) : ℝ := w.1 * n.1
def B (w n : Scalar) : X3 := fun i => w.2 i * n.1 + w.1 * n.2 i
def C (Λ : ℝ) (w n : Scalar) : ℝ := 2*Λ * w.1^5 * n.1
def T (w n : Scalar) : M3 := Matrix.of fun i j => -4*(w.2 i*n.2 j + n.2 i*w.2 j)

def conformal (Λ : ℝ) (w n : Scalar) (σ : Jt M3) : ℝ :=
  let q := σ.1⁻¹
  let Γ := EE.christ q σ.2
  vol σ.1 * (- A w n * quad q Γ Γ + B w n ⬝ᵥ surface q Γ + mdot q (T w n) + C Λ w n)

variable (Λ : ℝ) {w : Scalar} {σ : Jt M3}

private theorem volume (h : 0 < w.1) (v : M3) :
    vol (w.1^4 • v) = w.1^6 * vol v := by
  simpa only [← pow_mul] using vol_scale (pow_pos h 2) v

private def twist (g : M3) (a : X3) (Γ : Conn I3) : Conn I3 := fun i j k =>
  Γ i j k + 2 * ((1 : M3) i j * a k + (1 : M3) i k * a j -
    g j k * ∑ l, g⁻¹ i l * a l)

private theorem christ_scale (h : 0 < w.1) (det : σ.1.det ≠ 0) (s : Sym σ) :
    EE.christ (scale w σ).1⁻¹ (scale w σ).2 =
    twist σ.1 (fun i => w.2 i / w.1) (EE.christ σ.1⁻¹ σ.2) := by
  funext i j k
  bill_entries [scale, smatInv (pow_ne_zero _ h.ne'), EE.christ, twist, half, ← inv_pow]
  tensor_ring! [s.val.apply, inv_mul det, mul_inv_cancel₀ h.ne']

private theorem surface_twist {g : M3} (det : g.det ≠ 0) (s : g.IsSymm)
    (a Γ i) :
    surface g⁻¹ (twist g a Γ) i = surface g⁻¹ Γ i - 8 * ∑ j, g⁻¹ i j * a j := by
  bill_entries [surface, twist, ite_true]
  tensor_ring! [s.apply, s.inv.apply, inv_mul det]

private theorem quad_twist {g : M3} (det : g.det ≠ 0) (s : g.IsSymm)
    (a) {Γ : Conn I3} (τ : ∀ i j k, Γ i j k = Γ i k j) :
    quad g⁻¹ (twist g a Γ) (twist g a Γ) =
    quad g⁻¹ Γ Γ - 2 * (a ⬝ᵥ surface g⁻¹ Γ) + 8 * ∑ i, ∑ j, g⁻¹ i j * a i * a j := by
  bill_entries [quad,surface,dotProduct,twist, ite_true]
  tensor_ring! [s.apply,s.inv.apply,inv_mul det,τ]

private theorem surf_smul (r : ℝ) (q : M3) (Γ i) :
    surface (r • q) Γ i = r * surface q Γ i := by
  bill_entries [surface]; tensor_ring

private theorem quad_smul (r : ℝ) (q : M3) (Γ) :
    quad (r • q) Γ Γ = r * quad q Γ Γ := by
  bill_entries [quad]; tensor_ring

theorem potential_eq (h : 0 < w.1) (det : σ.1.det ≠ 0) (s : Sym σ)
    (p n Y) :
    potential Λ (castNet w σ p n Y) = conformal Λ w n σ := by
  simp only [potential, castNet, christ_scale h det s]
  simp only [scale, volume h, smatInv (pow_ne_zero _ h.ne'), surf_smul, quad_smul,
    surface_twist det s.val, quad_twist det s.val _ (torsion _ s.diff)]
  bill_entries [conformal, dotProduct, A,B,T,C, mdot, ← inv_pow]
  tensor_ring! [mul_inv_cancel₀ h.ne',s.val.inv.apply]

/-! ## Calculating variations along lines -/

section

private abbrev Twice (f : ℝ → ℝ) (a b : ℝ) :=
  SmoothNear f 0 ∧ Track (fun t => step f t 1) 0 1 a b

variable {f g : ℝ → ℝ} {a b c d : ℝ}

private theorem Twice.congr (h : Twice f a b) (e : f =ᶠ[𝓝 0] g) :
    Twice g a b :=
  ⟨h.1.congr e,h.2.congr ((eventually_eventually_nhds.mpr e).mono fun _ h => step_congr h)⟩

private theorem Twice.add (h : Twice f a b) (k : Twice g c d) :
    Twice (fun t => f t + g t) (a+c) (b+d) :=
  ⟨((h.1.track 1).add (k.1.track 1)).smooth,
    (h.2.add k.2).congr <| (h.1.eventually.and k.1.eventually).mono fun _ p =>
      ((p.1.track _).add (p.2.track _)).slope.symm⟩

private theorem Twice.ramp (h : Track f 0 1 a b) :
    Twice (fun t => t * f t) a (2*b) := by
  have k : Track (fun t => f t + t * fderiv ℝ f t 1) 0 1 a (2*b) := by
    have hs := h.smooth
    bill_track <;> simp [h.val,h.slope,two_mul]
  refine ⟨(Track.id.mul h).smooth,k.congr ?_⟩
  filter_upwards [h.smooth.eventually] with t ht
  bill_diff
  rw [one_mul]

private theorem Twice.square (h : SmoothNear f 0) :
    Twice (fun t => t * (t * f t)) 0 (2*f 0) := by
  apply ramp
  bill_track <;> simp

end

def vpp (v : M3) := v.trace^2/4 - (v*v).trace/2
def invpp (v : M3) := vpp v • (1:M3) - v.trace • v + (2:ℝ) • (v*v)

@[bill_rule]
theorem track_trace (v w : M3) :
    Track Matrix.trace v w v.trace w.trace := by
  simp only [Matrix.trace, Matrix.diag_apply]
  change Track (fun v : M3 => ∑ i, v i i) _ _ _ _
  bill_track

@[bill_rule]
theorem track_mdot {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f g : E → M3} {x v a b c d}
    (h : Track f x v a b) (k : Track g x v c d) :
    Track (fun t => mdot (f t) (g t)) x v (mdot a c) (mdot b c + mdot a d) :=
  track_pair h k

private theorem tracks (v : M3) :
    Track (fun t => (path 1 v t)⁻¹) 0 1 1 (-v) ∧
    Track (fun t => vol (path 1 v t)) 0 1 1 (v.trace/2) := by
  constructor <;> bill_track <;> simp [vol]

private theorem twice_base (v T : M3) (c : ℝ) :
    Twice (fun t => vol (path 1 v t) * (mdot (path 1 v t)⁻¹ T + c))
      ((T.trace + c)*v.trace/2 - mdot T v)
      (mdot T (invpp v) + c * vpp v) := by
  obtain ⟨i,e⟩ := tracks v
  refine ⟨?_, ?_⟩
  · bill_track <;> simp
  · refine Track.congr (f := fun t =>
      let q := (path 1 v t)⁻¹
      vol (path 1 v t) *
        ((q*v).trace/2 * (mdot q T + c) - mdot (q*v*q) T)) ?_ ?_
    · bill_track <;> bill_entries [mdot, invpp, vpp] <;> tensor_ring!
    · filter_upwards [along_path (det_ne_near (a := (1:M3)) (by simp)) v] with t ht
      have h : Track (path 1 v) t 1 (path 1 v t) v := by
        unfold path; bill_track; simp
      bill_diff
      · bill_entries [mdot]; tensor_ring!
      all_goals exact ht

def divJet (v : Jt M3) : X3 := fun i => ∑ k, v.2 k i k

def gradTrace (v : Jt M3) : X3 := fun i => (v.2 i).trace

/-- Second-order coefficient of the weighted surface vector. -/
def surface2 (v : Jt M3) : X3 :=
  let Γ := EE.christ (1:M3) v.2
  (2:ℝ) • ((v.1.trace/2) • surface 1 Γ +
    (surface (-v.1) Γ + surface 1 (EE.christ (-v.1) v.2)))

private theorem surface1 {v} (s : Sym v) :
    surface 1 (EE.christ (1:M3) v.2) = divJet v - gradTrace v := by
  funext
  bill_entries [surface, EE.christ, half, divJet, gradTrace]
  tensor_ring! [fun i => (s.diff i).apply]

private def driftTerm (b : X3) (v : Jt M3) (t : ℝ) : ℝ :=
  let g := path 1 v.1 t
  b ⬝ᵥ (vol g • surface g⁻¹ (EE.christ g⁻¹ v.2))

private theorem twice_drift {v} (s : Sym v) (b : X3) :
    Twice (fun t => t * driftTerm b v t)
      (b ⬝ᵥ (divJet v - gradTrace v)) (b ⬝ᵥ surface2 v) := by
  rw [show b ⬝ᵥ surface2 v = 2 * ((b ⬝ᵥ surface2 v)/2) by tensor_ring]
  apply Twice.ramp
  obtain ⟨h,k⟩ := tracks v.1
  unfold driftTerm dotProduct
  bill_track
  · simp [surface1 s]
  · bill_entries [surface2]
    rw [show EE.christ (1:M3) 0 = 0 by funext i j k; simp [EE.christ], zero_add]
    tensor_ring!

def divTerm (v : Jt M3) : ℝ :=
    (∑ i, mdot (v.2 i) (v.2 i)) / 2 +
    divJet v ⬝ᵥ gradTrace v - gradTrace v ⬝ᵥ gradTrace v / 2

def cross (v : Jt M3) := ∑ i, ∑ k, ∑ l, v.2 l i k * v.2 k i l

private theorem quad_term {v} (s : Sym v) :
    2 * quad 1 (EE.christ (1:M3) v.2) (EE.christ 1 v.2) = cross v - divTerm v := by
  bill_entries [quad, EE.christ, half, cross, divTerm, mdot, dotProduct, divJet, gradTrace]
  tensor_ring! [fun i => (s.diff i).apply]

private def quadTerm (a : ℝ) (v : Jt M3) (t : ℝ) : ℝ :=
  let g := path 1 v.1 t
  let Γ := EE.christ g⁻¹ v.2
  (-a) * vol g * quad g⁻¹ Γ Γ

private theorem twice_quad {v} (s : Sym v) (a : ℝ) :
    Twice (fun t => t * (t * quadTerm a v t))
      0 (a * (divTerm v - cross v)) := by
  have : a * (divTerm v - cross v) = 2 * quadTerm a v 0 := by
    simp [quadTerm,vol]
    rw [← neg_sub, ← quad_term s]; tensor_ring!
  rw [this]
  apply Twice.square
  unfold quadTerm; bill_track <;> simp

private theorem scaled_christ (q : M3) (d : I3 → M3) (t : ℝ) :
    EE.christ q (t • d) = t • EE.christ q d := by
  funext i j k; bill_entries [EE.christ]; tensor_ring

/-- First variation (at fixed lapse). -/
def J (w n : Scalar) (v : Jt M3) :=
  (((T w n).trace + C Λ w n)*v.1.trace/2 - mdot (T w n) v.1) +
    B w n ⬝ᵥ (divJet v - gradTrace v)

/-- Second variation, before integration by parts. -/
def Q (w n : Scalar) (v : Jt M3) :=
  (mdot (T w n) (invpp v.1) + C Λ w n * vpp v.1) + B w n ⬝ᵥ surface2 v +
    A w n * (divTerm v - cross v)

private theorem twice_conformal (w n : Scalar) {v} (s : Sym v) :
    Twice (fun t => conformal Λ w n (path idJet v t))
      (J Λ w n v) (Q Λ w n v) := by
  have h := ((twice_base v.1 (T w n) (C Λ w n)).add
    (twice_drift s (B w n))).add (twice_quad s (A w n))
  rw [add_zero] at h
  refine h.congr (Eventually.of_forall fun t => ?_)
  dsimp only
  rw [show path idJet v t = (path 1 v.1 t,t • v.2) from Prod.ext rfl (zero_add _)]
  bill_entries [conformal,quadTerm,driftTerm,scaled_christ,dotProduct,quad,surface]
  tensor_ring!

private theorem track_conformal (w n : Scalar) {v} (s : Sym v) :
    Track (fun t => conformal Λ w n (path idJet v t)) 0 1
      ((T w n).trace + C Λ w n) (J Λ w n v) := by
  have h := twice_conformal Λ w n s
  refine ⟨h.1, ?_, h.2.val⟩
  have z : EE.christ (1:M3) 0 = 0 := by funext i j k; simp [EE.christ]
  simp [conformal,idJet,vol,z,quad,dotProduct,surface]
  bill_entries [mdot]
  tensor_ring!

private theorem conformal_line (w n ν : Scalar) (t σ) :
    conformal Λ w (path n ν t) σ =
    conformal Λ w n σ + t * conformal Λ w ν σ := by
  bill_entries [conformal,A,B,T,C,path,dotProduct,mdot]
  tensor_ring

theorem cast_line (w n ν : Scalar) (v p Y t) :
    path (start w n) (castNet w v p ν Y) t =
      castNet w (path idJet v t) (t • p) (path n ν t) (t • Y) := by
  ext <;> bill_entries [castNet,scale,start,path] <;> tensor_ring

theorem det_cast (h : 0 < w.1) (n) : (start w n).1.1.det ≠ 0 :=
  det_smul_ne (pow_ne_zero _ h.ne') (by simp [idJet])

def stretch (w : Scalar) (Y : Jt X3) : M3 :=
  lie (castNet w idJet 0 0 Y)

def pay (w n : Scalar) (p : M3) (Y : Jt X3) : ℝ :=
  A w n * (mdot p p - p.trace^2/2) + mdot p (stretch w Y)

private def speeds (j : Net) := kinetic j + EE.pair (mom j) (lie j)

private theorem smooth_speeds {j} (h : j.1.1.det ≠ 0) : SmoothNear speeds j := by
  unfold speeds; bill_track; exact h

private theorem speeds_cast (h : 0 < w.1) (p n Y) :
    speeds (castNet w idJet p n Y) = pay w n p Y := by
  refine congrArg₂ (· + ·) ?_ rfl
  bill_entries [kinetic,castNet,idJet,scale,mom,volume h,
    show vol (1:M3) = 1 by simp [vol], mul_one, EE.pair, mdot, A, lower,
    div_eq_mul_inv, ← inv_pow]
  tensor_ring! [mul_inv_cancel₀ h.ne']

private theorem speeds_smul (w n : Scalar) (σ p Y) (t : ℝ) :
    speeds (castNet w σ (t•p) n (t•Y)) = t * (t * speeds (castNet w σ p n Y)) := by
  bill_entries [speeds, kinetic, lower, castNet, mom, EE.pair, lie]
  tensor_ring!

private theorem twice_speeds (h : 0 < w.1) (n v p ν Y) :
    Twice (fun t => speeds (path (start w n) (castNet w v p ν Y) t))
      0 (2 * pay w n p Y) := by
  let f := fun t => speeds (castNet w (path idJet v t) p (path n ν t) Y)
  simp only [cast_line, speeds_smul]
  rw [show pay w n p Y = f 0 by simp [f,speeds_cast h]]
  apply Twice.square
  apply (smooth_speeds _).comp
  · unfold castNet scale; bill_track
  · rw [path_zero,path_zero]; exact det_cast h n

theorem Sym.path {v} (s : Sym v) (t) : Sym (path idJet v t) :=
  ⟨Matrix.isSymm_one.add (s.val.smul t),
    fun i => Matrix.isSymm_zero.add ((s.diff i).smul t)⟩

private theorem twice_ham (h : 0 < w.1) {v} (s : Sym v) (n p ν Y) :
    Twice (fun t => ham Λ (path (start w n) (castNet w v p ν Y) t))
      (J Λ w n v + ((T w ν).trace + C Λ w ν))
      (Q Λ w n v + 2 * J Λ w ν v + 2 * pay w n p Y) := by
  have z := ((twice_conformal Λ w n s).add
    (Twice.ramp (track_conformal Λ w ν s))).add (twice_speeds h n v p ν Y)
  rw [add_zero] at z
  refine z.congr ?_
  have e : ∀ᶠ t in 𝓝 (0 : ℝ), (path idJet v t).1.det ≠ 0 :=
    along_path (x := idJet) (continuousAt_fst.eventually (det_ne_near (by simp [idJet]))) v
  filter_upwards [e] with t ht
  rw [cast_line, ham, add_assoc (potential ..), potential_eq Λ h ht (s.path t), conformal_line]
  rfl

private theorem twice_path (j k : Net) (h : j.1.1.det ≠ 0) :
    Twice (fun t => ham Λ (path j k t))
      (fderiv ℝ (ham Λ) j k) (form Λ j k k) := by
  constructor
  · bill_track
    simpa using h
  refine Track.congr (f := fun t => fderiv ℝ (ham Λ) (path j k t) k) ?_ ?_
  · bill_track
    · exact h
    · rw [map_zero,add_zero]; rfl
  · filter_upwards [along_path (smooth_ham Λ h).eventually k] with t ht
    have p : Track (path j k) t 1 (path j k t) k := by
      unfold path; bill_track; simp
    exact (p.thenApply (ht.track _)).slope.symm

theorem first (h : 0 < w.1) {v} (s : Sym v) (n p ν Y) :
    fderiv ℝ (ham Λ) (start w n) (castNet w v p ν Y) =
      J Λ w n v + ((T w ν).trace + C Λ w ν) :=
  (twice_path Λ _ _ (det_cast h n)).2.val.symm.trans
    (twice_ham Λ h s n p ν Y).2.val

theorem second (h : 0 < w.1) {v} (s : Sym v) (n p ν Y) :
    form Λ (start w n) (castNet w v p ν Y) (castNet w v p ν Y) =
      Q Λ w n v + 2 * J Λ w ν v + 2 * pay w n p Y :=
  (twice_path Λ _ _ (det_cast h n)).2.slope.symm.trans
    (twice_ham Λ h s n p ν Y).2.slope

theorem cast_split (w v p ν Y) :
    castNet w v p ν Y = castNet w v p 0 0 + castNet w 0 0 ν Y := by
  ext <;> simp [castNet, scale]

end Iso

theorem ham_smearing (Λ : ℝ) (j : Net) (v : HVal) (t : ℝ) :
    ham Λ (j + t • (0,v)) = ham Λ j + t * ham Λ (j.1,v) := by
  simp only [Prod.smul_mk,smul_zero]
  bill_entries [ham,potential,kinetic,mom,lie, EE.pair]
  tensor_ring!

theorem fderiv_smearing (Λ : ℝ) {j : Net} (h : j.1.1.det ≠ 0) (v : HVal) :
    fderiv ℝ (ham Λ) j (0,v) = ham Λ (j.1,v) := by
  rw [← ((track_path j (0,v)).thenApply ((smooth_ham Λ h).track _)).step_eq]
  simp only [path, ham_smearing]
  bill_diff
  simp

theorem form_smearing (Λ : ℝ) {j : Net} (h : j.1.1.det ≠ 0) (u v : HVal) :
    form Λ j (0,u) (0,v) = 0 := by
  have e := step_congr (v := (1:ℝ)) (x := 0)
    (f := fun t => fderiv ℝ (ham Λ) (path j (0,u) t) (0,v))
    (g := fun _ => ham Λ (j.1,v))
    (Eventually.of_forall fun t => by
      dsimp only
      have hj : (path j (0,u) t).1 = j.1 := by simp [path]
      rw [fderiv_smearing Λ (by rw [hj]; exact h), hj])
  refine Eq.trans ?_ (e.trans Track.const.slope)
  bill_diff
  · rw [map_zero,add_zero]; rfl
  · exact h

namespace Iso
variable (Λ : ℝ) {w : Scalar}

theorem cast_smear (w ν Y) :
    castNet w 0 0 ν Y = (0,(castNet w 0 0 ν Y).2) := by
  refine Prod.ext ?_ rfl
  simp [castNet,scale]; rfl

theorem J_no_lapse (w v) : J Λ w 0 v = 0 := by
  simp [J,T,B,C,dotProduct,mdot,Matrix.trace]

theorem pay_no_shift (w n p) :
    pay w n p 0 = A w n * (mdot p p - p.trace^2/2) := by
  simp [pay,mdot,stretch,lie,castNet]

theorem energy (h : 0 < w.1) {v} (s : Sym v) (n p) :
    form Λ (start w n) (castNet w v p 0 0) (castNet w v p 0 0) =
      Q Λ w n v + 2 * (A w n * (mdot p p - p.trace^2/2)) := by
  rw [second Λ h s, J_no_lapse, pay_no_shift, mul_zero, add_zero]

theorem mixed (h : 0 < w.1) {v} (s : Sym v) (n p ν Y) :
    form Λ (start w n) (castNet w 0 0 ν Y) (castNet w v p 0 0) =
    J Λ w ν v + mdot p (stretch w Y) := by
  have e := second Λ h s n p ν Y
  have z : form Λ (start w n) (castNet w 0 0 ν Y) (castNet w 0 0 ν Y) = 0 := by
    rw [cast_smear, form_smearing Λ (det_cast h n)]
  rw [cast_split,map_add,map_add,add_apply,add_apply,energy Λ h s,z,
    form_symm Λ (det_cast h n) (castNet w v p 0 0), pay] at e
  have alg (q a x j m : ℝ) (e : q+2*a+x+(x+0)=q+2*j+2*(a+m)) : x=j+m := by linarith
  exact alg _ _ _ _ _ e

end Iso

/-! ## Spatial fields -/

variable {E F G H : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable [NormedAddCommGroup F] [NormedSpace ℝ F]
variable [NormedAddCommGroup G] [NormedSpace ℝ G]
variable [NormedAddCommGroup H] [NormedSpace ℝ H]

def ax (i : I3) : X3 := Pi.single i 1

variable {x : X3}

theorem partial_step (f : X3 → E) (x i) : D f x i = step f x (ax i) := rfl

theorem partial_D (f : X3 → E) (x i) : fderiv ℝ f x (ax i) = D f x i := rfl

@[bill_rule]
theorem smooth_D {f : X3 → E} (h : SmoothNear f x) : SmoothNear (D f) x := by
  unfold D; bill_track

theorem hess_D {f : X3 → E} (h : SmoothNear f x) (i j) :
    D (D f) x i j = fderiv ℝ (fderiv ℝ f) x (ax i) (ax j) := by
  rw [partial_step]
  unfold D
  bill_diff
  rw [map_zero,add_zero]
  rfl

theorem D_comm {f : X3 → E} (h : SmoothNear f x) (i j) :
    D (D f) x i j = D (D f) x j i := by
  rw [hess_D h,hess_D h,hess_symm h]

def div3 (f : X3 → X3) (x : X3) : ℝ :=
  ∑ i, D f x i i

theorem div_step (f x) : div3 f x = ∑ i, step f x (ax i) i := rfl

open Iso

def j1 (f : X3 → E) (x : X3) : Jt E := (f x,D f x)

@[bill_rule]
theorem smooth_j1 {f : X3 → E} (h : SmoothNear f x) : SmoothNear (j1 f) x := by
  unfold j1; bill_track

structure SymField (v : X3 → M3) (x : X3) : Prop where
  smooth : SmoothNear v x
  sym : ∀ᶠ y in 𝓝 x, (v y).IsSymm

theorem SymField.symJet {v} (h : SymField v x) : Iso.Sym (j1 v x) :=
  ⟨h.sym.self_of_nhds,fun _ => step_symm h.smooth h.sym _⟩

namespace Iso

def d (Λ : ℝ) (w n : Scalar) : ℝ :=
  ((T w n).trace - C Λ w n)/4

def grad (w n : X3 → ℝ) (x : X3) : X3 :=
  B (j1 w x) (j1 n x)

structure Still (Λ : ℝ) (w n : X3 → ℝ) (x : X3) : Prop where
  smoothW : SmoothNear w x
  smoothN : SmoothNear n x
  lapse : div3 (D w) x = -(Λ * w x ^ 5 / 4)
  gradD (i j) : D (grad w n) x i j =
    d Λ (j1 w x) (j1 n x) * (1 : M3) i j - T (j1 w x) (j1 n x) i j

variable {Λ : ℝ} {w n : X3 → ℝ}

theorem smooth_grad (hw : SmoothNear w x) (hn : SmoothNear n x) :
    SmoothNear (grad w n) x := by
  unfold grad B; bill_track

theorem T_symm (w n) : (T w n).IsSymm := by
  refine Matrix.IsSymm.ext fun i j => ?_
  bill_entries [T]; tensor_ring

/-! ## Static energy modulo a divergence -/

def energyQ (Λ : ℝ) (w n : Scalar) (v : Jt M3) : ℝ :=
  A w n * (divTerm v - divJet v ⬝ᵥ divJet v) +
    mdot (T w n) (v.1 * v.1) - d Λ w n * v.1.trace^2 / 2 +
    B w n ⬝ᵥ v.1.mulVec (gradTrace v - (2:ℝ) • divJet v)

def flow (v : Jt M3) : X3 := fun l =>
  ∑ i, ((∑ k, v.1 i k * v.2 k i l) - v.1 i l * divJet v i)

def flowMat (v : M3) : M3 :=
  (2 * vpp v) • (1:M3) - v.trace • v + v * v

def flux (w n : X3 → ℝ) (v : X3 → M3) (x : X3) : X3 :=
  (w x * n x) • flow (j1 v x) + (flowMat (v x)).mulVec (grad w n x)

variable {v : X3 → M3}

theorem flow_div (hv : SmoothNear v x) :
    div3 (fun y => flow (j1 v y)) x =
    cross (j1 v x) - divJet (j1 v x) ⬝ᵥ divJet (j1 v x) := by
  have comm (i j k l) : D (D v) x i j k l = D (D v) x j i k l := by rw [D_comm hv]
  rw [div_step]
  unfold flow divJet j1
  bill_diff
  bill_entries [cross,dotProduct,partial_D]
  tensor_ring! [comm]

theorem sym_now (hv : SymField v x) : (v x).IsSymm := hv.sym.self_of_nhds

theorem symD (hv : SymField v x) (i) : (D v x i).IsSymm := hv.symJet.diff i

private theorem flowMat_div (hv : SymField v x) (k) :
    ∑ i, D (fun y => flowMat (v y)) x i i k =
    (v x).mulVec (gradTrace (j1 v x) - (2:ℝ) • divJet (j1 v x)) k -
      flow (j1 v x) k - surface2 (j1 v x) k := by
  have sv := hv.smooth
  simp only [flowMat,vpp,partial_step]
  bill_diff
  bill_entries [partial_D, Matrix.mulVec, dotProduct, j1, gradTrace, divJet,
    flow, surface2, surface, EE.christ, half, Nat.cast_ofNat, Nat.reduceSub, pow_one]
  tensor_ring! [(sym_now hv).apply, fun i => (symD hv i).apply]

@[bill_rule] theorem smooth_flow (z) : SmoothNear flow z := by
  unfold flow divJet; bill_track

@[bill_rule] theorem smooth_flowMat (v) : SmoothNear flowMat v := by
  unfold flowMat vpp; bill_track

theorem smooth_flux (hw : SmoothNear w x) (hn : SmoothNear n x) (hv : SmoothNear v x) :
    SmoothNear (flux w n v) x := by
  unfold flux Matrix.mulVec dotProduct; bill_track [smooth_grad]

private theorem div_combo {f b : X3 → X3} {S : X3 → M3}
    (hw : SmoothNear w x) (hn : SmoothNear n x)
    (hf : SmoothNear f x) (hb : SmoothNear b x) (hs : SmoothNear S x) :
    div3 (fun y => (w y * n y) • f y + (S y).mulVec (b y)) x =
    A (j1 w x) (j1 n x) * div3 f x + grad w n x ⬝ᵥ f x +
      b x ⬝ᵥ (fun k => ∑ i, D S x i i k) +
      ∑ i, ∑ k, S x i k * D b x i k := by
  rw [div_step]
  unfold Matrix.mulVec dotProduct
  bill_diff
  bill_entries [partial_D,A,j1,grad,B,div3]
  tensor_ring!

private theorem q_zero (Λ : ℝ) (a b : Scalar) (v : M3) :
    mdot (T a b) (invpp v) + C Λ a b * vpp v +
      (∑ i, ∑ k, flowMat v i k * (d Λ a b * (1:M3) i k - T a b i k)) =
    mdot (T a b) (v*v) - d Λ a b * v.trace^2/2 := by
  bill_entries [d,mdot,invpp,flowMat,vpp]
  tensor_ring!

theorem energyQ_eq (h : Still Λ w n x) (hv : SymField v x) :
    energyQ Λ (j1 w x) (j1 n x) (j1 v x) =
      Q Λ (j1 w x) (j1 n x) (j1 v x) + div3 (flux w n v) x := by
  have s := hv.smooth
  unfold flux energyQ Q
  rw [div_combo (f := fun y => flow (j1 v y)) (S := fun y => flowMat (v y))
    h.smoothW h.smoothN (by bill_track) (smooth_grad h.smoothW h.smoothN)
    (by bill_track), flow_div s]
  simp only [flowMat_div hv, h.gradD]
  rw [add_sub_assoc, ← q_zero]
  -- Only dot product expansion
  unfold grad dotProduct
  simp only [show (j1 v x).1 = v x from rfl]
  tensor_ring!

/-! ## Static backgrounds and spacetime fields -/

def costume (w : X3 → ℝ) (v : X3 → M3) (ν : X3 → ℝ)
    (Y : X3 → X3) (y : X4) : State :=
  ((w (sp y))^4 • v (sp y), ν (sp y)/w (sp y), Y (sp y))

def suit (w n : X3 → ℝ) :=
  costume w (fun _ => 1) n (fun _ => 0)

structure Wears (w n : X3 → ℝ) (b : X4 → State) (y : X4) : Prop where
  smoothW : SmoothNear w (sp y)
  smoothN : SmoothNear n (sp y)
  posW : 0 < w (sp y)
  posN : 0 < n (sp y)
  wears : b =ᶠ[𝓝 y] suit w n

variable {ν : X3 → ℝ} {Y : X3 → X3} {y : X4} {b : X4 → State}

theorem sp_cont (y : X4) : ContinuousAt sp y := (track_sp y 0).smooth.continuousAt

theorem sp_axis0 : sp (axis 0) = (0 : X3) := by
  funext i
  simp [sp,axis]

theorem sp_axis (i : I3) : sp (axis i.succ) = ax i := by
  funext j
  simp [sp,axis,ax,Pi.single_apply]

theorem costume_setup (hw : SmoothNear w (sp y)) (pos : 0 < w (sp y))
    (hv : SmoothNear v (sp y)) (hn : SmoothNear ν (sp y)) (hY : SmoothNear Y (sp y))
    (p : M3) :
    setup (jet (costume w v ν Y) y) p =
    castNet (j1 w (sp y)) (j1 v (sp y)) p (j1 ν (sp y)) (j1 Y (sp y)) := by
  simp only [setup,jet, ← step.eq_def]
  unfold costume
  bill_diff
  · simp only [sp_axis,partial_D,Nat.cast_ofNat,Nat.reduceSub]
    simp only [mul_comm _ (4*w (sp y)^3)]
    rfl
  all_goals exact pos.ne'

private theorem costume_probe (hw : SmoothNear w (sp y)) (pos : 0 < w (sp y))
    (hv : SymField v (sp y)) (hn : SmoothNear ν (sp y)) (hY : SmoothNear Y (sp y)) :
    Probe (costume w v ν Y) y :=
  ⟨by
    have s := hv.smooth
    unfold costume; bill_track; exact pos.ne',
    ((sp_cont _).eventually hv.sym).mono fun _ h => h.smul _⟩

theorem costume_tick (hw : SmoothNear w (sp y)) (pos : 0 < w (sp y))
    (hv : SmoothNear v (sp y)) (hn : SmoothNear ν (sp y)) (hY : SmoothNear Y (sp y)) :
    tick (costume w v ν Y) y = 0 := by
  change step (costume w v ν Y) _ _ = 0
  unfold costume
  bill_diff
  · simp [sp_axis0]
  · exact pos.ne'

theorem j_const (w : E) (x : X3) : j1 (fun _ => w) x = (w,0) :=
  Prod.ext rfl (funext fun _ => Track.const.slope)

namespace Wears
variable (h : Wears w n b y)
include h

theorem near : ∀ᶠ r in 𝓝 y, Wears w n b r := by
  filter_upwards [(sp_cont y).eventually (h.smoothW.eventually.and h.smoothN.eventually),
    (sp_cont y).eventually (h.smoothW.continuousAt.eventually (eventually_gt_nhds h.posW)),
    (sp_cont y).eventually (h.smoothN.continuousAt.eventually (eventually_gt_nhds h.posN)),
    eventually_eventually_nhds.mpr h.wears] with r a b c d
  exact ⟨a.1,a.2,b,c,d⟩

theorem good : Good (b y) := by
  rw [h.wears.self_of_nhds]
  refine ⟨⟨?_,?_⟩,Matrix.isSymm_one.smul _⟩
  · exact det_smul_ne (pow_ne_zero _ h.posW.ne') (by simp)
  · exact div_pos h.posN h.posW

theorem regular : RegularB b y := by
  have sw := h.smoothW
  have sn := h.smoothN
  refine ⟨Cal.SmoothNear.congr ?_ h.wears.symm,
    h.near.mono fun _ k => k.good⟩
  unfold suit costume
  bill_track
  exact h.posW.ne'

theorem tick_zero : (jet b y).2 0 = 0 := by
  rw [jet_congr h.wears]
  exact costume_tick h.smoothW h.posW (by bill_track) h.smoothN (by bill_track)

theorem setup_eq :
    setup (jet b y) 0 = start (j1 w (sp y)) (j1 n (sp y)) := by
  rw [jet_congr h.wears, suit, costume_setup h.smoothW h.posW
    (by bill_track) h.smoothN (by bill_track), j_const, j_const]
  rfl

theorem extrinsic_zero : extrinsic (jet b y) = 0 := by
  rw [extrinsic,h.tick_zero,h.setup_eq]
  ext
  simp [lie,start,castNet]

theorem momentum_zero : momentum (jet b y) = 0 := by
  simp [momentum,h.extrinsic_zero,raise,EE.pair]

theorem canon_eq : canonB b y = start (j1 w (sp y)) (j1 n (sp y)) := by
  rw [canonB,canon,h.momentum_zero,h.setup_eq]

theorem omega_zero (v : Net) : omega (tick (canonB b) y) v = 0 := by
  have z : mom (tick (canonB b) y) = 0 :=
    (((smooth_canonB h.regular).track _).thenApply (track_mom ..)).slope.symm.trans
     ((step_congr (g := fun _ => 0) (h.near.mono fun _ k => k.momentum_zero)).trans
       Track.const.slope)
  rw [omega,z,seat_tick h.regular,h.tick_zero]
  simp [EE.pair]

end Wears

def extra (i : I3) (u : E) : Jt E :=
  (0,fun j => (if i=j then (1:ℝ) else 0) • u)

theorem delta_costume (i) :
    delta i (costume w v ν Y y) =
    castNet (j1 w (sp y)) (extra i (v (sp y))) 0
      (extra i (ν (sp y))) (extra i (Y (sp y))) := by
  ext <;> bill_entries [delta,costume,setup,kick,j1,extra,castNet,scale,Fin.succ_inj] <;>
    tensor_ring!

theorem extra_sym {v : M3} (hv : v.IsSymm) (i) : Sym (extra i v) :=
  ⟨Matrix.isSymm_zero,fun _ => hv.smul _⟩

/-! ## Euler equation of the static action -/

private def boundary (w n : X3 → ℝ) (v : M3) (a : ℝ) (i : I3) (y : X4) :=
  ((∑ k, v k i * grad w n (sp y) k) - grad w n (sp y) i * v.trace) - 8 * D w (sp y) i * a

private theorem delta_ham (Λ) (h : Wears w n b y) (s : (v (sp y)).IsSymm) (ν Y i) :
    fderiv ℝ (ham Λ) (canonB b y) (delta i (costume w v ν Y y)) =
    boundary w n (v (sp y)) (ν (sp y)) i y := by
  rw [delta_costume,h.canon_eq,first Λ h.posW (extra_sym s i)]
  bill_entries [extra,J,T,C,mdot,dotProduct,divJet,gradTrace,boundary,grad,j1]
  tensor_ring!

private theorem boundary_div (h : Still Λ w n (sp y)) (v : M3) (a) :
    ∑ i, step (boundary w n v a i) y (axis i.succ) =
    J Λ (j1 w (sp y)) (j1 n (sp y)) (v,0) +
     ((T (j1 w (sp y)) (a,0)).trace + C Λ (j1 w (sp y)) (a,0)) := by
  have sw := h.smoothW
  have s := smooth_grad sw h.smoothN
  have z : (T (j1 w (sp y)) (a,0)).trace = 0 := by simp [T,Matrix.trace]
  have lap := h.lapse
  unfold div3 at lap
  rw [z]
  unfold boundary
  bill_diff
  bill_entries [sp_axis,partial_D,h.gradD,J,d,C,mdot,dotProduct,divJet,gradTrace,j1, ite_true]
  tensor_ring! [lap, fun a b => (T_symm a b).apply]

private theorem vacuum_aux (h : Still Λ w n (sp y)) (r : Wears w n b y)
    {v : M3} (s : v.IsSymm) (a : ℝ) (Y : X3) :
    EE.pair (ein Λ (fun y => metric (b y)) y)
      (fderiv ℝ metric (b y) ((w (sp y))^4 • v, a/w (sp y), Y)) = 0 := by
  have p : Probe (costume w (fun _ => v) (fun _ => a) (fun _ => Y)) y :=
    costume_probe r.smoothW r.posW ⟨by bill_track,Eventually.of_forall fun _ => s⟩
      (by bill_track) (by bill_track)
  have step_eq (i : I3) :
      fderiv ℝ (fun t => fderiv ℝ (ham Λ) (canonB b t)
        (delta i (costume w (fun _ => v) (fun _ => a) (fun _ => Y) t))) y (axis i.succ) =
      step (boundary w n v a i) y (axis i.succ) :=
    step_congr (r.near.mono fun _ r => delta_ham Λ (v := fun _ => v) r s _ _ _)
  have e := euler Λ r.regular p 0
  rw [r.omega_zero,zero_add] at e
  simp only [step_eq] at e
  rw [boundary_div h,r.canon_eq,
    costume_setup r.smoothW r.posW (by bill_track) (by bill_track) (by bill_track),
    j_const,j_const,
    first Λ r.posW (show Sym (v,0) from ⟨s,fun _ => Matrix.isSymm_zero⟩)] at e
  exact add_right_cancel (e.symm.trans (zero_add _).symm)

theorem pair_self {A : M4} (e : EE.pair A A = 0) : A = 0 := by
  ext i j
  have t := ((Finset.sum_eq_zero_iff_of_nonneg
    (fun _ _ => Finset.sum_nonneg (fun _ _ => mul_self_nonneg _))).mp e) i (Finset.mem_univ _)
  exact mul_self_eq_zero.mp
    ((Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => mul_self_nonneg _)).mp t j (Finset.mem_univ _))

theorem vacuum (h : Still Λ w n (sp y)) (r : Wears w n b y) :
    ein Λ (fun y => metric (b y)) y = 0 := by
  let e := ein Λ (fun y => metric (b y)) y
  have sym : e.IsSymm := (r.regular.metric.spot.isSymmAt.density_isSymm ..).smul _
  let u := fderiv ℝ readADM (metric (b y)) e
  have s : u.1.IsSymm := by
    rw [show u.1 = space e from space_read_d r.good.chart _]
    exact Matrix.IsSymm.ext fun _ _ => sym.apply _ _
  have eq : fderiv ℝ metric (b y) u = e := by
    have k := r.good.chart.recover_d (metric_symm r.good.sym) sym
    rw [r.good.recover] at k
    exact k
  have z := vacuum_aux h r (s.smul ((w (sp y))^4)⁻¹) (u.2.1 * w (sp y)) u.2.2
  rw [smul_smul,mul_inv_cancel₀ (pow_ne_zero _ r.posW.ne'), one_smul,
    mul_div_cancel_right₀ _ r.posW.ne', Prod.mk.eta, eq] at z
  exact pair_self z

/-! ## Gauge traces -/

variable {u : X4 → State} {X : X4 → X4}

theorem gauge_space (r : Wears w n b y) (hg : Gauge b X u y)
    {a : Scalar} {Y : Jt X3}
    (boosted : boostSlot b X y = castNet (j1 w (sp y)) 0 0 a Y) :
    (u y).1 = stretch (j1 w (sp y)) Y := by
  rw [hg.spatial r.regular,r.extrinsic_zero,r.setup_eq,smul_zero,zero_add, ← boostSlot,boosted]
  rfl

theorem extra_zero (i) : extra i (0 : E) = 0 := by
  simp [extra]; rfl

private def spatialI (w : X3 → ℝ) := costume w (fun _ => 1) (fun _ => 0) (fun _ => 0)

private theorem trace_flux (Λ) (r : Wears w n b y) {a : Scalar} {Y : Jt X3}
    (boosted : boostSlot b X y = castNet (j1 w (sp y)) 0 0 a Y) (i) :
    form Λ (canonB b y) (boostSlot b X y) (delta i (spatialI w y)) =
      -2 * B (j1 w (sp y)) a i := by
  rw [r.canon_eq,boosted,spatialI,delta_costume,extra_zero,extra_zero,
    mixed Λ r.posW (extra_sym Matrix.isSymm_one i)]
  bill_entries [extra,J,mdot,dotProduct,divJet,gradTrace,ite_true]
  tensor_ring!

private theorem ward_trace [EE.Theory] (h : Still Λ w n (sp y)) (r : Wears w n b y)
    (hg : Gauge b X u y) (s : SmoothNear ν (sp y))
    (boosted : ∀ᶠ t in 𝓝 y, boostSlot b X t =
      castNet (j1 w (sp t)) 0 0 (j1 ν (sp t)) (j1 Y (sp t))) :
    (w (sp y))^4 * (mom (tangent b u y)).trace +
      J Λ (j1 w (sp y)) (j1 ν (sp y)) idJet = -2 * div3 (grad w ν) (sp y) := by
  have p : Probe (spatialI w) y := costume_probe r.smoothW r.posW
    ⟨by bill_track,Eventually.of_forall fun _ => Matrix.isSymm_one⟩
    (by bill_track) (by bill_track)
  have e := ward Λ hg r.regular p 0
  have diff (i : I3) :
      fderiv ℝ (fun t => form Λ (canonB b t) (boostSlot b X t)
        (delta i (spatialI w t))) y (axis i.succ) = -2 * D (grad w ν) (sp y) i i := by
    refine (step_congr (g := fun t => -2 * grad w ν (sp t) i)
      ((r.near.and boosted).mono fun _ k => trace_flux Λ k.1 k.2 i)).trans ?_
    have k := smooth_grad r.smoothW s
    bill_diff
    rw [zero_mul,zero_add,sp_axis]
    rfl
  have net : setup (jet (spatialI w) y) 0 = castNet (j1 w (sp y)) idJet 0 0 0 := by
    rw [spatialI,costume_setup r.smoothW r.posW
      (by bill_track) (by bill_track) (by bill_track), j_const,j_const,j_const]
    rfl
  simp only [diff] at e
  have sid : Sym idJet := ⟨Matrix.isSymm_one,fun _ => Matrix.isSymm_zero⟩
  rw [vacuum h r,net,r.canon_eq,boosted.self_of_nhds,mixed Λ r.posW sid] at e
  refine Eq.trans ?_ (e.trans ?_)
  · bill_entries [mdot,omega,EE.pair,mom,seat,castNet,idJet,scale,j1]
    tensor_ring!
  · simp [EE.pair,push0,advect,EE.lieDen,div3,Finset.mul_sum]

theorem gauge_trace [EE.Theory] (h : Still Λ w n (sp y)) (r : Wears w n b y)
    (hg : Gauge b X u y) (s : SmoothNear ν (sp y))
    (boosted : ∀ᶠ t in 𝓝 y, boostSlot b X t =
      castNet (j1 w (sp t)) 0 0 (j1 ν (sp t)) (j1 Y (sp t))) :
    (w (sp y))^4 * (mom (tangent b u y)).trace =
      -2 * w (sp y) * div3 (D ν) (sp y) -
        5/2 * Λ * (w (sp y))^5 * ν (sp y) := by
  rw [eq_sub_of_add_eq (ward_trace h r hg s boosted), div_step]
  unfold grad B j1
  have sw := r.smoothW
  bill_diff
  bill_entries [partial_D,J,idJet,T,C,mdot,dotProduct,divJet,gradTrace,ite_true,div3]
  have lap := h.lapse
  unfold div3 at lap
  tensor_ring! [lap]

end Iso

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.Slab.Bill
