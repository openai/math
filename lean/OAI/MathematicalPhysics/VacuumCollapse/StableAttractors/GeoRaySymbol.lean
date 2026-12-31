module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ray.Infinitesimal
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Gauge.CalcTwin
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoLorentzTopology -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcPDiff -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoTensorBaseFacts -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcXLemmas -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcDominance -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcEvRW -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcEstSym -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcEstPi -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcDot -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Gauge.CalcSymShort -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Gauge.GeoTensorSymBounds -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSymComp -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoLorentzSlice -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ray.Algebra -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Mat.PosDef

-- internal

/-!
# Gauge bounds on ADM and Hamiltonian algebra

In any of the book's gauges, bounding the metric, inverse and lapse suffices to control
the null energy (comparable to frequency), etc.; see `Adm`.
This goes beyond compactness on temporal metrics: the dependence can stay polynomial.
`Twin` lets us keep track of differences while doing symbol estimates; it also lets us
track small variation (`Drift`).

* `Adm.ham_gap`: quantitative lower and upper strict convexity.
* `Twin.rhsJet`: estimates with differences, for the vector field (in its algebraic form).
* `Ray.drift_rhs`: summary for the vector field itself, in an isotropic case.
-/

@[expose] public section

noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors

set_option autoImplicit false
open scoped Accelerate FastAdditive

open scoped Dominance Est
namespace Gauge

variable {P : Gauge}
  {E ι : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [Axes E ι]
  {k : ℕ∞} {x : ℋ E} {c : ℋ (ι → ℝ)} {d : ℋ ℝ} {m : Mask ι}

-- begin internal

open Filter Topology
open scoped EstAuto

-- end internal

namespace Twin

lemma mat_inv {n : ℕ} {a b : ℋ (E → Mat n)}
    (h : P.Twin k a b x c d m)
    (hd : Ev ((a x).det ≠ 0 ∧ (b x).det ≠ 0))
    (ha : P.Dom (a x).inv 1) (hb : P.Dom (b x).inv 1) :
    P.Twin k (fun y => (a y).inv) (fun y => (b y).inv) x c d m := /-impl-/ by
  obtain ⟨pa, pb⟩ := Ev.and_iff.mp hd
  have sa := h.1.mat_inv pa ha
  have sb := h.2.mat_inv pb hb
  exact ⟨sa, sb, by simpa using Sym.mat_inv_sub sa sb pa pb h.3⟩

end Twin

/-! ## Dominance estimates -/

variable {n : ℕ}

/-- Gauge-control of a sequence of temporal matrices. -/
structure Adm (P : Gauge) (g : ℋ (Mat (n+1))) : Prop where
  temporal : Ev (Temporal g)
  size : P.Dom (temporalSize g) 1

namespace Adm
open scoped EvRW

variable {a : ℋ (Mat (n+1))} (h : P.Adm a)
include h

-- begin internal

private lemma pos_lapse : Ev (0 < a.lapse) := by evt [h.temporal] with h; exact h.lapse_pos

private lemma bd_all : P.Dom a 1 ∧ P.Dom a.inv 1 ∧ P.Dom a.lapse 1 := by
  have b := h.size
  unfold temporalSize at b
  refine ⟨?_, ?_, ?_⟩ <;> dominance only [b, h.pos_lapse]

-- end internal

lemma bd : P.Dom a 1 := /-impl-/ by
  exact h.bd_all.1

lemma inv : P.Dom a.inv 1 := /-impl-/ by
  exact h.bd_all.2.1

lemma lapse : P.Dom a.lapse 1 := /-impl-/ by
  exact h.bd_all.2.2

-- begin internal

private lemma pos_00 : Ev (0 < -a.inv 0 0) := by
  evt [h.temporal] with h; simpa using h.inv_zero_neg

private lemma lo_00 : P.Dom (1 : ℋ ℝ) (-a.inv 0 0) := by
  have h' := h.lapse
  unfold Mat.lapse at h'
  dominance! only [h', h.pos_00]

-- end internal

lemma lo_lapse : P.Dom (1 : ℋ ℝ) a.lapse := /-impl-/ by
  unfold Mat.lapse
  have he : P.Dom (a.inv 0 0) 1 := by est [h.inv]
  dominance! only [he, h.pos_00]

lemma shift : P.Dom a.shift 1 := /-impl-/ by
  unfold Mat.shift
  apply Dom.pi
  intro i
  have he : P.Dom (a.inv 0 i.succ) 1 := by est [h.inv]
  dominance! only [h.lo_00, he]

lemma normal : P.Dom a.normal 1 := /-impl-/ by
  unfold Mat.normal Mat.mv
  est [h.lapse, h.inv]

lemma slice : P.Dom a.slice 1 := /-impl-/ by
  unfold Mat.slice
  est [h.bd]

lemma slice_inv : P.Dom a.slice.inv 1 := /-impl-/ by
  refine Dom.pi fun i => Dom.pi fun j => ?_
  have eq : Ev (a.slice.inv i j = a.inv i.succ j.succ + (a.lapse^2)⁻¹ * a.shift i * a.shift j) := by
    evt [h.temporal] with h
    rw [h.inv_succ_succ, sub_add_cancel]
  evrw [eq]
  est [h.inv, h.shift, h.lo_lapse]

variable (p : ℋ (X n))

-- begin internal

open Mat hiding inv_inv

omit h in
private lemma quad {A : ℋ (Mat n)} {r : ℋ ℝ} (ha : Ev (A.PosDef))
    (hb : P.Dom A.inv 1) (hq : Ev (A.bil p p ≤ r^2)) : P.Dom p r := by
  have v : Ev (‖p‖^2 ≤ ‖A.inv‖ * r^2) := by
    evt [ha, hq] with ha hq
    exact (ha.norm_sq_le p).trans (mul_le_mul_of_nonneg_left hq (norm_nonneg _))
  dominance only [v, hb]

omit h in
private lemma energy_eq {a : Mat (n+1)} (ha : Temporal a) (p : X n) :
    a.slice.inv.bil p p = Ray.energy a 0 p ^ 2 := by
  rw [Ray.energy_sq (Ray.radicand_nonneg ha le_rfl _), Ray.radicand, add_zero]

private lemma en_sq : Ev (a.slice.inv.bil p p = Ray.energy a 0 p ^ 2) := by
  evt [h.temporal] with h; exact energy_eq h p

-- end internal

lemma energy : P.Dom (Ray.energy a 0 p) ‖p‖ := /-impl-/ by
  have b : P.Dom (a.slice.inv.bil p p) (‖p‖^2) := by
    unfold Mat.bil
    est [h.slice_inv, show P.Dom p ‖p‖ from Dom.self_norm]
  dominance only [b, h.en_sq p]

lemma lo_energy : P.Dom p (Ray.energy a 0 p) := /-impl-/ by
  have s := h.slice
  have hg : Ev (a.slice.inv.inv = a.slice) := by
    evt [h.temporal] with h; exact Mat.inv_inv h.slice_posDef.det
  apply quad (A := a.slice.inv)
  · evt [h.temporal] with h; exact h.slice_posDef.inv
  · evrw [hg]; exact s
  · evt [h.en_sq p] with eq; exact eq.le

lemma ham : P.Dom (Ray.ham a 0 p) ‖p‖ := /-impl-/ by
  unfold Ray.ham dotProduct
  est [h.energy p, h.lapse, h.shift, show P.Dom p ‖p‖ from Dom.self_norm]

lemma vel : P.Dom (Ray.vel a 0 p) ‖p‖ := /-impl-/ by
  unfold Ray.vel Ray.cov Mat.mv
  est [h.ham p, h.inv, show P.Dom p ‖p‖ from Dom.self_norm]

lemma lo_vel : P.Dom p (Ray.vel a 0 p 0) := /-impl-/ by
  have e : Ev (Ray.vel a 0 p 0 = Ray.energy a 0 p / a.lapse) := by
    evt [h.temporal] with h; exact Ray.vel_zero h _ _
  evrw [e]
  dominance only [h.pos_lapse, h.lapse, h.lo_energy p]

lemma speed : P.Dom (Ray.speed a 0 p) 1 := /-impl-/ by
  have b : P.Dom (X.tail (Ray.vel a 0 p)) ‖p‖ := by est [h.vel p]
  unfold Ray.speed Ray.clock
  dominance only [b, h.lo_energy p, h.lapse]

lemma future {v : ℋ (X (n+1))} (hv : Ev (Future a dtCov v)) :
    P.Dom v (v 0) := /-impl-/ by
  let w : ℋ (X n) := X.tail v + v 0 • a.shift
  have u : P.Dom w (a.lapse * v 0) := by
    refine quad w ?_ h.slice_inv ?_
    · evt [h.temporal] with h; exact h.slice_posDef
    · evt [h.temporal, hv] with h hv
      have hn := hv.1
      rw [h.bil] at hn
      dsimp only [w]; linear_combination hn
  have dw : P.Dom w (v 0) := by dominance! only [u, h.lapse]
  refine Dom.congr (by est [h.shift, show P.Dom (v 0) (v 0) from Dom.refl])
    (show Ev (X.cons (v 0) (w - v 0 • a.shift) = v) by evt []; simp [w])

/-! ## Strict convexity -/

-- begin internal

omit h in
private lemma gap_eq {a : Mat (n+1)} (ha : Temporal a) {q : X n} (hq : q ≠ 0)
    (p : X n) (r : ℝ) :
    2*r*Ray.energy a 0 q/a.lapse * (Ray.ham a 0 p - Ray.speed a 0 q ⬝ᵥ p) =
    Ray.energy a 0 (p - r • q)^2 - (Ray.energy a 0 p - r * Ray.energy a 0 q)^2 := by
  have hr := (Ray.radicand_zero_pos ha).mpr hq
  have e := Ray.energy_pos.mpr hr
  have l := ha.lapse_pos
  rw [Ray.ham, Ray.speed_eq ha hr, Ray.clock, sub_dotProduct, smul_dotProduct, smul_eq_mul,
    dotProduct_comm (a.slice.inv.mv q), ← bil_eq_dot,
    ← energy_eq ha (p - _), bil_sub_left, bil_sub_right, bil_sub_right]
  simp only [bil_smul_left, bil_smul_right, smul_eq_mul]
  rw [energy_eq ha p, energy_eq ha q, ha.slice_posDef.inv.symm.bil q p]
  field_simp; ring

omit h in
private lemma len_bd : P.Dom (len p) ‖p‖ :=
  Dom.self_norm.len

omit h in
private lemma via_dir {p q : X n} {r : ℝ} (hp : len p = 1) (hq : len q = 1) (hr : 0 ≤ r) :
    ‖p-q‖ ≤ 2 * len (p-r • q) := by
  have a := abs_len_sub_len_le p (r • q)
  rw [hp, len_smul, hq, abs_of_nonneg hr, mul_one] at a
  have b := len_sub_le (p-r • q) ((1-r) • q)
  rw [len_smul, hq, sub_smul, one_smul, sub_sub_sub_cancel_right] at b
  linear_combination norm_le_len (p-q) + b + a

-- end internal

/-- Separation from the tangent plane is comparable to squared distance on the
Euclidean unit sphere. Proof: polarize with a free multiple `r` of the base momentum.
Take `r=1` for the upper bound; for the lower bound, balance energies (using that
`len (p - r • q)` still controls distance). -/
lemma ham_gap {p q : ℋ (X n)} (h1 : Ev (len p = 1 ∧ len q = 1)) :
    P.Dom (Ray.ham a 0 p - Ray.speed a 0 q ⬝ᵥ p) (dist p q ^ 2) ∧
    P.Dom (dist p q ^ 2) (Ray.ham a 0 p - Ray.speed a 0 q ⬝ᵥ p) := /-impl-/ by
  simp only [dist_eq_norm]
  let g : ℋ ℝ := Ray.ham a 0 p - Ray.speed a 0 q ⬝ᵥ p
  let r : ℋ ℝ := Ray.energy a 0 p / Ray.energy a 0 q
  change P.Dom g _ ∧ P.Dom _ g
  have both : Ev (0 ≤ g ∧
      2*Ray.energy a 0 q/a.lapse*g ≤ Ray.energy a 0 (p-q)^2 ∧
      2*Ray.energy a 0 p/a.lapse*g = Ray.energy a 0 (p-r • q)^2 ∧
      ‖p-q‖ ≤ 2 * len (p-r • q)) := by
    evt [h1, h.temporal] with h1 ha
    have pn : p ≠ 0 := len_pos.mp (by rw [h1.1]; norm_num)
    have qn : q ≠ 0 := len_pos.mp (by rw [h1.2]; norm_num)
    have pe := Ray.energy_pos.mpr ((Ray.radicand_zero_pos ha).mpr pn)
    have qe := Ray.energy_pos.mpr ((Ray.radicand_zero_pos ha).mpr qn)
    have l := ha.lapse_pos
    have hr : r * Ray.energy a 0 q = Ray.energy a 0 p := div_mul_cancel₀ _ qe.ne'
    have lo := gap_eq ha qn p r
    rw [mul_assoc 2, hr, sub_self, zero_pow (by decide), sub_zero] at lo
    have hi := gap_eq ha qn p 1
    rw [mul_one, one_smul] at hi
    exact ⟨nonneg_of_mul_nonneg_right (lo.ge.trans' (sq_nonneg _)) (by positivity),
      hi.le.trans (sub_le_self _ (sq_nonneg _)), lo,
      via_dir h1.1 h1.2 (div_nonneg pe.le qe.le)⟩
  simp only [Ev.and_iff] at both h1
  obtain ⟨pos, hi, lo, de⟩ := both
  constructor
  · have qe : P.Dom (1 : ℋ ℝ) (Ray.energy a 0 q) := by
      dominance only [h.lo_energy q, h1.2, len_bd (P := P) q]
    have ne : Ev (0 ≤ Ray.energy a 0 q) := by evt []; exact Real.sqrt_nonneg _
    dominance! only [qe, ne, pos, hi, h.pos_lapse, h.lapse, h.energy (p-q)]
  · have pe : P.Dom (Ray.energy a 0 p) 1 := by
      have np : Ev (‖p‖ ≤ len p) := by evt []; exact norm_le_len _
      dominance only [np, h1.1, h.energy p]
    dominance! only [pe, de, len_bd (P := P) (p-r • q), lo, h.lo_energy (p-r • q), h.lo_lapse]

-- begin internal

private lemma rad (hp : P.Dom (1 : ℋ ℝ) ‖p‖) :
    Ev (0 < Ray.radicand a 0 p) ∧ P.Dom (1 : ℋ ℝ) (Ray.radicand a 0 p) := by
  have pn : Ev (p ≠ 0) := by dominance only [hp]
  have hr : Ev (0 < Ray.radicand a 0 p) := by
    evt [h.temporal, pn] with h pn; exact (Ray.radicand_zero_pos h).mpr pn
  have e := h.lo_energy p
  unfold Ray.energy at e
  exact ⟨hr, by dominance only [hr, e, hp]⟩

-- end internal

end Adm

/-! ## Symbol estimates -/

namespace Twin

variable {a b : ℋ (E → Mat (n+1))}
  (h : P.Twin k a b x c d m)
  (ha : P.Adm (a x)) (hb : P.Adm (b x))
include h ha hb

-- begin internal

omit h ha hb

private lemma dot {v v' w w' : ℋ (E → X n)} (hv : P.Twin k v v' x c d m)
    (hw : P.Twin k w w' x c d m) :
    P.Twin k (fun y => v y ⬝ᵥ w y) (fun y => v' y ⬝ᵥ w' y) x c d m := by
  exact hv.bilinear hw (dotCLM _)

private lemma mv {v v' : ℋ (E → X n)} {A B : ℋ (E → Mat n)}
    (hA : P.Twin k A B x c d m) (hv : P.Twin k v v' x c d m) :
    P.Twin k (fun y => (A y).mv (v y)) (fun y => (B y).mv (v' y)) x c d m :=
  pi fun i => (hA.apply i).dot hv

include h ha hb
private lemma inv_a :
    P.Twin k (fun y => (a y).inv) (fun y => (b y).inv) x c d m := by
  refine h.mat_inv ?_ ha.inv hb.inv
  evt [ha.temporal, hb.temporal] with ha hb
  exact ⟨ha.lorentz.det, hb.lorentz.det⟩

-- end internal

lemma lapse :
    P.Twin k (fun y => (a y).lapse) (fun y => (b y).lapse) x c d m := /-impl-/ by
  have t := (((h.inv_a ha hb).apply 0).apply 0).neg.sqrt (ha.pos_00.and hb.pos_00) ha.lo_00 hb.lo_00
  exact t.inv (by dominance! only [ha.lo_00, ha.pos_00]) (by dominance! only [hb.lo_00, hb.pos_00])

lemma shift :
    P.Twin k (fun y => (a y).shift) (fun y => (b y).shift) x c d m := /-impl-/ by
  have t := (h.inv_a ha hb).apply 0
  have r := (t.apply 0).inv (by dominance! only [ha.lo_00]) (by dominance! only [hb.lo_00])
  unfold Mat.shift
  simp only [div_eq_mul_inv]
  exact pi fun i => (t.apply _).neg.mul r

lemma normal :
    P.Twin k (fun y => (a y).normal) (fun y => (b y).normal) x c d m := /-impl-/
  (h.lapse ha hb).neg.smul ((h.inv_a ha hb).mv (fixed dtCov))

variable {p q : ℋ (E → X n)} (hp : P.Twin k p q x c d m)
  (hl : P.Dom (1 : ℋ ℝ) ‖p x‖) (hr : P.Dom (1 : ℋ ℝ) ‖q x‖)
include hp hl hr

lemma energy :
    P.Twin k (fun y => Ray.energy (a y) 0 (p y))
      (fun y => Ray.energy (b y) 0 (q y)) x c d m := /-impl-/ by
  have s : P.Twin k (fun y => (a y).slice) (fun y => (b y).slice) x c d m :=
    pi fun i => pi fun j => (h.apply i.succ).apply j.succ
  have t := s.mat_inv (by
    evt [ha.temporal, hb.temporal] with ha hb
    exact ⟨ha.slice_posDef.det, hb.slice_posDef.det⟩) ha.slice_inv hb.slice_inv
  obtain ⟨pa, ra⟩ := ha.rad (p x) hl
  obtain ⟨pb, rb⟩ := hb.rad (q x) hr
  unfold Ray.energy
  refine sqrt ?_ (pa.and pb) ra rb
  simp only [Ray.radicand, add_zero, Mat.bil_eq_dot]
  exact hp.dot (t.mv hp)

lemma ham :
    P.Twin k (fun y => Ray.ham (a y) 0 (p y))
      (fun y => Ray.ham (b y) 0 (q y)) x c d m := /-impl-/ by
  exact ((h.lapse ha hb).mul (h.energy ha hb hp hl hr)).sub ((h.shift ha hb).dot hp)

lemma cov :
    P.Twin k (fun y => Ray.cov (a y) 0 (p y))
      (fun y => Ray.cov (b y) 0 (q y)) x c d m := /-impl-/ by
  have c := (h.ham ha hb hp hl hr).neg.prodMk hp
  exact c.clm (X.consEquiv n).toContinuousLinearEquiv.toContinuousLinearMap

lemma vel :
    P.Twin k (fun y => Ray.vel (a y) 0 (p y))
      (fun y => Ray.vel (b y) 0 (q y)) x c d m := /-impl-/
  (h.inv_a ha hb).mv (h.cov ha hb hp hl hr)

lemma clock :
    P.Twin k (fun y => Ray.clock (a y) 0 (p y))
      (fun y => Ray.clock (b y) 0 (q y)) x c d m := /-impl-/ by
  unfold Ray.clock
  simp only [div_eq_mul_inv]
  exact (h.lapse ha hb).mul ((h.energy ha hb hp hl hr).inv
    (hl.trans (ha.lo_energy (p x)).norm) (hr.trans (hb.lo_energy (q x)).norm))

lemma speed :
    P.Twin k (fun y => Ray.speed (a y) 0 (p y))
      (fun y => Ray.speed (b y) 0 (q y)) x c d m := /-impl-/ by
  exact (h.clock ha hb hp hl hr).smul ((h.vel ha hb hp hl hr).clm (X.tailL _))

lemma rhsJet {A B : ℋ (E → X (n+1) →L[ℝ] Mat (n+1))}
    (hA : P.Twin k A B x c d m) :
    P.Twin k (fun y => Ray.rhsJet (a y) 0 (p y) (A y) 0)
      (fun y => Ray.rhsJet (b y) 0 (q y) (B y) 0) x c d m := /-impl-/ by
  unfold Ray.rhsJet Ray.delta
  simp only [Mat.bil_eq_dot, div_eq_mul_inv]
  refine (h.speed ha hb hp hl hr).prodMk (pi fun i => ?_)
  have v := h.vel ha hb hp hl hr
  have z := hA.clm (ContinuousLinearMap.apply ℝ _ (Pi.single i.succ 1))
  exact (((h.clock ha hb hp hl hr).mul (fixed _)).mul ((fixed 0).sub (v.dot (z.mv v)))).neg

end Twin

end Gauge

namespace Ray

/-! ## Application to the vector field -/

variable {P : Gauge} {n : ℕ} {k : ℕ∞} {G : ℋ (X (n+1) → Mat (n+1))}
  {t : ℋ ℝ} {z : ℋ (Phase n)}

-- begin internal

open Filter Topology Gauge

-- end internal

/-- Isotropic symbol control of null vector field. `d` is a spatial
scale (at most unit gauge size). -/
lemma drift_rhs {d : ℋ ℝ} (hd : P.Dom d 1) (hne : Ev (d ≠ 0))
    (ht : Ev (TemporalAt 1 G (event t z))) (ha : P.Adm (G (event t z)))
    (hg : P.Drift k G (event t z) (fun _ => d⁻¹) d)
    (hG : P.Dom (fderiv ℝ G (event t z)) 1)
    (hG' : P.Drift k (fderiv ℝ G) (event t z) (fun _ => d⁻¹) d)
    (hp : P.Dom z.2 1) (hl : P.Dom (1 : ℋ ℝ) ‖z.2‖) :
    P.Dom (rhs G 0 t z) 1 ∧
    P.Drift k (fun q => rhs G 0 q.1 q.2) (t, z) (fun _ => d⁻¹) d := /-impl-/ by
  have u : P.Drift k (fun x => x) (t, z) (fun _ => d⁻¹) d :=
    Drift.of_linear (ContinuousLinearMap.id ℝ _) (fun _ => by dominance only [hne])
  have e : P.Drift k (fun x => event x.1 x.2) (t, z) (fun _ => d⁻¹) d :=
    (u.fst.prodMk u.snd.fst).clm (X.consEquiv n).toContinuousLinearEquiv.toContinuousLinearMap
  have ef := e.fits (d := fun _ => d⁻¹) (fun _ => by dominance only)
  have a := (hg.comp (x := (t, z)) (f := Function.uncurry event) ef).twin ha.bd hd
  have b := (hG'.comp (x := (t, z)) (f := Function.uncurry event) ef).twin hG hd
  have c := a.rhsJet ha ha (u.snd.snd.twin hp hd) hl hl b
  have pn : Ev (z.2 ≠ 0) := by dominance only [hl]
  have eq : Ev ((fun x => rhs G 0 x.1 x.2) =ᶠ[𝓝 (t, z)] fun x =>
      rhsJet (G (event x.1 x.2)) 0 x.2.2 (fderiv ℝ G (event x.1 x.2)) 0) := by
    evt [ht, pn] with h p
    filter_upwards [(event_reg t z).continuousAt.eventually (h.eventually (by simp)),
      continuousAt_id.snd.snd.eventually_ne p] with x h p
    rw [rhs_eq (μ := 0) h (by exact contDiffAt_const) ((radicand_zero_pos h.temporal).mpr p)]
    simp
  exact ⟨(c.1.congr eq).val, c.drift.congr eq⟩

-- begin internal

private lemma drift_one {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : ℋ (X n → F)} {x : ℋ (X n)}
    (hf : Ev (CAt 1 f x)) (h : P.Dom (fderiv ℝ f x) 1) :
    P.Drift 1 f x (fun _ => (1 : ℝ)⁻¹) 1 := by
  refine Drift.build1 (UCAt.of_ev hf) fun i => ?_
  simpa only [pd, inv_one] using h.eval (Dom.const (axis _ i))

-- end internal

lemma dom_of_size {x : ℋ (X (n+1))} (h : Ev (TemporalAt k G x))
    (hs : P.Dom (size G x) 1) :
    P.Adm (G x) ∧ P.Dom (fderiv ℝ G x) 1 ∧ P.Dom (fderiv ℝ (fderiv ℝ G) x) 1 := /-impl-/ by
  unfold size at hs
  have ha : Ev (Temporal (G x)) := by evt [h] with h; exact h.temporal
  have hn : Ev (0 ≤ temporalSize (G x)) := by
    evt [ha] with h; have := h.lapse_pos; unfold temporalSize; positivity
  refine ⟨⟨ha, ?_⟩, ?_, ?_⟩ <;> dominance! only [hn, hs]

lemma sym_one_rhs (ht : Ev (TemporalAt 2 G (event t z)))
    (hs : P.Dom (size G (event t z)) 1)
    (hp : P.Dom z.2 1) (hl : P.Dom (1 : ℋ ℝ) ‖z.2‖) :
    P.Sym 1 (fun q => rhs G 0 q.1 q.2) (t, z) (fun _ => 1) 1 := /-impl-/ by
  obtain ⟨a, b, c⟩ := dom_of_size ht hs
  have ht' : Ev (TemporalAt 1 G (event t z)) := by
    evt [ht] with h; exact h.of_le (by norm_num)
  obtain ⟨v, d⟩ := drift_rhs (d := 1) Dom.refl (Ev.all one_ne_zero) ht' a
    (drift_one (by evt [ht'] with h; exact h.smooth) b) b
    (drift_one (by evt [ht] with h; est [h.smooth]) c) hp hl
  simpa only [inv_one] using d.sym v

end Ray

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors
