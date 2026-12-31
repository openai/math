module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Mem.Hunt.Quartet
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseZPrice

/-!
# The collinear estimate and the tracking change of variables

Same line and heading in all slots: gain from the determinant square.
Near a diagonal tilt, alignment forces energy near-diagonality and
an angular relation. Thus:

* even for through helicities the singularity in the Haar weight can
  be paid using one remaining shutter angle;
* when tracking frequencies, the canonical aligning tilt varies slowly
  in its off-diagonal entry.

We also track the angles, positions and phases in the integral along
the motion. Unimodular quadratic chirps about the ruling remove **all**
potentially large phases and cancel exactly.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Mem.Hunt

set_option autoImplicit false

@[expose] public section

noncomputable section

open Pack ZoomCalc
open scoped ComplexConjugate

variable [Zoom]

open KSpin Quartet

variable {r m k t : ℝ} {ℓ s : K} {θ : Phases} {g : KS3} {j : Fin 4 → Fin 2}

namespace Stack

def quartet (q : Stack) (j : Fin 4 → Fin 2) : Quartet :=
  fun i => ⟨q.post i, j i, q.tile i⟩

def axis (q : Stack) : Sp :=
  (2:K) • (q.post 0).V

variable {q : Stack}

lemma Mild.quartet (h : q.Mild m) (j) : (q.quartet j).Mild m := h

lemma pos (i) :
    ((q.quartet j).head θ i).anchor.1 = spC (q.coeff θ i) q.axis := by
  rw [Head.anchor_fst, Head.coeff, axis, ← ofK_spC, ← mul_spC]
  change spC (2 * (K.sqrt (q.f i) : KC) * _) _ = _
  rw [coeff]
  rw [mul_assoc, mul_comm (2 : KC), show ((2:K):KC) = 2 by norm_num]
  rfl

lemma det (q : Stack) (j θ) :
    spdet ((q.quartet j).braPos θ).1 ((q.quartet j).braPos θ).2 = 0 := by
  simp only [braPos, pos, spdet_spC_left, spdet_spC_right, spdet_self, mul_zero]

lemma note (i) :
    ((q.quartet j).head θ i).note false = q.coeff θ i * (2 * KC.phase (q.α/2)) := by
  change 2 * (K.sqrt (q.f i) : KC) * KC.phase (θ i + q.α/2) = _
  rw [coeff, KC.phase_add]
  ring

private lemma chord {a b : KC} {i n l}
    (h : Chord r a b ((q.quartet j).head θ i) ((q.quartet j).head θ n)
      ((q.quartet j).head θ l)) :
    Price r (a * q.coeff θ i + b * q.coeff θ n - q.coeff θ l) := by
  have h' := h.pos false
  simp only [note, ← mul_assoc, ← add_mul, ← sub_mul] at h'
  zprice [h']

namespace Mild

variable (h : q.Mild m)
include h

lemma twist_gap (le : k ≤ r) (hit : (q.quartet j).Hit r m k θ g) (tr : Turn k t g) :
    Price (t-20000*m) (twist θ) ∧ Price (t-20000*m) q.gap := by
  have s := hit.aligned.song rfl rfl rfl rfl
  have hb := tr.size.price
  have l := tr.le.trans le
  have nn := h.nonneg
  have diag : Price (t-10000*m) ((qa g.1).normSq-1) := by
    rw [show (qa g.1).normSq-1 = -(qb g.1).normSq by linarith only [qa_qb g]]
    zprice [tr.nonneg, hb, nn]
  have u : Price (t-10000*m) (q.coeff θ 0 - qa g.1 * q.coeff θ 2) := by
    have x := chord s.left
    rw [add_sub_right_comm, ← neg_sub (q.coeff θ 0)] at x
    zprice [hb, h.price_coeff θ 3, x, nn, l]
  have v : Price (t-10000*m) (q.coeff θ 1 - conj (qa g.1) * q.coeff θ 3) := by
    have y := chord s.right
    rw [add_sub_assoc, ← neg_sub (q.coeff θ 1)] at y
    zprice [hb, h.price_coeff θ 2, y, nn, l]
  obtain ⟨a, b⟩ := h.near_diagonal (free_qa.price (qprice g)) diag u v
  exact ⟨b.mono (by linarith only [nn]), a.mono (by linarith only [nn])⟩

variable [RotateTheory] [WarpTheory]
variable [ElemTheory] [ArcTheory] [IntegrationTheory] [GenericTheory]
  [LinChangeTheory] [KIPTheory] [FourierTheory]
  [KHopfTheory] [KAreaRender] [KAreaSym]

variable [KAreaPrice]

variable (p : Cut r m k ℓ s) (hp : Price 0 q.tile)
include p hp

lemma price (nn : 0 ≤ t)
    (ok : (q.quartet j).Match → r ≤ t ∨ Low t (twist θ) ∨ Low t q.gap) :
    Price (5*r-260000*m-2*t) ((q.quartet j).track ℓ s θ) := by
  refine ((h.quartet j).price (w := 2*r-40000*m-2*t) p hp le_rfl
    (by rw [det]; exact .zero) ?_).mono (by linarith only)
  intro g u hit tr
  obtain ⟨a, b⟩ := h.twist_gap p.k_le hit tr
  refine ⟨by linarith only [p.nonneg, tr.nonneg, nn], fun match_ => ?_⟩
  zprice [ok match_, a, b, tr.le, p.k_le, p.nonneg]

lemma collinear (j : Fin 4 → Fin 2) :
    Price (4*r-10^8*m) (q.result ℓ s j) ∧
    ((j 0 ≠ j 2 ∨ j 1 ≠ j 3 ∨ Low m q.gap) →
      Price (5*r-10^8*m) (q.result ℓ s j)) := by
  constructor
  · refine ((h.quartet j).pole_box p (w := 5*r-260000*m) ?_ ?_).mono (by linarith only [p.nonneg])
    · intro θ
      exact h.price p hp (p.kpos.le.trans p.k_le) (fun _ => .inl le_rfl)
    · intro θ t lo
      exact h.price p hp (by unfold twist at lo; zprice [lo]) (fun _ => .inr (.inl lo))
  · intro iff_
    refine (h.quartet j).price_box p (fun θ =>
      (h.price p hp p.nonneg ?_).mono (by linarith only [p.nonneg]))
    rintro ⟨a, b⟩
    exact .inr (.inr ((iff_.resolve_left (not_not.mpr a)).resolve_left (not_not.mpr b)))

end Mild

/-! ## Canonical alignment -/

def spoke (q : Stack) (θ : Phases) (i l : Fin 4) : Sp :=
  ofCol (q.coeff θ i) (q.coeff θ l)

def pot (q : Stack) (θ : Phases) (i l : Fin 4) : KS3 := by
  classical
  let v := (q.mass i l)⁻¹ • q.spoke θ i l
  exact if h : v ⬝ᵥ v = 1 then ⟨v, h⟩ else 1

def aim (q : Stack) (θ : Phases) : KS3 :=
  q.pot θ 0 1 * (q.pot θ 2 3)⁻¹

def row (q : Stack) (θ : Phases) (i l : Fin 4) : Duo :=
  tilt (q.pot θ i l).1 (q.axis, 0)

namespace Mild
variable (h : q.Mild m)
include h

lemma pot_val (θ i l) :
    (q.pot θ i l).1 = (q.mass i l)⁻¹ • q.spoke θ i l := by
  have vv : q.spoke θ i l ⬝ᵥ q.spoke θ i l = q.mass i l * q.mass i l := by
    rw [spoke, dot_ofCol, h.norm_coeff, h.norm_coeff, Stack.mass, ← sq,
      K.sq_sqrt (h.freq_add i l).pos.le]
  simp only [pot]
  rw [dite_eq_left]
  rw [smul_dotProduct, dotProduct_smul, vv, smul_eq_mul, smul_eq_mul,
    inv_mul_cancel_left₀ (h.mass i l).pos.ne', inv_mul_cancel₀ (h.mass i l).pos.ne']

lemma pair_pos (j θ i l) :
    (((q.quartet j).head θ i).anchor.1, ((q.quartet j).head θ l).anchor.1)
      = q.mass i l • q.row θ i l := by
  rw [pos, pos, row, h.pot_val, free_tilt.smul_left, smul_smul,
    mul_inv_cancel₀ (h.mass i l).pos.ne', one_smul]
  simp [tilt, spoke]

lemma aim_err (j θ) :
    (q.quartet j).err θ (q.aim θ) =
      -((q.mass 0 1 - q.mass 2 3) • q.row θ 0 1) := by
  rw [err, braPos, ketPos, h.pair_pos, h.pair_pos, free_tilt.smul_right,
    row, ← tilt_mul, aim, inv_mul_cancel_right, row, sub_smul, neg_sub]

lemma aim_off (θ) :
    qb (q.aim θ).1 =
      (q.mass 0 1)⁻¹ • (q.mass 2 3)⁻¹ • q.slip θ := by
  rw [aim, qb_mul, qa_inv, qb_inv, h.pot_val, h.pot_val]
  simp only [free_qa.smul, free_qb.smul, spoke, qa_ofCol, qb_ofCol, KC.smul_def,
    map_mul, KC.conj_ofK, slip]
  ring

end Mild
end Stack

/-! ## Tracking the tilt

Along a tracked arc replace the tilt g by u times the aiming tilt
(which would send bra center positions exactly onto ket ones if the
pair energies matched). This is the change of variables in Haar.

The lemmas track:

* aiming tilt and error (bra positions to ket);
* for fixed u giving incidence somewhere, the tilt g, error,
  and difference from aim;
* relative stability of the off-diagonal entry of g.
-/

namespace Tracked
variable [ElemTheory] {q : K → Stack} (h : Tracked r m q)
include h

lemma axis : Trail (10^8*m) 0 (fun t => (q t).axis) :=
  ((Trail.const (show Price 0 (2:K) by zprice [])).smul
    (trail_V (h.post 0) (by linarith only [h.nonneg]))).mono (by norm_num)

variable [ArcTheory]

lemma den (i l) : Trail (10^8*m) (-4*m) (fun t => ((q t).mass i l)⁻¹) :=
  ((h.trail_mass i l).inv ((h.mild _ zero_mem_delta).mass i l).low
    (by linarith only [h.nonneg])).mono (by linarith only)

lemma pot (θ i l) : Trail (10^8*m) (-6*m) (fun t => ((q t).pot θ i l).1) :=
  (((h.den i l).smul (trail_lin free_ofCol
    ((h.trail_coeff θ i).pair (h.trail_coeff θ l)))).mono (by linarith only)).congr
      fun t ht => ((h.mild t ht).pot_val _ _ _).symm

lemma aim (θ) : Trail (10^8*m) (-12*m) (fun t => ((q t).aim θ).1) :=
  ((trail_bil free_qmul (h.pot θ 0 1) (trail_inv (h.pot θ 2 3))).mono
    (by linarith only)).congr fun _ _ => qmul_val _ _

lemma row (θ i l) : Trail (10^8*m) (-6*m) (fun t => (q t).row θ i l) :=
  (trail_bil free_tilt (h.pot θ i l) (h.axis.pair (.const Price.zero))).mono (by linarith only)

lemma pos (j θ) :
    Trail (10^8*m) (-8*m) (fun t => ((q t).quartet j).braPos θ) :=
  (((h.trail_mass 2 3).smul (h.row θ 2 3)).mono (by linarith only)).congr
    fun t ht => ((h.mild t ht).pair_pos _ _ _ _).symm

lemma aim_err (j θ) :
    Trail (10^8*m) (r-11*m) (fun t => ((q t).quartet j).err θ ((q t).aim θ)) :=
  ((h.trail_mass_diff.smul (h.row θ 0 1)).neg.mono (by linarith only)).congr
    fun t ht => ((h.mild t ht).aim_err _ _).symm

lemma tiltTrail (θ u) :
    Trail (10^8*m) (-12*m) (fun t => (u * (q t).aim θ).1) :=
  ((trail_bil free_qmul (.const (qprice u)) (h.aim θ)).mono
    (by linarith only)).congr fun _ _ => qmul_val _ _

variable {u : KS3} {c} (hc : c ∈ delta)
  (hit : ((q c).quartet j).Hit r m k θ (u * (q c).aim θ))

include hc hit

lemma offset : Price (r-10001*m) (u.1 - (1:KS3).1) := by
  let v := (q c).aim θ
  have diff := localize hit.price
    (((h.aim_err j θ).price hc).mono (by linarith only [h.nonneg]))
    (((h.mild c hc).quartet j).low_bra θ)
  change Price _ ((u*v).1-v.1) at diff
  have q := free_qmul.price diff (qprice v⁻¹)
  rw [free_qmul.sub_left, qmul_val, qmul_val, mul_inv_cancel_right, mul_inv_cancel] at q
  exact q.mono (by linarith only [h.nonneg])

lemma deviation :
    Trail (10^8*m) (r-10013*m) (fun t => (u * (q t).aim θ).1 - ((q t).aim θ).1) :=
  ((trail_bil free_qmul (.const (h.offset hc hit)) (h.aim θ)).mono (by linarith only)).congr
    fun t _ => by dsimp only; rw [free_qmul.sub_left, qmul_val, qmul_val, one_mul]

lemma err :
    Trail (10^8*m) (r-10021*m) (fun t => ((q t).quartet j).err θ (u * (q t).aim θ)) :=
  (((trail_bil free_tilt (h.deviation hc hit) (h.pos j θ)).mono (by linarith only)).add
    ((h.aim_err j θ).mono (by linarith only [h.nonneg]))).congr
      fun t _ => by dsimp only; rw [free_tilt.sub_left, Quartet.err, Quartet.err, sub_add_sub_cancel]

lemma off (le : k ≤ r) {e} (tr : Turn k e (u * (q c).aim θ)) :
    Trail (10^8*m) (e-20016*m) (fun t => qb (u * (q t).aim θ).1) := by
  obtain ⟨tw, gap⟩ := (h.mild c hc).twist_gap le hit tr
  have slip := h.trail_slip (by linarith only [h.nonneg, tr.le, le]) hc gap tw
  have base : Trail (10^8*m) (e-20016*m) (fun t => qb ((q t).aim θ).1) :=
    (((h.den 0 1).smul ((h.den 2 3).smul slip)).mono (by linarith only)).congr
      fun t ht => ((h.mild t ht).aim_off _).symm
  refine (((trail_lin free_qb (h.deviation hc hit)).mono
    (by linarith only [h.nonneg, tr.le, le])).add base).congr ?_
  intro t _
  simp only [free_qb.sub, sub_add_cancel]

lemma priceArc (p : Cut r m k ℓ s) (ne : mass s (u * (q c).aim θ).1 ≠ 0) :
    Arc fun t => mass s (u * (q t).aim θ).1 := by
  refine arc_mass p.spos (h.tiltTrail θ u).arc hc ne ?_
  intro e ex t ht
  have tr : Turn k e (u * (q c).aim θ) :=
    ⟨ex, by zprice [ex, free_qb.price (qprice (u * (q c).aim θ))], by zprice [ex, hit.off]⟩
  exact ((h.off hc hit p.k_le tr).between ht hc).mono (by linarith only [h.nonneg])

end Tracked

/-! ## Tracking the chirped fields -/

def Arrow.hush (a : Arrow) (ℓ θ : K) : Rad :=
  fun z => KC.phase (-chirp a.post.L a.post.α z) • a.leaf ℓ θ z

variable [RotateTheory] [WarpTheory]

lemma Arrow.Mild.hush {a : Arrow} (ha : a.Mild m) (p : WarpPitch r m ℓ) (θ z) :
    a.pin ℓ θ ((a.center ℓ θ).1 + z) =
    KC.phase (chirp a.post.L a.post.α ((a.center ℓ θ).1 + z)) • a.hush ℓ θ z := by
  rw [ha.open_pin p, Arrow.hush, smul_smul, ← KC.phase_add]
  have e : chirp a.post.L a.post.α ((a.center ℓ θ).1 + z) =
      chirp a.post.L a.post.α z + a.clock ℓ + pairZ (a.center ℓ θ).2 z :=
    chirp_at (x := a.head θ) ha.1.freq.pos.le _ _
  rw [e]
  congr 2
  abel

namespace Stack

def hum (q : Stack) (j : Fin 4 → Fin 2) (ℓ : K) (θ : Phases) (i l : Fin 4) : Twin :=
  pair ((q.quartet j i).hush ℓ (θ i)) ((q.quartet j l).hush ℓ (θ l))

def stride (q : Stack) (j : Fin 4 → Fin 2) (ℓ : K) (θ : Phases) (g : KS3) (v : Duo) : Duo :=
  tilt g.1 v + ℓ⁻¹ • (q.quartet j).err θ g

namespace Mild
variable {q : Stack} (h : q.Mild m) (p : WarpPitch r m ℓ)
include h p

lemma hum_pair (j θ i l) (z v : Duo)
    (e : z = ℓ⁻¹ • (((q.quartet j).head θ i).anchor.1, ((q.quartet j).head θ l).anchor.1) + v) :
    pair ((q.quartet j).pin ℓ θ i) ((q.quartet j).pin ℓ θ l) z =
    KC.phase (chirp q.L q.α z.1 + chirp q.L q.α z.2) • q.hum j ℓ θ i l v := by
  subst z
  change pair _ _ (((q.quartet j i).center ℓ (θ i)).1 + v.1,
    ((q.quartet j l).center ℓ (θ l)).1 + v.2) = _
  funext x y
  simp only [hum, pair, pin, (h.quartet j i).hush p, (h.quartet j l).hush p, Pi.smul_apply, smul_eq_mul]
  rw [mul_mul_mul_comm, KC.phase_add]
  rfl

lemma scan (j θ g v) :
    (q.quartet j).scan ℓ θ g v =
    kip (q.hum j ℓ θ 2 3 v)
      (D (v+ℓ⁻¹ • (q.quartet j).braPos θ) •
        coat g.1 (q.hum j ℓ θ 0 1 (q.stride j ℓ θ g v))) := by
  have e : tilt g.1 (v+ℓ⁻¹ • (q.quartet j).braPos θ)
      = ℓ⁻¹ • (q.quartet j).ketPos θ + q.stride j ℓ θ g v := by
    rw [free_tilt.add_right, free_tilt.smul_right, stride, err, smul_sub]; abel
  rw [Quartet.scan, spot, bra, ket, h.hum_pair p j θ 2 3 (v+ℓ⁻¹ • (q.quartet j).braPos θ) v (add_comm ..),
    h.hum_pair p j θ 0 1 _ _ e, (coat_linear _).map_smul, chirp_tilt,
    kip_smul_left, smul_comm, kip_smul_right, ← mul_assoc, KC.conj_phase, ← KC.phase_add,
    neg_add_cancel, KC.phase_zero, one_mul]

end Mild
end Stack

namespace Tracked
variable {q : K → Stack} (h : Tracked r m q) (p : Cut r m k ℓ s)
include h p

lemma leaf (j i α z) : Arc fun t => ((q t).quartet j i).leaf ℓ α z := by
  have mv : Post.Move (fun t => (q t).post i) (10000*m) := by
    have le : 10000*m ≤ 10^8*m := by linarith only [h.nonneg]
    have a := h.post i
    exact ⟨a.arc, fun t ht => (a.frm t ht).mono le, fun t ht => (a.time t ht).mono le,
      fun t ht => (a.radius t ht).mono le, fun t ht => (a.angle t ht).mono le,
      fun t ht => (a.freq t ht).mono le⟩
  have blow := p.toWarpPitch.law.arc_blowup mv (fun t ht => (h.mild t ht i).1)
    (j i) (.const curtain) (fun _ _ => band_curtain p.nonneg) (h.tile.apply i)
    (fun t ht => (h.mild t ht i).2)
  exact (Arc.const ℓ).smul ((Arc.const (KC.phase (winding (j i)*α))).smul'
    ((blow.apply (phase (-α) z)).linear (LinearMap.single K (fun _ => KC) (j i))))

variable [ElemTheory] [ArcTheory]

lemma hush (j i α) {v : K → Sp} (hv : Trail (10^8*m) (-20000*m) v) :
    Arc fun t => ((q t).quartet j i).hush ℓ α (v t) := by
  have tr := (trail_chirp (h.post i) (h.mild _ zero_mem_delta i).1.valid
    (by linarith only [h.nonneg]) hv).neg
  have ph := tr.arc.phase fun _ ht => (tr.move ht).price.mono (by linarith only [h.nonneg])
  have l : Arc fun t => ((q t).quartet j i).leaf ℓ α (v t) :=
    arc_diag (fun t u => ((q t).quartet j i).leaf ℓ α (v u))
      (fun t ht => (((h.mild t ht).quartet j i).band_leaf p.toWarpPitch α).hol (v 0)
        hv.arc (fun _ hu => (hv.move hu).mono (by linarith only [h.nonneg])))
      (fun _ _ => h.leaf p j i α _)
  exact ph.smul' l

lemma hum (j θ i l) {v : K → Duo} (hv : Trail (10^8*m) (-20000*m) v) :
    Arc fun t => (q t).hum j ℓ θ i l (v t) :=
  arc_pi_iff.mpr fun x => arc_pi_iff.mpr fun y =>
    ((h.hush p j i (θ i) hv.fst).apply x).mul ((h.hush p j l (θ l) hv.snd).apply y)

lemma scan_at {c} (hc : c ∈ delta) {u}
    (hit : ((q c).quartet j).Hit r m k θ (u * (q c).aim θ)) {v} (hv : Price (-(10000*m)) v) :
    Arc fun t => ((q t).quartet j).scan ℓ θ (u * (q t).aim θ) v := by
  have inv : Price (-r) ℓ⁻¹ := by zprice [p.price]
  have step : Trail (10^8*m) (-20000*m) (fun t => (q t).stride j ℓ θ (u * (q t).aim θ) v) :=
    ((trail_bil free_tilt (h.tiltTrail θ u) (.const hv)).mono (by linarith only [h.nonneg])).add
      (((Trail.const inv).smul (h.err hc hit)).mono (by linarith only [h.nonneg]))
  have ket := arc_coat (h.tiltTrail θ u).arc (h.hum p j θ 0 1 step)
  have det := hol_D ((Arc.const v).add ((Arc.const ℓ⁻¹).smul (h.pos j θ).arc))
    (Set.mapsTo_univ _ _)
  have bra := h.hum p j θ 2 3 (.const (hv.mono (by linarith only [h.nonneg])))
  exact (bra.bilinear (det.smul ket) kipLinear).congr fun t ht =>
    ((h.mild t ht).scan p.toWarpPitch _ _ _ _).symm

variable [IntegrationTheory] [GenericTheory]
  [LinChangeTheory] [KIPTheory] [FourierTheory]
  [KHopfTheory] [KAreaRender] [KAreaSym]

lemma line (j θ u) :
    Arc fun t => ((q t).quartet j).line ℓ s θ (u * (q t).aim θ) := by
  by_cases z : ∀ t ∈ delta, ((q t).quartet j).line ℓ s θ (u * (q t).aim θ) = 0
  · exact (Arc.const (0:KC)).congr fun _ ht => (z _ ht).symm
  push Not at z
  obtain ⟨c, hc, n⟩ := z
  have hit := ((h.mild c hc).quartet j).hit p n
  refine (h.priceArc hc hit p (left_ne_zero_of_smul n)).smul
    (arc_note p (fun t ht => (h.mild t ht).quartet j) fun v => ?_)
  by_cases hv : Price (-(10000*m)) v
  · exact h.scan_at p hc hit hv
  · refine (Arc.const (0:KC)).congr fun t ht => Eq.symm ?_
    exact Classical.byContradiction fun nz => hv (((h.mild t ht).quartet j).support p nz)

lemma result (j) : Arc fun t => (q t).result ℓ s j := by
  change Arc fun t => ((q t).quartet j).box ℓ s
  refine arc_box p (fun t ht => (h.mild t ht).quartet j) fun θ => ?_
  exact arc_track p (fun t ht => (h.mild t ht).quartet j) (fun t => (q t).aim θ)
    (fun u => h.line p j θ u)

end Tracked

/-! ## Assembly -/

variable [ElemTheory] [ArcTheory] [IntegrationTheory] [GenericTheory]
  [LinChangeTheory] [KIPTheory] [FourierTheory]
  [KHopfTheory] [KBridgeTheory]

lemma RayLaws.of_cut (p : Cut r m k ℓ s) : RayLaws r m k ℓ s where
  small_near L _ _ _ := Hunt.small_near p L
  wide_near hk _ _ _ := p.wide_near hk
  collinear _ j hm hp := hm.collinear p hp j
  arc_result h j := h.result p j
  two_mixed := p.two_mixed

omit [Zoom] in
theorem assembled : DispatchTheory where
  restoreLaws := laws_restore
  wideLaws := laws
  largeLaws := laws_large
  large_bracket hm hr _ hs lo _ _ hz hw _ := Test.bracket hm hr hs lo hz hw
  postLaws p h := postLaws ⟨p, by linarith only [h, p.nonneg]⟩
  rayLaws p h hk le hs size :=
    RayLaws.of_cut ⟨⟨p, by linarith only [h, p.nonneg]⟩, h, hk, le, hs, size⟩

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Wave.Mem.Hunt.assembled

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Mem.Hunt
