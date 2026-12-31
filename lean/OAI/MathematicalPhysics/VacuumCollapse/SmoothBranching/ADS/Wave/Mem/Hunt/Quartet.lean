module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Mem.Hunt.Signal
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseZPrice

/-!
# Four pinned slots

Two integrals remaining at fixed shutter angles: Haar in the tilt g
and volume (two slots). The latter has effectively bounded volume in
the bra offsets; the former pays three powers because incidence
localizes g to a tiny ball.

We will need the angular average even after both estimates, to pay a
capped pole; this file also sets that up.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Mem.Hunt

set_option autoImplicit false

@[expose] public section

noncomputable section

open Pack ZoomCalc
open scoped ComplexConjugate

variable [Zoom]

open KSpin
variable {r m k : ℝ} {ℓ s : K}

lemma Arrow.periodic_pin (a : Arrow) (ℓ : K) : PeriodicAngle (a.pin ℓ) := by
  intro x n hn
  funext z
  simp only [pin, Post.shot, Pi.mul_apply, Post.shutter, ← sub_sub,
    periodicAngle_wrapAngle.sub_period _ hn]

abbrev Quartet := Fin 4 → Arrow

namespace Quartet

variable (q : Quartet)

def Mild (m : ℝ) : Prop := ∀ i, (q i).Mild m

def Cheap : Prop := ∀ i, Price 0 (q i).tile

variable (ℓ s)

def box : KC :=
  wide_box s ((q 0).signal ℓ) ((q 1).signal ℓ) ((q 2).signal ℓ) ((q 3).signal ℓ)

def pin (θ : Phases) (i : Fin 4) : Rad :=
  (q i).pin ℓ (θ i)

def ket (θ : Phases) : Twin :=
  pair (q.pin ℓ θ 0) (q.pin ℓ θ 1)

def bra (θ : Phases) : Twin :=
  pair (q.pin ℓ θ 2) (q.pin ℓ θ 3)

def track (θ : Phases) : KC :=
  view s (q.ket ℓ θ) (q.bra ℓ θ)

def angle (α : K) : KC :=
  lens s ((q 0).pin ℓ α) ((q 1).signal ℓ) ((q 2).signal ℓ) ((q 3).signal ℓ)

def angles (α β : K) : KC :=
  lens s ((q 0).pin ℓ α) ((q 1).pin ℓ β) ((q 2).signal ℓ) ((q 3).signal ℓ)

def slice (α β γ : K) : KC :=
  lens s ((q 0).pin ℓ α) ((q 1).pin ℓ β) ((q 2).pin ℓ γ) ((q 3).signal ℓ)

lemma track_slice (α β γ δ : K) :
    q.track ℓ s ![α, β, γ, δ] =
    lens s ((q 0).pin ℓ α) ((q 1).pin ℓ β) ((q 2).pin ℓ γ) ((q 3).pin ℓ δ) := rfl

lemma periodic (α β γ : K) : PeriodicAngle (fun δ => q.track ℓ s ![α, β, γ, δ]) := by
  simp only [track_slice]
  exact ((q 3).periodic_pin ℓ).post (lens s _ _ _)

lemma twist_low {α β γ δ : K}
    (h : Low k (KC.phase δ - KC.phase (α+β-γ))) : Low k (twist ![α, β, γ, δ]) := by
  change Low k (KC.phase β * conj (KC.phase γ) - conj (KC.phase α) * KC.phase δ)
  have e : KC.phase β * conj (KC.phase γ) = conj (KC.phase α) * KC.phase (α+β-γ) := by
    simp only [KC.conj_phase, ← KC.phase_add]; congr 1; abel
  rw [e, ← mul_sub, ← neg_sub (KC.phase δ)]
  zprice [h]

def note (θ : Phases) (g : KS3) : KC :=
  noteAt g (q.ket ℓ θ) (q.bra ℓ θ)

def line (θ : Phases) (g : KS3) : KC :=
  mass s g.1 • q.note ℓ θ g

def spot (θ : Phases) (g : KS3) (z : Duo) : KC :=
  kip (q.bra ℓ θ z) (D z • coat g.1 (q.ket ℓ θ (tilt g.1 z)))

lemma note_spot (θ g) : q.note ℓ θ g = ∫ᶻ z, q.spot ℓ θ g z := rfl

def head (θ : Phases) (i : Fin 4) : Head :=
  (q i).head (θ i)

def ketPos (θ : Phases) : Duo :=
  ((q.head θ 0).anchor.1, (q.head θ 1).anchor.1)

def braPos (θ : Phases) : Duo :=
  ((q.head θ 2).anchor.1, (q.head θ 3).anchor.1)

def err (θ : Phases) (g : KS3) : Duo :=
  tilt g.1 (q.braPos θ) - q.ketPos θ

structure Hit (r m k : ℝ) (θ : Phases) (g : KS3) : Prop where
  off : Low k (qb g.1)
  diag : Low 0 (qa g.1)
  aligned : Aligned (r-10000*m) (tilt g.1) (q.head θ 0).anchor
    (q.head θ 1).anchor (q.head θ 2).anchor (q.head θ 3).anchor

variable {q ℓ s} {θ : Phases} {g : KS3}

lemma Hit.price (h : q.Hit r m k θ g) : Price (r-10000*m) (q.err θ g) :=
  h.aligned.1

lemma Mild.low_bra (h : q.Mild m) (θ) : Low (m/2) (q.braPos θ) :=
  fun hi => (q.head θ 2).low_pos (h 2).1.freq.pos (h 2).1.freq.low hi.fst

variable [RotateTheory] [WarpTheory]
variable [ElemTheory] [ArcTheory] [IntegrationTheory] [GenericTheory]
  [LinChangeTheory] [KIPTheory] [FourierTheory]
  [KHopfTheory] [KAreaRender] [KAreaSym]

-- common context

set_option linter.unusedSectionVars false

namespace Mild

variable (h : q.Mild m) (p : Cut r m k ℓ s)
include h p

lemma signal (i) : SoftZ ((q i).signal ℓ) := ((h i).band p.toWarpPitch).softZ

lemma pin (i θ) : SoftZ ((q i).pin ℓ θ) := ((h i).band_pin p.toWarpPitch θ).softZ

lemma ket (θ) : SoftZ (q.ket ℓ θ) := soft_pair (h.pin p _ _) (h.pin p _ _)

lemma bra (θ) : SoftZ (q.bra ℓ θ) := soft_pair (h.pin p _ _) (h.pin p _ _)

/-! ### Open the angles -/

lemma box : Unroll (q.box ℓ s) (q.angle ℓ s) := by
  rw [Quartet.box, p.box (h 0) (h 1) (h.signal p 2) (h.signal p 3)]
  exact p.unrollX (h 0) (h.signal p 1) (h.signal p 2) (h.signal p 3)

lemma angle (α) : Unroll (q.angle ℓ s α) (q.angles ℓ s α) :=
  p.unrollY (h.pin p 0 α) (h 1) (h.signal p 2) (h.signal p 3)

lemma angles (α β) : Unroll (q.angles ℓ s α β) (q.slice ℓ s α β) :=
  p.unrollW (h.pin p 0 α) (h.pin p 1 β) (h 2) (h.signal p 3)

lemma slice (α β γ) :
    Unroll (q.slice ℓ s α β γ) (fun δ => q.track ℓ s ![α, β, γ, δ]) := by
  simp only [track_slice]
  exact p.unrollZ (h.pin p 0 α) (h.pin p 1 β) (h.pin p 2 γ) (h 3)

lemma active (n : q.box ℓ s ≠ 0) : ∃ θ, q.track ℓ s θ ≠ 0 := by
  obtain ⟨α, n⟩ := (h.box p).ne n
  obtain ⟨β, n⟩ := (h.angle p α).ne n
  obtain ⟨γ, n⟩ := (h.angles p α β).ne n
  obtain ⟨δ, n⟩ := (h.slice p α β γ).ne n
  exact ⟨_, n⟩

variable {w : ℝ}

lemma price_box (cost : ∀ θ, Price w (q.track ℓ s θ)) : Price w (q.box ℓ s) :=
  (h.box p).price fun α => (h.angle p α).price fun β => (h.angles p α β).price
    fun γ => (h.slice p α β γ).price fun _ => cost _

lemma pole_box (base : ∀ θ, Price (w-2*r) (q.track ℓ s θ))
    (cost : ∀ θ t, Low t (twist θ) → Price (w-2*t) (q.track ℓ s θ)) :
    Price (w-r) (q.box ℓ s) := by
  refine (h.box p).price fun α => (h.angle p α).price fun β => (h.angles p α β).price fun γ => ?_
  rw [(h.slice p α β γ).eqn]
  exact price_pole (h.slice p α β γ).lifts (q.periodic _ _ _ _ _) (α+β-γ) (fun _ => base _)
    (fun _ _ lo => cost _ _ (twist_low lo))

/-! ### Haar -/

lemma track (θ) : q.track ℓ s θ = ∫ᶻ g, q.line ℓ s θ g ∂kProb3 :=
  view_haar p.spos (h.ket p θ).lifts (h.bra p θ)

lemma lifts_line (θ) : Lifts (q.line ℓ s θ) :=
  ((lifts_mass p.spos).comp (LiftsOn.id.ksph_val) (Set.mapsTo_univ _ _)).smul
    (lifts_note (h.ket p θ).lifts (h.bra p θ))

lemma hit (n : q.line ℓ s θ g ≠ 0) : q.Hit r m k θ g := by
  have ma := left_ne_zero_of_smul n
  obtain ⟨W, rfl, a⟩ := p.pin_align (h 0) (h 1) (h 3) (h.pin p 2 (θ 2))
    ((h 2).tagged p.toWarpPitch _) (right_ne_zero_of_smul n)
  refine ⟨low_off p.spos p.size.low _ ma, low_diag p.spos _ ma, ?_⟩
  rw [Arrow.center, smul_smul, mul_inv_cancel₀ p.pos.ne', one_smul] at a
  exact a

lemma witness (n : q.box ℓ s ≠ 0) : ∃ θ g, q.Hit r m k θ g := by
  obtain ⟨θ, n⟩ := h.active p n
  rw [h.track p] at n
  obtain ⟨_, -, e⟩ := point_of_int n
  exact ⟨_, _, h.hit p e⟩

lemma price_track [KAreaPrice] (cost : ∀ g, q.line ℓ s θ g ≠ 0 → Price w (q.line ℓ s θ g)) :
    Price (w+3*r-60000*m) (q.track ℓ s θ) := by
  rw [h.track p]
  by_cases z : integralZ kProb3 (q.line ℓ s θ) = 0
  · rw [z]; exact Price.zero
  obtain ⟨g₀, -, n⟩ := point_of_int z
  have pay g : Price w (q.line ℓ s θ g) := by
    obtain e|e := eq_or_ne (q.line ℓ s θ g) 0
    · rw [e]; exact Price.zero
    · exact cost _ e
  have bound := kArea_price (q := g₀) (h.lifts_line p θ) pay fun _ nz =>
    localize (h.hit p nz).price (h.hit p n).price (h.low_bra θ)
  rw [kProb_integral (h.lifts_line p θ)]
  norm_num at bound
  zprice [bound, exactPrice_mass_kArea 3, p.nonneg]

end Mild

def scan (ℓ : K) (q : Quartet) (θ : Phases) (g : KS3) (v : Duo) : KC :=
  q.spot ℓ θ g (v + ℓ⁻¹ • q.braPos θ)

lemma spot_bra {z : Duo} (h : q.spot ℓ θ g z ≠ 0) : q.bra ℓ θ z ≠ 0 := by
  contrapose! h
  rw [spot, h, kip_zero_left]

namespace Mild

variable (h : q.Mild m) (p : Cut r m k ℓ s)
include h p

lemma spot_int (θ g) : IntegrableZ (q.spot ℓ θ g) volumeZ := by
  obtain ⟨l, b, bnd⟩ := integrableZ_volumeZ.mp (h.bra p θ).integrableZ
  refine integrableZ_volumeZ.mpr ⟨?_, b, fun z n => bnd z (spot_bra n)⟩
  exact l.kip (lifts_D.smul (lifts_coat (.const _) ((h.ket p θ).lifts.comp
    (free_tilt.lifts (.const _) .id) (Set.mapsTo_univ _ _))))

lemma lifts_scan (θ g) : Lifts (q.scan ℓ θ g) :=
  (integrableZ_volumeZ.mp (h.spot_int p θ g)).1.comp (LiftsOn.id.add (.const _)) (Set.mapsTo_univ _ _)

lemma note (θ g) : q.note ℓ θ g = ∫ᶻ v, q.scan ℓ θ g v := by
  rw [note_spot]; exact (volumeZ_translate _ (h.spot_int p θ g)).symm

lemma offset {z} (n : q.spot ℓ θ g z ≠ 0) :
    Price (-(10000*m)) (z - ℓ⁻¹ • q.braPos θ) := by
  obtain ⟨a, b⟩ := pair_ne (spot_bra n)
  exact ⟨(h 2).offset p.toWarpPitch a, (h 3).offset p.toWarpPitch b⟩

lemma support {v} (n : q.scan ℓ θ g v ≠ 0) : Price (-(10000*m)) v := by
  simpa using h.offset p n

lemma price_note {w : ℝ} (cost : ∀ z, q.spot ℓ θ g z ≠ 0 → Price w (q.spot ℓ θ g z)) :
    Price (w-80000*m) (q.note ℓ θ g) := by
  have dim : Nat.card (Cart.Index Duo) = 8 := by
    change Nat.card (Cart.Index Sp ⊕ Cart.Index Sp) = 8
    rw [Nat.card_sum, card_index_pi_k, Nat.card_fin]
  rw [h.note p]
  refine (price_volumeZ (b := w) (h.lifts_scan p θ g) ?_ (fun _ => h.support p)).mono ?_
  · intro v
    obtain e|e := eq_or_ne (q.scan ℓ θ g v) 0
    · rw [e]; exact Price.zero
    · exact cost _ e
  · rw [dim]; push_cast; linarith only

lemma scan_int (θ g) : IntegrableZ (q.scan ℓ θ g) volumeZ :=
  integrableZ_volumeZ.mpr ⟨h.lifts_scan p θ g, _, fun _ => h.support p⟩

end Mild

section arc
variable {Q : K → Quartet} (p : Cut r m k ℓ s) (h : ∀ t ∈ delta, (Q t).Mild m)
include p h

lemma arc_box (a : ∀ θ, Arc fun t => (Q t).track ℓ s θ) :
    Arc fun t => (Q t).box ℓ s :=
  Unroll.arc (fun t ht => (h t ht).box p) fun α =>
    Unroll.arc (fun t ht => (h t ht).angle p α) fun β =>
      Unroll.arc (fun t ht => (h t ht).angles p α β) fun γ =>
        Unroll.arc (fun t ht => (h t ht).slice p α β γ) fun _ => a _

lemma arc_note {G : K → KS3} (a : ∀ v, Arc fun t => (Q t).scan ℓ θ (G t) v) :
    Arc fun t => (Q t).note ℓ θ (G t) :=
  (arc_integralZ (fun v _ => a v) (fun t ht => (h t ht).scan_int p θ _)).congr
    fun t ht => ((h t ht).note p θ _).symm

lemma arc_track (F : K → KS3) (a : ∀ u, Arc fun t => (Q t).line ℓ s θ (u * F t)) :
    Arc fun t => (Q t).track ℓ s θ := by
  refine (arc_integralZ_finite (μ := kProb3) (fun u _ => a u) ?_).congr ?_
  · intro t ht
    exact ((h t ht).lifts_line p θ).comp (lifts_mul .id (.const _)) (Set.mapsTo_univ _ _)
  · intro t ht
    exact (haar_right _ ((h t ht).lifts_line p θ)).trans ((h t ht).track p θ).symm

end arc

/-! ## The line bound

Helicity-preserving entries of the mixing matrix need no cost, and
other entries gain the eighth power of the off-diagonal mixing
coefficient. Keep a free target d for this gain, and e for the
determinant square.
-/

def Match (q : Quartet) : Prop :=
  (q 0).hel = (q 2).hel ∧ (q 1).hel = (q 3).hel

lemma pin_active {i j z} (n : q.pin ℓ θ i z j ≠ 0) : (q i).hel = j := by
  contrapose! n
  simp [pin, Arrow.pin, n.symm]

lemma match_of_active {z v i j} (n : q.bra ℓ θ z i j ≠ 0) (m : q.ket ℓ θ v i j ≠ 0) :
    Match q := by
  obtain ⟨a, b⟩ := mul_ne_zero_iff.mp n
  obtain ⟨c, d⟩ := mul_ne_zero_iff.mp m
  exact ⟨(pin_active c).trans (pin_active a).symm, (pin_active d).trans (pin_active b).symm⟩

variable {t d e w : ℝ} {z : Duo}

private lemma price_coat {v : HH} {i j}
    (hb : Price t (qb g.1)) (le : d ≤ 8*t)
    (hv : Price w v) (diag : Price (d+w) (v i j)) :
    Price (d+w) (coat g.1 v i j) := by
  have a := free_qa.price (qprice g)
  fin_cases i <;> fin_cases j <;> simp [coat] at diag ⊢ <;> try exact diag
  · zprice [diag, hb, a, le, hv 1 0]
  · zprice [diag, hb, a, le, hv 0 1]

lemma price_spot (hb : Price t (qb g.1)) (le : d ≤ 8*t) (diag : Match q → d ≤ 0)
    (det : Price e (D z)) (bra : Price w (q.bra ℓ θ z))
    (ket : Price w (q.ket ℓ θ (tilt g.1 z))) :
    Price (w+w+d+e) (q.spot ℓ θ g z) := by
  simp only [spot, kip_pi]
  apply Price.sum
  intro i _
  apply Price.sum
  intro j _
  by_cases n : q.bra ℓ θ z i j = 0
  · rw [n, kip_zero_left]; exact Price.zero
  have dz : Price (d+w) (q.ket ℓ θ (tilt g.1 z) i j) := by
    by_cases m : q.ket ℓ θ (tilt g.1 z) i j = 0
    · rw [m]; exact Price.zero
    · exact (ket i j).mono (by linarith only [diag (match_of_active n m)])
  simp only [kip_kc, Pi.smul_apply]
  zprice [det, bra i j, price_coat hb le ket dz]

namespace Mild
variable (h : q.Mild m) (p : Cut r m k ℓ s)
include h p

lemma price_pair (hp : q.Cheap) (θ i j) :
    Price (2*r-20000*m) (pair (q.pin ℓ θ i) (q.pin ℓ θ j)) := by
  have pp (i) : Price (r-10000*m) (q.pin ℓ θ i) := (h i).price_pin p.toWarpPitch (hp i) _
  intro v a b
  rw [pair]
  zprice [pp i v.1 a, pp j v.2 b]

lemma price_center (θ) : Price (-(r+2*m)) (ℓ⁻¹ • q.braPos θ) :=
  ⟨((h 2).center_price p.toWarpPitch (θ 2)).fst, ((h 3).center_price p.toWarpPitch (θ 3)).fst⟩

lemma base_det (θ) : Price (-4*m) (spdet (q.braPos θ).1 (q.braPos θ).2) := by
  have pay : Price (-2*m) (q.braPos θ) := by zprice [h.price_center p θ, p.price]
  exact (free_spdet.price pay.fst pay.snd).mono (by linarith only)

lemma price_D (n : q.spot ℓ θ g z ≠ 0) (le : e ≤ r)
    (det : Price (e-4*m) (spdet (q.braPos θ).1 (q.braPos θ).2)) :
    Price (-4*r+2*e-40000*m) (D z) := by
  let C := ℓ⁻¹ • q.braPos θ
  have a := h.offset p n
  have c := h.price_center p θ
  change Price _ (z-C) at a
  change Price _ C at c
  have pay : Price (-(r+2*m)) z := by zprice [a, c, p.room, p.nonneg]
  have ctr : Price (-2*r+e-4*m) (spdet C.1 C.2) := by
    simp only [C, Prod.smul_fst, Prod.smul_snd, free_spdet.smul_left, free_spdet.smul_right]
    zprice [det, p.price]
  have x := free_spdet.price a.fst pay.snd
  have y := free_spdet.price c.fst a.snd
  rw [Prod.fst_sub, free_spdet.sub_left] at x
  rw [Prod.snd_sub, free_spdet.sub_right] at y
  rw [D, detSq]
  zprice [x, y, ctr, le, p.nonneg]

lemma price_line (hp : q.Cheap) (le : e ≤ r)
    (det : Price (e-4*m) (spdet (q.braPos θ).1 (q.braPos θ).2))
    (ex : ExactPrice t (qb g.1))
    (ok : w ≤ 2*e+6*t) (diag : q.Match → w ≤ 2*e-2*t) :
    Price (w-160000*m) (q.line ℓ s θ g) := by
  let d := w-2*e+2*t
  have pay : Price (d+2*e-160000*m) (q.note ℓ θ g) := by
    refine (h.price_note p (w := d+2*e-80000*m) ?_).mono (by linarith only)
    intro z n
    refine (price_spot (d := d) ex.price ?_ ?_ (h.price_D p n le det)
      (h.price_pair p hp θ 2 3 z) (h.price_pair p hp θ 0 1 _)).mono (by linarith only)
    · dsimp [d]; linarith only [ok]
    · intro M; dsimp [d]; linarith only [diag M]
  rw [line]
  unfold d at pay
  zprice [pay, price_mass p.spos g ex.low]

end Mild

structure Turn (k t : ℝ) (g : KS3) : Prop where
  size : ExactPrice t (qb g.1)
  nonneg : 0 ≤ t
  le : t ≤ k

lemma Hit.turn (h : q.Hit r m k θ g) : ∃ t, Turn k t g := by
  have n : qb g.1 ≠ 0 := by zprice [h.off]
  obtain ⟨t, ex⟩ := exists_exact n
  exact ⟨_, ex, by zprice [ex, free_qb.price (qprice g)], by zprice [ex, h.off]⟩

variable [KAreaPrice]

namespace Mild
variable (h : q.Mild m) (p : Cut r m k ℓ s)
include h p

lemma price (hp : q.Cheap) (le : e ≤ r)
    (det : Price (e-4*m) (spdet (q.braPos θ).1 (q.braPos θ).2))
    (ok : ∀ g t, q.Hit r m k θ g → Turn k t g → w ≤ 2*e+6*t ∧ (q.Match → w ≤ 2*e-2*t)) :
    Price (3*r+w-220000*m) (q.track ℓ s θ) := by
  refine (h.price_track p (w := w-160000*m) ?_).mono (by linarith only)
  intro g n
  have hit := h.hit p n
  obtain ⟨_, tr⟩ := hit.turn
  exact h.price_line p hp le det tr.size (ok _ _ hit tr).1 (ok _ _ hit tr).2

lemma mixed {Goal : Prop} (pred : ∀ θ g, q.Hit r m k θ g → Low (2*m) (qb g.1) ∧ Goal) :
    (q.box ℓ s ≠ 0 → Goal) ∧
    (q.Cheap → Price (3*r-10^8*m) (q.box ℓ s)) := by
  constructor
  · intro n
    obtain ⟨_, _, hit⟩ := h.witness p n
    exact (pred _ _ hit).2
  · intro hp
    refine h.price_box p fun θ => ?_
    refine (h.price (e := 0) (w := -4*m) p hp (p.kpos.le.trans p.k_le)
      (by simpa using h.base_det p θ) ?_).mono (by linarith only [p.nonneg])
    intro g t hit tr
    exact ⟨by linarith only [p.nonneg, tr.nonneg], fun _ => by zprice [tr.size, (pred _ _ hit).1]⟩

end Mild
end Quartet

/-! ## Two mixed legs -/

namespace Socket

def fill (o : Socket) (a b c d : Arrow) : Quartet :=
  o.order (fun x y w z => ![x, y, w, z]) a b c d

variable {o : Socket} {a b c d : Arrow}

lemma all {P : Arrow → Prop} (ha : P a) (hb : P b) (hc : P c) (hd : P d) :
    ∀ i, P (o.fill a b c d i) := by
  intro i
  cases o <;> fin_cases i <;> simp [fill, order, *]

lemma box :
    o.order (wide_box s) (a.signal ℓ) (b.signal ℓ) (c.signal ℓ) (d.signal ℓ) =
    (o.fill a b c d).box ℓ s := by cases o <;> rfl

lemma song {θ : Phases} {g : KS3} (h : (o.fill a b c d).Hit r m k θ g)
    (f : a.post.L.frm = d.post.L.frm ∧ b.post.L.frm = d.post.L.frm ∧
      c.post.L.frm = d.post.L.frm) :
    ∃ x y w z, o.order (Song (r-10000*m) (qa g.1) (qb g.1))
      (a.head x) (b.head y) (c.head w) (d.head z) := by
  have e : ∀ i, (o.fill a b c d i).post.L.frm = d.post.L.frm :=
    all (P := fun v => v.post.L.frm = d.post.L.frm) f.1 f.2.1 f.2.2 rfl
  have s := h.aligned.song (e 0) (e 1) (e 2) (e 3)
  cases o
  · exact ⟨θ 0, θ 1, θ 2, θ 3, s⟩
  · exact ⟨θ 0, θ 2, θ 1, θ 3, s⟩
  · exact ⟨θ 0, θ 3, θ 1, θ 2, s⟩

end Socket

variable [RotateTheory] [WarpTheory]
variable [ElemTheory] [ArcTheory] [IntegrationTheory] [GenericTheory]
  [LinChangeTheory] [KIPTheory] [FourierTheory]
  [KHopfTheory] [KAreaRender] [KAreaSym]

-- common context

set_option linter.unusedSectionVars false
variable [KAreaPrice]

lemma Cut.two_mixed (p : Cut r m k ℓ s) (hk : k < r-10^8*m) (o : Socket) {A B : Post} {C D : Line}
    (h : SplitTwo m A.L B.L C D) :
  ∃ P Q : Post, ∀ {a b c d : Arrow},
    a.post = A → b.post = B → c.post.L = C → d.post.L = D →
    a.Mild m → b.Mild m → c.Mild m → d.Mild m →
    let val := o.order (wide_box s) (a.signal ℓ) (b.signal ℓ) (c.signal ℓ) (d.signal ℓ)
    (val ≠ 0 → Near (r-10^8*m) c.post P ∧ Near (r-10^8*m) d.post Q) ∧
    (Price 0 a.tile → Price 0 b.tile → Price 0 c.tile → Price 0 d.tile →
      Price (3*r-10^8*m) val) := by
  have le : r-10^8*m ≤ r-10000*m-4*m := by linarith only [p.nonneg]
  obtain ⟨P, Q, F⟩ := song_mixed (r := r-10000*m) (k := k) o h p.nonneg
    (by linarith only [p.room, p.nonneg]) (by linarith only [hk, p.nonneg])
  refine ⟨P, Q, ?_⟩
  rintro a b c d rfl rfl rfl rfl ha hb hc hd
  dsimp only
  rw [Socket.box]
  have mild : (o.fill a b c d).Mild m :=
    Socket.all (P := fun v => v.Mild m) ha hb hc hd
  let Goal := Near (r-10^8*m) c.post P ∧ Near (r-10^8*m) d.post Q
  have pred θ g (hit : (o.fill a b c d).Hit r m k θ g) : Low (2*m) (qb g.1) ∧ Goal := by
    obtain ⟨_, _, _, _, s⟩ := Socket.song hit h.frame
    obtain ⟨lo, w, z⟩ := F rfl rfl rfl rfl ha.1 hb.1 hc.1 hd.1
      (free_qa.price (qprice g)) (free_qb.price (qprice g)) hit.diag hit.off
      (by rw [KC.mul_conj, KC.mul_conj, ← KC.ofK_add, qa_qb, KC.ofK_one]) s
    exact ⟨lo, w.mono le, z.mono le⟩
  obtain ⟨active, pay⟩ := mild.mixed p pred
  exact ⟨active, fun x y w z => pay (Socket.all (P := fun v => Price 0 v.tile) x y w z)⟩

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Mem.Hunt
