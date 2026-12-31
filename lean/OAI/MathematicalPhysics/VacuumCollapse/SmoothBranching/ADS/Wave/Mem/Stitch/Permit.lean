module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Mem.Stitch.Roster

/-!
# Inner products of localized arrows

The `Post.vector` realization preserves the patch inner product
with a simple scale factor. This is part of the Office estimates
(two visitors plus two streamers, ADS hcell).

As a proof trick, round the patch frequency and use the general
winding-packet kinematics. Wind by an integer and put the leftover
modulation inside the local window: this makes the global angular
carrier periodic.

-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Mem.Stitch

set_option autoImplicit false

@[expose] public section

noncomputable section

open ZoomCalc Pack
open scoped ComplexConjugate

variable [Zoom] {r m : ℝ} {ℓ : K}

open Hunt

namespace Calendar

/-! ## Periodize a tile -/

def page (ℓ : K) (u : Tile) : Pattern KC :=
  fun ψ y => u (wrapAngle ψ/ℓ,y)

variable {u v : Tile} {ψ : K} {y : Y}

section
variable (l : Pitch r m ℓ)
include l

theorem band_near (hu : Band m u) (h : u (ψ/ℓ,y) ≠ 0) : High 0 ψ := by
  zprice [l.small,l.nonneg,l.price,show Price (-m) (ψ/ℓ) from (hu.support _ h).fst]

theorem web (hu : Band m u) : Web (r+m) m m (page ℓ u) where
  periodic := periodicAngle_wrapAngle.post (fun θ y => u (θ/ℓ,y))
  lifts := by
    refine LiftsOn.id.fst.post_wrap_angle (g := fun z θ => u (θ/ℓ,z.2))
      (((LiftsOn.id.snd.div (.const _) (fun _ _ => l.pos.ne')).pair
        (.snd (.fst .id))).post hu.lifts) ?_
    intro _ _ _
    exact (not_ne_iff.mp (mt (band_near l hu) (by zprice []))).trans
      (not_ne_iff.mp (mt (band_near l hu) (by zprice []))).symm
  support _ _ h := (hu.support _ h).snd
  hol ψ y := by
    intro path d g
    have step t (ht : t ∈ delta) : High 0 ((path t).1 - ψ) :=
      High.mono (g ht).1 (by price [l.r_pos,l.nonneg])
    by_cases h : High 0 (wrapAngle ψ)
    · -- Wraps track increments exactly.
      let first (t : K) := wrapAngle (path t).1
      have inc t ht : first t - wrapAngle ψ = (path t).1 - ψ :=
        wrapAngle_inc h (step t ht)
      have a : Arc first := ((d.fst.sub (.const ψ)).add (.const (wrapAngle ψ))).congr
        (fun t ht => (sub_eq_iff_eq_add.mp (inc t ht)).symm)
      have b : Arc (fun t => first t / ℓ) := by
        simp only [div_eq_mul_inv]; exact a.mul (.const _)
      refine hu.hol (wrapAngle ψ/ℓ,y) (b.pair d.snd) ?_
      intro t ht; refine high_prod_iff.mpr ⟨?_,(g ht).2⟩
      change High _ (first t / ℓ - wrapAngle ψ / ℓ)
      rw [← sub_div,inc t ht]; zprice [show High _ _ from (g ht).1,l.price]
    · refine (Arc.const 0).congr (fun t ht => (not_ne_iff.mp (fun e => h ?_)).symm)
      rw [← sub_sub_cancel (path t).1 ψ]
      exact (band_near l hu e).wrapAngle_sub (step t ht).wrap_angle

end

/-! ## Kip integration -/

def spine (u v : Tile) (t : K) := kip2 (fun y => u (t,y)) (fun y => v (t,y))

section
variable [Rack] (l : Pitch r m ℓ) (hu : Band m u) (hv : Band m v)
include hu hv

theorem spine_lifts : Lifts (spine u v) :=
  liftsOn_kip2 (hu.lifts.restrict _) (hv.lifts.restrict _)
    (fun t _ y ne _ => (hu.support (t,y) ne).snd)

theorem spine_mass : kip2 u v = integralZ volumeZ (spine u v) :=
  volumeZ_prod (hu.bilinear hv kipLinear).softZ.integrableZ

include l

theorem page_mass (α : K) :
    fan ℓ • (∫ᶻ ψ, kip2 (page ℓ u (ψ-α)) (page ℓ v (ψ-α)) ∂circleZ)
      = kip2 u v := by
  let g := spine u v
  have hx : ∀ t, g t ≠ 0 → |t| < K.pi / ℓ := by
    intro t h
    have ht : Price (-m) t := by
      by_contra e
      have z : (fun y => u (t,y)) = 0 :=
        funext fun y => not_ne_iff.mp (fun ne => e (hu.support (t,y) ne).fst)
      exact h (by unfold g; rw [spine,z,kip2_zero_left])
    zprice +sign [ht,K.pi_pos,l.price,l.pos,l.nonneg,l.small]
  have f := spine_lifts hu hv
  simp only [sub_eq_add_neg]
  change fan ℓ • (∫ᶻ ψ, g (wrapAngle (ψ + -α)/ℓ) ∂circleZ) = _
  rw [circleZ_translate (-α) (periodicAngle_wrapAngle.post (fun t => g (t/ℓ)))
    (lifts_wrapAngle_div l.pos f hx),spine_mass hu hv]
  exact circleZ_wrapAngle_div l.pos f hx

end

/-! ## Choose a rounding -/

def index (p : Post) (ℓ : K) := K.floor (p.g / ℓ^2)

def fraction (p : Post) (ℓ : K) := p.g / ℓ^2 - index p ℓ

def grid (p : Post) (ℓ : K) : K → K :=
  fun _ => index p ℓ * ℓ^2

def slackHz (p : Post) (ℓ : K) := fraction p ℓ * ℓ

def base (p : Post) (ℓ : K) := stamp ℓ (grid p ℓ) p.α

def layer (p : Post) (ℓ : K) (u : Tile) :=
  conj (base p ℓ) • dye (mode (slackHz p ℓ)) u

def insert (p : Post) (ℓ : K) (u : Tile) : Pattern KC :=
  fun ψ => page ℓ (layer p ℓ u) (ψ-p.α)

theorem price_floor_gap (x : K) : Price 0 (x - x.floor) :=
  Price.one.of_abs_le (by
    rw [abs_of_nonneg (sub_nonneg.mpr (K.floor_le _)),abs_one]
    exact (sub_lt_iff_lt_add'.mpr (K.lt_floor_add_one x)).le)

variable {p : Post} {t : K}

theorem grid_wind (he : ℓ ≠ 0) : Wind ℓ (grid p ℓ) := by
  unfold Wind grid
  rw [circleZ_const,mul_div_cancel_right₀ _ (pow_ne_zero _ he)]
  exact IntK.floor _

/-- Modulation doesn't affect the row pairing. -/
theorem insert_kip (p : Post) (ℓ ψ : K) (u v : Tile) :
    kip2 (insert p ℓ u ψ) (insert p ℓ v ψ) =
      kip2 (page ℓ u (ψ-p.α)) (page ℓ v (ψ-p.α)) := by
  obtain ⟨b,h⟩ : ∃ b, ∀ w, insert p ℓ w ψ = KC.phase b • page ℓ w (ψ-p.α) := by
    unfold insert page layer
    simp only [dye,Pi.smul_apply,smul_eq_mul,base,mode,stamp,KC.conj_phase,
      ← mul_assoc, ← KC.phase_add]
    exact ⟨_,fun _ => rfl⟩
  rw [h,h,kip2_smul_left,kip2_smul_right,KC.conj_phase,← mul_assoc,← KC.phase_add,
    neg_add_cancel,KC.phase_zero,one_mul]

theorem stick [RibbonTheory] (he : ℓ ≠ 0) (p : Post) (t : K) :
    stamp ℓ (grid p ℓ) (p.α + ℓ*t) * conj (base p ℓ) * mode (slackHz p ℓ) t =
      p.tone ℓ t := by
  unfold base grid
  rw [(Ribbon.const (p := 0) _).stamp_translate]
  rw [circleZ_const,mul_div_cancel_right₀ _ (pow_ne_zero _ he),mul_assoc (KC.phase _),
    mul_comm _ (conj _),conj_stamp_mul_self,mul_one,mode,← KC.phase_add,Post.tone]
  unfold slackHz fraction
  congr 1; field_simp; ring

theorem insert_signal [RibbonTheory] (he : ℓ ≠ 0) (p : Post) (u : Tile) (j : Fin 2) :
    p.vector ℓ j u = p.L.packOne ℓ j (grid p ℓ) (insert p ℓ u) := by
  have hp := ((grid_wind (p := p) he).periodic (.const _)).translate' p.α
  have e (x : K) : stamp ℓ (grid p ℓ) x = stamp ℓ (grid p ℓ) (p.α + ℓ*p.tick ℓ x) := by
    rw [Post.tick,mul_div_cancel₀ _ he]
    simpa only [add_sub_cancel] using (hp.wrapAngle_eq (x-p.α)).symm
  have d : (fun ψ => stamp ℓ (grid p ℓ) ψ • insert p ℓ u ψ) = p.wave ℓ u := by
    funext ψ y
    let t := p.tick ℓ ψ
    change stamp ℓ (grid p ℓ) ψ * (conj (base p ℓ) * (mode (slackHz p ℓ) t * u (t,y))) =
      p.tone ℓ t * u (t,y)
    rw [e ψ, ← mul_assoc, ← mul_assoc, stick he]
  have f := Line.packOne_stamp_add p.L ℓ j 0 (grid p ℓ) (insert p ℓ u)
  rw [zero_add,d] at f
  exact ((funext (p.packOne_wave ℓ j u)).symm.trans f.symm)

theorem insert_web [Rack] (l : Pitch r m ℓ) (hu : Band m u) :
    Web (r+m) m m (insert p ℓ u) := by
  have h : Price (-m) (slackHz p ℓ) := by
    unfold slackHz
    zprice [show Price 0 (fraction p ℓ) from price_floor_gap _,l.price,l.nonneg,l.small]
  have b : Band m (layer p ℓ u) := ((mode_ink h).dye_band hu).const_smul (conj (base p ℓ))
  unfold insert
  simp only [sub_eq_add_neg]
  exact (web l b).translate _

/-! ## Tuning -/

def row (p : Post) (ℓ : K) : RayRow :=
  ⟨p.L.frm,p.L.τ,fun _ => p.f/ℓ^2,fun _ => p.g/ℓ^2⟩

abbrev broad (r m : ℝ) := r + 3*m

def Rate (e : ℝ) (p : Post) (ℓ : K) := ExactPrice (-2*e) (p.f/ℓ^2)

variable (l : Pitch r m ℓ) (h : p.Mild m) {e : ℝ}
include l h

theorem rate : ∃ e, Rate e p ℓ := by
  obtain ⟨q,hq⟩ := exists_exact (div_ne_zero h.freq.pos.ne' (pow_ne_zero 2 l.pos.ne'))
  refine ⟨q/(-2),?_⟩
  rwa [Rate,mul_div_cancel₀ _ (by norm_num : (-2:ℝ) ≠ 0)]

theorem row_good : RowGood (broad r m) (row p ℓ) := by
  let E := p.f/ℓ^2
  have d : 0 < E := div_pos h.freq.pos (pow_pos l.pos _)
  unfold row
  constructor
  · exact h.valid.time
  · intro; exact d
  · change Price _ (p.f/ℓ^2)
    zprice [h.freq.price,l.price,l.nonneg]
  · change High _ (p.f/ℓ^2)⁻¹
    zprice [h.freq.low,l.price,l.nonneg,l.small]
  · intro; change ExactPrice _ (E/E); rw [div_self d.ne']; zprice []
  · intro; change Price _ (p.L.β*p.f/ℓ^2/E)
    rw [mul_div_assoc,mul_div_cancel_right₀ _ d.ne']
    exact h.valid.radius.price
  · intros; rw [sub_self]; zprice []
  · intros; rw [sub_self]; zprice []
  · intros; rfl
  · intros; rfl

theorem tuned (f : Rate e p ℓ) :
    Mem.Tuned (row p ℓ) (broad r m) r e ℓ p.L (grid p ℓ) := by
  have gap : Price (-(broad r m)) ((index p ℓ * ℓ^2)/ℓ^2 - p.g/ℓ^2) := by
    rw [mul_div_cancel_right₀ _ (pow_ne_zero _ l.pos.ne'), ← neg_sub]
    exact (price_floor_gap _).neg.mono (by price [l.nonneg,l.small])
  refine ⟨row_good l h,h.valid,rfl,rfl,l.price,f,.const _,grid_wind l.pos.ne',?_,?_,fun _ => gap⟩
  · intro; unfold grid; rw [difZ_const,zero_div]; zprice []
  · intro; unfold Post.g at gap; rw [mul_div_assoc p.L.β] at gap; exact gap

theorem insert_cut [Rack] (f : Rate e p ℓ) (hu : Band m u) :
    CutWeb (broad r m) r e (insert p ℓ u) :=
  (insert_web l hu).mono (by price [l.nonneg]) (by price [l.nonneg]) (by
    unfold Rate at f; zprice [f,h.freq.price,l.price,l.nonneg])

theorem vector_kip [Rack] [Kinematics] [RibbonTheory]
    (hu : Band m u) (hv : Band m v) (j : Fin 2) :
    fan ℓ • kip2 (p.vector ℓ j u) (p.vector ℓ j v) = ℓ^2 • kip2 u v := by
  obtain ⟨e,f⟩ := rate l h
  rw [insert_signal l.pos.ne', insert_signal l.pos.ne',
    (tuned l h f).packOne_kip2 j (insert_cut l h f hu) (insert_cut l h f hv),
    smul_comm,← page_mass l hu hv p.α]
  simp only [insert_kip]

end Calendar

/-! ## Localized pairing -/

variable {x z : Arrow}

def token (ℓ : K) (x z : Arrow) := kip2 (z.signal ℓ) (x.signal ℓ)
def traceMass (x z : Arrow) := if x.hel = z.hel then kip2 z.tile x.tile else 0

theorem token_zero (ne : x.hel ≠ z.hel) : token ℓ x z = 0 := by
  unfold token kip2
  refine (integralZ_congr' ?_).trans (integralZ_zero _)
  intro w _
  rw [kip_pi]
  refine Finset.sum_eq_zero (fun i _ => ?_)
  simp only [Arrow.signal,Post.vector]
  obtain rfl|e := eq_or_ne i x.hel
  · rw [Pi.single_eq_of_ne ne,kip_zero_left]
  · rw [Pi.single_eq_of_ne e,kip_zero_right]

theorem norm_tile [Rack] (hx : x.Easy m) : Price (-2.5*m) (knorm2 x.tile) := by
  refine (hx.1.2.price_knorm2 hx.2).mono ?_
  have s : Nat.card (Cart.Index PatchDom) = 3 := by
    change Nat.card (Unit ⊕ ((i : Fin 2) × Unit)) = 3
    simp
  rw [s]; norm_num; price []

theorem trace_price [Rack] (hx : x.Easy m) (hz : z.Easy m) :
    Price (-5*m) (traceMass x z) := by
  unfold traceMass; split
  · exact (hz.1.2.softZ.integrableZ.price_kip2 hx.1.2.softZ.integrableZ
      (norm_tile hz) (norm_tile hx)).mono (by price [])
  · zprice []

namespace Spool

variable [Rack] (l : Spool r m ℓ)
include l

theorem arrow_int (hx : x.Easy m) : IntegrableZ (x.signal ℓ) volumeZ :=
  (l.arrow_nice hx).ess.softZ.integrableZ

theorem token_far (hx : x.Easy m) (hz : z.Easy m)
    (fr : x.post.L.frm = z.post.L.frm) (far : ¬ Near (oblique r m) x.post z.post) :
    token ℓ x z = 0 := by
  unfold token kip2
  refine (integralZ_congr' ?_).trans (integralZ_zero _)
  intro w _
  by_cases a : x.signal ℓ w = 0
  · rw [a,kip_zero_right]
  by_cases b : z.signal ℓ w = 0
  · rw [b,kip_zero_left]
  have h := l.small_stage.posts.overlap (arrow_easy_mono hx l.small_ge).1
    (arrow_easy_mono hz l.small_ge).1 fr a b
  have e := l.oblique_le.trans (show _ ≤ nearFee r m by price [l.active])
  exact False.elim (far ⟨h.1.mono e,h.2.mono e⟩)

variable [Kinematics] [RibbonTheory]

theorem token_eq (hx : x.Easy m) (hz : z.Easy m) (eq : x.post = z.post) :
    fan ℓ • token ℓ x z = ℓ^2 • traceMass x z := by
  unfold traceMass
  split
  · rename_i e
    simp only [token,Arrow.signal,eq,e]
    exact Calendar.vector_kip l.toPitch hz.1.1 hz.1.2 hx.1.2 _
  · rw [token_zero ‹_›,smul_zero,smul_zero]

theorem arrow_norm (hx : x.Easy m) : Price (1.5*r - 2.5*m) (knorm2 (x.signal ℓ)) := by
  have e := l.token_eq hx hx rfl
  rw [fan,token,(l.arrow_int hx).kip2_self] at e
  zprice [l.price,trace_price hx hx,e]

theorem token_price (hx : x.Easy m) (hz : z.Easy m) :
    Price (3*r - 5*m) (token ℓ x z) :=
  ((l.arrow_int hz).price_kip2 (l.arrow_int hx) (l.arrow_norm hz)
    (l.arrow_norm hx)).mono (by price [])

end Spool

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Mem.Stitch
