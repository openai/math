module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WaveLongitude
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Mem.Mixed.Desk
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Mem.Stitch.Face

/-!
# Mixed-row diagonal

 ADS hcell, reflecting proof. We define a diagonal operator
 on mixed waves by a function of longitude per helicity
 component of the radiation field, on each of the two rows
 separately. This file treats the scalar multiplier.

 * Regularized delay `lag`. Compare this simple clipped
   formula with the true delay. Use clipping with a small positive
   price so that the regularized delays are actual `Ribbon`s even
   in the secondary geometry.
 * `draft`: the diagonal multiplier, using only these clipped
   delays against *base* mass, as well as kinematic detuning.
 * `gap`: detuning persists. In particular the multiplier
   never vanishes and its inverse, still a ribbon, is bounded
   at unit price.
 * `Ticket`: family condition for lifting.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Mem.Mixed

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section

noncomputable section

open scoped ZoomCalc.KGrow

open ZoomCalc Pack Hunt
open scoped Matrix ComplexConjugate

open Stitch

/-- Bundle of tools. -/
class Mill : Prop where
  rack : Rack
  logs : CLogTheory
  ribbon : RibbonTheory

attribute [scoped instance] Mill.rack Mill.logs Mill.ribbon

/-! ## Clipped delays between mixed and pure -/

variable [Request] [Design] [Block]

/-- Not so small that it interferes with width. -/
def grain : K := mon 0.001

theorem grain_pos : 0 < grain := mon_pos _

theorem grain_pay : ExactPrice 0.001 grain := .mon _

/-- Clipped law with free (non-persistent) separation. -/
def chute (k : Fabric) (t b θ : K) : K :=
  match k with
  | .flat =>
    (1-K.cos θ) * (roundSin grain θ - 1 -
      clipL grain (b*K.sin (θ/2)-t*K.cos (θ/2)))
  | .through => thruReg grain θ

def rush (k : Fabric) (t b : K) (m : K → K) (φ : K) :=
  ∫ᶻ θ, chute k t b θ * m (φ-θ) ∂circleZ

namespace Chute

section

variable [Mill]

theorem price (k t b θ) : Price 0 (chute k t b θ) := by
  cases k
  · simp only [chute]
    zprice [Stitch.price_roundSin grain θ,
      price_clipL grain (b*K.sin (θ/2)-t*K.cos (θ/2))]
  · simp only [chute,thruReg]
    zprice [Stitch.price_roundSin grain θ,Stitch.price_roundSin grain (θ-K.pi)]

variable {P R : Type} [Reps P R] {U : Set P} {t b θ : P → K}

theorem lifts_round (hθ : LiftsOn θ U) :
    LiftsOn (fun x => roundSin grain (θ x)) U :=
  ((LiftsOn.const _).mul (hθ.div (.const 2) (fun _ _ => two_ne_zero)).sin).post
    (lifts_clipL grain_pos)

theorem lifts (ht : LiftsOn t U) (hb : LiftsOn b U) (hθ : LiftsOn θ U) (k) :
    LiftsOn (fun x => chute k (t x) (b x) (θ x)) U := by
  have l := (LiftsOn.const 1).sub hθ.cos
  cases k
  · have s := hθ.div (.const 2) (fun _ _ => two_ne_zero)
    exact l.mul (((lifts_round hθ).sub (.const _)).sub
      (((hb.mul s.sin).sub (ht.mul s.cos)).post (lifts_clipL grain_pos)))
  · exact l.mul (((lifts_round hθ).sub (lifts_round (hθ.sub (.const _)))).sub (.const _))

theorem lift (k t b) : Lifts (chute k t b) := lifts (.const _) (.const _) .id k

theorem lifts_rush (ht : LiftsOn t U) (hb : LiftsOn b U) (hθ : LiftsOn θ U)
    {m : P → K → K} (hm : LiftsOn (Function.uncurry m) (Prod.fst ⁻¹' U)) (k) :
    LiftsOn (fun x => rush k (t x) (b x) (m x) (θ x)) U := by
  apply LiftsOn.integralZ_finite
  refine (lifts (ht.comp LiftsOn.id.fst (fun _ h => h.1)) (hb.comp LiftsOn.id.fst (fun _ h => h.1))
    LiftsOn.id.snd k).mul ?_
  exact hm.comp (LiftsOn.id.fst.pair ((hθ.comp LiftsOn.id.fst (fun _ h => h.1)).sub LiftsOn.id.snd))
    (fun _ h => h.1)

end

variable [Mill]

theorem arc_clip {f : K → K} (h : Arc f)
    (u : ∀ x ∈ delta, Price 0.1 (f x - f 0)) :
    Arc (fun x => clipL grain (f x)) :=
  arc_clipL grain_pos h fun x hx => by kgrow [u x hx,grain_pos,grain_pay]

theorem arc_round {f : K → K} (h : Arc f)
    (u : ∀ x ∈ delta, Price 0.1 (f x - f 0)) :
    Arc (fun x => roundSin grain (f x)) := by
  simp only [roundSin,div_eq_mul_inv]
  have v (x) (hx : x ∈ delta) : Price 0.1 (f x*2⁻¹ - f 0*2⁻¹) := by
    rw [← sub_mul]; zprice [u x hx]
  refine arc_clip ((Arc.const 2).mul ((h.mul (.const _)).sin
    (fun x hx => (v x hx).mono (by norm_num)))) (fun x hx => ?_)
  rw [← mul_sub]
  zprice [(v x hx).sin_sub]

theorem hol (k) {t b} (ht : Price 0 t) (hb : Price 0 b) (θ) :
    Hol (fun x : K × K => chute k t x.1 x.2) (disc 0.1 (b,θ)) := by
  intro f hf hu
  have u (x) (hx : x ∈ delta) : Price 0.1 (f x - f 0) := by
    rw [← sub_sub_sub_cancel_right _ _ (b,θ)]
    exact (mem_disc.mp (hu hx)).price.sub (mem_disc.mp (hu zero_mem_delta)).price
  have v x (hx : x ∈ delta) : Price 0 ((f x).2 - (f 0).2) := (u x hx).2.mono (by norm_num)
  have c := (Arc.const 1).sub (hf.snd.cos v)
  have r := arc_round hf.snd (fun x hx => (u x hx).2)
  cases k
  · apply c.mul
    apply (r.sub (.const _)).sub
    simp only [div_eq_mul_inv]
    have d x (hx : x ∈ delta) : Price 0.1 ((f x).2*2⁻¹ - (f 0).2*2⁻¹) := by
      rw [← sub_mul]
      zprice [show Price _ ((f x).2 - (f 0).2) from (u x hx).2]
    have a := hf.snd.mul (.const 2⁻¹)
    have v' := fun x hx => (d x hx).mono (by norm_num : (0:ℝ) ≤ 0.1)
    apply arc_clip ((hf.fst.mul (a.sin v')).sub ((Arc.const t).mul (a.cos v')))
    intro x hx
    rw [sub_sub_sub_comm,← mul_sub t,← sub_add_sub_cancel (_ * _) ((f 0).1* K.sin ((f x).2*2⁻¹)),
      ← sub_mul, ← mul_sub]
    have b₀ : Price 0.1 ((f 0).1 - b) := (mem_disc.mp (hu zero_mem_delta)).price.1
    have e : Price 0.1 ((f x).1 - (f 0).1) := (u x hx).1
    zprice [b₀,e,hb,(d x hx).sin_sub,(d x hx).cos_sub,ht]
  · exact c.mul ((r.sub (arc_round (hf.snd.sub (.const _))
      (by simpa using fun x hx => show Price 0.1 ((f x).2-(f 0).2) from (u x hx).2))).sub (.const _))

theorem rush_price {m : K → K} {p} (hm : Lifts m) (mp : Price p m) (k t b φ) :
    Price p (rush k t b m φ) :=
  price_circleZ (((lift k t b).mul (((LiftsOn.const _).sub .id).post hm)).restrict _)
    (fun _ _ => by simpa only [zero_add] using (price ..).mul (mp _))

theorem rush_sub {m n : K → K} {p} (hm : Lifts m) (hn : Lifts n) (e : Price p (m - n))
    (k t b φ) : Price p (rush k t b m φ - rush k t b n φ) := by
  simpa only [rush,Pi.sub_apply,mul_sub,integralZ_sub] using rush_price (hm.sub hn) e k t b φ

theorem rush_flip {k t b} {m : K → K} (hc : PeriodicAngle (chute k t b))
    (hm : Lifts m) (mp : PeriodicAngle m) (φ) :
    rush k t b m φ = ∫ᶻ ψ, chute k t b (φ-ψ) * m ψ ∂circleZ := by
  have p : PeriodicAngle (fun ψ => m (φ-ψ)) := by
    simp only [sub_eq_add_neg]
    exact (mp.translate' _).comp_neg
  rw [rush,← circle_flip (hc.mul p) ((lift ..).mul (((LiftsOn.const φ).sub .id).post hm)) φ]
  simp only [sub_sub_cancel]

theorem rush_close {k t b b' φ φ'} {m : K → K} (hc : PeriodicAngle (chute k t b))
    (hc' : PeriodicAngle (chute k t b')) (ht : Price 0 t) (hb : Price 0 b)
    (d : Price 0.8 (b-b')) (d' : Price 0.8 (φ-φ'))
    (hm : Lifts m) (mp : PeriodicAngle m) (q : Price 0 m) :
    Price 0.7 (rush k t b m φ - rush k t b' m φ') := by
  rw [rush_flip hc hm mp,rush_flip hc' hm mp,← integralZ_sub]
  have l b φ := ((((LiftsOn.const φ).sub .id).post (lift k t b)).mul hm)
  refine price_circleZ (((l _ _).sub (l _ _)).restrict _) (fun ψ _ => ?_)
  rw [← sub_mul]
  have g : Price 0.8 ((b,φ-ψ)-(b',φ'-ψ)) :=
    ⟨d,show Price _ ((φ-ψ)-(φ'-ψ)) from by rwa [sub_sub_sub_cancel_right]⟩
  exact (((hol k ht hb _).price_sub_disc (fun _ _ => price ..)
    mem_disc_self (g.sub_symm.high (by norm_num)) g).mul (q ψ)).mono (by norm_num)

end Chute

variable [Loom] [Through]

/-! ## Diagonal -/

namespace Desk
variable (D : Desk)

/-- Use the base sum of energy densities. -/
def weigh (i : Clr) (φ : K) := D.base.m i 0 φ + D.base.m i 1 φ

/-- Free clipped delay with mixed target line L (not requiring a
frequency) and pure source on line S. -/
def lag (k : Fabric) (L S : Line) := rush k (L.τ-S.τ) (L.β+S.β)

def tab (k : Fabric) (w : Word) (e : Bool) (i : Clr) (φ : K) :=
  lag k (D.pin w e φ).L (D.line i) (D.weigh i) φ

def balance (k : Fabric) (w : Word) (e : Bool) (φ : K) :=
  ∑ i ∈ Finset.univ.erase (0 : Clr), D.tab k w e i φ

def adjust (w : Word) (e : Bool) (φ : K) :=
  D.balance .flat w e φ - D.balance .through w e φ

/-- The diagonal on a mixed row. -/
def draft (w : Word) (e : Bool) (φ : K) :=
  D.tariff w e φ + (D.pin w e φ).f * D.adjust w e φ

variable {i : Clr}

theorem weigh_zero (hi : ¬ D.Active i) : D.weigh i = 0 := by
  funext φ; rw [weigh,(D.sound.shape.off hi).1]
  exact add_zero _

theorem weigh_price : Price 0 D.weigh := by
  intro i
  by_cases hi : D.Active i
  · exact fun φ => (D.sound.mass hi 0 φ).2.price.add (D.sound.mass hi 1 φ).2.price
  rw [D.weigh_zero hi]; exact .zero

theorem weigh_nonneg (i φ) : 0 ≤ D.weigh i φ := by
  by_cases hi : D.Active i
  · exact add_nonneg (D.sound.mass hi 0 φ).1.le (D.sound.mass hi 1 φ).1.le
  rw [D.weigh_zero hi]; exact le_rfl

theorem weigh_ribbon (i) : Ribbon (D.v.ec i) (D.weigh i) := by
  rw [← D.pc_eq]
  exact ((D.sound.shape.m i).ribbon 0).add ((D.sound.shape.m i).ribbon 1)

theorem weigh_half (i φ) : D.weigh i (φ+K.pi) = D.weigh i φ := by
  have g := (D.sound.shape.m i).flip
  rw [weigh,weigh,add_comm]
  exact congrArg₂ _ (g 0 φ) (g 1 φ)

theorem weigh_avg (i) : integralZ circleZ (D.weigh i) = D.base.energy i := by
  rw [Vars.energy, Fin.sum_univ_two]
  exact integralZ_add ..

theorem weigh_cap (hi : i ≠ 0) (φ) : |D.weigh i φ| ≤ D.Λ.sqrt := by
  simp only [weigh,← (D.sound.twin i).1]
  kgrow [D.skew.mass i hi φ,D.log_large]

theorem tab_zero (hi : ¬ D.Active i) (k w e φ) : D.tab k w e i φ = 0 := by
  simp [tab,lag,rush,D.weigh_zero hi]

variable [Mill]

theorem tab_price (k w e i φ) : Price 0 (D.tab k w e i φ) :=
  Chute.rush_price (D.weigh_ribbon i).lifts (D.weigh_price i) ..

theorem balance_price (k w e φ) : Price 0 (D.balance k w e φ) :=
  .sum fun _ _ => D.tab_price ..

theorem adjust_price (w e φ) : Price 0 (D.adjust w e φ) :=
  (D.balance_price ..).sub (D.balance_price ..)

/-! ## Gap

Compare with true delays for the primary gap. For the ordinary
gap, a direct coarse estimate with the clip suffices.
-/

variable {w : Word} {e : Bool}

/-- Spans comfort for mixed versus pure. -/
structure Free (L S : Line) : Prop where
  left : L.Valid
  right : S.Valid
  gap : Low 0.0001 (L.shapeBowl.span S.shapeBowl)

namespace Free
variable {L S : Line} (h : Free L S)
include h

omit [Loom] [Through] in
theorem no : ¬ L.shapeBowl.Opp S.shapeBowl :=
  (Bowl.span_eq_zero ..).not.mp h.gap.ne_zero

omit [Loom] [Through] in
theorem free (k ℓ) : chute k (L.τ-S.τ) (L.β+S.β) = coast k grain ℓ L S := by
  cases k
  · funext θ
    rw [coast,flatReg,ite_eq_right h.no]
    rfl
  · rfl

omit [Loom] [Through] in
theorem periodic (k) : PeriodicAngle (chute k (L.τ-S.τ) (L.β+S.β)) := by
  rw [h.free k 0]
  exact coast_per k _ _ _ _

omit [Loom] [Through] in
theorem approx {p} {m : K → K} (hm : Lifts m) (mp : PeriodicAngle m) (pm : Price p m)
    (k : Fabric) (ℓ φ) :
    Price (0.0009+p) (k.delay ℓ L S m φ - lag k L S m φ) := by
  have a : k.delay ℓ L S m φ = Stitch.delay k ℓ L S m φ := by cases k <;> rfl
  rw [a,lag,rush,h.free k ℓ]
  exact (delay_approx (by norm_num : (0:ℝ) ≤ 0.0001) (.inr h.gap)
    mp hm pm grain_pos grain_pay.price ..).mono (by price [])

end Free

namespace Speck
variable {D} (h : D.Speck w e)
include h

omit [Mill] in
theorem free (hi : D.Active i) (φ) : Free (D.pin w e φ).L (D.line i) :=
  ⟨D.pin_valid h.pos.1 e φ, D.valid_line hi, (h.span hi φ).2.mono (by price [D.budget])⟩

end Speck

omit [Mill] in
theorem clip_bound {x} (p : Price 0 x) : |clipL grain x| ≤ D.Λ/100 := by
  have g : mon 0.003 ≤ grain^2+x^2 ∧ grain^2+x^2 ≤ mon (-0.003) := by
    kgrow [p,grain_pay]
  have a := K.log_le_log (mon_pos _) g.1
  have b := K.log_le_log ((mon_pos _).trans_le g.1) g.2
  rw [K.log_mon] at a b
  rw [clipL]
  kgrow [a,b,D.log_band]

omit [Mill] in
theorem chute_bound {t b} (pt : Price 0 t) (pb : Price 0 b) (θ) (k) :
    |chute k t b θ| ≤ D.Λ/10 := by
  have r x : |roundSin grain x| ≤ D.Λ/100 := D.clip_bound (by zprice [])
  have core {x : K} (hx : |x| ≤ D.Λ/20) :
      |(1-K.cos θ)*x| ≤ D.Λ/10 := by
    rw [abs_mul]
    have h : |1-K.cos θ| ≤ 2 := by kgrow []
    exact (mul_le_mul h hx (abs_nonneg _) (by norm_num)).trans (by apply le_of_eq; ring)
  have d : 1 ≤ D.Λ/100 := by kgrow [D.log_large]
  cases k
  · rw [chute]
    have c : Price 0 (b*K.sin (θ/2)-t*K.cos (θ/2)) := by zprice [pt,pb]
    apply core
    exact (abs_sub _ _).trans ((add_le_add ((abs_sub _ _).trans
      (add_le_add (r θ) (abs_one.trans_le d))) (D.clip_bound c)).trans (by linarith only [d]))
  · rw [chute,thruReg]
    apply core
    exact (abs_sub _ _).trans ((add_le_add
      ((abs_sub _ _).trans (add_le_add (r θ) (r _)))
      (show |(1:K)/2| ≤ D.Λ/100 from (le_trans (by norm_num) d))).trans (by linarith only [d]))

namespace Speck
variable {D} (h : D.Speck w e)
include h

theorem tab_bound (i k φ) :
    |D.tab k w e i φ| ≤ D.Λ/10 * D.base.energy i := by
  rw [← D.weigh_avg]
  by_cases hi : D.Active i
  swap
  · rw [D.tab_zero hi,D.weigh_zero hi]
    rw [show integralZ circleZ (0 : K → K) = 0 from integralZ_zero _,mul_zero,abs_zero]
  have m := D.weigh_ribbon i
  rw [tab,lag,Chute.rush_flip ((h.free hi φ).periodic k) m.lifts m.periodic,
    ← integralZ_const_mul]
  have p := h.free hi φ
  have l := (((LiftsOn.const φ).sub .id).post (Chute.lift k
    ((D.pin w e φ).L.τ - (D.line i).τ) ((D.pin w e φ).L.β + (D.line i).β))).mul m.lifts
  refine (abs_integralZ_le_integralZ_abs (Lifts.integrableZ l _)).trans
    (integralZ_mono (Lifts.integrableZ l.abs _)
      (Lifts.integrableZ ((LiftsOn.const _).mul m.lifts) _) ?_)
  intro ψ _
  rw [abs_mul,abs_of_nonneg (D.weigh_nonneg i ψ)]
  exact mul_le_mul_of_nonneg_right (D.chute_bound (p.left.time.sub p.right.time)
    (p.left.radius.price.add p.right.radius.price) ..) (D.weigh_nonneg _ _)

theorem balance_bound (k φ) :
    |D.balance k w e φ| ≤ D.Λ*D.halfBallast/5 := by
  unfold balance Seat.halfBallast
  rw [show ∀ t x : K, t*(x/2)/5 = t/10*x from by intros; ring, Finset.mul_sum]
  exact (Finset.abs_sum_le_sum_abs ..).trans (Finset.sum_le_sum fun _ _ => h.tab_bound ..)

theorem adjust_ord (φ) : D.Λ * D.halfBallast - D.adjust w e φ ≐ₖ D.Λ * D.halfBallast := by
  rw [adjust]
  kgrow [h.balance_bound .flat φ,h.balance_bound .through φ]

end Speck

theorem hit_small (hi : i ≠ 0) (φ) : hit (D.weigh i) φ ≺ₖ[haze] D.Λ := by
  have p : |hit (D.weigh i) φ| ≤ 2 * D.Λ.sqrt := by
    rw [hit,← one_mul (2*_)]
    convert (abs_integralZ_le
      ((((LiftsOn.const 1).sub LiftsOn.id.cos).smul
        (((LiftsOn.const φ).sub .id).post (D.weigh_ribbon i).lifts)).restrict circleZ.set)
      (fun θ _ => show |(1 - K.cos θ) * D.weigh i (φ-θ)| ≤ 2 * D.Λ.sqrt by
        rw [abs_mul]
        exact mul_le_mul (by kgrow []) (D.weigh_cap hi _) (abs_nonneg _) (by norm_num))) using 1
    rw [circleZ_mass,abs_one]
  kgrow [p,D.log_large]

theorem hitLog_small (hi : i ≠ 0) (t φ) : hitLog t (D.weigh i) φ ≺ₖ[haze] D.Λ := by
  kgrow [abs_hitLog_le (D.weigh_ribbon i).lifts (D.weigh_cap hi) t φ,D.log_large]

omit [Mill] [Through] [Loom] in
theorem log_small {x : K} (hx : x ≐ₖ[haze] 1) (xp : 0 ≤ x) : x.log ≲ₖ[haze] 1 := by
  have h : K.logSize⁻¹ ≤ x ∧ x ≤ K.logSize := by kgrow [hx,xp]
  have a := K.log_le_log (inv_pos.mpr K.logSize_pos) h.1
  have b := K.log_le_log ((inv_pos.mpr K.logSize_pos).trans_le h.1) h.2
  rw [K.log_inv] at a
  kgrow [a,b,haze_log]

theorem delay_small {L S : Line} (hi : i ≠ 0)
    (g : L.shapeBowl.span S.shapeBowl ≐ₖ[haze] 1) (k : Fabric) (φ) :
    k.delay D.ell L S (D.weigh i) φ ≺ₖ[haze] D.Λ := by
  have hn : ¬ L.shapeBowl.Opp S.shapeBowl :=
    (Bowl.span_eq_zero ..).not.mp (by kgrow [g])
  cases k
  · rw [Fabric.delay,flatDelay, ite_eq_right hn,smul_eq_mul]
    refine ((D.hitLog_small hi _ _).sub (D.hit_small hi _)).sub
      ((D.hitLog_small hi _ _).add ?_)
    have l : K.log (L.shapeBowl.span S.shapeBowl / 2) ≲ₖ[haze] 1 :=
      log_small (by kgrow [g]) (div_nonneg (Bowl.span_nonneg ..) (by norm_num))
    kgrow [l,D.hit_small hi φ]
  · rw [Fabric.delay,thruDelay,smul_eq_mul]
    refine ((D.hitLog_small hi _ _).sub (D.hitLog_small hi _ _)).sub ?_
    kgrow [D.hit_small hi φ]

namespace Speck
variable {D} (h : D.Speck w e)
include h

theorem tab_prim (hp : D.primary = true) (hi : i ≠ 0) (k φ) :
    D.tab k w e i φ ≺ₖ[haze] D.Λ := by
  by_cases ai : D.Active i
  swap
  · rw [D.tab_zero ai]; kgrow [D.log_large]
  have m := D.weigh_ribbon i
  have sub := ((h.free ai φ).approx m.lifts m.periodic (D.weigh_price i) k D.ell φ).sub_symm
  have sm := D.delay_small hi (h.span_prim hp ai φ) k φ
  rw [tab,← sub_add_cancel (lag _ _ _ _ _) (k.delay _ _ _ _ _)]
  refine KStrict.add ?_ sm
  kgrow [sub,D.log_large]

theorem adjust_prim (hp : D.primary = true) (φ) : D.adjust w e φ ≺ₖ[haze] D.Λ := by
  suffices ∀ k, D.balance k w e φ ≺ₖ[haze] D.Λ from (this _).sub (this _)
  intro k
  suffices ∀ s : Finset Clr, 0 ∉ s → ∑ i ∈ s, D.tab k w e i φ ≺ₖ[haze] D.Λ from
    this _ (Finset.notMem_erase _ _)
  intro s
  induction s using Finset.induction_on with
  | empty => intro _; rw [Finset.sum_empty]; kgrow [D.log_large]
  | insert i s hi ih =>
    intro hz
    simp only [Finset.mem_insert,not_or] at hz
    rw [Finset.sum_insert hi]
    exact (h.tab_prim hp (Ne.symm hz.1) _ _).add (ih hz.2)

theorem gap (φ) : D.draft w e φ ≐ₖ[haze] D.Λ * (D.pin w e φ).f := by
  cases hp : D.primary with
  | false =>
    have he : e = false := le_antisymm (hp ▸ h.ext) (by cases e <;> decide)
    subst e
    rw [draft, show ∀ x f d : K, x+f*d =
      (x + D.Λ*(f * D.halfBallast)) - f * (D.Λ*D.halfBallast - d)
      from by intros; ring]
    kgrow [h.adjust_ord φ,D.tariff_ord hp h.pos.1 φ,(D.skew.ord hp).2.ballast]
  | true =>
    rw [draft]
    kgrow [h.tariff_primary hp φ,h.adjust_prim hp φ,D.pin_low h.pos.1 e φ]

theorem exact_draft (φ) : ExactPrice (2*D.r - 2*D.v.ew w) (D.draft w e φ) := by
  kgrow [h.gap φ,D.pin_exact h.pos.1 e φ,D.log_large]

theorem low_draft (φ) : Low 0 (D.draft w e φ) :=
  (h.exact_draft φ).low.mono (by price [D.ew w])

/-! ## Oscillation -/

theorem tab_close {φ ψ} (hp : Price 0.8 (φ-ψ)) (k i) :
    Price 0.7 (D.tab k w e i φ - D.tab k w e i ψ) := by
  by_cases ai : D.Active i
  swap
  · rw [D.tab_zero ai,D.tab_zero ai,sub_self]; exact .zero
  have m := D.weigh_ribbon i
  have f := h.free ai φ
  exact Chute.rush_close (f.periodic k) ((h.free ai ψ).periodic k)
    (f.left.time.sub f.right.time) (f.left.radius.price.add f.right.radius.price)
    (by rw [add_sub_add_right_eq_sub]; exact (D.pin_lip h.pos.1 hp e).1)
    hp m.lifts m.periodic (D.weigh_price i)

theorem balance_close {φ ψ} (hp : Price 0.8 (φ-ψ)) (k) :
    Price 0.7 (D.balance k w e φ - D.balance k w e ψ) := by
  rw [balance,balance, ← Finset.sum_sub_distrib]
  exact Price.sum fun _ _ => h.tab_close hp ..

theorem draft_close {φ ψ} (hp : Price (D.r-10^6*D.A) (φ-ψ)) :
    Price (D.A*c 19) (D.draft w e φ - D.draft w e ψ) := by
  have a := h.balance_close (hp.mono (by price [D.budget]))
  have b : Price 0.7 (D.adjust w e φ - D.adjust w e ψ) := by
    rw [adjust,adjust,sub_sub_sub_comm]; exact (a _).sub (a _)
  rw [draft,draft,add_sub_add_comm]
  apply (h.tariff_close hp).add
  rw [← sub_add_sub_cancel _ ((D.pin w e φ).f*D.adjust w e ψ), ← mul_sub, ← sub_mul]
  zprice [b,(D.pin_lip h.pos.1 hp e).2,D.pin_exact h.pos.1 e φ,D.ew w,
    D.adjust_price w e ψ,D.budget]

end Speck

/-! ## Exact ribbon width -/

omit [Mill] [Through] [Loom] in
theorem lifts_level_ray : Lifts (fun φ => KS2.longitude φ 0) :=
  ⟨fun x => S2.longitude x 0,fun _ _ _ h => h.longitude .zero⟩

omit [Mill] in
theorem level_half (φ) : D.level (φ+K.pi) = D.level φ := by
  have t := KS2.longitude_neg φ 0
  rw [neg_zero] at t
  rw [level,level,t,D.sound.field.even]

theorem level_band : Ribbon D.r D.level := by
  constructor
  · intro φ n hn
    rw [level,level,mul_comm _ n,KS2.longitude_int _ _ hn]
  · exact lifts_level_ray.post (by simpa only [kThick_univ] using D.sound.field.reg.lifts)
  · intro φ f hf hu
    apply D.sound.field.reg.hol (KS2.longitude φ 0) (Set.mem_univ _)
    · change Arc (fun t => (KS2.longitude (f t) 0).1)
      simp only [KS2.longitude_val']
      have p t (ht : t ∈ delta) : Price 0 (f t - f 0) := by
        rw [← sub_sub_sub_cancel_right _ _ φ]
        have r : 0 ≤ D.r := by price [D.budget]
        exact ((mem_disc.mp (hu ht)).price.sub
          (mem_disc.mp (hu zero_mem_delta)).price).mono r
      intro j
      fin_cases j
      · exact (Arc.const _).mul (hf.cos p)
      · exact (Arc.const _).mul (hf.sin p)
      · exact .const _
    · intro t ht
      exact KS2.high_longitude_sub .zero .zero (mem_disc.mp (hu ht)) (by zprice [])

omit [Mill] in
theorem frequency_band (i) : Ribbon (D.v.ec i) (D.C.f i) := by
  rw [← D.pc_eq,C]
  let x := if D.primary then D.base else D.x
  have shape : D.v.Shape x := by
    dsimp only [x]
    split
    · exact D.sound.shape
    · exact D.view.shape
  change Ribbon _ (fun φ => (x.f i 0 φ + x.f i 1 φ)/2/D.ell^2)
  simp only [div_eq_mul_inv]
  exact ((((shape.f i).ribbon 0).add ((shape.f i).ribbon 1)).mul (.const _)).mul (.const _)

omit [Mill] in
theorem row_band (w e) :
    Ribbon (D.v.ew w) (D.C.row e w).F ∧ Ribbon (D.v.ew w) (D.C.G w) := by
  constructor
  · have h : Ribbon (D.v.ew w) (D.C.F w) := by
      apply Ribbon.sum
      intro i _
      by_cases hi : w i = 0
      · simp only [hi,zero_mul]; exact .const _
      exact (Ribbon.const _).mul ((D.frequency_band i).mono (D.ec_le hi))
    cases e
    · exact h
    · exact h.mul (.const _)
  · apply Ribbon.sum
    intro i _
    by_cases hi : w i = 0
    · simp only [hi,zero_mul]; exact .const _
    exact (Ribbon.const _).mul ((D.frequency_band i).mono (D.ec_le hi))

omit [Through] [Loom] in
theorem ribbon_inv {p q} {f : K → K} (r : Ribbon p f)
    (x : ∀ φ, ExactPrice q (f φ)) : Ribbon p (fun φ => (f φ)⁻¹) :=
  ⟨r.periodic.post _,r.lifts.inv (fun φ _ => (x φ).ne_zero),
   fun φ => (r.hol φ).inv (fun z _ => x z)⟩

omit [Mill] in
theorem pin_band (w e) : Ribbon (D.v.ew w) (fun φ => (D.pin w e φ).f) :=
  (Ribbon.const _).mul (D.row_band w e).1

theorem beta_band (hw : D.C.Shot w) (e) : Ribbon (D.v.ew w) (fun φ => (D.pin w e φ).L.β) := by
  simp only [pin,div_eq_mul_inv]
  have b := D.row_band w e
  exact b.2.mul (ribbon_inv b.1 (D.row_freq hw e))

theorem tariff_band (w e) : Ribbon (D.v.ew w) (D.tariff w e) :=
  (((D.pin_band w e).mul (((D.level_band).mono (D.ew w).1).sub (.const _))).sub
    ((Ribbon.const _).mul (D.row_band w e).2)).sub (.const _)

namespace Speck
variable {D} (h : D.Speck w e)
include h

theorem tab_band (hi : i ≠ 0) (k) : Ribbon (D.v.ew w) (D.tab k w e i) := by
  have m := (D.weigh_ribbon i).mono (show D.v.ec i ≤ D.v.ew w by
    rw [D.ec_eq, ite_eq_right hi]; exact (D.ew w).1)
  let b := fun φ => (D.pin w e φ).L.β + D.β i
  let t := (D.C.row e w).τ - D.τ i
  have r : Ribbon (D.v.ew w) b := (D.beta_band h.pos.1 e).add (.const _)
  change Ribbon _ (fun φ => ∫ᶻ θ, chute k t (b φ) θ * D.weigh i (φ-θ) ∂circleZ)
  apply ribbon_integral
  · exact (Chute.lifts (.const _) (LiftsOn.id.snd.post r.lifts) LiftsOn.id.fst k).mul
      ((LiftsOn.id.snd.sub LiftsOn.id.fst).post m.lifts)
  · intro θ _
    simp only [sub_eq_add_neg]
    refine Ribbon.mul ?_ (m.translate (-θ))
    refine ⟨r.periodic.post (chute k t · θ),Chute.lifts (.const _) r.lifts (.const _) k,?_⟩
    intro φ
    have v := D.pin_valid h.pos.1 e φ
    have pt : Price 0 t := v.time.sub (D.sound.price.2.1 i)
    have pb : Price 0 (b φ) := v.radius.price.add (D.sound.price.2.2 i)
    refine (Chute.hol k pt pb θ).comp (f := fun ψ => (b ψ,θ))
      ((r.hol φ).pair (.const _)) (fun ψ hψ => ?_)
    have lt : 0.1 < D.v.ew w := by price [D.budget,D.ew w]
    have a : Price (D.v.ew w) (b ψ - b φ) := by
      dsimp only [b]; rw [add_sub_add_right_eq_sub]
      exact (D.pin_lip h.pos.1 (mem_disc.mp hψ).price e).1
    exact (show Price (D.v.ew w) ((b ψ,θ)-(b φ,θ)) from
      ⟨a,show Price _ (θ-θ) from by rw [sub_self]; exact .zero⟩).high lt

theorem draft_band : Ribbon (D.v.ew w) (D.draft w e) := by
  have b k : Ribbon (D.v.ew w) (D.balance k w e) :=
    Ribbon.sum fun _ hi => h.tab_band (Finset.mem_erase.mp hi).1 k
  exact (D.tariff_band w e).add ((D.pin_band w e).mul ((b _).sub (b _)))

omit [Mill] in
theorem draft_half (φ) : D.draft w e (φ+K.pi) = D.draft w e φ := by
  have hw := h.pos.1
  have f := D.pin_period hw e φ IntK.one
  have g := D.basic.period_G hw φ IntK.one
  rw [mul_one] at f g
  have b (k) : D.balance k w e (φ+K.pi) = D.balance k w e φ := by
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [tab,tab,f.1]
    unfold lag rush
    congr 1
    funext θ
    rw [add_sub_right_comm,D.weigh_half]
  unfold draft tariff adjust
  rw [b,b,g,f.2,D.level_half]

end Speck

end Desk

/-! ## Families -/

variable [Mill] {P R Q S : Type} [Reps P R] [Reps Q S]

structure Ticket (D : P → Desk) (U : Set P) : Prop where
  ell : LiftsOn (fun t => (D t).ell) U
  beta : LiftsOn (fun t => (D t).β) U
  time : LiftsOn (fun t => (D t).τ) U
  field : LiftsOn (fun t : P × K => (D t.1).level t.2) (Prod.fst ⁻¹' U)
  freq (i) : LiftsOn (fun t : P × K => (D t.1).C.f i t.2) (Prod.fst ⁻¹' U)
  mass (i) : LiftsOn (fun t : P × K => (D t.1).weigh i t.2) (Prod.fst ⁻¹' U)
  nu : LiftsOn (fun t => (D t).x.nu) U
  b : LiftsOn (fun t => (D t).x.b) U
  spin : LiftsOn (fun t => (D t).w) U

namespace Ticket

variable {D : P → Desk} {U : Set P}

theorem const (d : Desk) : Ticket (fun _ => d) U :=
  ⟨.const _,.const _,.const _,LiftsOn.id.snd.post d.level_band.lifts,
   fun i => LiftsOn.id.snd.post (d.frequency_band i).lifts,
   fun i => LiftsOn.id.snd.post (d.weigh_ribbon i).lifts,.const _,.const _,.const _⟩

omit [Mill] in
theorem get (l : Seat.Joint (fun t => (D t).toSeat) U)
    (lx : Vars.Joint (fun t => (D t).x) U)
    (ls : Stem.Joint (fun t => (D t).lamp) U) : Ticket D U :=
  ⟨l.menu.ell,l.menu.β,l.menu.τ,l.menu.W.comp
    (LiftsOn.id.fst.pair (LiftsOn.id.snd.post Desk.lifts_level_ray)) (fun _ h => h),
   fun i => ls.f_lifts.apply i,fun i => (l.base.m i 0).add (l.base.m i 1),
   lx.nu,lx.b,l.menu.w⟩

omit [Mill] in
theorem comp (l : Ticket D U) {f : Q → P} {V : Set Q}
    (lf : LiftsOn f V) (mf : Set.MapsTo f V U) : Ticket (D ∘ f) V := by
  have ll : LiftsOn (fun t : Q × K => (f t.1,t.2)) (Prod.fst ⁻¹' V) :=
    (lf.comp LiftsOn.id.fst (fun _ h => h)).pair LiftsOn.id.snd
  exact ⟨l.ell.comp lf mf,l.beta.comp lf mf,l.time.comp lf mf,
         l.field.comp ll (fun _ h => mf h),
         fun i => (l.freq i).comp ll (fun _ h => mf h),
         fun i => (l.mass i).comp ll (fun _ h => mf h),
         l.nu.comp lf mf,l.b.comp lf mf,l.spin.comp lf mf⟩

variable {w : P → Word}
omit [Mill] [Through] in
theorem avg (lw : LiftsOn w U) (nw : ∀ t ∈ U, w t ≠ 0) {g : P → Word}
    (lg : LiftsOn g U) : LiftsOn (fun t => Canopy.avg (w t) (g t)) U := by
  refine (LiftsOn.sum (fun i _ => (lw.apply i).abs.mul (lg.apply i))).div
    (.sum (fun i _ => (lw.apply i).abs)) (fun t ht => ?_)
  apply ne_of_gt
  obtain ⟨i,hi⟩ : ∃ i, w t i ≠ 0 := not_forall.mp (fun h => nw t ht (funext h))
  exact Finset.sum_pos' (fun _ _ => abs_nonneg _) ⟨i,Finset.mem_univ _,abs_pos.mpr hi⟩

variable (l : Ticket D U) (lw : LiftsOn w U)
  (s : ∀ t ∈ U, (D t).C.Shot (w t))
include l lw s

omit [Mill] in
theorem basic_time : LiftsOn (fun t => (D t).C.time (w t)) U :=
  avg lw (fun t ht => (s t ht).ne_zero) l.time

variable {φ : P → K}

theorem draft (lφ : LiftsOn φ U) (e) : LiftsOn (fun t => (D t).draft (w t) e (φ t)) U := by
  have f {ψ} (h : LiftsOn ψ U) i : LiftsOn (fun t => (D t).C.f i (ψ t)) U :=
    (l.freq i).comp (LiftsOn.id.pair h) (fun _ ht => ht)
  have lF {ψ} (h : LiftsOn ψ U) : LiftsOn (fun t => (D t).C.F (w t) (ψ t)) U :=
    .sum fun i _ => (lw.apply i).mul (f h i)
  have lG {ψ} (h : LiftsOn ψ U) : LiftsOn (fun t => (D t).C.G (w t) (ψ t)) U := by
    apply LiftsOn.sum
    intro i _
    apply LiftsOn.mul _ (f h i)
    refine ((lw.apply i).mul (l.beta.apply i)).congr ?_
    intro t ht
    dsimp only
    by_cases hi : w t i = 0
    · rw [hi,zero_mul,zero_mul]
    · rw [(D t).impact ((s t ht).uses hi).2.1]
  have lt := l.basic_time lw s
  have ratio : LiftsOn (fun t => (D t).C.extRatio (w t)) U := by
    have r : LiftsOn (fun t => (D t).C.rad (w t)) U :=
      avg lw (fun t ht => (s t ht).ne_zero) (.pi fun i => (l.beta.apply i).abs)
    refine LiftsOn.div ?_ ((lt.pow 2).add (r.pow 2)) ?_
    · refine (lt.pow 2).add (((lG (.const 0)).div (lF (.const 0)) ?_).pow 2)
      exact fun t ht => ((D t).row_freq (s t ht) false 0).ne_zero
    · exact fun t ht => (div_ne_zero_iff.mp
        ((D t).basic.exact_ratio (s t ht)).ne_zero).2
  have lg := lG lφ
  have lf : LiftsOn (fun t => ((D t).C.row e (w t)).F (φ t)) U := by
    cases e
    · exact lF lφ
    · exact (lF lφ).mul ratio
  have b := lg.div lf (fun t ht => ((D t).row_freq (s t ht) _ _).ne_zero)
  have r : LiftsOn (fun t => ((D t).C.row e (w t)).τ) U := by
    cases e
    · exact lt
    · exact lt.div ratio (fun t ht => ((D t).basic.exact_ratio (s t ht)).ne_zero)
  have bal k : LiftsOn (fun t => (D t).balance k (w t) e (φ t)) U :=
    .sum fun i _ => Chute.lifts_rush (m := fun t => (D t).weigh i) (r.sub (l.time.apply i))
      (b.add (l.beta.apply i)) lφ (l.mass i) k
  have g := (l.ell.pow 2).mul lf
  have d := l.field.comp (LiftsOn.id.pair lφ) (fun _ h => h)
  refine LiftsOn.add ?_ (g.mul ((bal _).sub (bal _)))
  exact ((g.mul (d.sub l.b)).sub (((l.spin.apply 2).mul (l.ell.pow 2)).mul lg)).sub
    (.sum fun i _ => (lw.apply i).mul (l.nu.apply i))

end Ticket

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Mem.Mixed
