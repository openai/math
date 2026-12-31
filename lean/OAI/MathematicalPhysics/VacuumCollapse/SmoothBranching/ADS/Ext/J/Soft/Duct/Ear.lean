module
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.Soft.Duct.Pore
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseOscAPI

/-!
# Soft high gap operations: angular high-pass at each pitch

We cut out a spectrum in two ways:
* angular high-pass at the inner edge `w`, expressed by `Tall`;
* angular low-pass (outer edge `s.bandN`) and radial low-pass
  (outer edge `R`), expressed by `Fine`.

Both use **pitch** in place of the normal variable. This file
develops their basic closure properties at the priced widths. We're
in physical coordinates. The normal coordinate and pitch have the
same prices; the pitch of an unscaled point is `s.α` times the pitch
we'll use at Penrose scale.

Also: from window parametrices (`Motor`, constructed later) to the
inverse and self-adjoint uniqueness, and then the gauge cleanup
(`Motor.L_eq`). See ADS `jbelt`, high angular gap and script
arguments.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.Soft.Duct

set_option autoImplicit false

@[expose] public section
noncomputable section

open ZoomCalc
open scoped Matrix ComplexConjugate ZoomCalc.Tablet FastAdd

variable [Zoom] [Request] [Design] [Forecast]

open scoped XPay

abbrev ankle (s : Stage) := s.fy (0.005*s.w)
abbrev foot (s : Stage) := s.fy (0.01*s.w)
abbrev rise (s : Stage) := s.fy (0.015*s.w)
abbrev bill (s : Stage) := s.fy 2

structure Dial (s : Stage) where
  R : ℝ
  w : ℝ
  row : s.bandN ≤ R
  upper : R < bill s
  floor : rise s < w
  cap : w ≤ s.bandN
  valid : s.Valid
  grid : Grid s.ξ (geo s)

abbrev Cheap (s : Stage) (l : Label) := Price (-ankle s) l

section
variable (s : Stage)
lemma ankle_geo : geo s < ankle s := by xpay s.weight_pos []
lemma ankle_foot : ankle s < foot s := by xpay s.weight_pos []
lemma foot_rise : foot s < rise s := by xpay s.weight_pos []
lemma ankle_pos : 0 < ankle s := (geo_pos s).trans (ankle_geo s)
lemma foot_pos : 0 < foot s := (ankle_pos s).trans (ankle_foot s)
lemma geo_foot : geo s ≤ foot s := (ankle_geo s).le.trans (ankle_foot s).le
lemma bill_pos : 0 < bill s := by xpay s.weight_pos []
lemma foot_band : foot s ≤ s.bandN := by xpay s.weight_pos []
end

variable {s : Stage} {d : Dial s} {l : Label} {G : Rest} {e : ℝ} {t : K} {X : K4}

namespace Dial

variable (d)

lemma bottom : foot s < d.w := (foot_rise s).trans d.floor
lemma base : ankle s ≤ d.w := (ankle_foot s).le.trans d.bottom.le
lemma slow : geo s ≤ d.w := (geo_foot s).trans d.bottom.le
lemma rad : d.w ≤ d.R := d.cap.trans d.row
lemma geo_rad : geo s ≤ d.R := d.slow.trans d.rad
lemma foot_rad : foot s ≤ d.R := d.bottom.le.trans d.rad
lemma pos : 0 < d.w := (foot_pos s).trans d.bottom

lemma grid_w : Grid s.ξ d.w := d.grid.mono d.slow
include d
lemma gridN : Grid s.ξ s.bandN := d.grid_w.mono d.cap
lemma price_lane : Price e (lane s X) ↔ Price e (X 2) := d.grid.price_slope_iff

end Dial

/-- Circuit at pitch `t`. -/
abbrev castAt {A : Type} (s : Stage) (f : K4 → A) (t u : K) :=
  f (shot s.ξ t u)

def House {A : Type} [Zero A] (e : ℝ) (f : K4 → A) : Prop :=
  Set.EqOn f 0 (bank e)ᶜ

structure Ear (d : Dial s) (l : Label) (f : Scalar) : Prop where
  lifts : Lifts f
  flo : Flo l f
  house : House (foot s) f
  fine : ∀ t, Fine s f t d.R
  tall : ∀ t, Tall l.ell d.w (castAt s f t)

structure Chime (d : Dial s) (l : Label) (f : MF) : Prop where
  entry : ∀ i j, Ear d l (fun X => f X i j)

namespace House

omit [Request] [Design] [Forecast]

variable {A : Type} [Zero A] {f : K4 → A}

lemma mono {a} (h : House e f) (ha : a ≤ e) : House a f :=
  Set.EqOn.mono (Set.compl_subset_compl.mpr (bank_anti ha)) h

lemma vanish (h : House e f) (hx : X ∉ bank e) : f X = 0 := h hx

lemma bank (h : House e f) (hx : f X ≠ 0) : X ∈ Soft.bank e :=
  by_contra fun k => hx (h k)

lemma short (h : House e f) : Short f := bank_short (fun _ => h.bank)

end House

namespace Ear

variable {f g : Scalar}

lemma zero : Ear d l 0 :=
  ⟨.const _, .zero, fun _ _ => rfl, fun _ => .zero, fun _ => .zero⟩

lemma add (h : Ear d l f) (k : Ear d l g) : Ear d l (f+g) :=
  ⟨h.lifts.add k.lifts, h.flo.add k.flo, fun _ hx => by
    rw [Pi.add_apply,h.house hx,k.house hx,Pi.zero_apply,add_zero],
    fun t => (h.fine t).add (k.fine t), fun t => (h.tall t).add (k.tall t)⟩

lemma smul (h : Ear d l f) (c : KC) : Ear d l (c • f) :=
  ⟨(LiftsOn.const c).smul h.lifts, h.flo.const_smul c,
    fun _ hx => by rw [Pi.smul_apply,h.house hx,Pi.zero_apply,smul_zero],
    fun t => (h.fine t).const_smul _, fun t => (h.tall t).smul c⟩

lemma sub (h : Ear d l f) (k : Ear d l g) : Ear d l (f-g) := by
  simpa [sub_eq_add_neg] using h.add (k.smul (-1))

variable [ArcTheory] [ElemTheory]

lemma tube (h : Ear d l f) (hl : Cheap s l) (t) :
    Tube s.ξ d.R s.bandN t d.R f :=
  (fine_iff.mp (h.fine t)).tube d.gridN h.flo
    (hl.1.1.mono (neg_le_neg (d.base.trans d.rad)))
    (hl.1.2.mono (neg_le_neg (d.base.trans d.rad)))

lemma uniform (h : Ear d l f) (hl : Cheap s l) : UniformZ d.R f :=
  uniform_of_tubes d.gridN h.lifts le_rfl d.row le_rfl fun _ hx =>
    ⟨Price.mono (h.house.bank hx) (by simpa using (foot_pos s).le), h.tube hl _⟩

lemma profile (h : Ear d l f) (hl : Cheap s l) : Profile l f :=
  ⟨⟨_,h.uniform hl⟩, h.house.short, h.flo⟩

end Ear

lemma lane_shot (d : Dial s) (t u) : lane s (shot s.ξ t u) = t :=
  d.grid.slope_shot ..

namespace House
variable {A : Type} [Zero A] {f : K4 → A}

lemma cast_zero (d : Dial s) (h : House e f) (ht : ¬Price e t) :
    castAt s f t = 0 :=
  funext fun _ => h.vanish fun hx => ht (by
    simpa only [lane_shot d] using d.price_lane.mpr hx)

lemma fine_zero [Arcs A] (d : Dial s) (h : House e f) (ht : ¬Price e t)
    {v} (hv : e ≤ v) : Fine s f t v := by
  intro u
  refine (Hol.const (0 : A)).congr ?_
  rintro ⟨x,y⟩ ⟨hx,-⟩
  have k : ¬Price e x := fun he => ht (by
    rw [← sub_sub_cancel x t]
    exact he.sub ((High.price hx).mono hv))
  exact (congrFun (h.cast_zero d k) y).symm

end House

lemma Ear.build {f : Scalar} (hl : Lifts f) (hf : Flo l f) (hs : House (foot s) f)
    (hw : ∀ t, Price (foot s) t → Fine s f t d.R)
    (ht : ∀ t, Price (foot s) t → Tall l.ell d.w (castAt s f t)) :
    Ear d l f :=
  ⟨hl,hf,hs,fun t => by
    by_cases h : Price (foot s) t
    · exact hw t h
    · exact hs.fine_zero d h d.foot_rad,
   fun t => by
    by_cases h : Price (foot s) t
    · exact ht t h
    · rw [hs.cast_zero d h]; exact .zero⟩

section
variable {A B : Type} {f : K4 → A}

lemma cast_lifts [Reps A B] (d : Dial s) (hl : Lifts f) (t) :
    Lifts (castAt s f t) :=
  hl.comp (liftsOn_shot d.grid (.const _) .id) (fun _ _ => trivial)

lemma cast_twist [SMul KC A] (d : Dial s) (hf : Flo l f) (t u k) (hk : IntK k) :
    castAt s f t (u + 2 * K.pi * k) = KC.wave (l.ell * k) • castAt s f t u := by
  unfold castAt shot; rw [d.grid.periodic _ _ hk,Bell.flo_twist hf _ _ _ hk]

lemma cast_uniform [Reps A B] [Arcs A] (d : Dial s) (hl : Lifts f) {w r : ℝ}
    (hf : Cone s.ξ w t r f) :
    UniformZ w (castAt s f t) := by
  refine ⟨cast_lifts d hl _, fun u => ?_⟩
  change Hol (fun v => onSkew s.ξ f (t,v)) _
  exact (hf u).comp ((Hol.const t).pair Hol.id) (fun _ h => ⟨mem_disc_self,h⟩)

end

section
variable {f g : Scalar}

lemma cast_periodic (d : Dial s) (hf : Still f) (t) : Periodic (castAt s f t) := by
  intro u k hk
  rw [cast_twist d hf.flo t u k hk]
  change KC.wave (0 * k) • _ = _
  simp

lemma Ear.cast (h : Ear d l f) (t) : UniformZ s.bandN (castAt s f t) :=
  cast_uniform d h.lifts (fine_iff.mp (h.fine t))

lemma Ear.round (h : Ear d l f) (t) : Round l.ell (castAt s f t) :=
  ⟨⟨_,h.cast t⟩,cast_twist d h.flo t⟩

lemma slow_cone {A B : Type} [Reps A B] [Arcs A] {m : K4 → A} (hu : UniformZ d.w m)
    (ht : Price (foot s) t) : Cone s.ξ d.w t d.R m :=
  (tube_of_uniform d.grid_w hu le_rfl le_rfl d.rad
    (ht.mono (by simpa using (foot_pos s).le))).cone d.grid_w

lemma Ear.mul (h : Ear d l f) (hs : Still g) (hu : UniformZ d.w g) :
    Ear d l (fun X => g X * f X) := by
  refine Ear.build (hu.lifts.mul h.lifts) ?_ ?_ ?_ ?_
  · intro X y u k hk; dsimp only; rw [hs X y u k hk, h.flo X y u k hk, mul_smul_comm]
  · intro X hx; dsimp only; rw [h.house.vanish hx,mul_zero]; rfl
  · intro t ht; exact (fine_iff.mpr ((slow_cone hu ht).mono d.cap le_rfl)).smul (h.fine t)
  · intro t ht
    exact (h.tall t).mul (cast_periodic d hs t) (cast_uniform d hu.lifts (slow_cone hu ht))

end

section
omit [Request] [Design] [Forecast]

lemma secLin_eq (a b : K) :
    secLin (a,b) = a • (Pi.single 2 1 : K4) + b • (Pi.single 3 1 : K4) := by
  change section4 a b = _
  funext i
  fin_cases i <;> simp [section4]

variable [ArcTheory] {A : Type} [AddCommGroup A] [Module K A] [Prices A] [Arcs A] [Cart A] {f : K4 → A}

lemma dif_section {a b : K → K} {x} (ha : HolAt a x) (hb : HolAt b x)
    (hf : HolAt f (section4 (a x) (b x))) :
    difZ (fun y => f (section4 (a y) (b y))) x 1 =
      difZ a x 1 • Cal.D 2 f (section4 (a x) (b x)) +
      difZ b x 1 • Cal.D 3 f (section4 (a x) (b x)) := by
  let h := ha.pair hb
  let k : HolAt f (secLin (a x,b x)) := hf
  change difZ (fun y => f (secLin (a y,b y))) x 1 = _
  rw [k.difZ_comp (f:=fun y => secLin (a y,b y)) (h.linear _), h.difZ_linear, ha.difZ_pair hb]
  conv_lhs => arg 3; rw [secLin_eq]
  rw [k.difZ_dir_add,k.difZ_dir_smul,k.difZ_dir_smul]
  rfl

end

section
variable [ArcTheory] {A : Type} [AddCommGroup A] [Module K A] [Prices A] [Arcs A] [Cart A] {f : K4 → A}

lemma dif_r (t u : K) (hf : HolAt f (shot s.ξ t u)) :
    difZ (fun x => castAt s f x u) t 1 = s.ξ u • castAt s (Cal.D 2 f) t u := by
  unfold castAt shot
  rw [dif_section (HolAt.id.mul (.const _)) (.const _) hf, HolAt.id.difZ_mul (.const _)]
  simp

lemma dif_u (d : Dial s) (t u) (hf : HolAt f (shot s.ξ t u)) :
    difZ (castAt s f t) u 1 =
      (t * difZ s.ξ u 1) • castAt s (Cal.D 2 f) t u + castAt s (Cal.D 3 f) t u := by
  have h := d.grid.uniform.holAt u
  have k : HolAt (fun _ => t) u := .const _
  unfold castAt shot
  rw [dif_section (k.mul h) .id hf, k.difZ_mul h]
  simp

end

omit [Request] [Design] [Forecast] in
lemma tall_weight {f : K → KC} {b : K → K} {m : K} {w : ℝ} (ht : Tall m w f)
    (hp : Periodic b) (hu : UniformZ w b) :
    Tall m w (fun u => b u • f u) := by
  have p : Periodic (fun u => (b u : KC)) := fun u k hk => congrArg _ (hp u k hk)
  simp_rw [Algebra.smul_def]
  exact ht.mul p hu.ofK

lemma periodic_deriv (d : Dial s) : Periodic (fun u => difZ s.ξ u 1) := by
  intro u k hk
  exact difZ_congr_line (.of_forall fun t => by rw [add_right_comm,d.grid.periodic _ _ hk])

section
variable [IntegrationTheory] [ArcTheory] [ElemTheory] {f : Scalar}

lemma Ear.tall_r (h : Ear d l f) (hl : Cheap s l) (t) :
    Tall l.ell d.w (castAt s (Cal.D 2 f) t) := by
  have v : Tall l.ell d.w (fun u => difZ (fun x => castAt s f x u) t 1) :=
    Tall.dif_family (v:=castAt s f) (x:=t) (r:=d.R) (fun x _ => (h.cast x).lifts)
      (fun u => by
        change Hol (fun x => pitched s f (x,u)) _
        exact (h.fine t u).comp (Hol.id.pair (.const u)) (fun _ hx => ⟨hx,mem_disc_self⟩))
      (fun x _ => h.tall x) 1
  have p : Periodic (fun u => (s.ξ u)⁻¹) :=
    fun _ _ hk => congrArg _ (d.grid.periodic _ _ hk)
  have z := tall_weight v p (d.grid_w.uniform.inv d.grid.exact)
  have e : castAt s (Cal.D 2 f) t =
      fun u => (s.ξ u)⁻¹ • difZ (fun x => castAt s f x u) t 1 := by
    funext u; rw [dif_r t u ((h.uniform hl).holAt _),inv_smul_smul₀ (d.grid.ne u)]
  rw [e]
  exact z

variable [TransferTheory] [FilterTheory]

lemma Ear.tall_u (h : Ear d l f) (hl : Cheap s l) (t) :
    Tall l.ell d.w (castAt s (Cal.D 3 f) t) := by
  have p : Periodic (fun u => t * difZ s.ξ u 1) :=
    fun _ _ hk => congrArg _ (periodic_deriv d _ _ hk)
  have y := tall_weight (h.tall_r hl t) p
    ((UniformZ.const t).mul' (d.grid_w.uniform.difZ_dir 1))
  rw [show castAt s (Cal.D 3 f) t =
    fun u => difZ (castAt s f t) u 1 - (t * difZ s.ξ u 1) • castAt s (Cal.D 2 f) t u from
    funext fun u => by rw [dif_u d t u ((h.uniform hl).holAt _), add_sub_cancel_left]]
  exact ((h.tall t).dif (h.round t)).sub y

lemma Ear.D (h : Ear d l f) (hl : Cheap s l) (i) : Ear d l (Cal.D i f) where
  lifts := ((h.uniform hl).difZ_dir _).lifts
  flo := h.flo.D (h.uniform hl).holAt i
  house := D_van outside_wide h.house i
  fine t := fine_iff.mpr ((fine_iff.mp (h.fine t)).D d.gridN h.flo i)
  tall t := by
    fin_cases i
    · change Tall _ _ (castAt s (Cal.D 0 f) t)
      rw [funext h.flo.D_Y]
      exact (h.tall t).smul _
    · change Tall _ _ (castAt s (Cal.D 1 f) t)
      rw [funext h.flo.D_U]
      exact (h.tall t).smul _
    · exact h.tall_r hl t
    · exact h.tall_u hl t

lemma Pore.ear {x : Rest → MF → Scalar} {n} {f} (hx : Pore s n x)
    (h : Calm s G) (hl : Cheap s l) (hf : Chime d l f) :
    Ear d l (x G f) := by
  induction hx with
  | entry i j => exact hf.entry i j
  | add _ _ ih ik => exact ih.add ik
  | mul _ hb ih => exact ih.mul (hb.still h) ((hb.uniform h).mono' d.slow)
  | D _ i ih => exact ih.D hl i
  | congr _ he ih => rwa [← he h]

lemma Dais.chime {o n f} (ho : Dais s n o)
    (h : Calm s G) (hl : Cheap s l) (hf : Chime d l f) :
    Chime d l (o G f) :=
  ⟨fun i j => (ho.entry i j).ear h hl hf⟩

end

omit [Request] [Design] [Forecast] in
lemma tall_conj {f : K → KC} {m : K} {w : ℝ} (ht : Tall m w f) :
    Tall (-m) w (fun u => conj (f u)) := by
  intro g hg hu
  apply (starRingEnd KC).injective
  simp only [← mean_conj,map_mul,starRingEnd_self_apply,map_zero]
  refine ht (fun u => conj (g u)) ⟨⟨_,hu.conjKC⟩,?_⟩ hu.conjKC
  intro u k hk
  rw [hg.twist u k hk,map_mul,KC.conj_wave,neg_neg,neg_mul]

lemma Ear.conjugate {f} (h : Ear d l f) : Ear d (-l) (fun X => conj (f X)) where
  lifts := h.lifts.conj
  flo := h.flo.conjKC
  house := fun _ hx => by dsimp only; rw [h.house.vanish hx,map_zero]; rfl
  fine t := (h.fine t).conjKC
  tall t := tall_conj (h.tall t)

/-- Clip by a pitch function. -/
def edge {A : Type} [SMul KC A] (s : Stage) (v : K → KC) (f : K4 → A) (X : K4) :=
  v (lane s X) • f X

lemma cast_edge {A : Type} [SMul KC A] (d : Dial s) (v) (f : K4 → A) (t) :
    castAt s (edge s v f) t = v t • castAt s f t :=
  funext fun _ => by rw [castAt,edge,lane_shot d]; rfl

lemma Dial.still_lane (d : Dial s) : Still (lane s) := slope_shift d.grid
lemma Dial.lifts_lane (d : Dial s) : Lifts (lane s) := lifts_slope d.grid

lemma fine_edge {A : Type} [AddCommGroup A] [Module K A] [Prices A] [Arcs A] [Cart A] [Module KC A] [IsScalarTower K KC A]
    [SMulCommClass K KC A] {v : K → KC} {f : K4 → A} {r}
    (d : Dial s) (hv : Hol v (disc r t)) (hf : Fine s f t r) :
    Fine s (edge s v f) t r := by
  have j : pitched s (fun X => v (lane s X)) = fun x => v x.1 := by
    funext x
    change v (lane s (shot _ _ _)) = _
    rw [lane_shot d]
  have h : Fine s (fun X => v (lane s X)) t r :=
    fun _ => by rw [j]; exact hv.comp Hol.id.fst (fun _ h => h.1)
  exact h.smul hf

lemma ear_edge {f : Scalar} {v : K → KC} (hv : UniformZ d.R v)
    (hs : House (foot s) (edge s v f)) (hl : Lifts f) (hf : Flo l f)
    (hw : ∀ t, Fine s f t d.R) (ht : ∀ t, Tall l.ell d.w (castAt s f t)) :
    Ear d l (edge s v f) where
  lifts := (hv.lifts.comp d.lifts_lane (fun _ _ => trivial)).smul hl
  flo X y u k hk := by
    unfold edge
    rw [d.still_lane X y u k hk, hf X y u k hk, smul_comm]
  house := hs
  fine t := fine_edge d (hv.hol t) (hw t)
  tall t := by rw [cast_edge d]; exact (ht t).smul _

lemma Ear.edge {f} (h : Ear d l f) {v : K → KC} (hv : UniformZ d.R v) :
    Ear d l (edge s v f) :=
  ear_edge hv (fun _ hx => by rw [Duct.edge,h.house.vanish hx,smul_zero]; rfl)
    h.lifts h.flo h.fine h.tall

lemma Ear.integral [IntegrationTheory] [GenericTheory] {A B : Type} [Reps A B]
    {μ : MeasureZ A} [μ.Finite] {v : A → Scalar} (hv : Rows v μ.set)
    (h : ∀ i ∈ μ.set, Ear d l (v i)) :
    Ear d l (fun X => ∫ᶻ i, v i X ∂μ) where
  lifts := hv.lifts_integral
  flo X y u k hk := by
    dsimp only
    rw [← integralZ_csmul]
    exact integralZ_congr fun i hi => (h i hi).flo X y u k hk
  house X hx := by
    dsimp only [Pi.zero_apply]
    exact (integralZ_congr fun i hi => (h i hi).house.vanish hx).trans (integralZ_zero ..)
  fine t u := by
    have hp : Rows (fun i => pitched s (v i)) μ.set :=
      hv.evalOn LiftsOn.id.fst (liftsOn_shot d.grid LiftsOn.id.snd.fst LiftsOn.id.snd.snd)
        (fun _ hx => hx.1)
    exact hp.hol_integral (fun i hi => (h i hi).fine t u)
  tall t := by
    have hp : Rows (fun i => castAt s (v i) t) μ.set :=
      hv.evalOn LiftsOn.id.fst (liftsOn_shot d.grid (.const _) LiftsOn.id.snd)
        (fun _ hx => hx.1)
    exact Tall.integral μ hp (fun i hi => (h i hi).tall t)

namespace Chime

variable {f g : MF}

lemma house (h : Chime d l f) : House (foot s) f :=
  fun _ hx => Matrix.ext fun i j => (h.entry i j).house hx

lemma flo (h : Chime d l f) : Flo l f := .matrix fun i j => (h.entry i j).flo

lemma lifts (h : Chime d l f) : Lifts f := LiftsOn.matrix fun i j => (h.entry i j).lifts

lemma fine (h : Chime d l f) (t) : Fine s f t d.R :=
  .matrix fun i j => (h.entry i j).fine t

lemma bar (h : Chime d l f) : Chime d (-l) (bar f) :=
  ⟨fun i j => (h.entry i j).conjugate⟩

lemma zero : Chime d l 0 := ⟨fun _ _ => .zero⟩

lemma add (h : Chime d l f) (k : Chime d l g) : Chime d l (f+g) :=
  ⟨fun i j => (h.entry i j).add (k.entry i j)⟩

lemma sub (h : Chime d l f) (k : Chime d l g) : Chime d l (f-g) :=
  ⟨fun i j => (h.entry i j).sub (k.entry i j)⟩

lemma smul (h : Chime d l f) (c : KC) : Chime d l (c • f) :=
  ⟨fun i j => (h.entry i j).smul _⟩

lemma edge (h : Chime d l f) {v} (hv : UniformZ d.R v) :
    Chime d l (edge s v f) :=
  ⟨fun i j => (h.entry i j).edge hv⟩

lemma integral [IntegrationTheory] [GenericTheory] {A B : Type} [Reps A B]
    {μ : MeasureZ A} [μ.Finite] {v : A → MF} (hv : Rows v μ.set)
    (h : ∀ i ∈ μ.set, Chime d l (v i)) :
    Chime d l (fun X => ∫ᶻ i, v i X ∂μ) :=
  ⟨fun i j => by
    simp_rw [integral_entry]
    exact Ear.integral (hv.entry i j) fun a ha => (h a ha).entry i j⟩

variable [ArcTheory] [ElemTheory]

lemma profile (h : Chime d l f) (hl : Cheap s l) : Profile l f :=
  .matrix fun i j => (h.entry i j).profile hl

lemma uniform (h : Chime d l f) (hl : Cheap s l) : UniformZ d.R f :=
  .matrix fun i j => (h.entry i j).uniform hl

end Chime

/-! ## Pitch geometry and cutoffs -/

/-- Fixed-width pitch neighborhood, price not strict. -/
def cell (s : Stage) (e : ℝ) (t : K) : Set K4 :=
  {X | Price e (lane s X - t)}

section
variable {Y : K4} {a : ℝ}

lemma cell_bank (d : Dial s) (e) : cell s e 0 = bank e := by
  ext X
  change Price e (lane s X - 0) ↔ _
  rw [sub_zero,d.price_lane]
  rfl

lemma cell_center (e) (X : K4) : X ∈ cell s e (lane s X) := by
  change Price e (lane s X - lane s X)
  rw [sub_self]; exact .zero

lemma cell_lane (ht : Price a t) (ha : a ≤ e) (hx : X ∈ cell s e t) :
    Price a (lane s X) := by
  rw [← sub_add_cancel (lane s X) t]
  exact (Price.mono hx ha).add ht

lemma cell_in (d : Dial s) (ht : Price a t) (ha : a ≤ e) : cell s e t ⊆ bank a :=
  fun _ hx => d.price_lane.mp (cell_lane ht ha hx)

lemma cell_out (d : Dial s) (ha : a ≤ e) (hx : X ∉ bank a) :
    cell s e (lane s X) ⊆ (bank a)ᶜ :=
  fun Y hy hk => hx (cell_in d (d.price_lane.mpr hk) ha (by
    change Price e (lane s X - lane s Y)
    rw [← neg_sub]; exact Price.neg hy))

lemma cell_wide (d : Dial s) (ht : Price 0 t) (he : 0 ≤ e) : WideZ (cell s e t) := by
  refine ⟨max e d.w,fun X hx => ?_⟩
  -- Lane is Lipschitz here.
  have gx := mem_shadowBox (σ:=s.ξ) (X:=X) (w:=d.w) (m:=e)
    (t:=lane s X) (z:=e) mem_disc_self
  let p := max e d.w
  have hq : e ≤ p := le_max_left ..
  have h0 : Price (e-p) (lane s X) := (cell_lane ht he hx).mono (sub_nonpos.mpr hq)
  intro Y hy
  have z := (d.grid_w.disc_subset_box hq (le_max_right ..) hq h0 gx hy).2.2.1
  change Price e (lane s Y - t)
  rw [← sub_add_sub_cancel (lane s Y) (lane s X) t]
  exact (High.price z).add hx

end

/-- Window at a pitch. -/
def bump (e : ℝ) (t : K) (x : K) : KC := (radialCutZ e (x-t) : K)

section
omit [Request] [Design] [Forecast]

lemma bump_one {x} (hx : High e (x-t)) : bump e t x = 1 := by
  simp [bump,radialCutZ_one hx]

lemma bump_zero {x} (hx : ¬Price e (x-t)) : bump e t x = 0 := by
  simp [bump,not_ne_iff.mp (mt radialCutZ_support hx)]

lemma bump_price (e t) : Price 0 (bump e t) :=
  fun _ => (price_radialCutZ ..).ofK

lemma conj_bump (e t x) : conj (bump e t x) = bump e t x := by simp [bump]

lemma uniform_bump [ArcTheory] [ElemTheory] (e t) : UniformZ e (bump e t) :=
  let h : UniformZ e (radialCutZ e : K → K) := ⟨lifts_radialCutZ _, hol_radialCutZ _⟩
  by unfold bump; simp_rw [sub_eq_add_neg]; exact (h.translate (-t)).ofK

end

section
variable {A B : Type} [Arcs A] [Reps A B] [Zero A] [ArcTheory]

lemma dial_lane (d : Dial s) {b : K → A} (he : geo s ≤ e) (hb : UniformZ e b)
    (h0 : ∀ {x}, ¬Price 0 x → b x = 0) :
    UniformZ e (fun X => b (lane s X)) :=
  uniform_of_tubes (d.grid.mono he)
    (hb.lifts.comp d.lifts_lane (fun _ _ => trivial)) le_rfl le_rfl le_rfl fun X hx =>
    ⟨by rw [sub_self,← d.price_lane]; exact by_contra fun k => hx (h0 k),
      Tube.pitch (d.grid.mono he) (hb.hol _)⟩

lemma uniform_bump_lane [ElemTheory] (d : Dial s) (he : geo s ≤ e) (ht : Price 0 t) :
    UniformZ e (fun X => bump e t (lane s X)) :=
  dial_lane d he (uniform_bump _ _) fun {x} hx => bump_zero fun k => hx (by
    rw [← sub_add_cancel x t]; exact (k.mono ((geo_pos s).le.trans he)).add ht)

end

section
variable {A : Type} [AddCommMonoid A] [Module KC A]

lemma house_bump (d : Dial s) (e) (f : K4 → A) :
    House e (edge s (bump e 0) f) :=
  fun _ hx => by
    rw [edge,bump_zero (by rw [sub_zero,d.price_lane]; exact hx),zero_smul]
    rfl

lemma plateau_bump (d : Dial s) {a} (ha : e < a) (f : K4 → A) :
    Set.EqOn (edge s (bump e 0) f) f (bank a) :=
  fun _ hx => by
    rw [edge,bump_one (by rw [sub_zero]; exact (d.price_lane.mpr hx).high ha),one_smul]

end

/-! ## Primitive -/

/-- Normal primitive starting from pitch `r`, cut off at outer width `rise`. -/
def reel (s : Stage) (r : K) (f : Scalar) :=
  edge s (bump (rise s) 0) (stitch s.ξ r f)

section
variable {f g : Scalar} {r : K}

lemma house_reel (d : Dial s) (r f) : House (rise s) (reel s r f) :=
  house_bump d ..

lemma reel_add (r f g) : reel s r (f+g) = reel s r f + reel s r g := by
  unfold reel; rw [stitch_add]; exact funext fun _ => smul_add ..

lemma reel_smul (r f) (c : KC) : reel s r (c • f) = c • reel s r f := by
  unfold reel; rw [stitch_smul]; funext X; simp only [edge,Pi.smul_apply]; exact smul_comm _ _ _

variable [IntegrationTheory]

lemma cast_stitch (hf : Lifts f) (r t u) :
    castAt s (stitch s.ξ r f) t u =
      s.ξ u • ∫ᶻ x, castAt s f x u ∂(boxZ r t) := by
  let X := shot s.ξ t u
  have hx : X 2 = t * s.ξ u := rfl
  have hx' : X 3 = u := rfl
  have h := boxZ_scale (a:=r) (b:=t) (c:=s.ξ u)
    ((lifts_normal hf X).mono (Set.subset_univ _))
  have eq x : Function.update X 2 (s.ξ u * x) = shot s.ξ x u := by
    funext i
    fin_cases i <;> simp [X,shot,section4,mul_comm]
  simp only [smul_eq_mul,eq] at h
  change stitch _ _ _ X = _
  rw [stitch,hx,hx',mul_comm r,mul_comm t,← h]
  rw [show Nat.card (Cart.Index K) = 1 by change Nat.card Unit = 1; simp,pow_one]

lemma D_reel (d : Dial s) (hf : Lifts f) (r) (he : rise s < e) :
    Set.EqOn (Cal.D 2 (reel s r f)) f (bank e) := by
  simpa only [reel,D_stitch _ _ hf] using
    D_eqOn bank_wide (plateau_bump d he (stitch s.ξ r f)) 2

lemma rows_reel {A B : Type} [Reps A B] {v : A → Scalar} {U : Set A}
    [ArcTheory] [ElemTheory] (d : Dial s) (r) (hv : Rows v U) :
    Rows (fun i => reel s r (v i)) U :=
  let hb := uniform_bump_lane d ((geo_foot s).trans (foot_rise s).le) (t:=0) .zero
  (hb.lifts.comp LiftsOn.id.snd (fun _ _ => trivial)).smul
    (rows_stitch d.grid.uniform.lifts (.const r) hv)

variable [GenericTheory]

lemma price_reel {p : ℝ} (d : Dial s) (hr : Price 0 r) (hf : Lifts f) (hp : Price p f) :
    Price p (reel s r f) := by
  intro X
  by_cases hx : X ∈ bank (rise s)
  · have hv : Price 0 (X 2 - r * s.ξ (X 3)) :=
      (Price.mono hx ((foot_pos s).trans (foot_rise s)).le).sub
        ((hr.mul (d.grid.price _)).mono (by simp))
    exact ((bump_price _ _ _).smul (price_stitch hf hv (fun _ _ => hp _))).mono (by simp)
  · rw [(house_reel d r f).vanish hx]; exact .zero

lemma Ear.tall_stitch (h : Ear d l f) (r t) :
    Tall l.ell d.w (castAt s (stitch s.ξ r f) t) := by
  let μ := boxZ r t
  have hv : Rows (castAt s f) μ.set :=
    h.lifts.comp (liftsOn_shot d.grid LiftsOn.id.fst LiftsOn.id.snd) (fun _ _ => trivial)
  rw [funext (cast_stitch h.lifts r t)]
  exact tall_weight (Tall.integral μ hv (fun x _ => h.tall x)) d.grid.periodic
    d.grid_w.uniform

lemma Ear.reel [ArcTheory] [ElemTheory] (h : Ear d l f) (hl : Cheap s l) (r) :
    Ear d l (reel s r f) :=
  ear_edge ((uniform_bump _ _).mono' (d.floor.le.trans d.rad))
    ((house_reel d _ _).mono (foot_rise s).le)
    (lifts_stitch d.grid.uniform.lifts _ h.lifts) (stitch_flo d.grid _ h.flo)
    (fun t => fine_iff.mpr (((h.tube hl t).stitch_any d.gridN h.lifts
      (h.tube hl) r).cone d.gridN))
    (h.tall_stitch _)

end

/-! ## Half-tails -/

section
omit [Request] [Design] [Forecast]

variable {o x y z : K}

/-- Strictly outside a zone, on the `o` side. -/
def far (o : K) (e : ℝ) (x : K) := ¬Price e x ∧ 0 ≤ o * x
def tail (o : K) (e : ℝ) : Set K4 := {X | far o e (X 2)}

lemma far.up (hx : far o e x) (ho : Sign o) (le : o*x ≤ o*y) : far o e y := by
  have a := hx.2
  refine ⟨fun hp => hx.1 (hp.of_abs_le ?_), a.trans le⟩
  have u : |o| = 1 := by rcases ho with rfl|rfl <;> simp
  have k : |o*x| ≤ |o*y| := by rw [abs_of_nonneg a, abs_of_nonneg (a.trans le)]; exact le
  simpa only [abs_mul,u,one_mul] using k

lemma far.between (hx : far o e x) (ho : Sign o) (hy : far o e y)
    (hz : z ∈ Set.uIcc x y) : far o e z := by
  by_cases h : o*x ≤ o*z
  · exact hx.up ho h
  refine hy.up ho ?_
  rcases ho with rfl|rfl <;> rcases Set.mem_uIcc.mp hz with h|h <;> linarith [h.1,h.2]

lemma far.close (hx : far o e x) (ho : Sign o) (hy : Price e (y-x)) : far o e y := by
  refine ⟨fun h => hx.1 (by rw [← sub_sub_cancel y x]; exact h.sub hy), ?_⟩
  by_contra! h
  exact (hx.up ho (show o*x ≤ o*(x-y) by rw [mul_sub]; linarith)).1 (by rw [← neg_sub]; exact hy.neg)

lemma wide_tail (ho : Sign o) (e) : WideZ (tail o e) :=
  ⟨e,fun _ hx _ hy => far.close hx ho ((High.price hy) 2)⟩

lemma tail_split (hx : X ∉ bank e) : X ∈ tail 1 e ∨ X ∈ tail (-1) e := by
  rcases le_total 0 (X 2) with h | h
  · exact .inl ⟨hx,by simpa⟩
  · exact .inr ⟨hx,by simpa⟩

end

variable {o : K}

lemma far_lane (d : Dial s) : far o e (lane s X) ↔ X ∈ tail o e := by
  change far .. ↔ far o e (X 2)
  rw [far,far,d.price_lane,lane,← mul_div_assoc, le_div_iff₀ (d.grid.pos _),zero_mul]

lemma tail_cell (d : Dial s) (ho : Sign o) (hx : X ∈ tail o e) :
    cell s e (lane s X) ⊆ tail o e :=
  fun _ hy => (far_lane d).mp (((far_lane d).mpr hx).close ho hy)

lemma far_outer (d : Dial s) (ho : Sign o) (he : 0 < e) (u) : far o e (o * s.ξ u) := by
  have p := (d.grid.exact u).low
  have h := (d.grid.pos u).le
  rcases ho with rfl | rfl
  · rw [one_mul]
    exact ⟨fun q => p (q.high he), by simpa⟩
  · rw [neg_one_mul]
    exact ⟨fun q => p ((by simpa using q.neg : Price e (s.ξ u)).high he), by simpa⟩

lemma reel_tail (d : Dial s) (ho : Sign o) (he : 0 < e)
    {f : Scalar} (h : Set.EqOn f 0 (tail o e)) :
    Set.EqOn (reel s o f) 0 (tail o e) := by
  intro X hx
  have z : stitch s.ξ o f X = 0 := by
    unfold stitch
    refine (integralZ_congr (g := fun _ => 0) ?_).trans (integralZ_zero ..)
    intro x hk
    apply h
    change far o e ((Function.update X 2 x) 2)
    rw [Function.update_self]
    rw [boxZ_set_k] at hk
    exact (far_outer d ho he _).between ho hx hk
  rw [reel,edge,z,smul_zero]; rfl

/-! ## From a parametrix on windows to the inverse

Take a window in pitch at width `e` below `w`. We'll construct
right solutions for windowed sources, supported in the same cell as
the window. The operator `P` is formally self-adjoint, so these
right solutions will give local uniqueness as well as a unique
inverse for compact sources, on our spectrum.
-/

structure Hatch (d : Dial s) where
  e : ℝ
  t : K
  floor : foot s ≤ e
  top : e < d.w
  near : Price (foot s) t

namespace Hatch
variable (a : Hatch d)

abbrev zone := cell s a.e a.t
abbrev pane (X : K4) := bump a.e a.t (lane s X)
abbrev panel (f : MF) := edge s (bump a.e a.t) f

lemma price0 : Price 0 a.t := a.near.mono (foot_pos s).le

lemma pos : 0 < a.e := (foot_pos s).trans_le a.floor

lemma slow : geo s ≤ a.e := (geo_foot s).trans a.floor

lemma inside : a.zone ⊆ bank (foot s) := cell_in d a.near a.floor

lemma wide : WideZ a.zone := cell_wide d a.price0 a.pos.le

lemma price : Price 0 a.pane := fun _ => bump_price ..

lemma zero {X} (hx : X ∉ a.zone) : a.pane X = 0 := bump_zero hx

lemma still : Still a.pane := d.still_lane.post _

variable [ArcTheory] [ElemTheory]

lemma uniform : UniformZ a.e a.pane := uniform_bump_lane d a.slow a.price0

lemma chime {f} (hf : Chime d l f) : Chime d l (a.panel f) :=
  hf.edge ((uniform_bump _ _).mono' (a.top.le.trans d.rad))

end Hatch

structure Ready (d : Dial s) (l : Label) (f : MF) : Prop where
  cheap : Cheap s l
  chime : Chime d l f
  sym : SymF f

structure Motor (d : Dial s) where
  op : Rest → Hatch d → Label → MF → MF
  ready {G : Rest} {l : Label} {f : MF} (a) : Calm s G → Ready d l f → Ready d l (op G a l f)
  right {G : Rest} {l : Label} {f : MF} (a) : Calm s G → Ready d l f → P G (op G a l f) = a.panel f
  off {G : Rest} {l : Label} {f : MF} (a) : Calm s G → Ready d l f → Set.EqOn (op G a l f) 0 a.zoneᶜ
  price {G : Rest} {l : Label} {f : MF} (a) {p} :
    Calm s G → Ready d l f → Price p f →
    Price (p - 4 * bill s) (op G a l f)
  rows {G : Rest} (a) {A B : Type} [Reps A B] {U : Set A} {l : A → Label} {f : A → MF} {p : ℝ} :
    Calm s G → LiftsOn l U → Rows f U → (∀ i ∈ U, Ready d (l i) (f i)) →
    (∀ i ∈ U, Price p (f i)) →
    Rows (fun i => op G a (l i) (f i)) U

variable {f g : MF}

namespace Ready

lemma add (hf : Ready d l f) (hg : Ready d l g) : Ready d l (f+g) :=
  ⟨hf.cheap,hf.chime.add hg.chime,hf.sym.add hg.sym⟩

lemma sub (hf : Ready d l f) (hg : Ready d l g) : Ready d l (f-g) :=
  ⟨hf.cheap,hf.chime.sub hg.chime,hf.sym.sub hg.sym⟩

lemma smul (hf : Ready d l f) (c : KC) : Ready d l (c • f) :=
  ⟨hf.cheap,hf.chime.smul _,hf.sym.const_smul _⟩

lemma bar (hf : Ready d l f) : Ready d (-l) (bar f) :=
  ⟨hf.cheap.neg,hf.chime.bar,hf.sym.bar⟩

variable [ArcTheory] [ElemTheory]

lemma panel (hf : Ready d l f) (a : Hatch d) : Ready d l (a.panel f) :=
  ⟨hf.cheap,a.chime hf.chime,hf.sym.smul _⟩

lemma uniform (hf : Ready d l f) : UniformZ d.R f := hf.chime.uniform hf.cheap
lemma reg (hf : Ready d l f) : Reg f := ⟨_,hf.uniform⟩
lemma profile (hf : Ready d l f) : Profile l f := hf.chime.profile hf.cheap

variable [TransferTheory] [FilterTheory] [IntegrationTheory] [ProfileTheory]

lemma apply_P (hf : Ready d l f) (h : Calm s G) : Ready d l (P G f) :=
  ⟨hf.cheap,dais_P.chime h hf.cheap hf.chime,sym_P h hf.reg hf.sym⟩

lemma apply_gauge (hf : Ready d l f) (h : Calm s G) : Ready d l (gauge G f) :=
  ⟨hf.cheap,dais_gauge.chime h hf.cheap hf.chime,sym_gauge h _⟩

end Ready

def broad (d : Dial s) : Hatch d :=
  ⟨foot s,0,le_rfl,d.bottom,.zero⟩

lemma broad_eq (d : Dial s) (hf : House (rise s) f) :
    (broad d).panel f = f := by
  funext X
  by_cases hx : X ∈ bank (rise s)
  · exact plateau_bump d (foot_rise s) f hx
  · rw [Hatch.panel,edge,hf hx,Pi.zero_apply,smul_zero]

namespace Motor

variable (m : Motor d)

/-- The global inverse on sources supported at `rise`. -/
abbrev solve (G : Rest) := m.op G (broad d)

lemma P_solve (h : Calm s G) (hf : Ready d l f) (hs : House (rise s) f) :
    P G (m.solve G l f) = f :=
  (m.right _ h hf).trans (broad_eq _ hs)

lemma solve_ready (h : Calm s G) (hf : Ready d l f) :
    Ready d l (m.solve G l f) :=
  m.ready _ h hf

variable [ArcTheory] [TransferTheory] [FilterTheory] [ProfileTheory] [ElemTheory]
  [IntegrationTheory] [GenericTheory] [Cal.ZoomTheory] [EE.Theory]
include m

lemma local_zero (h : Calm s G) (hf : Ready d l f) (a : Hatch d)
    (he : Set.EqOn (P G f) 0 a.zone) :
    a.panel f = 0 := by
  apply (hf.panel a).profile.listen_self_eq_zero.mp
  have hp := (hf.panel a).bar
  let g := bar (a.panel f)
  let k := m.op G a (-l) g
  have hk : Ready d (-l) k := m.ready _ h hp
  calc
    _ = couple (a.panel g) f := congrArg pave (funext fun X =>
      show EE.pair (g X) (a.pane X • f X) = EE.pair (a.pane X • g X) (f X) by
        rw [EE.pair_smul,EE.smul_pair])
    _ = couple f (P G k) := by rw [couple_comm, m.right a h hp]
    _ = couple k (P G f) := (couple_P h hk.profile hf.profile hk.sym hf.sym).symm
    _ = 0 := by
      unfold couple
      rw [← pave_zero]
      refine congrArg pave (funext fun X => ?_)
      by_cases hx : X ∈ a.zone
      · rw [he hx,Pi.zero_apply,EE.pair_zero]
      · rw [show k X = 0 from m.off _ h hp hx, EE.zero_pair]

lemma van (h : Calm s G) (hf : Ready d l f) (h1 : foot s ≤ e) (h2 : e < d.w)
    (he : Set.EqOn (P G f) 0 (cell s e (lane s X))) :
    f X = 0 := by
  by_cases hx : X ∈ bank (foot s)
  · let a : Hatch d := ⟨e, lane s X, h1, h2, d.price_lane.mpr hx⟩
    have y : bump e (lane s X) (lane s X) • f X = 0 :=
      congrFun (m.local_zero h hf a he) X
    rwa [bump_one (by rw [sub_self]; exact .zero),one_smul] at y
  · exact hf.chime.house hx

lemma unique (h : Calm s G) (hf : Ready d l f) (hg : Ready d l g)
    (he : P G f = P G g) : f = g := by
  refine sub_eq_zero.mp (funext fun _ => m.van h (hf.sub hg) le_rfl d.bottom ?_)
  rw [dais_P.sub h hf.reg hg.reg,he,sub_self]; exact fun _ _ => rfl

lemma solve_add (h : Calm s G) (hf : Ready d l f) (hg : Ready d l g) :
    m.solve G l (f+g) = m.solve G l f + m.solve G l g := by
  have a := m.solve_ready h hf
  have b := m.solve_ready h hg
  refine m.unique h (m.solve_ready h (hf.add hg)) (a.add b) ?_
  unfold solve
  rw [dais_P.add h a.reg b.reg,m.right _ h (hf.add hg),m.right _ h hf,m.right _ h hg]
  exact funext fun _ => smul_add ..

lemma solve_smul (h : Calm s G) (hf : Ready d l f) (c : KC) :
    m.solve G l (c • f) = c • m.solve G l f := by
  have a := m.solve_ready h hf
  refine m.unique h (m.solve_ready h (hf.smul _)) (a.smul _) ?_
  unfold solve
  rw [dais_P.smul h a.reg,m.right _ h (hf.smul _),m.right _ h hf]
  funext X; simp only [Hatch.panel,edge,Pi.smul_apply]; exact smul_comm _ _ _

lemma house (h : Calm s G) (hf : Ready d l f)
    (h1 : foot s ≤ e) (h2 : e < d.w) (hs : House e f) :
    House e (m.solve G l f) := by
  intro X hx
  refine m.van h (m.solve_ready h hf) h1 h2 ?_
  unfold solve; rw [m.right _ h hf]
  exact fun _ hy => by rw [Hatch.panel,edge,hs (cell_out d le_rfl hx hy),
    Pi.zero_apply,smul_zero]

lemma solve_tail (h : Calm s G) (hf : Ready d l f) (ho : Sign o)
    (h1 : foot s ≤ e) (h2 : e < d.w) (hs : Set.EqOn f 0 (tail o e)) :
    Set.EqOn (m.solve G l f) 0 (tail o e) := by
  intro X hx
  refine m.van h (m.solve_ready h hf) h1 h2 ?_
  unfold solve; rw [m.right _ h hf]
  exact fun _ hy => by rw [Hatch.panel,edge,hs (tail_cell d ho hx hy),Pi.zero_apply,smul_zero]

lemma estimate (h : Calm s G) (hf : Ready d l f) (hs : House (rise s) f)
    {p} (hp : Price p (P G f)) :
    Price (p - 4 * bill s) f := by
  have hq := hf.apply_P h
  have eq : f = m.solve G l (P G f) :=
    m.unique h hf (m.solve_ready h hq) (m.P_solve h hq (dais_P.vanish h outside_wide hs)).symm
  rw [eq]
  exact m.price _ h hq hp

lemma solve_lip {p δ} {H} (h : Calm s G) (k : Calm s H) (hc : Close s G H δ)
    (hf : Ready d l f) (hg : Ready d l g) (sf : House (rise s) f) (sg : House (rise s) g)
    (hp : Price p g) (hq : Price (δ+p) (f-g)) :
    Price (δ+p - 10*bill s) (m.solve G l f - m.solve H l g) := by
  have a := m.solve_ready h hf
  have b := m.solve_ready k hg
  have r := (foot_rise s).le
  have u := m.house h hf r d.floor sf
  have v := m.house k hg r d.floor sg
  have j : Price (δ+p - 6*bill s) (P G (m.solve G l f - m.solve H l g)) := by
    rw [dais_P.sub h a.reg b.reg,m.P_solve h hf sf]
    have z := dais_P.lip h k hc d.geo_rad b.uniform (m.price _ k hg hp)
    rw [m.P_solve k hg sg] at z
    rw [← sub_sub_sub_cancel_right f (P G _) g]
    exact (hq.mono (by linarith only [bill_pos s])).sub
      (z.mono (by push_cast; linarith only [d.upper]))
  exact (m.estimate h (a.sub b) (fun _ hx => by rw [Pi.sub_apply,u hx,v hx,
    Pi.zero_apply,sub_self]) j).mono (by linarith)

omit m [ArcTheory] [TransferTheory] [FilterTheory] [ProfileTheory] [ElemTheory]
  [IntegrationTheory] [GenericTheory] [Cal.ZoomTheory] [EE.Theory] in
lemma vacuum {X} (h : Calm s G) (hx : X ∈ bank (foot s)) : G.Vacuum X :=
  h.vacuum _ (Price.high hx (by xpay s.weight_pos []))

lemma L_eq (h : Calm s G) (hf : Ready d l f) (sf : House (rise s) f)
    (h1 : foot s ≤ e) (h2 : e < d.w)
    (hz : Set.EqOn (div G f) 0 (bank e)) :
    Set.EqOn (G.L (m.solve G l f)) f (bank e) := by
  have a := m.solve_ready h hf
  have pe := m.P_solve h hf sf
  have vac : ∀ X ∈ bank e, G.Vacuum X := fun _ hx => vacuum h (bank_anti h1 hx)
  have eq := clean h bank_wide vac a.reg a.sym (by rwa [pe])
  intro X hx
  have k := m.van h (a.apply_gauge h) h1 h2 (X:=X)
    (Set.EqOn.mono (cell_in d (d.price_lane.mpr hx) le_rfl) eq)
  have w := congrFun pe X
  rwa [P,Pi.sub_apply,S,k,density_zero,sub_zero] at w

end Motor

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.Soft.Duct
