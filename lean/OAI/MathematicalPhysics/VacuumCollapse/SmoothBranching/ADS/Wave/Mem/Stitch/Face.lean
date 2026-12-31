module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Mem.Stitch.Profile
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Mem.Stitch.Permit

/-!
# On-diagonal with two localized visitors

ADS mixed row argument (hcell). Here both visitors use the same post.
Then there is a leading term in the interaction tester, from the
classical delay against the full streamer. There is no persistent
crossing.

* `tour`: chord for a pair of visitors and a patch on the streamer,
  at a selected pair of streamer helicities.
* `breeze`: shift by patch longitude and integrate against the
  window; preserves circular average.
* Comparison of the chord contribution with a `breeze` of the
  delay integrand.
* `office`: interaction estimates.

-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Mem.Stitch

set_option autoImplicit false

@[expose] public section

noncomputable section

section

open ZoomCalc Pack
open scoped ComplexConjugate

variable [Zoom] {r m : ℝ} {ℓ : K}

open Hunt Edge

/-! ## Breeze -/

def breathe (f : Taper) : KC := ∫ᶻ t, thread t * f t

def breeze (ℓ : K) (f : Taper) : Taper := fun α => breathe (fun t => f (α+ℓ*t))

theorem breathe_sub (f g : Taper) :
    breathe (fun t => f t - g t) = breathe f - breathe g := by
  simp only [breathe,mul_sub,integralZ_sub]

theorem breathe_scale (k : K) (f : Taper) :
    breathe (fun t => k • f t) = k • breathe f := by
  simp only [breathe,mul_smul_comm,integralZ_smul]

section

variable [Rack] {f : Taper}

theorem breathe_tin (hm : 0 < m) (hf : Lifts f) :
    breathe f = ∫ᶻ t, thread t * f t ∂tin (-m) :=
  volume_tin (thread_band.lifts.mul hf) (fun _ h =>
    tin_mem ((thread_support (left_ne_zero_of_mul h)).high (by price [hm])))

theorem breathe_price {p : ℝ} (hf : Lifts f) (d : ∀ t, Price 0 t → Price p (f t)) :
    Price p (breathe f) := by
  refine Price.close (fun q hq => ?_)
  rw [breathe_tin (sub_pos.mpr hq) hf]
  have hp : Price (-(p-q)) (tin (-(p-q))).mass := by
    rw [tin,boxZ_mass_k]; zprice []
  refine (price_integralZ_finite hp ((thread_band.lifts.mul hf).restrict _)
    (q := p) (fun t _ => ?_)).mono (by price [])
  by_cases e : thread t = 0
  · rw [e,zero_mul]; zprice []
  · zprice [thread_price t,d t (thread_support e)]

theorem breeze_info (h : PeriodicAngle f) (g : Lifts f) (ℓ : K) :
    Lifts (breeze ℓ f) ∧ integralZ circleZ (breeze ℓ f) = integralZ circleZ f := by
  have d : Lifts (fun x : Spin => thread x.2 * f (x.1 + ℓ*x.2)) :=
    (LiftsOn.id.snd.post thread_band.lifts).mul
      ((LiftsOn.id.fst.add ((LiftsOn.const _).mul (.snd .id))).post g)
  have e α : breeze ℓ f α = ∫ᶻ t, thread t * f (α+ℓ*t) ∂tin (-1) :=
    breathe_tin one_pos (((LiftsOn.const _).add ((LiftsOn.const _).mul .id)).post g)
  rw [funext e]
  refine ⟨.integralZ_finite (d.restrict _),?_⟩
  rw [integralZ_swap_finite (d.restrict _)]
  simp only [integralZ_const_mul_c,circleZ_translate _ h g]
  rw [← breathe_tin one_pos (.const _),breathe,integralZ_mul_const_c,thread_mass,one_mul]

end

/-! ## Mass and flow -/

theorem stdMass_eq [Rack] [QuadTheory] {n : ℝ} {d : Dyad} (h : d.Good m n)
    (e : m ≤ n) :
    d.stdMass = d.p.f • kip2 d.v d.u := by
  rw [kip2,volumeZ_prod, ← integralZ_smul]
  · refine integralZ_congr' (fun t _ => ?_)
    let c : Chip := ⟨d.p.L,d.p.f,fun y => d.u (t,y),fun y => d.v (t,y)⟩
    have g : c.Good n :=
      ⟨h.mild.valid,h.mild.freq.mono e,h.band_u.fix_fst t,h.band_v.fix_fst t⟩
    exact g.energy_eq
  · exact (h.band_v.bilinear h.band_u kipLinear).softZ.integrableZ

def water (c : Leaf) (β : K) : KC := kip2 (c.U β) (c.U β)

def dropFee (k : Fabric) (ℓ : K) (P : Post) (c : Leaf) (β : K) : K :=
  coast k (ℓ^10) ℓ P.L c.L (P.α-β) * c.f β

def rain (k : Fabric) (ℓ : K) (P : Post) (c : Leaf) (β : K) : KC :=
  dropFee k ℓ P c β • water c β

section

variable {c : Leaf} (h : c.Easy r m ℓ)
include h

theorem water_per : PeriodicAngle (water c) :=
  h.web.periodic.post (fun u => kip2 u u)

theorem f_per : PeriodicAngle c.f :=
  h.carrier.ribbon.periodic.post (fun x => x / c.L.β)

theorem f_lifts : Lifts c.f :=
  h.carrier.ribbon.lifts.div (.const _) (fun _ _ => h.carrier.valid.radius.ne_zero)

variable [Rack]

theorem water_lifts : Lifts (water c) :=
  liftsOn_kip2 (h.web.lifts.restrict _) (h.web.lifts.restrict _)
    (fun _ _ _ hx _ => h.web.support _ _ hx)

theorem water_price (β : K) : Price (-(4*m)) (water c β) := by
  have s : Nat.card (Cart.Index Y) = 2 := by
    change Nat.card ((i : Fin 2) × Unit) = 2
    simp
  have p := (h.web.band β).price_knorm2 (h.amp β)
  have d := (h.web.band β).softZ.integrableZ
  rw [s] at p; norm_num at p
  exact (d.price_kip2 d p p).mono (by price [])

theorem water_real (β : K) : (KC.ofK (water c β).re) = water c β := by
  rw [water,(h.web.band β).softZ.integrableZ.kip2_self,KC.ofK_re]

variable [CLogTheory]

omit [Rack] in
theorem rain_per (k : Fabric) (P : Post) : PeriodicAngle (rain k ℓ P c) := by
  have g : PeriodicAngle (fun β => coast k (ℓ^10) ℓ P.L c.L (P.α-β)) := by
    simp only [sub_eq_add_neg]
    exact ((coast_per _ _ _ _ _).translate' _).comp_neg
  exact (g.mul (f_per h)).smul (water_per h)

theorem rain_lifts (he : 0 < ℓ) (k : Fabric) (P : Post) : Lifts (rain k ℓ P c) :=
  ((((LiftsOn.const _).sub .id).post (coast_lifts k (pow_pos he 10) ..)).mul (f_lifts h)).smul
    (water_lifts h)

end

namespace Spool

variable [Rack] [CLogTheory] (l : Spool r m ℓ) {c : Leaf} {P : Post}
  (h : c.Easy r m ℓ) (hp : P.L.Valid) (g : Gutters m P.L c.L) (k : Fabric)
include l h hp g

theorem drop_move {α β : K} (d : Price r (α-β)) :
    Price (r-2*m) ((warning ℓ P.L c.L (P.α-α))⁻¹ *
      (dropFee k ℓ P c α - dropFee k ℓ P c β)) := by
  let C := coast k (ℓ^10) ℓ P.L c.L
  let w := warning ℓ P.L c.L (P.α-α)
  have lw : Low 0 w := (l.danger_hot _).low _
  have shift : Price (r-m) (w⁻¹ * (C (P.α-α) - C (P.α-β))) :=
    Coast.shift k l.pos l.price.price (pow_pos l.pos _) l.nonneg hp h.carrier.valid g
      (by rw [sub_sub_sub_cancel_left, ← neg_sub]; exact d.neg) lw
  change Price _ (w⁻¹ * (C (P.α-α)*c.f α - C (P.α-β)*c.f β))
  rw [← sub_add_sub_cancel _ (C (P.α-β)*c.f α), ← sub_mul,← mul_sub,mul_add, ← mul_assoc]
  have fα : Freq m (c.f α) := h.carrier.freq α
  zprice [shift,fα.price,freq_lip h.toMild d.wrap_angle,lw,l.nonneg,
    show Price 0 (C (P.α-β)) from coast_price ..]

theorem breeze_move (α : K) :
    Price (r-6*m) ((warning ℓ P.L c.L (P.α-α))⁻¹ •
      (dropFee k ℓ P c α • breeze ℓ (water c) α - breeze ℓ (rain k ℓ P c) α)) := by
  rw [breeze,breeze, ← breathe_scale, ← breathe_sub, ← breathe_scale]
  have a : Lifts (fun t => α+ℓ*t) := (LiftsOn.const _).add ((LiftsOn.const _).mul .id)
  refine breathe_price ((LiftsOn.const _).smul
    (((LiftsOn.const _).smul (a.post (water_lifts h))).sub (a.post (rain_lifts h l.pos k P)))) ?_
  intro t ht
  rw [rain,← sub_smul,smul_smul]
  have d : Price r (α-(α+ℓ*t)) := by rw [sub_add_eq_sub_sub,sub_self]; zprice [l.price,ht]
  zprice [l.drop_move h hp g k d,water_price h (α+ℓ*t)]

end Spool

/-! ## Delay of the streamer -/

variable {s : Streamer} {P : Post}

theorem mass_eq (s : Streamer) (β : K) :
    s.mass β = ∑ i, (s.leaf i).f β * (water (s.leaf i) β).re := rfl

def reservoir (k : Fabric) (ℓ : K) (P : Post) (s : Streamer) : K :=
  delayClip k (ℓ^10) ℓ P.L s.L s.mass P.α

def tidal (k : Fabric) (ℓ : K) (P : Post) (s : Streamer) :=
  k.delay ℓ P.L s.L s.mass P.α

section

variable [Rack] (h : s.Easy r m ℓ)
include h

omit [Rack] in
theorem mass_per : PeriodicAngle s.mass := by
  intro β j hj; rw [mass_eq,mass_eq]
  exact Finset.sum_congr rfl (fun i _ => by rw [f_per (h.leaf i) β hj,water_per (h.leaf i) β hj])

theorem mass_lifts : Lifts s.mass := by
  rw [funext (mass_eq s)]
  simp only [Fin.sum_univ_two]
  exact ((f_lifts (h.leaf _)).mul (water_lifts (h.leaf _)).re).add
    ((f_lifts (h.leaf _)).mul (water_lifts (h.leaf _)).re)

theorem mass_paid : Price (-(5*m)) s.mass := by
  intro β; rw [mass_eq]
  refine Price.sum (fun i _ => ?_)
  have d : Price (-m) ((s.leaf i).f β) := ((h.leaf i).carrier.freq β).price
  zprice [d,water_price (h.leaf i) β]

variable [CLogTheory] (l : Spool r m ℓ)
include l

theorem tidal_diff (g : Gutters m P.L s.L) (k : Fabric) :
    Price (10*r-6*m) (tidal k ℓ P s - reservoir k ℓ P s) := by
  have e : tidal k ℓ P s = delay k ℓ P.L s.L s.mass P.α := by cases k <;> rfl
  rw [e]
  exact (delay_approx l.nonneg g (mass_per h) (mass_lifts h) (mass_paid h)
    (pow_pos l.pos 10) (show Price (10*r) _ by zprice [l.price]) k ℓ P.α).mono (by price [])

theorem reservoir_sum (P : Post) (k : Fabric) (u : KC) :
    (∑ i : Fin 2, integralZ circleZ (rain k ℓ P (s.leaf i))) * u =
      reservoir k ℓ P s • u := by
  have e i := (circle_flip (rain_per (h.leaf i) k P) (rain_lifts (h.leaf i) l.pos k P) P.α).symm
  simp only [e]
  rw [← integralZ_sum, ← integralZ_mul_const_c,reservoir,delayClip,← integralZ_smul_const]
  refine integralZ_congr' (fun t _ => ?_)
  rw [mass_eq,smul_eq_mul,Finset.mul_sum,Finset.sum_mul,Finset.sum_smul]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [rain,dropFee,sub_sub_cancel,KC.smul_def,KC.smul_def,KC.ofK_mul,KC.ofK_mul,KC.ofK_mul,
    water_real (h.leaf i),mul_assoc]
  simp only [mul_assoc]; rfl

end

/-! ## The chord -/

def booth (x z : Arrow) : Dyad := ⟨z.post,x.hel,z.hel,x.tile,z.tile⟩

def shiftKey (ℓ : K) (c d : Leaf) (α : K) :=
  (d.f α - c.f α)*c.L.β/ℓ

def packTile (ℓ : K) (c : Leaf) (α : K) (f : Taper) :=
  stamp ℓ c.g α • c.tile ℓ α f

def deskPair (m : ℝ) (ℓ : K) (c d : Leaf) (α : K) : Dyad :=
  ⟨c.post α,c.hel,d.hel,packTile ℓ c α thread,
    dye (mode (shiftKey ℓ c d α)) (packTile ℓ d α (wide m))⟩

theorem booth_eq {x z : Arrow} (eq : x.post = z.post) :
    (booth x z).ket ℓ = x.signal ℓ := by rw [Arrow.signal,eq]; rfl

section
variable {c d : Leaf}

theorem deskKet (α : K) :
    (deskPair m ℓ c d α).ket ℓ = stripN ℓ c α :=
  Post.vector_smul ..

theorem deskBra (he : 0 < ℓ) (hv : c.L.Valid) (same : d.L = c.L) (α : K) :
    (deskPair m ℓ c d α).bra ℓ = stripB m ℓ d α := by
  have e : slide (c.post α) (ℓ*shiftKey ℓ c d α) = d.post α := by
    refine Post.ext same.symm rfl ?_
    change c.f α + ℓ*shiftKey ℓ c d α / c.L.β = d.f α
    rw [shiftKey,mul_div_cancel₀ _ he.ne',mul_div_cancel_right₀ _ hv.radius.ne_zero,
      add_sub_cancel]
  simp only [Dyad.bra,deskPair]
  rw [vector_mode (P := c.post α) hv he.ne',e]
  exact Post.vector_smul ..

def banner (ℓ : K) (c : Leaf) (α t : K) :=
  stamp ℓ c.g α * chirp ℓ c.g α t

theorem banner_unit (c : Leaf) (α t : K) :
    conj (banner ℓ c α t) * banner ℓ c α t = 1 := by
  simp only [banner,chirp,stamp,KC.conj_phase, ← KC.phase_add,neg_add_cancel,KC.phase_zero]

theorem pack_row (ℓ : K) (c : Leaf) (α : K) (f : Taper) (t : K) :
    (fun y => packTile ℓ c α f (t,y)) =
      banner ℓ c α t • (f t • c.U (α+ℓ*t)) := by
  funext y; simp only [packTile,Leaf.tile,banner,Pi.smul_apply,smul_eq_mul]
  ac_rfl

theorem desk_second (α : K) :
    (deskPair m ℓ c c α).v = packTile ℓ c α (wide m) := by
  funext u
  simp [deskPair,dye,shiftKey,mode]

theorem desk_mass [Rack] (hm : 0 < m) {α : K} (g : Fit m (deskPair m ℓ c c α)) :
    (deskPair m ℓ c c α).mass = breeze ℓ (water c) α := by
  rw [Dyad.mass,kip2,volumeZ_prod,desk_second]
  · refine integralZ_congr' (fun t _ => ?_)
    change kip2 (fun y => packTile ℓ c α _ (t,y))
      (fun y => packTile ℓ c α _ (t,y)) = _
    rw [pack_row,pack_row,kip2_smul_left,kip2_smul_right,
      ← mul_assoc,banner_unit,one_mul,kip2_smul_left,kip2_smul_right]
    by_cases h : thread t = 0
    · rw [h,zero_mul,zero_mul,mul_zero]
    · rw [wide,tent_one (by price [hm]) ((thread_support h).high (by price [hm])),
        map_one,one_mul]; rfl
  · exact (g.band_v.bilinear g.band_u kipLinear).softZ.integrableZ

end

def tour (m : ℝ) (ℓ : K) (x z : Arrow) (s : Streamer) (i j : Fin 2) (α : K) : Chord :=
  ⟨booth x z,deskPair m ℓ (s.leaf i) (s.leaf j) α⟩

namespace Spool

variable [Rack] (l : Spool r m ℓ)
include l

omit [Rack] in
theorem booth_fit {x z : Arrow} (hx : x.Easy m) (hz : z.Easy m) :
    Fit m (booth x z) :=
  have e : m ≤ bigW m := by price [l.active]
  ⟨hz.1.1.mono l.small_ge,hx.1.2.mono e e,hz.1.2.mono e e,
   hx.2.mono (neg_le_neg e),hz.2.mono (neg_le_neg e)⟩

theorem pack_band {c : Leaf} {f : Taper} (h : c.Easy r m ℓ)
    (hf : Shade m f) (α : K) : Band (bigW m) (packTile ℓ c α f) :=
  (l.mild_dart h.toMild hf α).2.const_smul (stamp ..)

omit [Rack] in
theorem pack_price {c : Leaf} {f : Taper} (h : c.Easy r m ℓ)
    (hf : Shade m f) (α : K) : Price (-(bigW m)) (packTile ℓ c α f) := by
  intro u
  simp only [packTile,Leaf.tile,Pi.smul_apply,smul_eq_mul,chirp,stamp]
  zprice [l.active,hf.price u.1,h.amp (α+ℓ*u.1) u.2]

theorem desk_fit (h : s.Easy r m ℓ) (i j : Fin 2) (α : K) :
    Fit m (deskPair m ℓ (s.leaf i) (s.leaf j) α) := by
  have c := h.leaf i
  have d := h.leaf j
  have a : Price (-(bigW m)) (shiftKey ℓ (s.leaf i) (s.leaf j) α) := by
    have b : Price (r-m) ((s.leaf j).f α - (s.leaf i).f α) := by
      rw [← sub_sub_sub_cancel_left _ _ (s.f α)]
      exact (h.gap i α).sub (h.gap j α)
    unfold shiftKey; zprice [b,l.active,l.price,c.carrier.valid.radius]
  refine ⟨(c.toMild.post α).mono l.small_ge,l.pack_band c l.thin α,
    (mode_ink a).dye_band (l.pack_band d l.broad α),l.pack_price c l.thin α,fun u => ?_⟩
  simp only [deskPair,dye,mode]
  zprice [l.pack_price d l.broad α u]

end Spool

/-! ## On diagonal -/

structure Host (r m : ℝ) (ℓ : K) (x z : Arrow) (s : Streamer) : Prop
    extends Roster r m ℓ x z s s where
  eq : x.post = z.post
  low : Low m (span z.post.L s.L)

/-- Common factor. -/
def entryFee (x z : Arrow) : KC := z.post.f • traceMass x z

def guide (k : Fabric) (ℓ : K) (x z : Arrow) (s : Streamer) (i j : Fin 2) : Taper :=
  fun α => if i = j then breeze ℓ (rain k ℓ z.post (s.leaf i)) α * entryFee x z else 0

variable {x z : Arrow}

namespace Host

variable (h : Host r m ℓ x z s)
include h

theorem gutters : Gutters m z.post.L s.L := .inr h.low

theorem notOpp : ¬ Opp z.post.L s.L := by
  rintro ⟨a,b⟩
  apply h.low.ne_zero
  change z.post.L.τ = s.L.τ at a
  change z.post.L.β = - s.L.β at b
  change K.sqrt ((z.post.L.β + s.L.β)^2 + (z.post.L.τ - s.L.τ)^2) = 0
  rw [a,b,neg_add_cancel,sub_self]; simp

variable [Rack] (l : Spool r m ℓ)
include l

theorem chart (k : Fabric) (i j : Fin 2) (α : K) :
    Chart (.silk k) m (tour m ℓ x z s i j α) :=
  ⟨l.booth_fit h.xOk h.zOk,l.desk_fit h.left i j α,h.far.split.frame.2.1,h.gutters,
    fun g => by cases g⟩

omit l in
theorem entry_price : Price (-(6*m)) (entryFee x z) := by
  unfold entryFee; zprice [h.zOk.1.1.freq.price,trace_price h.xOk h.zOk]

omit [Rack] in
theorem tour_value (k : Fabric) (i j : Fin 2) (α : K) :
    (Lane.silk k).value r m ℓ (tour m ℓ x z s i j α) =
      fan ℓ ^ 2 • fine k r m (x.signal ℓ) (stripN ℓ (s.leaf i) α) (z.signal ℓ)
        (stripB m ℓ (s.leaf j) α) := by
  rw [Lane.value,Lane.score,tour,booth_eq h.eq,deskKet,
    deskBra l.pos (h.left.leaf i).carrier.valid (by rfl)]
  rfl

variable (k : Fabric) (i j : Fin 2)

theorem tour_lifts :
    Lifts (fun α => (Lane.silk k).value r m ℓ (tour m ℓ x z s i j α)) := by
  simp only [h.tour_value l]
  exact (LiftsOn.const _).smul (lifts_form (boxCore_fine k r m) (.const (l.arrow_nice h.xOk))
    ((l.streamer_window h.left i).narrow _) (.const (l.arrow_nice h.zOk))
    ((l.streamer_window h.left j).broad _))

theorem tour_avg :
    (∫ᶻ α, (Lane.silk k).value r m ℓ (tour m ℓ x z s i j α) ∂circleZ) =
      fan ℓ • stub ℓ .third (fine k r m) x z s s i j := by
  simp only [h.tour_value l]
  rw [l.form_face h.toRoster,sweep,integralZ_smul,sq,mul_smul]

omit h l [Rack] in
private theorem lane_center {d : Chord} (no : ¬ d.Opp) :
    (Lane.silk k).center ℓ d =
      coast k (ℓ^10) ℓ d.x.p.L d.y.p.L d.θ • (d.x.stdMass*d.y.stdMass) := by
  cases k
  · rw [Lane.center,Chord.flatLead,ite_eq_right no,sub_zero]
    rfl
  · rfl

theorem tour_center [QuadTheory] (α : K) (matchHel : x.hel = z.hel) :
    (Lane.silk k).center ℓ (tour m ℓ x z s i i α) =
      (dropFee k ℓ z.post (s.leaf i) α • breeze ℓ (water (s.leaf i)) α) * entryFee x z := by
  have g := h.chart l k i i α
  have e : smallW m ≤ bigW m := by price [l.active]
  rw [lane_center k (d := tour m ℓ x z s i i α) h.notOpp,stdMass_eq g.left e,stdMass_eq g.right e]
  rw [← desk_mass l.active (l.desk_fit h.left i i α),
    entryFee, traceMass, ite_eq_left matchHel,dropFee,mul_smul,
    smul_mul_assoc (coast k _ ℓ z.post.L (s.leaf i).L (z.post.α-α))]
  -- products in opposite order
  congr 1
  exact mul_comm ..

variable [CLogTheory]

theorem breeze_rain :
    Lifts (breeze ℓ (rain k ℓ z.post (s.leaf i))) ∧
    integralZ circleZ (breeze ℓ (rain k ℓ z.post (s.leaf i))) =
      integralZ circleZ (rain k ℓ z.post (s.leaf i)) :=
  breeze_info (rain_per (h.left.leaf i) k z.post) (rain_lifts (h.left.leaf i) l.pos k z.post) ℓ

theorem guide_lifts : Lifts (guide k ℓ x z s i j) := by
  unfold guide
  by_cases g : i = j
  · simp only [ite_eq_left g]; exact (h.breeze_rain l k i).1.mul (.const _)
  · simp only [ite_eq_right g]; exact .const _

theorem guide_avg :
    ∑ j, integralZ circleZ (guide k ℓ x z s i j) =
      integralZ circleZ (rain k ℓ z.post (s.leaf i)) * entryFee x z := by
  rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ _)]
  · unfold guide; simp only [ite_eq_left,integralZ_mul_const_c,(h.breeze_rain l k i).2]
  · intro j _ hj; unfold guide; simp only [ite_eq_right (Ne.symm hj),integralZ_zero]

variable [EdgeTheory] [QuadTheory]

theorem approx_patch (α : K) :
    Price (r-tax m) ((warning ℓ z.post.L s.L (z.post.α-α))⁻¹ •
      ((Lane.silk k).value r m ℓ (tour m ℓ x z s i j α) - guide k ℓ x z s i j α)) := by
  have g := h.chart l k i j α
  let w := warning ℓ z.post.L s.L (z.post.α-α)
  by_cases a : x.hel = z.hel ∧ i = j
  · obtain ⟨e,rfl⟩ := a
    let d := tour m ℓ x z s i i α
    rw [← sub_add_sub_cancel _ ((Lane.silk k).center ℓ d),smul_add]
    refine (l.value_error g ⟨e,rfl⟩ (fun o => False.elim (h.notOpp o))).add ?_
    change Price _ (w⁻¹ •
      ((Lane.silk k).center ℓ (tour m ℓ x z s i i α) - _))
    rw [h.tour_center l k i α e, guide, ite_eq_left rfl, ← sub_mul, ← smul_mul_assoc]
    have b : Price (r-6*m) (w⁻¹ • _) :=
      l.breeze_move (P := z.post) (h.left.leaf i) h.zOk.1.1.valid h.gutters k α
    zprice [b,h.entry_price,l.active]
  · have no : guide k ℓ x z s i j α = 0 := by
      rw [guide]
      split
      · rw [entryFee,traceMass,ite_eq_right (fun e => a ⟨e,‹_›⟩),smul_zero,mul_zero]
      · rfl
    have b := l.value_flip g a
    have e : Low 0 (warning ℓ z.post.L s.L (z.post.α-α)) := l.cost_low (Lane.silk k) (tour m ℓ x z s i j α)
    rw [no,sub_zero]
    zprice [e,b,l.active,l.room]

end Host

theorem Hot.bound [Rack] {w : K → K} (h : Hot w) {f : Taper} (hf : Lifts f)
    (hp : ∀ α, Price r ((w α)⁻¹ • f α)) :
    Price r (integralZ circleZ f) := by
  have g : Weight (fun x => w x.1) := by
    simpa only [mul_one] using h.product Hot.one
  simpa only [avg,circleZ_const] using g.bound (LiftsOn.id.fst.post hf) (fun _ => hp _)

namespace Host

variable [Rack] [EdgeTheory] [QuadTheory] [CLogTheory] (h : Host r m ℓ x z s)
  (l : Spool r m ℓ) (k : Fabric)
include h l

theorem approx_stub (i j : Fin 2) :
    Price (r-tax m) (fan ℓ • stub ℓ .third (fine k r m) x z s s i j -
      integralZ circleZ (guide k ℓ x z s i j)) := by
  have w : Hot (fun α => warning ℓ z.post.L s.L (z.post.α-α)) := by
    simpa only [Lane.weight, neg_sub] using (l.weight_hot (.silk k) z.post.L s.L).reverse.shift z.post.α
  rw [← h.tour_avg, ← integralZ_sub]
  · exact w.bound ((h.tour_lifts l k i j).sub (h.guide_lifts l k i j))
      (h.approx_patch l k i j)
  · exact l

theorem fine_sum :
    Price (r-tax m) (fan ℓ • ticket ℓ .third (fine k r m) x z s s -
      reservoir k ℓ z.post s • entryFee x z) := by
  rw [l.stubs h.toRoster (boxCore_fine ..), ← reservoir_sum h.left l,
    Finset.sum_mul,Finset.smul_sum, ← Finset.sum_sub_distrib]
  refine Price.sum (fun i _ => ?_)
  rw [← h.guide_avg l,Finset.smul_sum, ← Finset.sum_sub_distrib]
  exact Price.sum (fun j _ => h.approx_stub l k i j)

theorem exact_sum :
    Price (r-tax m) (fan ℓ • ticket ℓ .third k.box x z s s -
      tidal k ℓ z.post s • entryFee x z) := by
  rw [← sub_add_sub_cancel _ (fan ℓ • ticket ℓ .third (fine k r m) x z s s), ← smul_sub]
  refine Price.add ?_ ?_
  · have e := l.ticket_fine h.toRoster .third k
    unfold largeRate at e; rw [fan]; zprice [e,l.price,l.active,l.room]
  · rw [← sub_sub_sub_cancel_right _ _ (reservoir k ℓ z.post s • entryFee x z)]
    refine (h.fine_sum l k).sub ?_
    rw [← sub_smul]; zprice [tidal_diff (P := z.post) h.left l h.gutters k,h.entry_price,l.active,l.room]

theorem face [RibbonTheory] [Kinematics] :
    Price (2*r - floss m) (ticket ℓ .third k.box x z s s -
      (z.post.f / ℓ^2 * tidal k ℓ z.post s) • token ℓ x z) := by
  have e : fan ℓ • ((z.post.f / ℓ^2 * tidal k ℓ z.post s) • token ℓ x z) =
      tidal k ℓ z.post s • entryFee x z := by
    rw [smul_comm,l.token_eq h.xOk h.zOk h.eq,mul_comm,mul_smul,
      smul_smul (z.post.f / ℓ^2), div_mul_cancel₀ _ (pow_ne_zero _ l.pos.ne')]
    rfl
  have d := h.exact_sum l k
  rw [← e, ← smul_sub,fan] at d
  unfold floss; zprice [d,l.price,l.active]

end Host

/-! ## Assembly -/

theorem Spool.office [Rack] [EdgeTheory] [QuadTheory] [CLogTheory]
    [RibbonTheory] [Kinematics] (l : Spool r m ℓ) :
    OfficeAPI r m ℓ where
  skip hx hz hs ht g := l.skip ⟨hx,hz,hs,ht,g⟩
  face hx hz hs eq g low k := Host.face ⟨⟨hx,hz,hs,hs,g⟩,eq,low⟩ l k
  inner hx hz fr :=
    ⟨(l.token_price hx hz).mono (by unfold floss; price [l.active]),l.token_far hx hz fr⟩

theorem margin_spool (h : Margin r m ℓ) (hm : 0 < m) : Spool r m ℓ := by
  have d := h.margin
  unfold floss at d
  exact ⟨h.toPitch,by price [d,hm],hm⟩

omit [Zoom] in
theorem office [Rack] [EdgeTheory] [QuadTheory] [CLogTheory] [RibbonTheory] [Kinematics] :
    OfficeTheory where
  office h hm := (margin_spool h hm).office

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Wave.Mem.Stitch.office

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Mem.Stitch
