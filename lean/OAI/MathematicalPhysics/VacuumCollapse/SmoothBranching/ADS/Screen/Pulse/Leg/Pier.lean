module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Screen.Pulse.Leg.RadiationSplice
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Screen.Pulse.RadiationWall
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseZPrice
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.KArith
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Cal.Taylor

/-!
# At the wall: short profiles

We now work on `WallBackend`, interfacing between
* actual packet lab tensors, typically at the wall dock, and
* the flat-slab model.

Here we put the source into slab variables (deferring the divergence
price), use short-slab reflection and put the answer back (deferring
residual price), check tail attachment, and prove the wall conditions.
`Pier.wall_solver` gets the backend modulo three explicit obligations;
`Pier.ballast` then handles the wall one. ADS wall scale,
lifting.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Screen.Pulse.Leg.Pier

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open scoped KArith

open ZoomCalc Wave Wave.Lab Ext Kin
open Echo.Rays (Dir)
open scoped Matrix FastAdd

-- Use assembly lists for internal theorems

set_option linter.unusedSectionVars false

variable [Request] [Design] [Block] [Loom]
variable [Tidy] [Solo] [Kiosk.Feedback]

variable [BoxTheory] [ArcTheory] [KmanTheory] [ElemTheory] [IntegrationTheory]
  [GenericTheory] [TimeTheory] [Channel.Theory] [ParcelTheory]
  [WidthTheory] [Kin.BridgeTheory] [Portal] [HearTheory] [PayloadTheory]
  [DetuneTheory] [LinearTheory] [SW.Theory]
variable [TorusTheory] [BraceTheory]

section

variable {R : Radio} {T : BandSpec}

/-! ## Where we work

In short coordinates: depth ζ, time τ (from the common cut).
We compare on depths not too large, through the wall. Time t is
measured near π/2 — one period's worth (plus redundancy); all
other times can be covered by deck shifts.
-/

/-- Comparison range (depth). -/
structure Zone (ζ : K) : Prop where
  half : ζ ∈ Slab.half
  bound : Price (-trimCost) ζ

variable {ζ : K}

lemma zone {ζ : K} (h : High 0 ζ) : Zone ζ := ⟨.inr h, by zprice [h]⟩

def lat (T : BandSpec) (ζ : K) := wallAngle - ζ / T.N

def cut (R : Radio) := R.stage.event .wall

def time (R : Radio) (T : BandSpec) (t : K) (n : KS2) := T.N * (t - cut R n)

lemma short (T : BandSpec) (ζ) : T.short .wall (lat T ζ) = ζ := by
  rw [BandSpec.short, depth, lat, sub_sub_cancel, mul_div_cancel₀ _ (nz T)]

lemma lat_short (T : BandSpec) (x) : lat T (T.short .wall x) = x := by
  rw [BandSpec.short, depth, lat, mul_div_cancel_left₀ _ (nz T), sub_sub_cancel]

lemma cos_lat (T : BandSpec) (ζ) : K.cos (lat T ζ) = K.sin (ζ / T.N) := by
  rw [← K.sin_pi_div_two_sub, lat, wallAngle, sub_sub_cancel]

def credit (ζ : K) : ℝ := α (1 + ζ)

lemma one_plus {ζ : K} (h : ζ ∈ Slab.half) :
    ExactPrice (credit ζ) (1 + ζ) ∧ credit ζ ≤ 0 := by
  have z : Low 0 (1 + ζ) := by
    rcases h with h | h
    · zprice +sign [le_add_of_nonneg_right (a := 1) h]
    · zprice [h]
  have e : ExactPrice (credit ζ) (1 + ζ) := exact_α z.ne_zero
  exact ⟨e, by zprice [z, e]⟩

lemma half_near {u} (h : ζ ∈ Slab.half) (d : u ∈ disc 0 ζ) :
    u ∈ Slab.half := by
  rcases h with h | h
  · rcases le_total 0 u with a | a
    · exact .inl a
    · exact .inr (by zprice +sign [d, h, a, sub_le_self u h])
  · exact .inr (by zprice [d, h])

namespace Zone

variable (h : Zone ζ)
include h

lemma near {u} (d : u ∈ disc 0 ζ) : Zone u :=
  ⟨half_near h.half d, by zprice [d, h.bound]⟩

lemma range : credit ζ ∈ Set.Icc (-trimCost) 0 :=
  ⟨by zprice [h.bound, one_plus h.half], (one_plus h.half).2⟩

lemma dist (T : BandSpec) : Price (T.r - trimCost) (lat T ζ - wallAngle) := by
  unfold lat
  rw [sub_right_comm, sub_self]
  zprice [pN T, h.bound]

variable (ht : T.OK)
include ht

lemma pos : 0 < lat T ζ := by
  zprice +sign [h.dist T, ht.high, wallAngle_pos, exactPrice_wallAngle]
lemma px : ExactPrice 0 (lat T ζ) := by zprice [h.dist T, ht.high, exactPrice_wallAngle]
lemma lo : bodyAngle 3 ≤ lat T ζ := by zprice +sign [h.px ht, h.pos ht, exact_gate]

omit h ht in
lemma hi (a : 0 ≤ ζ) : lat T ζ ≤ wallAngle :=
  sub_le_self _ (div_nonneg a (Npos T).le)

lemma main (a : 0 ≤ ζ) : Main (lat T ζ) := ⟨h.lo ht, hi a⟩

lemma voyage {w} : lat T ζ ∈ voyage w T.r := by
  rcases h.half with a | a
  · exact (h.main ht a).voyage
  · refine mem_voyage.mpr ⟨.inl (h.lo ht), .inr ?_⟩
    unfold lat
    change High T.r (wallAngle - (wallAngle - ζ / T.N))
    rw [sub_sub_cancel]
    zprice [a, pN T]

lemma sector : lat T ζ ∈ sector :=
  track_sector (r₀ ht) (voyage_track (le_refl 0) (h.voyage ht))

lemma radius : ExactPrice 0 (rho (lat T ζ)) := by
  zprice [val_rho (h.sector ht), h.px ht]

lemma radius' : Price (T.r - trimCost) (rho (lat T ζ) - 2) := by
  rw [← rho_wall]
  zprice [val_rho_sub (h.sector ht) sector_wall, h.dist T]

lemma approx :
    Price (s 459) (ζ - T.N * K.cos (lat T ζ)) := by
  have d : Price (T.r - trimCost) (ζ / T.N) := by zprice [pN T, h.bound]
  rw [cos_lat]
  rw [show ζ - _ = T.N * (ζ / T.N - K.sin (ζ / T.N)) by rw [mul_sub, mul_div_cancel₀ _ (nz T)]]
  zprice [d.sub_sin, pN T, ht.high]

lemma cos : Price (T.r - trimCost) (K.cos (lat T ζ)) := by
  zprice [h.approx ht, h.bound, pN T]

lemma cos_val : valZ (T.N * K.cos (lat T ζ)) = valZ ζ := by
  have e := short T ζ; rw [BandSpec.short] at e
  rw [valZ_mul, sector_val_cos (h.sector ht), ← valZ_mul, e]

end Zone

/-- Pointwise data for a comparison (time condition imposed separately). -/
structure Window (R : Radio) (T : BandSpec) where
  t : K
  ζ : K
  n : KS2
  θ : Phase
  here : Zone ζ
  ht : T.OK
  hs : R.stage.OK

namespace Window

variable (k : Window R T)

def localTime := |k.t - wallAngle| ≤ 3
def shortTime := |k.t - wallAngle| ≤ 2

lemma short_local (a : k.shortTime) : k.localTime := le_trans a (by karith)

def τ := time R T k.t k.n
def x := lat T k.ζ
def u := pt k.t k.x k.n

def lab {A : Type} (f : TField A) := stamp R.stage.ν f k.θ k.u
def slab (f : Slab.Field) := f k.τ k.ζ k.n

lemma voy : k.x ∈ voyage R.stage.w T.r := k.here.voyage k.ht
lemma pos : 0 < k.x := k.here.pos k.ht
lemma sector : k.x ∈ sector := k.here.sector k.ht
lemma sea : k.u ∈ sea R.stage.w T.r := pt_mem_sea k.hs.good.w0 (r₀ k.ht) k.voy ..
lemma shell (a : 0 ≤ k.ζ) : k.u ∈ shell gate 1 := (k.here.main k.ht a).shell ..

lemma angle : angleAt k.u = k.x := angleAt_pt _ _ k.sector k.pos
lemma depth : T.short .wall k.x = k.ζ := short T _
lemma dir : dirAt k.u = k.n := dirAt_pt _ _ k.sector k.pos
lemma z : kZ k.u = K.cos k.x := kZ_pt _ _ k.sector
lemma rho : rhoAt k.u = rho k.x := rhoAt_pt _ _ k.sector k.pos
lemma radius : ExactPrice 0 (rhoDisk k.u) := (show rhoDisk _ = _ from k.rho) ▸ k.here.radius k.ht

lemma limit : Price (-trimCost) k.ζ := k.here.bound
lemma half : k.ζ ∈ Slab.half := k.here.half
lemma credit_eq : ExactPrice (credit k.ζ) (1 + k.ζ) := (one_plus k.half).1
lemma credit_span : -trimCost ≤ credit k.ζ ∧ credit k.ζ ≤ 0 := k.here.range
lemma twin : Price (s 459) (k.ζ - T.N * kZ k.u) := k.z ▸ k.here.approx k.ht
lemma val : valZ (T.N * kZ k.u) = valZ k.ζ := k.z ▸ k.here.cos_val k.ht

lemma plus : ExactPrice (credit k.ζ) (1 + T.N * kZ k.u) := by
  zprice [k.credit_eq, k.credit_span, show Price (s 459) ((1 + k.ζ) - (1 + T.N * kZ k.u)) by
    rw [add_sub_add_left_eq_sub]; exact k.twin]

lemma weight : ExactPrice (3 * T.r + 2 * credit k.ζ) (T.weight k.u) := by
  rw [BandSpec.weight, show kZ k.u + T.N⁻¹ = (1 + T.N * kZ k.u) / T.N by
    field_simp [nz T]; karith]
  zprice [k.plus, k.radius, pN T]

lemma fee : ExactPrice (credit k.ζ) (T.fee k.u) := by
  rw [BandSpec.fee, BandSpec.sx]
  zprice [k.plus, k.radius, pN T, k.ht.high]

lemma pit {f} (a : k.localTime) (h : Close R.stage T .wall f) :
    k.lab (pit R.stage T .wall f) = k.slab f :=
  (h.pit_eq k.hs k.ht k.θ k.t k.x k.voy a k.n).trans (by rw [k.depth]; rfl)

end Window

lemma small_cut (hs : R.stage.OK) (n) :
    Price (s 570) (cut R n - wallAngle) := by
  have p := hs.price .plus 0 wallAngle n track_wall
  rw [hs.plus, show Dir.plus.val * wallAngle = wallAngle from one_mul _] at p
  exact p

lemma cut_event (hs : R.stage.OK) (θ n) :
    cut R n = R.stage.G.face .plus θ wallAngle n := (hs.plus _ _).symm

lemma cut_even (B : SetUp R T) (n) : cut R (-n) = cut R n := by
  rw [cut_event B.hs 0, cut_event B.hs 0]
  exact B.face _ _ ⟨gate_lt.le, le_rfl⟩ _

lemma time_even (B : SetUp R T) (t n) : time R T t (-n) = time R T t n := by
  rw [time, time, cut_even B]

lemma on_time (hs : R.stage.OK) (ht : T.OK) {τ} (a : Price (-trimCost) τ)
    (c : Zone ζ) (n) (θ) :
    ∃ k : Window R T, k.shortTime ∧ k.τ = τ ∧ k.ζ = ζ ∧ k.n = n ∧ k.θ = θ := by
  refine ⟨⟨τ / T.N + cut R n, ζ, n, θ, c, ht, hs⟩, ?_, ?_, rfl, rfl, rfl⟩
  · change |τ / T.N + cut R n - wallAngle| ≤ 2
    rw [add_sub_assoc]
    zprice +sign [a, pN T, ht.high, small_cut hs n]
  · change T.N * (τ / T.N + cut R n - cut R n) = τ
    rw [add_sub_cancel_right, mul_div_cancel₀ _ (nz T)]

/-- Arc test at a positive point, arbitrarily shallow valuation. -/
lemma test_pos {A : Type} [AddCommGroup A] [Module K A] [Prices A] [Arcs A] [Cart A]
    {f : K → A} (h : Arc f) {r p} (a : 0 < r)
    (v : ∀ d, 0 < d → d ≤ r → ∀ t : K, ExactPrice d t → 0 < t → Price p (f t)) :
    ∀ t : K, High 0 t → Price p (f t) := by
  let g : Bool → K → A
    | false => f
    | true => fun t => f (-t)
  have b (i) : Arc (g i) := by
    cases i
    · exact h
    · exact h.hol (.neg .id) (fun _ e => e.neg)
  rintro t ⟨c, hc, t'⟩
  set d := min r c
  have e : 0 < d := lt_min a hc
  obtain ⟨x, x', y⟩ := arc_exists_test b e
  have w := v d e (min_le_left ..)
  have z := t'.mono (show d ≤ c from min_le_right ..)
  rcases x'.ne_zero.lt_or_gt with u | u
  · have e' : Price p (f (- -t)) := y true _ (w _ x'.neg (neg_pos.mpr u)) _ z.neg
    rwa [neg_neg] at e'
  · exact y false _ (w _ x' u) t z

lemma half_price {A : Type} [AddCommGroup A] [Module K A] [Prices A] [Arcs A] [Cart A]
    {p} {f : K → A} (h : Arc f)
    (v : ∀ t, 0 ≤ t → Price p (f t)) :
    ∀ t ∈ Slab.half, Price p (f t) := fun t a =>
  a.elim (v t) (test_pos h zero_lt_one (fun _ _ _ _ _ u => v _ u.le) t)

lemma half_eq {f g : K → M} (a : Arc f) (b : Arc g)
    (e : ∀ t, 0 ≤ t → f t = g t) (h : ζ ∈ Slab.half) : f ζ = g ζ :=
  sub_eq_zero.mp (zero_of_price fun p =>
    half_price (a.sub b) (p := p)
      (fun t d => by rw [e t d, sub_self]; exact .zero) ζ h)

/-! ## Profiles -/

lemma rev_eq (x : M) : rev x = keta 4 * x * keta 4 := by
  have e : -keta 4 = mirDisk := Wrap.parity_eq
  rw [rev, ← e, neg_mul, neg_mul_neg]

variable {f : Slab.Field}

/-- Short profile fitting packet conditions. -/
structure Profile (R : Radio) (T : BandSpec) (f : Slab.Field) : Prop where
  close : Close R.stage T .wall f
  fair (τ ζ) (h : ζ ∈ Slab.half) : Fair (f τ ζ)

lemma joint (a : Close R.stage T .wall f) (ht : T.OK)
    (d : ζ ∈ Slab.half) (τ n) :
    Hol (Slip.eval f) (disc 0 τ ×ˢ disc 0 ζ ×ˢ kBall R.P.p n) :=
  hol_prod (fun q _ => a.wall rfl q ζ d n) (fun y h =>
    ((a.string _ (half_near d h.1) y.2).band.hol τ).mono (disc_anti (sub_nonpos.mpr ht.freq)))

lemma hol (a : Close R.stage T .wall f) (d : ζ ∈ Slab.half) (τ n) :
    Hol (fun z => f τ z n) (disc 0 ζ) :=
  fun _ c m => a.wall rfl τ ζ d n (c.pair (.const n)) (fun _ e => ⟨m e, mem_kBall⟩)

lemma arc (a : Close R.stage T .wall f) (τ n) : Arc (fun ζ => f τ ζ n) :=
  hol a (.inl le_rfl) τ n .id (fun _ t => by simpa [mem_disc, mem_delta] using t)

lemma Profile.sheet (p : Profile R T f) : Slab.Sheet R.P.p T f where
  lifts := p.close.lifts
  symm τ ζ n d := (p.fair τ ζ d).symm n
  even τ ζ n d := ((p.fair τ ζ d).even n).trans (rev_eq _)
  band ζ n d := p.close.string ζ d n
  support τ ζ n d := p.close.support τ ζ d n
  depth τ _ n d := hol p.close d τ n
  angle τ ζ n d := fun _ c m =>
    p.close.wall rfl τ ζ d n ((Arc.const ζ).pair c) (fun _ e => ⟨mem_kBall, m e⟩)

lemma profile_sheet {v} (p : Slab.Sheet R.P.p T f)
    (q : ∀ τ ζ n, ζ ∈ Slab.half → Price v (f τ ζ n)) :
    Profile R T f where
  fair τ ζ d := ⟨fun n => p.symm τ ζ n d, fun n => by rw [p.even _ _ _ d, rev_eq]⟩
  close := {
    lifts_coord := fun i => p.lifts.coord.apply i
    bound := ⟨v, fun τ ζ d n => q τ ζ n d⟩
    string := fun ζ d n => p.band ζ n d
    support := fun τ ζ d n => p.support τ ζ n d
    wall := fun _ τ ζ d n =>
      hol_prod (fun z h => p.angle τ z n (half_near d h)) (fun m _ => p.depth τ ζ m d)
    center := by simp
    far := by simp
    both := by simp }

lemma active (a : Close R.stage T .wall f) (ht : T.OK)
    {τ n} (d : ζ ∈ Slab.half) (h : f τ ζ n ≠ 0) :
    Zone ζ ∧ Price (-trimCost) τ :=
  have e : -trimCost ≤ -T.β := by price [ht.buffer.2]
  ⟨⟨d, (a.support _ _ d n h).mono e⟩, ((a.string _ d n).support _ h).mono e⟩

/-! ## Source -/

variable {p : Burden}

/-- Lab wall letter represented exactly by a short source in local windows. -/
structure Source (R : Radio) (T : BandSpec) (p : Burden) (f : Slab.Field) : Prop
    extends Letter R T .wall p where
  close : Close R.stage T .wall f
  read (k : Window R T) (a : k.localTime) :
    (T.N ^ 3)⁻¹ • k.lab p.1 = k.slab f

lemma source_exists (B : SetUp R T) (l : Letter R T .wall p) :
    ∃ f, Source R T p f := by
  obtain ⟨h, c, r⟩ := l.pit
  refine ⟨_, l, c.const_smul B.hs B.ht ((T.N ^ 3)⁻¹), fun k a => ?_⟩
  rw [show k.lab p.1 = k.lab (pit R.stage T .wall h) from r _ k.sea, k.pit a c]
  rfl

namespace Source

variable (s : Source R T p f)
include s

lemma day (k : Window R T) (a : k.localTime) (d : 0 ≤ k.ζ) :
    Price paid ((1 + k.ζ) ^ 2 • k.slab f) := by
  have m : Price paid (T.weight k.u • k.lab p.1) := s.size.bulk _ _ (k.shell d)
  rw [← s.read k a]
  zprice [m, k.credit_eq, k.weight, pN T]

variable (B : SetUp R T)
include B

lemma price (τ ζ n) (h : ζ ∈ Slab.half) :
    Price paid ((1 + ζ) ^ 2 • f τ ζ n) := by
  refine half_price (f := fun u => (1 + u) ^ 2 • f τ u n)
    ((((Arc.const 1).add Arc.id).pow _).smul (arc s.close τ n)) ?_ ζ h
  intro u hu
  by_cases z : f τ u n = 0
  · rw [z, smul_zero]; exact .zero
  obtain ⟨d, e⟩ := active s.close B.ht (.inl hu) z
  obtain ⟨k, a, rfl, rfl, rfl, _⟩ := on_time B.hs B.ht e d n 0
  exact s.day k (k.short_local a) hu

lemma bound (τ ζ n) (h : ζ ∈ Slab.half) :
    Price paid (f τ ζ n) := by
  zprice [s.price B τ ζ n h, one_plus h]

lemma day_pair (k : Window R T) (a : k.localTime) (d : 0 ≤ k.ζ) :
    (k.slab f).IsSymm ∧ f k.τ k.ζ (-k.n) = rev (k.slab f) := by
  have h := ((Lovely.boxed s.box).on R.stage k.θ k.t (k.here.main k.ht d)).smul ((T.N ^ 3)⁻¹)
  rw [← s.read k a]
  refine ⟨h.symm k.n, ?_⟩
  rw [Window.τ, ← time_even B]
  let k' := {k with n := -k.n}
  change k'.slab f = _
  rw [← s.read k' a]
  exact h.even k.n

lemma profile : Profile R T f := by
  have day (τ u) (hu : 0 ≤ u) (n) :
      (f τ u n).IsSymm ∧ f τ u (-n) = rev (f τ u n) := by
    by_cases e : Zone u ∧ Price (-trimCost) τ
    · obtain ⟨k, a, rfl, rfl, rfl, _⟩ := on_time B.hs B.ht e.2 e.1 n 0
      exact s.day_pair B k (k.short_local a) hu
    have z (m) : f τ u m = 0 := by
      by_contra hz; exact e (active s.close B.ht (.inl hu) hz)
    rw [z, z, lin_rev.map_zero]
    exact ⟨Matrix.isSymm_zero, rfl⟩
  exact ⟨s.close, fun τ _ d => {
    symm n := half_eq (f := fun u => (f τ u n)ᵀ) (fun i j => arc s.close τ n j i) (arc s.close τ n)
      (fun _ hu => (day τ _ hu n).1) d
    even n := half_eq (arc s.close τ (-n)) ((arc s.close τ n).linear (lin_rev.mk' _))
      (fun _ hu => (day τ _ hu n).2) d
  }⟩

end Source

/-! ## Return with a tilt

For the compact tensors solving our equation, include a small tilt
by the lab speed on the return trip. Although negligible for price
comparisons, it is useful to get the exact wall cubic trace.
-/

def tilt (R : Radio) (n : KS2) : M :=
  Collar.tilt R.σ.d0 R.σ.Ω n.val

def wind (R : Radio) : KV 3 →ₗ[K] KV 3 where
  toFun x := -(Collar.spin R.σ.Ω x)
  map_add' x y := by
    ext i; fin_cases i <;> simp [Collar.spin] <;> karith
  map_smul' c x := by
    ext i; fin_cases i <;> simp [Collar.spin] <;> karith

def buoy (R : Radio) (n : KS2) : KV 4 := ktx R.σ.d0 (wind R n.val)

lemma formula (R : Radio) (n) :
    tilt R n = 1 + Matrix.vecMulVec (buoy R n) Leg.time := by
  ext i j
  cases i using Fin.cases <;> cases j using Fin.cases <;>
    simp [tilt, Collar.tilt, Collar.block, Matrix.one_apply, Leg.time, buoy, Matrix.vecMulVec, Collar.put,
      Ne.symm (Fin.succ_ne_zero _)]
  rfl

lemma tilt_even (R : Radio) (n) : tilt R (-n) = rev (tilt R n) := by
  rw [formula, formula, lin_rev.map_add, rev_one, ← rev_vecMulVec, rev_time, buoy, buoy, revV_ktx,
      ← map_neg]
  rfl

lemma tilt_vec (R : Radio) (n) (x) : tilt R n *ᵥ ktx 0 x = ktx 0 x := by
  simp [formula, Matrix.add_mulVec, Matrix.vecMulVec_mulVec, Leg.time]
  left; rw [dotProduct, Fin.sum_univ_succ]; simp

def breeze (R : Radio) : KV 3 →ₗ[K] M where
  toFun x := Matrix.vecMulVec (ktx 0 (wind R x)) Leg.time
  map_add' x y := by rw [map_add, ← Matrix.add_vecMulVec, ← ktx_add, zero_add]
  map_smul' c x := by
    simp only [map_smul, RingHom.id_apply, ← Matrix.smul_vecMulVec, ← ktx_smul, mul_zero]

lemma breeze_eq (R : Radio) (n) :
    tilt R n = 1 + Matrix.vecMulVec (ktx R.σ.d0 0) Leg.time + breeze R n.val := by
  simp [formula, buoy, breeze, add_assoc, ← Matrix.add_vecMulVec, ← ktx_add]

lemma close_tilt (B : SetUp R T)
    (a : Close R.stage T .wall f) :
    Close R.stage T .wall (fun q ζ n => f q ζ n * tilt R n) := by
  simp only [breeze_eq, mul_add _ (_ + _) _]
  exact (a.linear B.hs B.ht (LinearMap.mulRight K _)).add
    (a.bilinear (Brush.angle B.hs B.ht) B.hs B.ht
      (((LinearMap.mul K M).flip.comp (breeze R)).flip)) B.hs B.ht

lemma closeT (B : SetUp R T) (a : Close R.stage T .wall f) :
    Close R.stage T .wall (fun q ζ n => (f q ζ n)ᵀ) :=
  a.linear B.hs B.ht (Matrix.transposeLinearEquiv _ _ _ _).toLinearMap

lemma tilt_price (B : SetUp R T) (n) : Price (s 570) (tilt R n - 1) := by
  rw [formula, add_sub_cancel_left]
  have c : Price (s 570) R.σ := B.ok.enabled.speed.mono (by price [])
  obtain ⟨d, a, _⟩ := Speed.price_iff.mp c
  have m := (KSph.exactPrice_val n).price
  have v (i j) := ((a.apply i).mul (m.apply j)).mono (add_zero _).ge
  have b : Price (s 570) (buoy R n) := by
    refine Price.ktx d ?_
    intro i
    change Price (s 570) (- Collar.spin _ _ _)
    apply Price.neg
    unfold Collar.spin
    split
    · exact (v _ _).sub (v _ _)
    · split <;> exact (v _ _).sub (v _ _)
  intro i j
  exact ((b.apply i).mul (price_time.apply j)).mono (add_zero _).ge

/-- Pullback by the tilt matrix. -/
def cox (R : Radio) (n : KS2) (m : M) := (tilt R n)ᵀ * m * tilt R n

lemma transpo {v} {m : M} (h : Price v m) : Price v mᵀ := fun i j => h j i

lemma cox_close (B : SetUp R T) {v} {m} (h : Price v m) (n) :
    Price (v + s 570) (cox R n m - m) := by
  have a := tilt_price B n
  have b : Price 0 (tilt R n) := by
    simpa using (a.mono (by price [] : 0 ≤ (s 570 : ℝ))).add .one
  rw [cox]
  have i := (((transpo a).mul h).mul b).mono (by price [] : v + s 570 ≤ _)
  rw [Matrix.transpose_sub, Matrix.transpose_one, sub_mul, sub_mul, one_mul] at i
  refine i.sub_trans ?_
  simpa [mul_sub] using h.mul a

lemma cox_price (B : SetUp R T) {v} {m} (h : Price v m) (n) :
    Price v (cox R n m) := by
  zprice [h, cox_close B h n]

/-- Put in lab variables. -/
def rudder (R : Radio) (T : BandSpec) (h : Slab.Field) : Slab.Field :=
  fun τ ζ n => T.N⁻¹ • cox R n (h τ ζ n)

/-- Short field as actual packet. -/
def boat (R : Radio) (T : BandSpec) (h : Slab.Field) : Burden :=
  (pit R.stage T .wall (rudder R T h), 0)

variable {h : Slab.Field}

/-- Choosing a turn. -/
def lap (t : K) := clockTurn (t - wallAngle)

/-- Short time τ relative to wall cut after choosing a turn. -/
def fast (R : Radio) (T : BandSpec) (t : K) (n) :=
  time R T (t - K.pi * lap t) n

lemma boat_at (θ u) :
    (boat R T h).1 θ u =
      rudder R T h (fast R T (u 0) (dirAt u)) (T.short .wall (angleAt u)) (dirAt u) :=
  rfl

lemma boat_pt {x} (a : x ∈ sector) (b : 0 < x) (θ t n) :
    (boat R T h).1 θ (pt t x n) =
      T.N⁻¹ • cox R n (h (fast R T t n) (T.short .wall x) n) := by
  rw [boat_at, angleAt_pt _ _ a b, dirAt_pt _ _ a b]
  rfl

namespace Profile

variable (pp : Profile R T h) (B : SetUp R T)
include pp B

lemma steers : Profile R T (rudder R T h) where
  close := by
    have c := closeT B (close_tilt B (closeT B pp.close))
    simp only [Matrix.transpose_mul, Matrix.transpose_transpose] at c
    exact (close_tilt B c).const_smul B.hs B.ht _
  fair τ ζ d := by
    have q := pp.fair τ ζ d
    unfold rudder
    refine Fair.smul ⟨fun n => ?_, fun n => ?_⟩ _
    · simp only [cox, Matrix.IsSymm, Matrix.transpose_mul, Matrix.transpose_transpose,
        (q.symm n).eq, mul_assoc]
    · rw [cox, cox, q.even, tilt_even, rev_transpose, rev_mul, rev_mul]

lemma boxed : Boxed R.stage T (boat R T h) := by
  have q := pp.steers B
  refine box B.pack (q.close.parcel B.hs B.ht) (fun θ t x hx => ?_)
  change Fair (fun n => (boat R T h).1 θ (pt t x n))
  simp only [boat_at, hx.dir, hx.ang]
  exact Fair.curve (fun τ => q.fair τ _ (.inl (hx.short _ _))) (fast R T t) (time_even B _)

lemma read (k : Window R T) (a : k.localTime) :
    T.N • k.lab (boat R T h).1 = cox R k.n (k.slab h) := by
  rw [boat, (k.pit a (pp.steers B).close), Window.slab, rudder, smul_inv_smul₀ (nz T)]
  rfl

lemma cabin (θ u) (a : u ∈ cabinShell ftn) :
    (boat R T h).1 θ u = 0 := by
  rw [boat_at]
  by_contra d
  obtain ⟨c, _⟩ := active (pp.steers B).close B.ht
    (.inl ((main_iff.mpr (Wrap.Cup.sub a)).short _ _)) d
  have e := c.radius B.ht
  rw [lat_short, rho_angleAt] at e
  zprice [e, Wrap.Cup.cabin_radius a]

lemma fits : R.Fits (boat R T h) :=
  B.pass (pp.cabin B 0)

end Profile

/-! ## Solver obligations -/

abbrev spend : ℝ := paid - s 447

/-- Profile with short FG conditions. -/
structure Dockable (R : Radio) (T : BandSpec) (h : Slab.Field) : Prop
    extends Profile R T h where
  price (τ ζ n) (d : ζ ∈ Slab.half) : Price spend (h τ ζ n)
  radial (τ ζ n) (d : High 0 ζ) : h τ ζ n *ᵥ ktx 0 n.val = 0
  van (τ n i) (hi : i < 3) : coeffZ (fun ζ => h τ ζ n) i = 0
  trace (τ n) : (keta 4 * coeffZ (fun ζ => h τ ζ n) 3).trace = 0

lemma Dockable.weak (H : Dockable R T h) (B : SetUp R T) (θ u) (hu : u ∈ shell gate 1) :
    Price tiny ((boat R T h).1 θ u) := by
  rw [boat_at, rudder]
  exact (((pN T).low.inv).smul
    (cox_price B (H.price _ _ _ (.inl ((main_iff.mpr hu).short _ _))) _)).mono
      (by price [B.ht.high])

/-- Situation for the residual comparison. -/
structure Run (R : Radio) (T : BandSpec) (p : Burden) (f h : Slab.Field) (D : K) : Prop
    extends SetUp R T, Dockable R T h where
  fixed : R.Fixed (boat R T h)
  target : Boxed R.stage T p
  target_price (τ ζ n) (d : ζ ∈ Slab.half) : Price paid (f τ ζ n)
  target_read (k : Window R T) (a : k.localTime) :
    (T.N ^ 3)⁻¹ • k.lab p.1 = k.slab f
  spool : Spool T D
  error (τ ζ n) (d : ζ ∈ Set.Ioc 0 (2 * D)) :
    Price (paid + eps) ((1 + ζ) ^ 2 • (Slab.density h τ ζ n - f τ ζ n))

/-- Exact wall conditions. -/
def Ballast :=
  ∀ {R T h}, SetUp R T → Dockable R T h → R.Fixed (boat R T h)

/-- Divergence price. -/
def Soundings :=
  ∀ {R T p f}, SetUp R T → Source R T p f → Slab.Need R.P.p T paid f

/-- Residual price. -/
def Afloat :=
  ∀ {R T p f h D}, Run R T p f h D →
    ∀ u ∈ shell gate 1, range T .wall u ≤ 2 * D →
      Gets R T finish u (boat R T h) p

/-! ## Putting it together -/

variable {w : RangeOut} {i J : Tail}

abbrev Reply (R : Radio) (T : BandSpec) (w : RangeOut) :=
  Slab.Answer R.P.p {T with β := w.β} paid (sw w)

namespace Reply

variable (r : Reply R T w f i J h)
include r

lemma ready : Dockable R (out T w) h where
  toProfile := profile_sheet {
    lifts := r.lifts
    symm := r.symm
    even := r.even
    band := fun z n d => ⟨(r.band z n d).band, (r.band z n d).support⟩
    depth := r.depth
    angle := r.angle
    support := r.support
  } r.price
  price := r.price
  radial := r.radial
  van := r.van
  trace := r.trace

variable (B : Hop R T w)
include B

lemma attach (j : Ring R T J) (g : Ring R T i)
    (k : Knot R T w .wall) :
    k.welcomes (wallPorts J i) (boat R (out T w) h) := by
  have lo : Low 0 k.r := by
    have u : Low (-rim) k.r := k.span.low _
    zprice [u]
  have z : Zone k.r := ⟨.inl (k.span.main.short _ _), k.short B⟩
  have x : lat T k.r = k.x := lat_short T k.x
  let c := K.sin k.x * (k.r / (T.N * K.cos k.x))
  have n := x ▸ z.approx B.ht
  have d : Low 0 (T.N * K.cos k.x) := by zprice [lo, n]
  have cc : Price (s 459) (c - K.sin k.x) := by
    rw [show c - K.sin k.x = K.sin k.x * ((k.r - T.N * K.cos k.x) / (T.N * K.cos k.x))
      by unfold c; rw [sub_div, div_self d.ne_zero, mul_sub, mul_one]]
    zprice [k.span.psin, k.span.span, n, d]
  have e : Price finish (K.sin k.x - a k.x ^ 2) := by
    have ang := rho_half_eq k.span.sector
    rw [show K.sin k.x - a k.x ^ 2 =
        ((rho k.x - 2) / 2 - K.cos k.x) * a k.x from ?_]
    · zprice [x ▸ z.radius' B.ht, x ▸ z.cos B.ht, B.ht.high, k.span.pa]
    · unfold a
      karith [((eq_div_iff (show 1 + K.cos k.x ≠ 0 from k.span.live.aa)).mp ang)]
  refine Knot.tune_factor (c := c) (m := 1) (j := k.r⁻¹ * T.N) ?_ ?_ ?_ ?_ ?_
  · intro σ; cases σ
    · exact g
    · exact B.ring_add g j
  · unfold c F; field_simp [lo.ne_zero, nz T]
  · zprice [cc, k.span.psin, k.span.span]
  · rw [mul_one]; exact (cc.mono (by price [])).sub_trans e
  let m : Window R (out T w) := ⟨k.t, k.r, k.n, k.θ, z, B.next, B.hs⟩
  have b : m.localTime := by
    have v : |cut R k.n - wallAngle| ≤ 1 := by zprice +sign [small_cut B.hs k.n]
    change |k.t - wallAngle| ≤ 3
    exact (abs_sub_le _ (cut R k.n) _).trans ((add_le_add k.brief v).trans (by karith))
  have read : T.N • k.read (boat R (out T w) h) = cox R k.n (h k.tau k.r k.n) := by
    rw [Knot.read, ← x]
    exact r.ready.read B.later m b
  rw [one_smul, mul_smul, read,
      show k.ray .plus = k.tau + k.r by change k.tau + 1 * k.r = _; karith,
      show k.ray .minus = k.tau - k.r by change k.tau + -1 * k.r = _; karith]
  have tail := r.tail k.tau k.r k.n k.radius
  rw [add_assoc] at tail
  refine Price.sub_trans ?_ (tail.mono (by price []))
  rw [← smul_sub]
  zprice [cox_close B.toSetUp (r.price k.tau k.r k.n z.half) k.n, lo]

lemma sleeve (ballast : Ballast) (afloat : Afloat) (s : Source R T p f)
    (j : Ring R T J) (g : Ring R T i) :
    Sleeve R T w .wall (boat R (out T w) h) p (wallPorts J i) := by
  have fix := ballast B.later r.ready
  have step : Run R (out T w) p f h (sw w) := {
    toSetUp := B.later
    toDockable := r.ready
    fixed := fix
    target := B.widen s.box
    target_price := s.bound B.toSetUp
    target_read := fun k a =>
      s.read ⟨k.t, k.ζ, k.n, k.θ, k.here, B.ht, B.hs⟩ a
    spool := B.spool'
    error := r.error
  }
  exact {
    cuff := by simp
    away := fun _ => ⟨fix, rfl, r.ready.cabin B.later 0⟩
    box := r.ready.boxed B.later
    hit := fun u hu d => ⟨afloat step u hu d, fun θ => r.ready.weak B.later θ u hu⟩
    attach := r.attach B j g
  }

end Reply

theorem wall_solver [WallTheory] (b : Ballast) (s : Soundings) (a : Afloat) :
    WallBackend := by
  intro R T w p B l
  obtain ⟨f, h⟩ := source_exists B.toSetUp l
  obtain ⟨J, r, t⟩ := WallTheory.solve B.ok.enabled.valid.tier B.ht B.lower (s B.toSetUp h)
  refine ⟨J, again r, fun i g => ?_⟩
  obtain ⟨_, d⟩ := t i (accept g) _ _ B.room B.after B.limit
  exact ⟨_, Reply.sleeve d B b a h (again r) g⟩

end

/-!
# FG conditions and fixed wall variables

The tilt used to return from short coordinates makes the
trace-free condition exact. The high component's wall
variations are neutral in phase; on its support the drive
vanishes and we do not detect a change in odd wall momentum.
-/

variable {R : Radio} {T : BandSpec}

/-! ## Cubic coefficients -/

section
variable {A : Type} [AddCommGroup A] [Module K A] [Prices A] [Arcs A] [Cart A]
variable {f : K → A}

lemma cubic_factor (a : Arc f) (z : ∀ i < 3, coeffZ f i = 0) :
    ∃ g : K → A, Arc g ∧ g 0 = coeffZ f 3 ∧
      ∀ y, f y = y ^ 3 • g y := by
  refine ⟨_, a.shift.shift.shift, ?_, ?_⟩
  · rw [← coeffZ_zero (shiftZ _), a.shift.shift.coeffZ_shift, a.shift.coeffZ_shift, a.coeffZ_shift]
  · have u : f 0 = 0 := by rw [← coeffZ_zero f, z]; decide
    have v : shiftZ f 0 = 0 := by rw [← coeffZ_zero (shiftZ _), a.coeffZ_shift, z]; decide
    have w : shiftZ (shiftZ f) 0 = 0 := by
      rw [← coeffZ_zero (shiftZ _), a.shift.coeffZ_shift, a.coeffZ_shift, z]; decide
    intro y
    rw [pow_succ, mul_smul, smul_shiftZ, w, sub_zero, pow_two, mul_smul, smul_shiftZ, v, sub_zero,
        smul_shiftZ, u, sub_zero]

lemma at_0 (a : Arc f) : HolAt f 0 :=
  ⟨0, a.hol.mono (by simp [Set.subset_def, mem_disc, mem_delta])⟩

lemma coeff_raise_arc (a : Arc f) (i) :
    coeffZ (fun y => y • f y) (i + 1) = coeffZ f i := by
  let g := fun y => y • f y
  have c : Arc g := Arc.id.smul a
  have e : shiftZ g = f := by
    funext y
    by_cases z : y = 0
    · subst y
      have d : difZ g 0 1 = f 0 := by
        rw [HolAt.id.difZ_smul (at_0 a), difZ_id, one_smul, zero_smul, add_zero]
      simpa [shiftZ] using d
    · apply smul_right_injective A z
      dsimp only
      rw [smul_shiftZ]
      simp [g]
  exact (c.coeffZ_shift i).symm.trans (by rw [e])

lemma coeff_raise (a : HolAt f 0) (i) :
    coeffZ (fun y => y • f y) (i + 1) = coeffZ f i := by
  obtain ⟨r, c⟩ := a
  apply smul_right_injective A (pow_ne_zero (i + 1) (mon_pos r).ne')
  dsimp only
  rw [← (Hol.id.smul c).coeffZ_scale, pow_succ', mul_smul, ← c.coeffZ_scale]
  simp only [mul_smul]
  rw [(Arc.id.smul c.arc_scaled).coeffZ_const_smul, coeff_raise_arc c.arc_scaled]

lemma cubic (a : HolAt f 0) (i : ℕ) (hi : i ≤ 3) :
    coeffZ (fun y => y ^ 3 • f y) i = if i = 3 then f 0 else 0 := by
  simp only [pow_succ', pow_zero, mul_one, mul_smul]
  interval_cases i
  · simp
  · rw [coeff_raise (HolAt.id.smul (HolAt.id.smul a)) 0]; simp
  · rw [coeff_raise (HolAt.id.smul (HolAt.id.smul a)) 1,
        coeff_raise (HolAt.id.smul a) 0]; simp
  · rw [coeff_raise (HolAt.id.smul (HolAt.id.smul a)) 2,
        coeff_raise (HolAt.id.smul a) 1, coeff_raise a 0]; simp

end

/-! ## Algebra of the wall frame -/

abbrev m3 := KMat 3 3

def subblock (u : M) : m3 := u.submatrix Fin.succ Fin.succ

variable [Cal.ZoomTheory] [Collar.Theory]

lemma pair_border (w : m3) (u : M) :
    EE.pair (Collar.border w) u = u 0 0 + EE.pair w (subblock u) := by
  simp only [EE.pair, Collar.border, @Fin.sum_univ_succ _ _ 3, Collar.block_zero, Collar.block_succ,
    Collar.put_zero, Collar.put_succ, Pi.zero_apply, one_mul, zero_mul,
    Finset.sum_const_zero, add_zero, zero_add]
  rfl

lemma trace_block {A C : M} {w : m3} (d : IsUnit A.det)
    (e : Aᵀ * keta 4 * A = Collar.border w) (z : (Aᵀ * C * A) 0 0 = 0) :
    EE.pair w⁻¹ (subblock (Aᵀ * C * A)) = (keta 4 * C).trace := by
  have dt : IsUnit Aᵀ.det := by simpa using d
  have dk : IsUnit (keta 4).det := by
    have e : (keta 4).det * (keta 4).det = 1 := by
      rw [← Matrix.det_mul, keta_mul_self, Matrix.det_one]
    exact ⟨⟨_, _, e, e⟩, rfl⟩
  have dw : IsUnit w.det := by
    rw [← Collar.det_border, ← e, Matrix.det_mul, Matrix.det_mul]
    exact (dt.mul dk).mul d
  have b : (Collar.border w)⁻¹ = Collar.border w⁻¹ := Matrix.inv_eq_left_inv (by
    rw [Collar.border_mul, Matrix.nonsing_inv_mul _ dw, Collar.border_one])
  have s : (Collar.border w)ᵀ = Collar.border w := by
    rw [← e, Matrix.transpose_mul, Matrix.transpose_mul]
    simp [keta, mul_assoc]
  rw [← zero_add (EE.pair ..), ← z, ← pair_border, ← b, EE.pair_eq_trace, Matrix.transpose_nonsing_inv,
      s, ← e, Matrix.mul_inv_rev, Matrix.mul_inv_rev, Matrix.inv_eq_left_inv (keta_mul_self _)]
  rw [← mul_assoc, Matrix.trace_mul_cycle]
  rw [← mul_assoc A, Matrix.mul_nonsing_inv _ d, one_mul, mul_assoc, ← mul_assoc Aᵀ⁻¹,
      Matrix.nonsing_inv_mul _ dt, one_mul]

/-- Total wall frame for returning the short solution. -/
def frame (R : Radio) (n : KS2) (y : K) := tilt R n * Collar.frame y n.val

def wall (R : Radio) (n : KS2) :=
  (wCo R.σ n)ᵀ * Collar.tang 0 n.val * wCo R.σ n

lemma rad_zero : Collar.rad (0 : K) = 1 := by unfold Collar.rad; field_simp; karith
lemma co_zero : Collar.co (0 : K) = 1 := by simp [Collar.co]

lemma tail_zero (t) (n : KS2) : Collar.tail (Collar.pt 0 t n.val) = n.val := by
  rw [Collar.pt, rad_zero, one_smul]
  exact ksp_ktx ..

lemma g_zero (t) (n : KS2) : Collar.g (Collar.pt 0 t n.val) = keta 4 := by
  rw [Collar.g, tail_zero, Collar.factor, n.property, keta]
  norm_num

lemma frame_wall (R : Radio) (n) :
    (frame R n 0)ᵀ * keta 4 * frame R n 0 = Collar.border (wall R n) := by
  have e := Collar.col_shift (y := 0) (by norm_num) n.property 0 R.σ.d0 R.σ.Ω
  rw [co_zero, one_pow, one_smul, Collar.shift, g_zero, tail_zero] at e
  simpa only [frame, wall, wCo, tilt, Matrix.transpose_mul, mul_assoc] using e

lemma det_frame (B : SetUp R T) (n) : IsUnit (frame R n 0).det := by
  rw [frame, Matrix.det_mul, Collar.det_frame _ n.property, tilt, Collar.det_tilt]
  refine (isUnit_iff_ne_zero.mpr B.fit.pos.ne').mul ?_
  rw [rad_zero, Collar.slope]; norm_num

lemma frame_rad (R : Radio) (n : KS2) :
    frame R n 0 *ᵥ Pi.single 0 1 = Collar.slope (0 : K) • ktx 0 n.val := by
  have e : Collar.frame 0 n.val *ᵥ Pi.single 0 1 = ktx 0 (Collar.slope (0 : K) • n.val) := by
    ext i
    cases i using Fin.cases <;>
      simp [Collar.frame, Collar.block_zero, Collar.block_succ, Collar.put_zero]
  rw [frame, ← Matrix.mulVec_mulVec, e, tilt_vec, ← ktx_smul, mul_zero]

lemma wall_trace (B : SetUp R T) (n : KS2) {C : M}
    (r : C *ᵥ ktx 0 n.val = 0) (h : (keta 4 * C).trace = 0) :
    EE.pair (wall R n)⁻¹ (subblock ((frame R n 0)ᵀ * C * frame R n 0)) = 0 := by
  refine (trace_block (det_frame B n) (frame_wall R n) ?_).trans h
  have e : ((frame R n 0)ᵀ * C * frame R n 0) *ᵥ Pi.single 0 1 = 0 := by
    rw [← Matrix.mulVec_mulVec, frame_rad, Matrix.mulVec_smul,
        ← Matrix.mulVec_mulVec, r, Matrix.mulVec_zero, smul_zero]
  simpa using congrFun e 0

/-! ## Cubic transformation -/

def abscissa (y : K) := angle (2 * Collar.rad y)

def scaled (T : BandSpec) (y : K) := T.short .wall (abscissa y)

lemma abscissa_zero : abscissa 0 = wallAngle := by
  rw [abscissa, rad_zero, mul_one, angle_two]

lemma scaled_zero (T : BandSpec) : scaled T 0 = 0 := by
  rw [scaled, abscissa_zero, BandSpec.short, depth, sub_self, mul_zero]

lemma rad_close {y : K} (h : y ∈ delta) :
    2 * Collar.rad y ∈ disc 0 (2 : K) := by
  rw [mem_disc, Collar.rad, show 2 * (_ / _) - 2 = -(4 * y) / (2 + y) by
    field_simp [show 2 + y ≠ 0 by zprice [h]]; karith]
  zprice [h]

lemma abs_close {y : K} (h : y ∈ delta) :
    High 0 (abscissa y - wallAngle) := by
  rw [abscissa, ← angle_two]
  zprice [rad_close h, val_angle_sub (2 * Collar.rad y) 2]

lemma abs_sec {y : K} (h : y ∈ delta) :
    abscissa y ∈ sector ∧ 0 < abscissa y :=
  ⟨⟨_, ⟨wallAngle_pos.le, le_rfl⟩, abs_close h⟩,
    by zprice +sign [wallAngle_pos, exactPrice_wallAngle, abs_close h]⟩

lemma pt_abscissa (y t : K) (n : KS2) :
    Collar.pt y t n.val = pt t (abscissa y) n := by
  rw [pt, abscissa, rho_angle, mul_div_cancel_left₀ _ two_ne_zero]
  rfl

lemma rad_arc : Arc (Collar.rad (F := K)) :=
  ((Arc.const 2).sub .id).div ((Arc.const 2).add .id)
    (p := 0) (fun _ h => by zprice [h]) (by zprice [])

lemma scaled_arc (T : BandSpec) : Arc (scaled T) :=
  (Arc.const _).mul ((Arc.const _).sub
    (hol_angle 2 ((Arc.const _).mul rad_arc) (fun _ h => rad_close h)))

lemma frame_arc (R : Radio) (n : KS2) : Arc (frame R n) := by
  have s : Arc (Collar.slope (F := K)) :=
    (Arc.const _).div (((Arc.const 2).add .id).pow _)
      (p := 0) (fun _ h => by zprice [h]) (by zprice [])
  refine (Arc.const (tilt R n)).mul (g := fun y => Collar.frame y n.val) ?_
  intro i j
  cases i using Fin.cases <;> cases j using Fin.cases <;>
    simp [Collar.frame, Collar.block_zero, Collar.block_succ, Collar.put_zero, Collar.put_succ]
  · exact .const _
  · exact .const _
  · exact s.mul (.const _)
  · exact rad_arc.mul (.const _)

lemma lin_subblock : IsLinearMap K subblock :=
  ⟨fun _ _ => rfl, fun _ _ => rfl⟩

def weigh (T : BandSpec) (y : K) :=
  Collar.co y ^ 2 * T.N⁻¹ * shiftZ (scaled T) y ^ 3

def trackBlock (R : Radio) (n : KS2) (y : K) (u : M) :=
  subblock ((frame R n y)ᵀ * u * frame R n y)

lemma hol_carry (R : Radio) (T : BandSpec) (n) {g : K → M} (p : Arc g) :
    HolAt (fun y => weigh T y • trackBlock R n y (g (scaled T y))) 0 := by
  have c : Arc (Collar.co (F := K)) := by
    unfold Collar.co; simp only [div_eq_mul_inv]
    exact (Arc.const _).add ((Arc.id.pow _).mul (.const _))
  have s := scaled_arc T
  have w : Arc (weigh T) := ((c.pow _).mul (.const _)).mul (s.shift.pow _)
  have b := frame_arc R n
  have bt : Arc (fun y => (frame R n y)ᵀ) := fun i j => b j i
  have e := (show HolAt g (scaled T 0) from (scaled_zero T).symm ▸ at_0 p).comp (at_0 s)
  exact (at_0 w).smul ((((at_0 bt).mul e).mul (at_0 b)).linear (lin_subblock.mk' _))

def cubicZ (h : Slab.Field) (τ : K) (n : KS2) :=
  coeffZ (fun ζ => h τ ζ n) 3

namespace Dockable

variable {h : Slab.Field}

lemma gamma_eq (θ t n) {g : K → M}
    (e : ∀ ζ, h (fast R T t n) ζ n = ζ ^ 3 • g ζ) {y} (d : y ∈ delta) :
    FG.gamma ((boat R T h).1 θ) y t n.val =
      y ^ 3 • (weigh T y • trackBlock R n y (g (scaled T y))) := by
  have r : (Collar.frame y n.val).map (algebraMap K K) = Collar.frame y n.val := rfl
  rw [FG.gamma, FG.pack, pt_abscissa, r, boat_pt (abs_sec d).1 (abs_sec d).2,
      show T.short .wall (abscissa y) = scaled T y from rfl, e]
  have w : y ^ 3 * weigh T y =
      Collar.co y ^ 2 * (T.N⁻¹ * scaled T y ^ 3) := by
    rw [weigh, mul_left_comm, ← mul_pow, show y * shiftZ (scaled T) y = scaled T y by
      rw [← smul_eq_mul, smul_shiftZ, scaled_zero, sub_zero], mul_assoc]
  rw [smul_smul, w]
  simp only [cox, mul_smul_comm, smul_mul_assoc, smul_smul, mul_assoc, trackBlock, frame,
             Matrix.transpose_mul]
  rfl

variable (H : Dockable R T h)
include H

lemma coef_eq (θ t n) (i) (hi : i ≤ 3) :
    coef i (boat R T h).1 θ (t, n) =
      if i = 3 then weigh T 0 • trackBlock R n 0 (cubicZ h (fast R T t n) n)
      else 0 := by
  obtain ⟨g, a, b, c⟩ := cubic_factor (arc H.close _ _) (H.van (fast R T t n) n)
  have e : Filter.EventuallyEq (nhdsZ 0)
      (fun y => FG.gamma ((boat R T h).1 θ) y t n.val)
      (fun y => y ^ 3 • (weigh T y • trackBlock R n y (g (scaled T y)))) :=
    ⟨0, fun _ d => gamma_eq _ _ _ c (by simpa [mem_disc, mem_delta] using d)⟩
  have w := hol_carry R T n a
  rw [coef, FG.coef, Cal.coeffM_zoom (((HolAt.id.pow 3).smul w).congr e.symm),
      coeffZ_congr e, cubic w i hi, scaled_zero, b]
  rfl

lemma vanish (i) (d : i < 3) : coef i (boat R T h).1 = 0 := by
  funext θ ⟨t, n⟩
  rw [H.coef_eq θ t n i d.le, ite_eq_right d.ne]; rfl

lemma drive_zero : dDrive R.σ (boat R T h).1 = 0 := by
  funext θ x
  simp [dDrive, inert, H.vanish 0 (by decide)]

lemma rad_coef (τ n) : cubicZ h τ n *ᵥ ktx 0 n.val = 0 := by
  let L : M →ₗ[K] KV 4 :=
    ⟨⟨fun u => u *ᵥ ktx 0 n.val, fun _ _ => Matrix.add_mulVec ..⟩,
      fun a b => Matrix.smul_mulVec a b (ktx 0 n.val)⟩
  have e : Filter.EventuallyEq (nhdsZ 0) (fun z => L (h τ z n)) (fun _ => 0) :=
    ⟨0, fun _ d => H.radial _ _ _ (by simpa [mem_disc] using d)⟩
  change L (cubicZ h τ n) = 0
  rw [cubicZ, ← (arc H.close τ n).coeffZ_linear, coeffZ_congr e, coeffZ_const_zero]

end Dockable

/-! ## Wall neutrality -/

/-- Time near the nominal wall event after choosing a turn. -/
def Early (t : K) :=
  ∃ j, IntK j ∧ High (c 170) (t - K.pi * j - wallAngle)

namespace Early

variable {t : K}

lemma shift : Early t ↔ Early (t + K.pi) := by
  constructor <;> rintro ⟨j, a, b⟩
  · refine ⟨j + 1, a.add .one, ?_⟩
    rwa [mul_add, mul_one, add_sub_add_right_eq_sub]
  · refine ⟨j - 1, a.sub .one, ?_⟩
    rwa [mul_sub, mul_one, sub_sub_eq_add_sub]

lemma lap_int (t) : IntK (lap t) := (Gate.spec _).1

lemma the_lap {j} (i : IntK j) (u : High (c 170) (t - K.pi * j - wallAngle)) :
    lap t = j := by
  refine Gate.turn_unique K.pi_pos (lap_int _) i (Gate.spec _).2 ?_
  rw [sub_right_comm]
  zprice +sign [u]

lemma lap_plus (e : Early t) : lap (t + K.pi) = lap t + 1 := by
  obtain ⟨j, a, b⟩ := e
  rw [the_lap a b]
  apply the_lap (a.add .one)
  rwa [mul_add, mul_one, add_sub_add_right_eq_sub]

lemma of_fast (B : SetUp R T) {n}
    (v : Price (-T.β) (fast R T t n)) : Early t := by
  unfold fast time at v
  refine ⟨_, lap_int t, ?_⟩
  rw [← sub_add_sub_cancel (t - _) (cut R n) wallAngle]
  zprice [v, pN T, B.ht.high, B.ht.buffer.2, small_cut B.hs n]

lemma steady (R : Radio) (T : BandSpec) (n) (e : Early t) :
    fast R T (t + K.pi) n = fast R T t n := by
  rw [fast, fast, e.lap_plus, mul_add, mul_one, add_sub_add_right_eq_sub]

variable (e : Early t) (B : SetUp R T)
include e B

lemma same (θ n) :
    R.g θ (pt (t + K.pi) wallAngle n) = R.g θ (pt t wallAngle n) := by
  have m : Main wallAngle := ⟨gate_lt.le, le_rfl⟩
  let ph (t j : K) := R.stage.turnPhase (θ - t • R.stage.ν) j
  have lift (t : K) {j} (i : IntK j) :
      R.g θ (pt t wallAngle n) = R.stage.on R.g (ph t j) (t - K.pi * j) wallAngle n := by
    have p := Stage.on_shift (S := R.stage) B.fit.toPerT B.fit.deck
      (θ - t • R.stage.ν) t wallAngle n (fun _ => m.shell ..) i
    rw [Stage.on, stamp, show (pt _ _ _) 0 = t from rfl, sub_add_cancel] at p
    exact p
  obtain ⟨j, a, d⟩ := e
  rw [lift t a, lift _ (a.add IntK.one), mul_add, mul_one, add_sub_add_right_eq_sub]
  apply B.test.payload.neutral .plus
  refine ⟨?_, mem_kBall, mem_kBall⟩
  change High _ (_ - 1 * _)
  rwa [one_mul]

lemma drive_same (θ n) :
    dDrive R.σ R.g θ (t + K.pi, n) = dDrive R.σ R.g θ (t, n) := by
  simp only [dDrive, inert, coef, FG.coef, Cal.coeffM_zero, FG.gamma, FG.pack,
    pt_abscissa, abscissa_zero, e.same B]

/-- Background induced metric takes driven-free value near the event: neutral
there by payload, hence drive is unchanged upon shift, but the drive is odd. -/
lemma induced (θ n) : coef 0 R.g θ (t, n) = wall R n := by
  have q := B.fit.odd θ t n
  simp only [drive, e.drive_same B] at q
  have m : dDrive R.σ R.g θ (t, n) = Collar.tang 0 n.val := by
    ext i j
    have a := Matrix.ext_iff.mpr q i j
    simp only [Matrix.sub_apply, Matrix.neg_apply] at a
    karith [a]
  have d : IsUnit (wCo R.σ n).det := by
    rw [wCo, Collar.det_wtilt _ _ n.property]
    exact isUnit_iff_ne_zero.mpr B.fit.pos.ne'
  rw [wall, ← m, dDrive, inert]
  rw [← mul_assoc, ← mul_assoc, ← Matrix.transpose_mul, Matrix.nonsing_inv_mul _ d,
      Matrix.transpose_one, one_mul, mul_assoc, Matrix.nonsing_inv_mul _ d, mul_one]
end Early

lemma density_zero_var (γ b v : m3) :
    dWallDensity γ b 0 v = wallDensity γ v := by
  simp [dWallDensity, EE.linInv, EE.linVol, EE.pair, EE.raise]

lemma density_zero (γ : m3) : wallDensity γ 0 = 0 := by
  simp [wallDensity, EE.raise, EE.pair]

namespace Dockable

variable {h : Slab.Field}
variable (H : Dockable R T h) (B : SetUp R T)
include H B

lemma late {t} (e : ¬ Early t) (θ n) :
    coef 3 (boat R T h).1 θ (t, n) = 0 := by
  have z : Filter.EventuallyEq (nhdsZ 0)
      (fun ζ => h (fast R T t n) ζ n) (fun _ => 0) :=
    ⟨0, fun ζ d => by
      have a : ζ ∈ Slab.half := .inr (by simpa [mem_disc] using d)
      by_contra u
      exact e (Early.of_fast B ((H.close.string _ a n).support _ u))⟩
  rw [H.coef_eq _ _ _ 3 le_rfl, ite_eq_left rfl, cubicZ, coeffZ_congr z]
  simp [trackBlock, subblock]

lemma tf (θ x) : EE.pair (coef 0 R.g θ x)⁻¹ (coef 3 (boat R T h).1 θ x) = 0 := by
  obtain ⟨t, n⟩ := x
  by_cases e : Early t
  · rw [H.coef_eq _ _ _ _ le_rfl, ite_eq_left rfl, e.induced B, EE.pair_smul, trackBlock]
    rw [wall_trace B n (H.rad_coef _ _) (H.trace _ _), mul_zero]
  · rw [H.late B e]; simp [EE.pair]

lemma clean : CleanVar R.σ.ν R.g (boat R T h).1 :=
  (B.test.clean_iff H.drive_zero).mpr
    ⟨H.vanish _ (by decide), H.vanish _ (by decide), H.tf B⟩

lemma mom : dmom R.σ R.g (boat R T h).1 = 0 := by
  funext θ ⟨t, n⟩
  simp only [dmom, H.drive_zero, oddW, Pi.zero_apply, density_zero_var, inert]
  by_cases e : Early t
  · rw [e.drive_same B, H.coef_eq _ _ _ _ le_rfl, H.coef_eq _ _ _ _ le_rfl,
        e.steady, sub_self, smul_zero]
  · simp [H.late B e, H.late B (mt Early.shift.mpr e), density_zero]

lemma gauge : radialVar (boat R T h).1 SetUp.edge := by
  intro θ u hu
  have d : High 0 (T.short .wall (angleAt u)) := by
    rw [BandSpec.short]
    zprice [(SetUp.tip hu).2, pN T, margin B.ht]
  have m : Collar.tail u = (rho (angleAt u) / 2) • (dirAt u).val := by
    rw [← pt_space (u 0), pt_at]
    rfl
  change (boat R T h).1 θ u *ᵥ ktx 0 (Collar.tail u) = 0
  rw [boat_at, rudder, Matrix.smul_mulVec, cox, ← Matrix.mulVec_mulVec, tilt_vec,
      ← Matrix.mulVec_mulVec, m,
      show ktx 0 (_ • (dirAt u).val) = (rho (angleAt u) / 2) • ktx 0 (dirAt u).val by
        rw [← ktx_smul, mul_zero]]
  rw [Matrix.mulVec_smul, H.radial _ _ _ d]
  simp

lemma fixed : R.Fixed (boat R T h) := by
  have a := H.boxed B
  have b := a.neat
  have fit : FitH R.σ gate (boat R T h).1 :=
    ⟨b.smooth, B.fit.radii, B.fit.pos, b.symm, b.deck, b.invt,
      ⟨_, SetUp.edge_ok, H.gauge B⟩, H.vanish _ (by decide),
      by rw [H.drive_zero]; simp [ATFW],
      by rw [H.drive_zero]; simp [OddW]⟩
  exact ⟨⟨fit, H.clean B, b, H.fits B, B.pack.wide a⟩, H.gauge B, H.mom B, H.drive_zero⟩

end Dockable

theorem ballast : Ballast := fun B H => H.fixed B

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Screen.Pulse.Leg.Pier
