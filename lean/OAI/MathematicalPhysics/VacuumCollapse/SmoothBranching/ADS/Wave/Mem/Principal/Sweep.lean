module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Mem.Principal.Rate

/-!
# The modulation along arcs; principal membrane data

The modulation solve gives more than joint dependence and bounds. It
has sharp Fog estimates, reflecting the power of the frequency
mismatch, even on comparing two arcs. We get these by controlling
interpolation errors with the residual of the modulation equations.
In particular we obtain here all the ordinary-modulation results along
a sweep, including first-order accuracy versus the screen.

Then we set up the principal membrane data, check balances, stationarity
identities in longitude, and estimates. This file goes through `BaseOK`
and angular regularity; the full equations are treated later.

We record a class of spots, `Lamp`, on which these estimates are effective.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Mem.Principal

set_option autoImplicit false

@[expose] public section
noncomputable section

open ZoomCalc Ultra

open scoped ZoomCalc.KGrow
open Hart Pack ZoomCalc.Cart

set_option genSizeOf false
set_option genInjectivity false
set_option linter.unusedSectionVars false

variable [Request] [Design] [Block] [Selection] [Limit] [Hart.Theory]
variable [ArcTheory] [IntegrationTheory] [GenericTheory] [KIPTheory] [SobTheory]
  [FogTrapTheory] [QuadTheory] [ElemTheory] [GalTheory] [CLogTheory]
variable {P R : Type} [Reps P R] {s : Spot P}

section
variable {A X I : Type} [AddCommGroup A] [Module K A] [Prices A] [Arcs A] [Cart A]
  [AddCommGroup X] [Module K X]
variable {b : Budget} [Wispy b] {n : ℕ} {l : List K}

structure Cut (b : Budget) (n : ℕ) (l : List K) where
  c : Budget
  ok : c = thin ∨ (c = b ∧ l.length ≤ n)

theorem Cut.vanish (r : Cut b n l) {f : K → A} {M t} (h : Fog b n M f)
    (hl : Nodes l) (hz : ∀ x ∈ l, f x = 0) (ht : t ∈ delta) :
    size (f t) ≲ₖ[r.c] nodeProd l t * M := by
  rcases r.ok with e|⟨e,g⟩
  · rw [e]; exact (h.thin_all _).vanishing hl hz le_rfl ht
  · rw [e]; exact h.vanishing hl hz g ht

theorem fog_boot (L : I → X →ₗ[K] A) {M : I → K} {f : K → X}
    (step : ∀ l, Nodes l → (∀ i, Fog b n (M i) (fun t => L i (newton f l t))) →
      ∀ r : Cut b n l, ∀ t ∈ delta, ∀ i,
        size (L i (f t - newton f l t)) ≲ₖ[r.c] nodeProd l t * M i)
    (i) : Fog b n (M i) (fun t => L i (f t)) := by
  refine fog_of_nodes (f := fun i t => L i (f t)) (M := M) ?_
    (fun l hl _ g c hc t ht _ j => Fog.err_of_sub ?_) i
  · intro j
    simpa only [newton, sub_zero, nodeProd, one_mul] using step [] .nil
      (fun _ => by simp only [newton,map_zero]; exact .zero)
      ⟨b,.inr ⟨rfl,Nat.zero_le _⟩⟩ _ zero_mem_delta j
  · rw [newton_map,←map_sub]
    exact step l hl (fun k => (g k).congr fun _ _ => newton_map ..) ⟨c,hc⟩ t ht j

end

def Vapor (n : ℕ) (M : K) (x : K → Modulation) :=
  ∀ i ψ, Fog haze n M (fun t => x t i ψ)

variable {n : ℕ}

theorem Vapor.peek {M x} (h : Vapor n M x) {t} (ht : t ∈ delta) : Peek haze M (x t) :=
  fun i ψ => (h i ψ).bound ht

theorem Vapor.zero {M} : Vapor n M (fun _ => 0) :=
  fun _ _ => Fog.zero

theorem Vapor.add {M x y} (h : Vapor n M x) (g : Vapor n M y) :
    Vapor n M (fun t => x t + y t) :=
  fun i ψ => (h i ψ).add (g i ψ)

theorem Vapor.mono {M x} (h : Vapor n M x) {N} (e : M ≲ₖ[haze] N) : Vapor n N x :=
  fun i ψ => (h i ψ).mono e

theorem newton_song {x : K → Modulation} (h : ∀ t ∈ delta, Song (x t))
    {l} (hl : Nodes l) (t) : Song (newton x l t) := by
  rw [newton_sum]
  exact Finset.sum_induction _ _ (fun _ _ => Form.add) .zero
    (fun _ hz => (h _ (hl.mem (List.mem_toFinset.mp hz))).smul _)

private theorem roll_boot {p : K → Reel} {V : K → K → K} {B : K}
    (h : ∀ t ∈ delta, (p t).Reach) (g : ∀ t ∈ delta, Canvas (V t))
    (base : K → Modulation) (b : ∀ t ∈ delta, Song (base t))
    (step : ∀ z : K → Modulation, (∀ t ∈ delta, Song (z t)) → Vapor n B z →
      (∀ t ∈ delta, Modulation.Valid (base t + z t)) ∧
      Vapor n B (fun t => (p t).update (V t) (base t + z t) - base t)) :
    Vapor n B (fun t => (p t).roll (V t) - base t) := by
  let L (w : Species × K) : Modulation →ₗ[K] K × K :=
    ⟨⟨fun x => x w.1 w.2, fun _ _ => rfl⟩,fun _ _ => rfl⟩
  let f t := (p t).roll (V t) - base t
  refine fun i ψ => fog_boot (M := fun _ => B) (f := f) L
    (fun l hl q r t ht => ?_) (i,ψ)
  have ok u hu := roll (h u hu) (g u hu)
  let z := newton f l
  have s u : Song (z u) := newton_song (fun t ht => (sang (ok t ht).valid).sub (b t ht)) hl u
  have q : Vapor n B z := fun i ψ => q (i,ψ)
  obtain ⟨vs,vu⟩ := step z (fun u _ => s u) q
  let x u := base u + z u
  let err u := (p u).update (V u) (x u) - x u
  have ve : Vapor n B err := fun i θ =>
    ((vu i θ).sub (q i θ)).congr fun _ _ => sub_sub ..
  have ze u (hu : u ∈ l) : err u = 0 := by
    have ex : x u = (p u).roll (V u) :=
      (congrArg (base u + ·) (newton_at f hu)).trans (add_sub_cancel ..)
    unfold err
    rw [ex,(ok _ (hl.mem hu)).update,sub_self]
  have w : Peek r.c (nodeProd l t * B) ((p t).roll (V t) - x t) := by
    apply (reel_shrinks (h t ht) (g t ht)).pay (ok t ht).valid (vs t ht)
    rw [(ok t ht).update,sub_self,zero_sub,neg_sub]
    exact fun i θ => r.vanish (ve i θ) hl (fun u hu => by rw [ze u hu]; rfl) ht
  have eq : f t - newton f l t = (p t).roll (V t) - x t := sub_sub ..
  rw [eq]
  exact fun i => w _ _

namespace Cam
variable {p : P → Reel} {V : P → K → K}

def tracks (s : Spot P) (p : P → Reel) (i) (t) := p (s.see i t)
def screen (s : Spot P) (V : P → K → K) (i) (t) (ψ) := s.view V ψ i t
def result (s : Spot P) (p : P → Reel) (V : P → K → K) (i) (t) :=
  (tracks s p i t).roll (screen s V i t)

-- Unclipped

private def spool (s : Spot P) : Spot Dial where
  b := s.b
  hb := s.hb
  n := s.n
  cost := s.cost
  small := s.small
  see i t := ⟨(i,t)⟩
  tilt _ _ := 0

private theorem spoolGem {A Q : Type} [AddCommGroup A] [Module K A]
    [Prices A] [Arcs A] [Cart A] [Reps A Q] {M : K} {f : Bool → K → K → A}
    (l : ∀ i t, Lifts (f i t)) (p : ∀ i t, PeriodicAngle (f i t))
    (h : ∀ ψ, Streak s M (fun i t => f i t ψ)) :
    Gem (spool s) M (fun d => f d.bit d.val.2) where
  per _ := p _ _
  lifts := over_ice fun _ => l _ _
  streak ψ := ⟨(h (ψ+0)).fog,(h (ψ+0)).diff⟩

private theorem spoolToken {M} {f : P → K} (h : Token s M f) :
    Token (spool s) M (fun d => f (s.see d.bit d.val.2)) :=
  spoolGem (fun _ _ => .const _) (fun _ _ => .const _) h.streak

variable (h : Cam s p V)
include h

private theorem reach' (i t) : (tracks s p i t).Reach := h.reach _
private theorem screen' (i t) : Canvas (screen s V i t) := shift_canvas (h.canvas _) _

private theorem spooled :
    Cam (spool s) (fun d => tracks s p d.bit d.val.2)
      (fun d => screen s V d.bit d.val.2) where
  hazy := h.hazy
  reach _ := h.reach' _ _
  freq _ := ice _
  same := h.same
  z := spoolToken h.z
  j := spoolToken h.j
  canvas _ := h.screen' _ _
  field := spoolGem (fun i t => (h.screen' i t).ribbon.lifts)
    (fun i t => (h.screen' i t).ribbon.periodic) h.field.streak
  k := ⟨spoolToken h.k.toGem, fun _ => h.k.nz _,h.k.cover⟩
  corr := spoolToken h.corr

private theorem play {x : Bool → K → Modulation}
    (v : ∀ i t, t ∈ delta → (x i t).Valid)
    (g : ∀ j ψ, Streak s 1 (fun i t => x i t j ψ)) (j ψ) :
    Streak s (p s.eye).k⁻¹ (fun i t => (tracks s p i t).update (screen s V i t) (x i t) j ψ) := by
  classical
  let f i t := if t ∈ delta then x i t else x i 0
  have k i t : Modulation.Valid (f i t) := by
    unfold f; split
    · exact v _ _ (by assumption)
    · exact v _ _ zero_mem_delta
  have m := h.spooled.mount (fun d => k d.bit d.val.2)
    (fun j => spoolGem (fun i t => (sang (k i t)).lifts j)
      (fun i t => (sang (k i t)).per j)
      (fun ψ => (g j ψ).congr (fun i t ht => by simp only [f,ite_eq_left ht])))
  have a : Streak s (p s.eye).k⁻¹ (fun i t =>
      (tracks s p i t).update (screen s V i t) (f i t) j (ψ+0)) :=
    ⟨((m.update j).streak ψ).fog, ((m.update j).streak ψ).diff⟩
  exact a.congr (fun i t ht => by simp only [f,ite_eq_left ht,add_zero])

local notation "fee" => (Reel.k (p (Spot.eye s)))⁻¹

private theorem low : fee ≲ₖ[haze] 1 := by kgrow [(h.reach s.eye).k_large]

private theorem cost : s.cost ≲ₖ[haze] 1 := by rw [←h.hazy]; exact s.small

private theorem fits {x : K → Modulation} {t} (ht : t ∈ delta) (g : Vapor s.n fee x)
    (v : Song (x t)) : (x t).Valid :=
  narrow_valid v ((g.peek ht).mono (by kgrow [eps_tol (h.reach s.eye),tol_haze]))

private theorem save {x : Bool → K → Modulation}
    (v : ∀ i, Vapor s.n fee (x i))
    (d : Vapor s.n (s.cost*fee) (fun t => x true t - x false t)) (j ψ) :
    Streak s fee (fun i t => x i t j ψ) :=
  ⟨fun i => by rw [h.hazy]; exact v i j ψ, by rw [h.hazy]; exact d j ψ⟩

private theorem single (i) : Vapor s.n fee (result s p V i) := by
  have step := roll_boot (n := s.n) (B := fee)
    (fun t _ => h.reach' i t) (fun t _ => h.screen' i t) (fun _ => 0) (fun _ _ => Form.zero)
  simp only [zero_add,sub_zero] at step
  refine step (fun x w g => ?_)
  have v t ht := h.fits ht g (w t ht)
  refine ⟨v, fun j ψ => ?_⟩
  rw [←h.hazy]
  exact (h.play (fun _ => v) (fun j ψ => (h.save (fun _ => g)
    (by simp only [sub_self]; exact Vapor.zero) j ψ).mono h.small) j ψ).fog i

/-- For the edge, use the first path (now known regular) as reference,
bootstrapping the change along the second path. -/
private theorem double_roll :
    Vapor s.n (s.cost*fee) (fun t => result s p V true t - result s p V false t) := by
  let b := result s p V false
  have k t := roll (h.reach' false t) (h.screen' false t)
  have v t : (b t).Valid := (k t).valid
  refine roll_boot (fun t _ => h.reach' true t) (fun t _ => h.screen' true t) b
    (fun t _ => sang (v t)) (fun z w g => ?_)
  let x : Bool → K → Modulation := fun i => bif i then (fun t => b t + z t) else b
  have dx : (fun t => x true t - x false t) = z := funext fun _ => add_sub_cancel_left ..
  have u (i) : Vapor s.n fee (x i) := by
    cases i
    · exact h.single false
    · exact (h.single false).add (g.mono (by kgrow [h.cost]))
  have y i t (ht : t ∈ delta) : (x i t).Valid := by
    cases i
    · exact v t
    · exact h.fits ht (u _) ((sang (v t)).add (w t ht))
  refine ⟨y true,fun j ψ => ?_⟩
  rw [←h.hazy]
  have d := (h.play y (fun j ψ => (h.save u (dx.symm ▸ g) j ψ).mono h.small) j ψ).diff
  exact d.congr fun t _ => congrArg (_ - ·) (congrFun (congrFun (k t).update _) _)

theorem shimmer (l : Lifts p) :
    Shimmer s fee (fun v => (p v).roll (V v)) := by
  have g : Canister p V := ⟨⟨h.reach,l⟩,h.canvas,h.field.lifts⟩
  have k v := Principal.roll (h.reach v) (h.canvas v)
  intro j
  refine ⟨fun v => (sang (k v).valid).per j, g.roll j,
    fun ψ => (h.save h.single h.double_roll j ψ).congr (fun i t _ => ?_)⟩
  exact congrFun (congrFun ((k _).shift (s.tilt i t)) j) ψ

theorem mounted (l : Lifts p) :
    Mount s p V (fun v => (p v).roll (V v)) :=
  h.mount (fun _ => (roll (h.reach _) (h.canvas _)).valid) ((h.shimmer l).mono h.small)

end Cam

/-! ## Meter geometry -/
section
variable {p : Reel}

theorem size_pos (p : Reel) : 0 < p.size :=
  add_pos_of_nonneg_of_pos (abs_nonneg _) plume_pos

theorem sine_one (h : p.Reach) : p.s ≲ₖ 1 := by
  have e : p.s ^ 2 ≤ 1 := h.circle ▸ le_add_of_nonneg_right (sq_nonneg _)
  kgrow [KBound.of_le (b := Budget.base) (sq_nonneg _) e]

theorem cosine_one (h : p.Reach) : p.c ≲ₖ 1 := by
  have e : p.c ^ 2 ≤ 1 := h.circle ▸ le_add_of_nonneg_left (sq_nonneg _)
  kgrow [KBound.of_le (b := Budget.base) (sq_nonneg _) e]

theorem size_one (h : p.Reach) : p.size ≲ₖ 1 := by
  have g : 0 < 1-a₀ := by price []
  unfold Reel.size; kgrow [sine_one h,g,plume_price]

theorem sine_bound (p : Reel) : p.s ≲ₖ p.size :=
  .of_abs_le (by rw [abs_of_pos (size_pos p)]; exact le_add_of_nonneg_right plume_pos.le)

theorem plume_bound (p : Reel) : plume ≲ₖ p.size :=
  .of_le plume_pos.le (le_add_of_nonneg_left (abs_nonneg _))

theorem exact_val {x : K} (e : x ≠ 0) : ExactPrice (valZ x).toReal x := by
  obtain ⟨_,h⟩ := exists_exact e
  rwa [exactPrice_iff_valZ.mp h, EReal.toReal_coe]

theorem size_price (p : Reel) : ExactPrice p.inclination p.size :=
  exact_val (size_pos p).ne'

theorem k_price (h : p.Reach) : ExactPrice (-p.height) p.k := by
  rw [Reel.height,neg_neg]
  exact exact_val h.k_ne

theorem inc_lo (h : p.Reach) : 0 ≤ p.inclination := by kgrow [size_one h,size_price p]
theorem inc_hi (p : Reel) : p.inclination ≤ 1-a₀ := by
  kgrow [plume_bound p,size_price p,plume_price]

theorem height_lo (h : p.Reach) : 0 ≤ p.height := by kgrow [k_price h,h.k_large]
theorem height_hi (h : p.Reach) : p.height ≤ 1-a₀/2 := by kgrow [k_price h,h.k_price]

theorem meter_good (h : p.Reach) : p.meter.Good where
  primary := by simp [Reel.meter]
  ord _ := ⟨h.r_lo,h.sat_lo,h.sat_hi⟩
  budget := by
    have d : p.meter.sig ≤ p.inclination := sub_le_iff_le_add'.mpr (min_le_right ..)
    have gap : 10000 * p.meter.H ≤ a₀/2 := by
      simp only [Meter.H,Meter.a,Reel.meter, Bool.false_eq_true, ↓reduceIte]
      price []
    refine ⟨height_lo h, le_min (sub_le_self _ (height_lo h))
        (le_add_of_nonneg_right (inc_lo h)), min_le_left .., le_min ?_ ?_, min_le_left ..⟩
    · change p.meter.D - (p.r-p.height) + _ ≤ p.meter.D
      linarith only [gap,h.r_lo,height_hi h]
    · change _ ≤ p.r + p.inclination - _
      have : 0 < a₀ := by price []
      linarith only [d,gap,h.r_lo,this]

end

section
variable {p : K → Reel} (h : Reel.Sweep n p)
include h

theorem sweep_Λ : Fog haze n (p 0).Λ (fun t => (p t).Λ) :=
  (Fog.constK .rfl).congr (fun t ht => by simp only [Reel.Λ,h.ell t ht])

theorem sweep_k : Fog haze n (p 0).k (fun t => (p t).k) := by
  have g := h.reach _ zero_mem_delta
  change Fog _ _ _ (fun t => _ * _ / _ + _ * _)
  simp only [div_eq_mul_inv]
  exact (((h.j.mul (sweep_Λ h)).mul (Fog.constK (M := 1) (by kgrow []))).mono
    (by kgrow [K.sq_sqrt g.Λ_pos.le,g.left])).add ((h.w.mul h.c).mono (by rw [mul_one]))

theorem sweep_size {t} (ht : t ∈ delta) : (p t).size ≐ₖ[haze] (p 0).size := by
  constructor
  · exact KBound.add (KBound.abs (h.s.val ht)) (plume_bound _).up
  by_cases e : (p 0).size ≲ₖ[haze] (p 0).s
  · exact (h.s.same e ht).2.trans (sine_bound _).up
  · refine (show (p 0).size ≲ₖ[haze] plume from ?_).trans (plume_bound _).up
    unfold Reel.size at *
    kgrow [show (p 0).s ≺ₖ[haze] _ from e]

theorem sweep_meter (t) (ht : t ∈ delta) : (p t).meter = (p 0).meter := by
  have k : (p t).height = (p 0).height := by
    kgrow [(sweep_k h).same .rfl ht,k_price (h.reach _ zero_mem_delta),k_price (h.reach t ht)]
  have i : (p t).inclination = (p 0).inclination := by
    kgrow [sweep_size h ht,size_price (p t),size_price (p 0)]
  simp only [Reel.meter,Reel.sat,Reel.r,k,i,h.ts t ht,h.ell t ht]

end

theorem mass_unit {p : Reel} (h : p.Reach) : p.σ ≐ₖ 1 := by
  have l : (0.5:K) ≲ₖ p.σ := .of_le (by norm_num) h.mass.1
  have r : p.σ ≲ₖ 2 := .of_le (le_trans (by norm_num) h.mass.1) h.mass.2
  kgrow [l,r]
theorem mass_pos {p : Reel} (h : p.Reach) : 0 < p.σ := lt_of_lt_of_le (by norm_num) h.mass.1

structure Lamp (s : Spot P) (p : P → Reel) (V : P → K → K) : Prop extends Cam s p V where
  lifts : Lifts p
  ell (i t) : (p (s.see i t)).ell = (p s.eye).ell
  σ : Token s 1 (fun v => (p v).σ)
  sine : Token s (p s.eye).size (fun v => (p v).s)
  c : Token s 1 (fun v => (p v).c)
  w : Token s (p s.eye).k (fun v => (p v).w)

theorem lamp_const {p : Reel} (h : p.Reach) (e : s.b = haze) {V}
    (g : ∀ v, Canvas (V v)) (q : Gem s 1 V) :
    Lamp s (fun _ => p) V :=
  ⟨still_cam h e g q,.const _,fun _ _ => rfl,
    Gem.constK (mass_unit h).1.up,Gem.constK (sine_bound p).up,
    Gem.constK (cosine_one h).up,Gem.constK (h.tube.mono s.hb)⟩

theorem Canister.lamp {p : P → Reel} {V} (h : Canister p V) (v) :
    Lamp (eyeSpot v) p V :=
  let r := h.reach v
  ⟨h.cam v,h.lifts,fun i _ => by cases i <;> rfl,
    token_eye h.σ (mass_unit r).1.up, token_eye h.sine (sine_bound _).up,
    token_eye h.c (cosine_one r).up, token_eye h.w r.tube⟩

namespace Lamp
variable {p : P → Reel} {V} (h : Lamp s p V)
include h

theorem roll : Shimmer s (p s.eye).k⁻¹ (fun v => (p v).roll (V v)) :=
  h.shimmer h.lifts
theorem fieldRoll : Mount s p V (fun v => (p v).roll (V v)) :=
  h.mounted h.lifts
theorem mσ : Coin s 1 (fun v => (p v).σ) :=
  ⟨h.σ,fun _ _ => (mass_pos (h.reach _)).ne',fun _ _ => (mass_unit (h.reach _)).2.up⟩

theorem bundle : Bundle p := ⟨h.reach,h.lifts⟩

theorem ellCoin : Coin s (p s.eye).ell (fun v => (p v).ell) :=
  ⟨Gem.token h.bundle.ell (by simp_rw [h.ell]; exact .constK .rfl),
    fun _ _ => (h.reach _).ell_pos.ne',fun _ _ => by dsimp only; rw [h.ell]⟩
theorem logCoin : Coin s (p s.eye).Λ (fun v => (p v).Λ) :=
  ⟨Gem.token h.bundle.Λ (by unfold Reel.Λ; simp_rw [h.ell]; exact .constK .rfl),
   fun _ _ => (h.reach _).Λ_pos.ne',fun _ _ => by dsimp only [Reel.Λ]; rw [h.ell]⟩

end Lamp

structure Walk (n) (p : K → Reel) (V : K → K → K) : Prop extends Reel.Sweep n p where
  canvas : ∀ t ∈ delta, Canvas (V t)
  field (ψ) : Fog haze n 1 (fun t => V t ψ)

namespace Walk
variable {p : K → Reel} {V} (h : Walk n p V)
include h

theorem lamp {e} (he : e ≲ₖ[haze] 1) :
    Lamp (arcSpot n he) (fun d => p d.time) (fun d => V d.time) := by
  have r := h.reach 0 zero_mem_delta
  exact
   { toFilm := dialFilm he h.reach h.ts (h.j.mono (by kgrow [r.root_large])) h.z
     canvas := fun d => h.canvas _ d.mem
     field := dialGem _ (fun _ t => (h.canvas _ t).ribbon.lifts)
       (fun _ t => (h.canvas _ t).ribbon.periodic) h.field
     k := by
       rw [dialEye]
       exact ⟨dialToken _ (sweep_k h.toSweep),
         fun d _ => (h.reach _ d.mem).k_ne,
         fun i _ => by dsimp only; rw [dialTime _ _ zero_mem_delta]⟩
     corr := dialToken _ (((h.j.pow 2).mul (sweep_Λ h.toSweep)).mono
       (by kgrow [K.sq_sqrt r.Λ_pos.le]))
     lifts := ice _
     ell := fun _ _ => by rw [dialEye]; exact h.ell _ (Dial.mem _)
     σ := dialToken _ h.σ
     sine := by rw [dialEye]; exact dialToken _ h.s
     c := dialToken _ h.c
     w := by rw [dialEye]; exact dialToken _ h.w }

theorem roll (i ψ) :
    Fog haze n (p 0).k⁻¹ (fun t => (p t).roll (V t) i ψ) := by
  have g := (h.lamp .rfl).roll i
  rw [dialEye] at g
  exact dial_fog g ψ

end Walk

theorem dialDiff {e M} {he : e ≲ₖ[haze] 1}
    {A Q : Type} [AddCommGroup A] [Module K A] [Prices A] [Arcs A] [Cart A] [Reps A Q]
    {f : Bool → K → K → A} (g : Gem (arcSpot n he) M (fun d => f d.bit d.time)) (ψ) :
    Fog haze n (e*M) (fun t => f true t ψ - f false t ψ) :=
  (g.streak ψ).diff.congr fun t ht => by
    change f true _ (ψ+0) - f false _ (ψ+0) = _
    rw [add_zero,dialTime _ _ ht,dialTime _ _ ht]

theorem dialOrbDiff {e M} {he : e ≲ₖ[haze] 1}
    {f : Bool → K → K → Orbital} (g : Orb (arcSpot n he) 0 M (fun d => f d.bit d.time)) (ψ) :
    FogCap haze n (e*M) (fun t => f true t ψ - f false t ψ) :=
  (g.curl ψ).diff.pristine.congr fun t ht => by
    change f true _ (ψ+0) - f false _ (ψ+0) = _
    rw [add_zero,dialTime _ _ ht,dialTime _ _ ht]

def duoX (p : K → Reel) (V : K → K → K) (i : Bool) (t : K) : Modulation :=
  bif i then (p t).roll (V t) else 0

theorem walkCost {p : K → Reel} (h : Reel.Sweep n p) : (p 0).k⁻¹ ≲ₖ[haze] 1 := by
  kgrow [(h.reach _ zero_mem_delta).k_large]

namespace Walk
variable {p : K → Reel} {V} (h : Walk n p V)
include h
theorem duo :
    Mount (arcSpot n (walkCost h.toSweep)) (fun d => p d.time)
      (fun d => V d.time) (fun d => duoX p V d.bit d.time) := by
  have he := walkCost h.toSweep
  have v (d : Dial) : (duoX p V d.bit d.time).Valid := by
    cases d.bit
    · exact zero_valid
    · exact (Principal.roll (h.reach _ d.mem) (h.canvas _ d.mem)).valid
  refine (h.lamp he).mount v
    (fun i => ⟨fun d => (sang (v d)).per _,over_ice fun d => (sang (v d)).lifts _,fun ψ => ?_⟩)
  have q : Streak (arcSpot n he) 1 (fun j t => duoX p V j t i ψ) := by
    refine ⟨?_, ?_⟩
    · rintro (_|_)
      · exact Fog.zero
      exact (h.roll _ _).mono he
    rw [mul_one]; exact (h.roll _ _).congr fun _ _ => (sub_zero _).symm
  exact q.congr fun j t ht => by
    change _ = duoX p V j _ i (ψ+0)
    rw [add_zero,dialTime _ _ ht]

theorem sharp : Reel.RollFog n p V where
  roll := h.roll
  finite i ψ :=
    (dialDiff (f := fun j t => (p t).finite (duoX p V j t) i)
      (h.duo.finite i) ψ).mono (by rw [mul_one])
  d i ψ :=
    (dialDiff (f := fun j t => (p t).d (duoX p V j t) i)
      (h.duo.d i) ψ).mono (by rw [mul_one])
  U i ψ :=
    (dialOrbDiff (f := fun j t => (p t).U (duoX p V j t) i)
      (h.duo.U i) ψ).mono (by rw [mul_one])
  offset := dial_fog (f := fun t _ => (p t).offset (V t) ((p t).roll (V t)))
    ((h.lamp .rfl).fieldRoll.offset) 0
  sub i ψ := by
    have c := h.lamp KBound.rfl
    have g := c.first i
    rw [dialEye] at g
    have q : Fog haze n (p 0).k⁻¹ (fun t =>
        (p t).k • (p t).update (V t) 0 i ψ - Reel.screen (V t) i ψ) :=
      dial_fog (f := fun t ψ => (p t).k • (p t).update (V t) 0 i ψ - Reel.screen (V t) i ψ) g ψ
    have m := h.duo
    have r := dialDiff (f := fun j t θ => (p t).k • (p t).update (V t) (duoX p V j t) i θ)
      (m.k.toGem.smul (m.update i)) ψ
    rw [mul_inv_cancel₀ m.k.ne,mul_one] at r
    refine (r.add q).congr fun t ht => ?_
    simp only [duoX,Bool.cond_true,Bool.cond_false,(Principal.roll (h.reach _ ht)
      (h.canvas _ ht)).update, sub_add_sub_cancel]

end Walk

/-! ## The base -/

variable [Loom]

open Reel (col shade)

def sideSign (b : Bool) : K := if b then -1 else 1

theorem parts_sum (p : Reel) (f : Bool → K) :
    ∑ i ∈ active false, f i.side * p.piece i =
      ∑ b, f b * ((1 + sideSign b * p.j)/2) := by
  rw [←Finset.sum_fiberwise _ Species.side]
  refine Finset.sum_congr rfl (fun b _ => ?_)
  have e : ∑ i ∈ active false with i.side = b, Selection.frac p.z i = 1 := by
    simpa only [beq_iff_eq] using Selection.kit.total p.z b
  conv_rhs => rw [←mul_one (_*_ ), ←e, Finset.mul_sum, e]
  exact Finset.sum_congr rfl fun i hi => by
    rw [←(Finset.mem_filter.mp hi).2,mul_assoc]; rfl

theorem piece (p : Reel) : ∑ i ∈ active false, p.piece i = 1 := by
  have b := parts_sum p (fun _ => 1)
  simp only [one_mul,Fintype.sum_bool,sideSign, ↓reduceIte, Bool.false_eq_true] at b
  rw [b]; ring

theorem piece_signed (p : Reel) :
    ∑ i ∈ active false, i.σ * p.piece i = p.j := by
  exact (parts_sum p sideSign).trans (by simp [sideSign]; ring)

theorem pair_zero (p : Reel) :
    p.pair 0 = Selection.kit.uniform p.freq p.z := by
  simp [Reel.pair,Kit.uniform]

variable {p : Reel} {V : K → K}

theorem wire_off {c} (e : ¬ p.Active c) {X : Type} (off : X) (f : Species → X) :
    p.wire off f c = off := by rw [Reel.wire,ite_eq_right e]

theorem use_color (p : Reel) {M : Clr → Prop}
    (on : ∀ i, p.used i → M (col i)) (off : ∀ c, ¬p.Active c → M c) (c) : M c := by
  by_cases e : p.Active c
  · rw [←e.col]; exact on _ e.used
  · exact off _ e

theorem col_ne (i) : col i ≠ 0 ↔ activeOrd i := by
  rw [activeOrd_iff]
  exact not_congr (Reel.col_injective.eq_iff (b := .sat))

theorem used_active {i} (e : activeOrd i) : p.used i :=
  .inl ((activeOrd_iff _).mp e)

theorem sum_real {A : Type} [AddCommMonoid A] {f : Clr → A}
    (h : ∀ c, ¬ p.Active c → f c = 0) :
    ∑ i ∈ Finset.univ.erase 0, f i = ∑ i ∈ active false, f (col i) := by
  rw [← Finset.sum_image Reel.col_injective.injOn]
  refine (Finset.sum_subset ?_ ?_).symm
  · intro _ e
    obtain ⟨i,g,rfl⟩ := Finset.mem_image.mp e
    exact Finset.mem_erase.mpr ⟨(col_ne i).mpr g,Finset.mem_univ _⟩
  · refine fun c e g => h c ?_
    rintro ⟨i,_,rfl⟩
    exact g (Finset.mem_image_of_mem _ ((col_ne i).mp (Finset.mem_erase.mp e).1))

section
variable (p V)
abbrev pair0 := p.pair (p.roll V)
abbrev f0 := (pair0 p V).f
abbrev u0 := p.U (p.roll V)
abbrev m0 (i) (ψ) := p.mass i / 2 * (1 + (p.roll V i ψ).1)
abbrev h0 := p.h V (p.roll V)
abbrev d0 := p.d (p.roll V)
abbrev nu0 (i) := p.σ * h0 p V i 0 * f0 p V i 0
end

theorem base_m {i} (hi : p.used i) (j) :
    (p.base V).m (col i) j = m0 p V i := by
  unfold Reel.base; dsimp only; rw [Reel.wire_col hi]
theorem base_moff {i} (hi : ¬ p.Active i) :
    (p.base V).m i = 0 := by
  unfold Reel.base; dsimp only; rw [wire_off hi]

theorem base_f {i} (hi : p.used i) (j) :
    (p.base V).f (col i) j = f0 p V i := by
  unfold Reel.base; dsimp only; rw [Reel.wire_col hi]
theorem base_foff {i} (hi : ¬ p.Active i) :
    (p.base V).f i = 0 := by
  unfold Reel.base; dsimp only; rw [wire_off hi]

theorem base_u {i} (hi : p.used i) (j) :
    (p.base V).u (col i) j = u0 p V i := by
  unfold Reel.base; dsimp only; rw [Reel.wire_col hi]
theorem base_uoff {i} (hi : ¬ p.Active i) :
    (p.base V).u i = 0 := by
  unfold Reel.base; dsimp only; rw [wire_off hi]

theorem base_nu {i} (hi : p.used i) :
    (p.base V).nu (col i) = nu0 p V i := by
  unfold Reel.base; dsimp only; rw [Reel.wire_col hi]
theorem base_nuoff {i} (hi : ¬ p.Active i) :
    (p.base V).nu i = 0 := by
  unfold Reel.base; dsimp only; rw [wire_off hi]

theorem share_part (p : Reel) (i) : p.share i = p.σ * p.part i := by
  rw [Reel.share,Reel.part,mul_div_assoc]

theorem mass_piece {i} (e : activeOrd i) : p.mass i = p.σ * p.piece i := by
  rw [Reel.mass, ite_eq_right ((activeOrd_iff _).mp e),Reel.piece,share_part,mul_assoc]

theorem mass_sum (p : Reel) : ∑ i ∈ active false, p.mass i = p.σ := by
  rw [Finset.sum_congr rfl (fun i e => mass_piece (p := p) e),←Finset.mul_sum,piece,mul_one]

theorem signed_sum (p : Reel) :
    ∑ i ∈ active false, i.σ * p.mass i = p.σ * p.j := by
  rw [←piece_signed p,Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ e => by rw [mass_piece e,mul_left_comm]

section
variable (h : p.Reach) (g : Canvas V)
include h g

private theorem means_zero (i) :
    (integralZ circleZ (fun ψ => (p.roll V i ψ).1),
     integralZ circleZ (fun ψ => (p.roll V i ψ).2)) = (0,0) := by
  rw [←integralZ_pair]
  exact (roll h g).valid.mean i

theorem mean_m (i) : integralZ circleZ (m0 p V i) = p.mass i / 2 := by
  unfold m0
  rw [integralZ_const_mul,integralZ_add,mean_const,(Prod.mk.inj (means_zero h g i)).1,
    add_zero,mul_one]

theorem mean_f (i) : integralZ circleZ (f0 p V i) = p.freq i := by
  unfold f0 pair0 Reel.pair
  dsimp only
  rw [integralZ_const_mul,integralZ_add,mean_const,(Prod.mk.inj (means_zero h g i)).2,
    add_zero,mul_one]

private theorem base_freq : ∀ c j, integralZ circleZ ((p.base V).f c j) = p.meanFreq c :=
  use_color p
    (fun _ e _ => by rw [base_f e,mean_f h g, Reel.meanFreq,Reel.wire_col e])
    (fun _ e _ => by rw [base_foff e, Reel.meanFreq,wire_off e]; exact integralZ_zero _)

theorem energy_eq : (p.base V).energy = p.wire 0 p.mass := by
  apply funext
  unfold Vars.energy
  refine use_color p (fun _ e => ?_) (fun _ e => ?_)
  · rw [Reel.wire_col e, Fin.sum_univ_two,base_m e,base_m e,mean_m h g]
    ring
  · simp only [base_moff e, wire_off e, Pi.zero_apply]
    rw [Fin.sum_univ_two, show integralZ circleZ (0 : K → K) = 0 from integralZ_zero _, add_zero]

theorem base_mass :
    ∑ i ∈ Finset.univ.erase 0, (p.base V).energy i = p.σ := by
  rw [energy_eq h g, sum_real (p := p) (fun _ e => wire_off e _ _)]
  exact (Finset.sum_congr rfl fun i e => Reel.wire_col (used_active e) _ _).trans (mass_sum _)

private theorem base_balance :
    ∑ i ∈ Finset.univ.erase 0, p.flag i * (p.base V).energy i = p.σ * p.j := by
  rw [energy_eq h g,sum_real (p := p)]
  · refine Eq.trans (Finset.sum_congr rfl ?_) (signed_sum p)
    intro i hi
    have v := used_active (p := p) hi
    rw [Reel.flag, Reel.wire_col v,Reel.wire_col v]
  · intro _ e
    rw [wire_off e,mul_zero]

theorem h_ne (i ψ) : h0 p V i ψ ≠ 0 :=
  ((onemount h g (roll h g).valid).hRich i).nz 0 ψ
theorem pay_ne (i ψ) : h0 p V i ψ + d0 p V i ψ ≠ 0 :=
  ((onemount h g (roll h g).valid).payRich i).nz 0 ψ

omit h g in
private theorem stat_id {a b : K} (ha : a ≠ 0) (hb : b ≠ 0) (m f c d : K) :
    m / 2 * (a⁻¹ / b / c) / (f * (a⁻¹ / d)) * b = m / 2 / f * (d/c) := by
  field_simp

theorem stationary (i) :
    (∀ ψ, p.σ * h0 p V i ψ * f0 p V i ψ = nu0 p V i) ∧
    ∃ c, ∀ ψ, m0 p V i ψ / f0 p V i ψ * (h0 p V i ψ + d0 p V i ψ) = c := by
  let t ψ := (h0 p V i ψ)⁻¹
  let w ψ := t ψ / (h0 p V i ψ + d0 p V i ψ)
  have e ψ : p.roll V i ψ =
      (w ψ / integralZ circleZ w - 1, t ψ / integralZ circleZ t - 1) :=
    congrFun (congrFun (roll h g).update.symm i) ψ
  have f ψ : f0 p V i ψ = p.freq i * (t ψ / integralZ circleZ t) := by
    dsimp only [f0,pair0,Reel.pair]
    rw [e]; simp
  have r ψ : p.σ * h0 p V i ψ * f0 p V i ψ =
      p.σ * p.freq i / integralZ circleZ t := by
    rw [f,mul_div_assoc',mul_div_assoc']
    congr 1
    calc
      _ = p.σ * p.freq i * (h0 p V i ψ * t ψ) := by ac_rfl
      _ = _ := by rw [show _ * t ψ = 1 from mul_inv_cancel₀ (h_ne h g i ψ),mul_one]
  refine ⟨fun ψ => (r ψ).trans (r 0).symm, p.mass i / 2 / p.freq i *
    (integralZ circleZ t / integralZ circleZ w), fun ψ => ?_⟩
  rw [m0,f,e]
  dsimp only
  rw [add_sub_cancel]
  exact stat_id (h_ne h g i ψ) (pay_ne h g i ψ) _ _ _ _

theorem shift_m (a i ψ) : m0 p (fun t => V (t+a)) i ψ = m0 p V i (ψ+a) := by
  rw [m0,(roll h g).shift]; rfl

theorem shift_f (a i ψ) : f0 p (fun t => V (t+a)) i ψ = f0 p V i (ψ+a) := by
  unfold f0 pair0
  rw [(roll h g).shift]; rfl

theorem shift_u (a i ψ) : u0 p (fun t => V (t+a)) i ψ = u0 p V i (ψ+a) := by
  rw [u0,(roll h g).shift,U_shift h (roll h g).valid]

theorem shift_nu (a i) : nu0 p (fun t => V (t+a)) i = nu0 p V i := by
  rw [nu0,shift_f h g,h0,(roll h g).shift, shift_h h g (roll h g).valid]
  exact (stationary h g i).1 _

omit h g in
theorem turn_geo_zero (a) : GeoVec.turn a 0 = 0 := by
  funext i j; fin_cases j <;> simp [GeoVec.turn]

theorem base_turn (a) :
    (p.base V).turn a = p.base (fun t => V (t + -a)) := by
  apply Vars.ext
  · unfold Vars.turn; dsimp only
    apply funext
    refine use_color p (fun _ e => ?_) (fun _ e => ?_)
    · funext j ψ; rw [base_m e,base_m e,shift_m h g,sub_eq_add_neg]
    · rw [base_moff e,base_moff e]; rfl
  · unfold Vars.turn; dsimp only
    apply funext
    refine use_color p (fun _ e => ?_) (fun _ e => ?_)
    · funext j ψ; rw [base_f e,base_f e,shift_f h g,sub_eq_add_neg]
    · rw [base_foff e,base_foff e]; rfl
  · unfold Vars.turn; dsimp only
    apply funext
    refine use_color p (fun _ e => ?_) (fun _ e => ?_)
    · funext j ψ; rw [base_u e,base_u e,shift_u h g,sub_eq_add_neg]
    · rw [base_uoff e,base_uoff e]; rfl
  · unfold Vars.turn; dsimp only
    apply funext
    refine use_color p (fun _ e => ?_) (fun _ e => ?_)
    · rw [base_nu e,base_nu e,shift_nu h g]
    · rw [base_nuoff e,base_nuoff e]
  · dsimp only [Vars.turn,Reel.base]
    rw [(roll h g).shift,shift_offset h g (roll h g).valid]
  · exact turn_geo_zero a
  · rfl

theorem half_base : (p.base V).turn K.pi = p.base V := by
  rw [base_turn h g]
  apply congrArg (fun W => p.base W)
  funext t; rw [←g.half (t + -K.pi),neg_add_cancel_right]

theorem rest_base (e : ∀ x y, V x = V y) : (p.base V).Rest := by
  have f a : p.base V = (p.base V).turn a := by
    rw [base_turn h g]
    apply congrArg (fun W => p.base W)
    funext t; exact e _ _
  exact
   { m := fun i j ψ => by
       conv_lhs => rw [f ψ]
       dsimp only [Vars.turn]; rw [sub_self]
     f := fun i j ψ => by
       conv_lhs => rw [f ψ]
       dsimp only [Vars.turn]; rw [sub_self]
     u := fun i j ψ => by
       conv_lhs => rw [f ψ]
       dsimp only [Vars.turn]; rw [sub_self]
     geo := fun _ => ⟨rfl,rfl⟩
     harm := rfl }

omit h g in
private theorem flip_base : {p with s := -p.s}.base V = p.base V := by
  let q := {p with s := -p.s}
  have pair : q.pair = p.pair := rfl
  have u : q.U = p.U := by unfold Reel.U; rw [pair]
  have core : q.core = p.core := by
    unfold Reel.core; rw [u,pair]; rfl
  have fin : q.finite = p.finite := by
    unfold Reel.finite; rw [core,u]; rfl
  have off : q.offset V = p.offset V := by
    unfold Reel.offset; rw [fin]; rfl
  have rate : q.h V = p.h V := by
    unfold Reel.h; rw [fin,off]; rfl
  have upd : q.update V = p.update V := by
    unfold Reel.update Reel.d; rw [rate,core,u]
  have roll : q.roll V = p.roll V := by
    unfold Reel.roll; rw [upd]
  change q.base V = _
  unfold Reel.base
  rw [roll,rate,pair,u,off]; rfl

end

theorem part_pos (h : p.Reach) (i) : 0 < p.part i := by
  unfold Reel.part; kgrow [h.j_small,σ_sum i]

theorem part_unit (h : p.Reach) (i) : p.part i ≐ₖ 1 := by
  unfold Reel.part; kgrow [h.j_small,σ_sum i]

theorem share_pos (h : p.Reach) (i) : 0 < p.share i := by
  rw [share_part]
  exact mul_pos (mass_pos h) (part_pos h _)

theorem share_unit (h : p.Reach) (i) : p.share i ≐ₖ 1 := by
  rw [share_part]; kgrow [mass_unit h,part_unit h i]

theorem mass_good (h : p.Reach) (i) : 0 < p.mass i ∧ p.mass i ≐ₖ[haze] 1 := by
  unfold Reel.mass
  split
  · exact ⟨zero_lt_one,.rfl⟩
  rename_i hi
  have f := reel_sound h zero_valid
  rw [pair_zero] at f
  have e := (activeOrd_iff i).mpr hi
  have w : Selection.frac p.z i ≐ₖ[haze] 1 := f.m e 0
  exact ⟨mul_pos (share_pos h i) (f.mass_pos e 0),by kgrow [w,share_unit h i]⟩

theorem freq_unit (h : p.Reach) {i} (e : activeOrd i) : p.freq i ≐ₖ[haze] 1 := by
  have f := reel_sound h zero_valid
  rw [pair_zero] at f
  exact f.f e 0

theorem m_pos (h : p.Reach) (g : Canvas V) (i ψ) : 0 < m0 p V i ψ := by
  apply mul_pos (half_pos (mass_good h i).1)
  kgrow [(pair_cost.mp (valid_tol (roll h g).valid i ψ)).1,tol_haze]

namespace Lamp
variable {p : P → Reel} {V : P → K → K} (h : Lamp s p V)
include h

theorem share (i) : Coin s 1 (fun v => (p v).share i) :=
  ⟨(h.σ.mulR (h.part i)).congr (fun _ _ => (share_part ..).symm),
    fun _ _ => (share_pos (h.reach _) _).ne',fun _ _ => (share_unit (h.reach _) _).2.up⟩

theorem mass (i) : Coin s 1 (fun v => (p v).mass i) where
  nz v _ := (mass_good (h.reach v) i).1.ne'
  cover _ _ := ((mass_good (h.reach _) _).2.2.mono s.hb)
  toGem := by
    unfold Reel.mass; split
    · exact Gem.one
    exact (h.share i).toGem.mulR (h.z.frac i)

theorem m (i) : Rich s 1 (fun v => m0 (p v) (V v) i) where
  toGem := (h.mass i).toGem.half.mulR (Gem.one.add (h.fieldRoll.shimmering i).fst)
  nz _ _ := (m_pos (h.reach _) (h.canvas _) _ _).ne'
  cover r ψ := by
    let v := s.see r 0
    change _ ≲ₖ[s.b] (p v).mass i / 2 * (1+_)
    kgrow [(h.mass i).cover r ψ,valid_m (h.fieldRoll.valid v) i ψ,s.hb]

theorem f (i) : Rich s ((p s.eye).freq i) (fun v => f0 (p v) (V v) i) :=
  h.fieldRoll.f i

theorem u (i) : Orb s 0 1 (fun v => u0 (p v) (V v) i) :=
  h.fieldRoll.U i

theorem nu (i) : Coin s ((p s.eye).k * (p s.eye).freq i)
    (fun v => nu0 (p v) (V v) i) := by
  have t := (h.mσ.mul (h.fieldRoll.hRich i)).mul (h.f i)
  rw [one_mul] at t
  exact t.congr (fun _ _ => (stationary (h.reach _) (h.canvas _) i).1 _)

theorem level :
    Token s 1 (fun v => ((p v).base (V v)).b - (p v).σ * (p v).Λ / 2) :=
  (h.σ.mulR h.fieldRoll.offset).congr (fun v _ => by dsimp only [Reel.base]; ring)

theorem change_m (i) :
    Gem s (p s.eye).k⁻¹ (fun v ψ => m0 (p v) (V v) i ψ - (p v).mass i/2) :=
  ((h.mass i).toGem.half.mulL (h.roll i).fst).congr (fun _ _ => by dsimp only [m0]; ring)

theorem change_f (i) :
    Gem s ((p s.eye).freq i * (p s.eye).k⁻¹) (fun v ψ => f0 (p v) (V v) i ψ - (p v).freq i) :=
  ((h.freqCoin i).toGem.mul (h.roll i).snd).congr
    (fun _ _ => by dsimp only [f0,pair0,Reel.pair]; ring)

end Lamp

abbrev massErr (p : Reel) (V : K → K) (ψ : K) :=
  (∑ i ∈ Finset.univ.erase 0, ∑ j, (p.base V).m i j ψ) - p.σ

theorem massErr_eq (ψ) : massErr p V ψ =
    ∑ i ∈ active false, 2 * (m0 p V i ψ - p.mass i/2) := by
  unfold massErr
  rw [sum_real (p := p), ←mass_sum p, ←Finset.sum_sub_distrib]
  · refine Finset.sum_congr rfl (fun i hi => ?_)
    rw [Fin.sum_univ_two, base_m (used_active hi),base_m (used_active hi)]
    ring
  · intro _ e; simp [base_moff e]

theorem Lamp.massErr {p : P → Reel} {V} (h : Lamp s p V) :
    Gem s (p s.eye).k⁻¹ (fun v => Principal.massErr (p v) (V v)) :=
  (Gem.sum fun i _ => Gem.two.mulL (h.change_m i)).congr fun _ _ => (massErr_eq _).symm

theorem dial_token_fog {e M} {he : e ≲ₖ[haze] 1}
    {f : K → K} (h : Token (arcSpot n he) M (fun d => f d.time)) :
    Fog haze n M f :=
  dial_fog (f := fun t _ => f t) h 0

theorem Walk.base {p : K → Reel} {V} (h : Walk n p V) : Reel.BaseFog n p V where
  level := dial_token_fog (h.lamp .rfl).level
  mass ψ := by
    have t := (h.lamp .rfl).massErr
    rw [dialEye] at t
    exact dial_fog (f := fun t => massErr (p t) (V t)) t ψ

/-! ## Angular bandwidth -/

theorem fog0 {A : Type} [AddCommGroup A] [Module K A] [Prices A] [Arcs A] [Cart A]
    {b : Budget} {M} {f : K → A} (a : Arc f)
    (h : ∀ t ∈ delta, size (f t) ≲ₖ[b] M) : Fog b 0 M f :=
  ⟨a, fun ht => h _ ht,fun _ g => by
    rw [Nat.eq_zero_of_le_zero g, coeffZ_zero]
    exact h _ zero_mem_delta⟩

structure Tilt (r : ℝ) where
  fn : K → K
  arc : Arc fn
  range (t) : t ∈ delta → High r (fn t)

namespace Tilt
variable {r : ℝ}

def zero (r) : Tilt r := ⟨_, .const _, fun _ _ => .zero⟩

theorem hol {A : Type} [Arcs A] {f : K → A}
    (h : ∀ (a : Tilt r) ψ, Arc (fun t => f (ψ + a.fn t))) (x) :
    Hol f (disc r x) := by
  intro z q hz
  simpa only [add_sub_cancel] using h ⟨_, q.sub (.const x),fun _ ht => hz ht⟩ x

def lens (a : Tilt r) : Spot K where
  b := haze
  hb := le_rfl
  n := 0
  cost := 1
  small := .rfl
  see _ _ := 0
  tilt _ := a.fn

theorem ribbon {M} {f : K → K} (h : ∀ a : Tilt r, Gem a.lens M (fun _ => f)) :
    Ribbon r f :=
  ⟨(h (zero r)).per 0,(h (zero r)).left 0,hol (fun a ψ => ((h a).fog ψ false).arc)⟩

theorem web {M q} {f} (h : ∀ a : Tilt r, Orb a.lens q M (fun _ => f)) :
    Web r q q f :=
  let g := h (zero r)
  web_intro (of_clear (g.left 0) (g.per 0)) (hol (fun a ψ => (((h a).curl ψ).tr false).arc))

theorem lamp (h : p.Reach) (g : Canvas V) (a : Tilt (1-a₀)) :
    Lamp a.lens (fun _ => p) (fun _ => V) := by
  refine lamp_const h rfl (fun _ => g)
    ⟨fun _ => g.ribbon.periodic, LiftsOn.id.snd.post g.ribbon.lifts,fun ψ => ?_⟩
  have f : Fog haze 0 1 (fun t => V (ψ + a.fn t)) :=
    fog0 ((g.ribbon.hol ψ).arc ((Arc.const ψ).add a.arc) (fun t ht => by
      rw [mem_disc, add_sub_cancel_left]; exact a.range _ ht)) (fun t _ => by
        rw [size_k]; exact (g.size _).abs)
  exact ⟨fun _ => f,(f.sub f).mono (by show _ ≲ₖ[haze] 1*1; rw [mul_one])⟩

end Tilt

theorem base_band (h : p.Reach) (g : Canvas V) :
    ∀ c, Reel.BandOK (p.base V) c (1-a₀) 0 := by
  refine use_color p (fun i e => ?_) (fun i e => ?_)
  · exact
     { m := fun _ => by
         rw [base_m e]; exact Tilt.ribbon (fun a => ((a.lamp h g).m i).toGem)
       f := fun _ => by
         rw [base_f e]; exact Tilt.ribbon (M := p.freq i) (fun a => ((a.lamp h g).f i).toGem)
       u := fun _ => by rw [base_u e]; exact Tilt.web (fun a => (a.lamp h g).u i) }
  · exact
     { m := fun _ => by rw [base_moff e]; exact Ribbon.zero
       f := fun _ => by rw [base_foff e]; exact Ribbon.zero
       u := fun _ => by rw [base_uoff e]; exact Web.zero }

theorem base_ok (h : p.Reach) (g : Canvas V) : p.BaseOK V :=
  ⟨base_freq h g,energy_eq h g,base_mass h g,base_balance h g,
    half_base h g,rest_base h g,flip_base,base_band h g⟩

/-! ## Sharp angular variations -/

def Skating (D M : K) (u : K → Orbital) :=
  ∀ s : Slide haze, s.Pays D → Orb (s.test le_rfl) 0 M (fun _ => u)

namespace Skating
variable {D M} {u : K → Orbital}
variable (h : Skating D M u)
include h

theorem cap0 (ψ) : FogCap haze 0 M (fun _ => u ψ) := by
  have v := (((h _ flat_pays).curl ψ).tr false).pristine
  change FogCap _ _ _ (fun _ => u (ψ+0)) at v
  rwa [add_zero] at v

theorem cap (ψ) : SchwartzCap haze M (u ψ) := (h.cap0 ψ).cap zero_mem_delta

theorem sub (ψ θ) :
    SchwartzCap haze (D*(ψ-θ)*M) (u ψ - u θ) := by
  by_cases e : D*(ψ-θ) ≲ₖ[haze] 1
  · have v := ((h ⟨ψ-θ,_,e⟩ KBound.rfl).curl θ).diff.pristine.cap zero_mem_delta
    change SchwartzCap _ _ (u (θ + (ψ-θ)) - u (θ+0)) at v
    rwa [add_sub_cancel,add_zero] at v
  · exact (((h.cap0 ψ).sub (h.cap0 θ)).mono
      (show _ ≲ₖ[haze] D*(ψ-θ)*M from
        (by simpa only [one_mul] using (KStrict.bound e).mul (KBound.rfl (x := M))))).cap
        zero_mem_delta

end Skating

theorem Sliding.change {b : Budget} [Wispy b] {hb : haze ≤ b} {D M} {f : K → K}
    (h : Sliding hb D M f) (x y) : f x - f y ≲ₖ[b] D*(x-y)*M := by
  have q := h.sub x y
  rw [size_k] at q; kgrow [q]

theorem calm {M F D} {x : Vars} {i}
    (m : ∀ j, sliding_haze D M (x.m i j))
    (f : ∀ j, sliding_haze D (M * F) (x.f i j))
    (u : ∀ j, Skating D M (x.u i j)) : Reel.Calm x i M (D*M) F where
  m j := (m j).val
  f j := (f j).val
  u j := (u j).cap
  m_sub j _ _ := by rw [mul_right_comm]; exact (m j).change _ _
  f_sub j ψ θ := by rw [mul_right_comm _ M,mul_assoc _ M]; exact (f j).change ψ θ
  u_sub j _ _ := by rw [mul_right_comm]; exact (u j).sub _ _

theorem cloth_slides {W} (g : p.Cloth W) : sliding_haze p.size 1 (p.light W) :=
  sliding g.light.ribbon.lifts g.light.ribbon.periodic
    (fun ψ => by rw [size_k]; exact (g.light.size ψ).abs)
    (fun x y => by rw [size_k,mul_one]; exact (g.lip x y).abs)

theorem base_calm (h : p.Reach) (g : Canvas V) {D} (d : sliding_haze D 1 V) :
    ∀ c, Reel.Calm (p.base V) c 1 (D / p.k) (p.meanFreq c) := by
  have ok := (roll h g).valid
  -- First test the input slide for potential; on modulation this
  -- gives a better angular constant.
  have slides i : Sliding (le_refl haze) (D/p.k) 1 (p.roll V i) := by
    have z : Sliding (le_refl haze) D p.k⁻¹ (p.roll V i) :=
      fun t e => (lamp_const h rfl (fun _ => g) (d t e)).roll i
    exact sliding z.lifts z.per (valid_peek ok i)
      (fun x y => by rw [mul_one,div_eq_mul_inv,mul_right_comm]; exact z.sub x y)
  -- Then apply the transverse branch estimate on this better scale.
  have f (t : Slide haze) (e : t.Pays (D/p.k)) :
      Frame (Slide.test t (le_refl haze)) (fun _ => p) (fun _ => p.roll V) :=
    ⟨still h rfl,fun _ => ok,fun i => slides i t e⟩
  rw [show D/p.k = D/p.k*1 from (mul_one _).symm]
  refine use_color p (fun i hi => calm (fun j => ?_) (fun j => ?_) (fun j => ?_))
    (fun i hi => calm (fun j => ?_) (fun j => ?_) (fun j => ?_))
  · rw [base_m hi]
    intro t e
    exact (Gem.constK ((mass_good h i).2.1)).half.mulR (Gem.one.add (slides i t e).fst)
  · rw [base_f hi,Reel.meanFreq,Reel.wire_col hi,one_mul]
    exact fun t e => ((f t e).f i).toGem
  · rw [base_u hi]
    exact fun t e => (f t e).U i
  · rw [base_moff hi]
    exact fun _ _ => Gem.zero
  · rw [base_foff hi]
    exact fun _ _ => Gem.zero
  · rw [base_uoff hi]
    exact fun _ _ => Orb.zero

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Mem.Principal
