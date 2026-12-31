module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Mem.Stitch.Shuttle
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseIntegrationDisc

/-!
# Beat estimates and conclusion of weaving

ADS hmem. We pass from the phase cancellation to the derivative
bounds, using analytic continuation on each patch.

* `Rhythm`: estimates of value and up to two derivatives,
  with allowances for localization.
* `rhythm_avg`: averaging, with variations rescaled on
  each patch.
* Apply to the continued patch formula at allowed beat directions.
  Further, the continuation ranges extend at angles far from an
  angle localizing such a direction. Recovering a local mixed
  derivative estimate like this is important — these estimates
  will control differentiation of pointwise residuals in the
  profile equations.
* Reassemble the formula, estimate the clip discrepancy, get
  `Spool.beat`.
* Pass in particular to zero mild exponent,
  using shrinking and positive-cost estimates. Provides `WeaveTheory`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Mem.Stitch

set_option autoImplicit false

@[expose] public section

noncomputable section

section

open ZoomCalc Pack
open scoped ComplexConjugate

variable [Zoom] {r m : ℝ} {ℓ : K}

/-! ## Rhythms -/

open Filter

abbrev Disc (v : ℝ) := disc v (0 : Spin)
abbrev leftVec : Spin := (1,0)
abbrev rightVec : Spin := (0,1)

def twist (v : Spin) (f : Spin → KC) (t : Spin) := difZ f t v

abbrev first (f : Spin → KC) := twist leftVec f 0
abbrev cross (f : Spin → KC) := twist rightVec (twist leftVec f) 0

structure Rhythm (r v q : ℝ) (test a b : Prop) (f : Spin → KC) : Prop where
  hol : Hol f (Disc v)
  base : Save r q test (f 0)
  one : Save r q (test ∨ a) (first f)
  both : Save r q (test ∨ a ∨ b) (cross f)

variable {v q : ℝ} {test a b : Prop} {f g : Spin → KC}

theorem some_disc {t : Spin} (d : t ∈ Disc v) : High v t := by
  simpa only [Disc,mem_disc,sub_zero] using d

theorem twist_congr (e : Set.EqOn f g (Disc v)) (u : Spin) :
    Set.EqOn (twist u f) (twist u g) (Disc v) :=
  fun _ ht => difZ_congr
    ((mem_nhdsZ.mpr ((WideZ.disc ..).near ht)).mono fun _ hx => e hx) _

private theorem on_disc (h : Hol f (Disc v)) {t : Spin} (ht : t ∈ Disc v) :
    HolAt f t := h.atZ ((WideZ.disc ..).near ht)

namespace Rhythm

private theorem zero (r v q : ℝ) (test a b : Prop) :
    Rhythm r v q test a b (fun _ => 0) where
  hol := .const 0
  base := .zero
  one := by simp only [first,twist,difZ_const]; exact .zero
  both := by unfold cross twist; simp only [difZ_const]; exact .zero

variable (h : Rhythm r v q test a b f)
include h

theorem mono {p : ℝ} (d : p ≤ q) : Rhythm r v p test a b f :=
  ⟨h.hol,h.base.mono d id,h.one.mono d id,h.both.mono d id⟩

theorem congr (e : Set.EqOn f g (Disc v)) : Rhythm r v q test a b g :=
  have t := twist_congr e leftVec
  ⟨h.hol.congr e,
   (e mem_disc_self) ▸ h.base,
   (show first f = first g from t mem_disc_self) ▸ h.one,
   (show cross f = cross g from twist_congr t rightVec mem_disc_self) ▸ h.both⟩

variable [ArcTheory]

theorem sub (j : Rhythm r v q test a b g) :
    Rhythm r v q test a b (fun t => f t - g t) := by
  have e : Set.EqOn (twist leftVec (fun t => f t - g t))
      (fun t => twist leftVec f t - twist leftVec g t) (Disc v) :=
    fun _ ht => (on_disc h.hol ht).difZ_sub (on_disc j.hol ht) _
  refine ⟨h.hol.sub j.hol,h.base.sub j.base,?_,?_⟩
  · rw [first,e mem_disc_self]; exact h.one.sub j.one
  · have hf : HolAt (twist leftVec f) 0 :=
      on_disc (h.hol.hol_difZ_const (.disc ..) _) mem_disc_self
    have hg : HolAt (twist leftVec g) 0 :=
      on_disc (j.hol.hol_difZ_const (.disc ..) _) mem_disc_self
    rw [cross,twist_congr e rightVec mem_disc_self,twist,hf.difZ_sub hg]
    exact h.both.sub j.both

theorem add (j : Rhythm r v q test a b g) :
    Rhythm r v q test a b (fun t => f t + g t) :=
  (h.sub ((zero ..).sub j)).congr (fun t _ => show f t - (0 - g t) = _ from by simp)

end Rhythm

/-! ## Differentiating an angle average -/

structure Roll (v : ℝ) (F : Spin → Spin → KC) : Prop where
  lifts (t : Spin) : t ∈ Disc v → Lifts (fun z => F z t)
  hol (z : Spin) : Hol (F z) (Disc v)

namespace Roll
variable [Rack] {F : Spin → Spin → KC} (h : Roll v F)
include h

theorem hol_avg : Hol (fun t => avg (fun z => F z t)) (Disc v) :=
  fun _ a d => avg_arc (fun _ ht => h.lifts _ (d ht)) (fun z => h.hol z a d)

theorem turn (u : Spin) : Roll v (fun z => twist u (F z)) where
  hol z := (h.hol z).hol_difZ_const (.disc ..) _
  lifts t ht := by
    apply LiftsOn.of_price
    intro p
    obtain ⟨q,hq⟩ := exists_lt p
    have hi : IntegrableZ (fun z => twist u (F z) t) (duo (-q)) :=
      integrableZ_difZ_hol (fun z _ => h.hol z)
        (fun x hx => ((h.lifts x hx).restrict _).integrableZ)
        ((WideZ.disc ..).near ht) u
    refine hi.lifts.mono ?_
    rintro z ⟨_,hz⟩
    have hz' := hz.high (show - -q < p from by simpa using hq)
    exact mem_duo.mpr ⟨tin_mem hz'.fst,tin_mem hz'.snd⟩

theorem turn_avg (u : Spin) :
    Set.EqOn (twist u (fun t => avg (fun z => F z t)))
      (fun t => avg (fun z => twist u (F z) t)) (Disc v) := by
  intro t ht
  have d := (WideZ.disc ..).near ht
  let g := fun t α => ∫ᶻ β, F (α,β) t ∂circleZ
  have l α t (ht : t ∈ Disc v) : Lifts (fun β => F (α,β) t) :=
    (LiftsOn.pair (.const _) .id).post (h.lifts t ht)
  have a α : Hol (fun t => g t α) (Disc v) :=
    fun _ b e => arc_integralZ_finite (fun _ _ => h.hol _ b e)
      (fun _ hi => (l α _ (e hi)).restrict _)
  refine (hasDifZ_integralZ_finite_hol (μ := circleZ) (f := g) (fun _ _ => a _)
    (fun t ht => .integralZ_finite ((h.lifts t ht).restrict _)) d u).difZ.trans ?_
  exact integralZ_congr' fun α _ =>
    (hasDifZ_integralZ_finite_hol (fun _ _ => h.hol _) (fun _ hi => (l α _ hi).restrict _) d u).difZ

theorem cross_avg :
    cross (fun t => avg (fun z => F z t)) = avg (fun z => cross (F z)) :=
  (twist_congr (h.turn_avg _) _ mem_disc_self).trans
    ((h.turn leftVec).turn_avg rightVec mem_disc_self)

end Roll

/-! ## Paying for derivatives -/

structure Earn (v q : ℝ) (s : K) (f : Spin → KC) : Prop where
  hol : Hol f (Disc v)
  price (t : Spin) : t ∈ Disc v → Price q (s • f t)

namespace Earn
variable [ArcTheory] {s : K} (h : Earn v q s f)
include h

theorem turn {u : Spin} (d : Price 0 u) : Earn v (q-v) s (twist u f) where
  hol := h.hol.hol_difZ_const (.disc ..) _
  price t ht := by
    have b : Hol (fun x => s • f x) (Disc v) := (Hol.const _).smul h.hol
    rw [twist, ← (on_disc h.hol ht).difZ_const_smul]
    simpa only [add_zero] using b.price_difZ_disc h.price ht d

theorem three (n : 0 ≤ v) :
    Price (q-2*v) (s • f 0) ∧ Price (q-2*v) (s • first f) ∧ Price (q-2*v) (s • cross f) :=
  have l := h.turn (u := leftVec) (Price.one.pair Price.zero)
  have r := l.turn (u := rightVec) (Price.zero.pair Price.one)
  ⟨(h.price _ mem_disc_self).mono (by price [n]),
    (l.price _ mem_disc_self).mono (by price [n]),
    (r.price _ mem_disc_self).mono (by price [])⟩

end Earn

theorem Earn.rhythm [ArcTheory] (h : Earn v q 1 f) (n : 0 ≤ v)
    (hr : 0 ≤ r) {p : ℝ} (d : p+r ≤ q-2*v) :
    Rhythm r v p test a b f := by
  have good {x : KC} {loc : Prop} (h : Price (q-2*v) ((1 : K) • x)) :
      Save r p loc x := by
    rw [one_smul] at h
    exact ⟨h.mono (by price [d,hr]),fun _ => h.mono d⟩
  obtain ⟨x,y,z⟩ := h.three n
  exact ⟨h.hol, good x,good y,good z⟩

theorem twist_speed (u k : Spin) (f : Spin → KC) :
    twist u (fun t => f (k*t)) = fun t => twist (k*u) f (k*t) :=
  funext fun _ => difZ_congr_line (Eventually.of_forall fun _ => by rw [mul_add,mul_smul_comm])

theorem speed [ArcTheory] (h : Hol f (Disc v)) (i j : K) :
    first (fun t => f ((i,j)*t)) = i • first f ∧
      cross (fun t => f ((i,j)*t)) = (i*j) • cross f := by
  have l : (i,j)*leftVec = i • leftVec := by simp [leftVec]
  have r : (i,j)*rightVec = j • rightVec := by simp [rightVec]
  have e : Set.EqOn (twist (i • leftVec) f) (fun t => i • twist leftVec f t) (Disc v) :=
    fun _ ht => (on_disc h ht).difZ_dir_smul ..
  have hf : HolAt (twist leftVec f) 0 :=
    on_disc (h.hol_difZ_const (.disc ..) _) mem_disc_self
  constructor
  · rw [first,twist_speed,l]
    dsimp only
    rw [mul_zero]
    exact e mem_disc_self
  · rw [cross,twist_speed,twist_speed,l,r]
    dsimp only
    rw [mul_zero,twist_congr e _ mem_disc_self,
      twist,hf.difZ_const_smul,hf.difZ_dir_smul,smul_smul]
    rfl

/-- An averaged patch estimate. Stakes `A` and `B` rescale beat
speeds. `T` rescales value. The same `q` works for all three
estimates; the integrand may also spend `w`. -/
theorem rhythm_avg [Rack] (l : Spool r m ℓ)
    {F : Spin → Spin → KC} (h : Roll v F)
    {w : K → K} (hw : Hot w) {T A B : Stake}
    (t : Loan ℓ test T) (x : Loan ℓ a A) (y : Loan ℓ b B)
    {s : ℝ} (n : 0 ≤ s)
    (e : ∀ z c i j, T z c → A z i → B z j →
      Earn s q ((w (z.1-z.2))⁻¹ * c) (fun u => F z ((i,j)*u))) :
    Rhythm r v (q-2*s) test a b (fun u => avg (fun z => F z u)) where
  hol := h.hol_avg
  base := by
    refine t.save l hw (h.lifts _ mem_disc_self) (fun z c hc => ?_)
    simpa only [mul_zero,mul_smul] using ((e z c 1 1 hc (x.plain _) (y.plain _)).three n).1
  one := by
    rw [first,h.turn_avg _ mem_disc_self]
    refine (t.mul x).save l hw ((h.turn _).lifts _ mem_disc_self) ?_
    rintro z _ ⟨c,i,hc,hi,rfl⟩
    have p := ((e z c i 1 hc hi (y.plain _)).three n).2.1
    rw [(speed (h.hol z) _ _).1,mul_smul,smul_smul c] at p
    exact p
  both := by
    rw [h.cross_avg]
    refine (t.mul (x.mul y)).save l hw (((h.turn _).turn _).lifts _ mem_disc_self) ?_
    rintro z _ ⟨c,_,hc,⟨i,j,hi,hj,rfl⟩,rfl⟩
    have p := ((e z c i j hc hi hj).three n).2.2
    rw [(speed (h.hol z) _ _).2,mul_smul,smul_smul c] at p
    exact p

end

section

open ZoomCalc Pack
open scoped ComplexConjugate

variable [Zoom] {r m : ℝ} {ℓ : K}

/-! ## Wisp perturbations as voyages -/

namespace Spool
variable (l : Spool r m ℓ)
include l

variable [RibbonTheory]

private theorem glide_wisp (y : Leaf) {h : K → Dir}
    (p : Arc h) (b : ∀ t ∈ delta, Wisp r m (h t)) :
    Glides (glideCost m) (fun t => { y with g := y.g + h t }) := by
  have c := b _ zero_mem_delta
  refine ⟨⟨.const _,fun _ _ => rfl, (fun ψ => (Arc.const (y.g ψ)).add (p ψ)), .const _⟩,
    ?_,?_,?_,?_,?_⟩
  · intro _ _; simp only [sub_self]; exact Price.zero
  · intro _ _; simp only [sub_self]; exact Price.zero
  · intro _ _; simp only [sub_self]; exact Price.zero
  · intro t ht
    dsimp only; rw [add_sub_add_left_eq_sub]
    exact ((b _ ht).price.sub c.price).mono (by price [l.room,l.active])
  · intro t ht ψ
    dsimp only; rw [add_sub_add_left_eq_sub]
    have d : Ribbon (r+m) (h t - h 0) := (b _ ht).ribbon.sub c.ribbon
    exact (d.price_deriv ((b _ ht).price.sub c.price) ψ).mono (by price [l.active])

variable [Rack]

theorem easy_wisp {y : Leaf} (a : y.Easy r m ℓ) {h : Dir} (b : Wisp r m h) :
    ({ y with g := y.g + h } : Leaf).Easy r m ℓ := by
  have t := a.carrier
  refine ⟨⟨⟨t.valid,t.ribbon.add b.ribbon,?_,?_,?_⟩,a.web⟩,a.amp⟩
  · change Wind ℓ (fun ψ => y.g ψ + h ψ)
    rw [Wind,integralZ_add,b.zero,add_zero]
    exact t.wind
  · intro ψ
    change Price _ (difZ (fun t => y.g t + h t) ψ 1)
    rw [(t.ribbon.holAt ψ).difZ_add (b.ribbon.holAt ψ)]
    exact (t.lip _).add ((b.ribbon.price_deriv b.price _).mono (by price [l.active]))
  · intro ψ
    change Freq m ((y.g ψ + h ψ)/y.L.β)
    rw [add_div]
    have d : High m (h ψ/y.L.β) := by zprice [b.price ψ,t.valid.radius,l.room,l.active]
    have e := t.freq ψ
    constructor <;> zprice +sign [e.pos,e.price,e.low,d,l.active]

theorem easy_wisps {x : Fold} (hx : x.Easy r m ℓ) {H : Fold.Freqs}
    (w : Wisps r m H) : (x.windBy H).Easy r m ℓ :=
  ⟨hx.geometry,
   ⟨l.easy_wisp hx.left.ketEasy w.1,l.easy_wisp hx.left.braEasy w.1⟩,
   ⟨l.easy_wisp hx.right.ketEasy w.2,l.easy_wisp hx.right.braEasy w.2⟩⟩

theorem voyage_wisps {x : Fold} (hx : x.Easy r m ℓ) {H : K → Fold.Freqs}
    (p : Arc H) (w : ∀ t ∈ delta, Wisps r m (H t)) :
    Voyage r m ℓ (fun t => x.windBy (H t)) :=
  ⟨l,fun _ ht => l.easy_wisps hx (w _ ht),
   ⟨l.glide_wisp x.a.ket p.fst (fun _ ht => (w _ ht).1),
    l.glide_wisp x.a.bra p.fst (fun _ ht => (w _ ht).1),
    l.glide_wisp x.b.ket p.snd (fun _ ht => (w _ ht).2),
    l.glide_wisp x.b.bra p.snd (fun _ ht => (w _ ht).2),
    .inr (.inl fun _ _ => ⟨rfl,rfl⟩)⟩⟩

end Spool

/-! ## A pair of beat directions -/

abbrev rootW (r m : ℝ) := r + tick m 79
abbrev extendW (m : ℝ) := tick m 70
abbrev loss (m : ℝ) := tick m 85

private def blend (t : Spin) (h g : Dir) :=
  t.1 • h + t.2 • g

def pulse (H G : Fold.Freqs) (t : Spin) : Fold.Freqs :=
  t.1 • H + t.2 • G

def Lane.tempStake (k : Lane) (m : ℝ) (ℓ : K) (h : Fold.Freqs) : Stake :=
  fun z i => Tender m ℓ h.1 z.1 i ∧ Tender m ℓ h.2 (k.right z) i

abbrev act (x : Fold) (H G : Fold.Freqs) (t : Spin) :=
  x.windBy (pulse H G t)

abbrev Accord (r m : ℝ) (x : Fold) (H G : Fold.Freqs) (p : ℝ) :=
  Rhythm r (rootW r m) (p - loss m) (x.Pinch r m) (Fold.pinching r m H) (Fold.pinching r m G)

structure Dance (r m : ℝ) (ℓ : K) (x : Fold) (H G : Fold.Freqs) : Prop where
  spool : Spool r m ℓ
  easy : x.Easy r m ℓ
  paired : x.Match
  left : Fold.Allowed r m H
  right : Fold.Allowed r m G

private theorem arc_blend {p : K → Spin} (a : Arc p) (h g : Dir) :
    Arc (fun i => blend (p i) h g) :=
  fun ψ => (a.fst.smul (.const (h ψ))).add (a.snd.smul (.const (g ψ)))

theorem arc_pulse {p : K → Spin} (a : Arc p) (H G : Fold.Freqs) :
    Arc (fun i => pulse H G (p i)) :=
  (arc_blend a H.1 G.1).pair (arc_blend a H.2 G.2)

theorem arc_speed {p : K → Spin} (a : Arc p) (z : Spin) :
    Arc (fun i => z * p i) :=
  ((Arc.const z.1).mul a.fst).pair ((Arc.const z.2).mul a.snd)

section
variable {h g : Dir} (a : Fold.Allows r m h) (b : Fold.Allows r m g)
include a b

private theorem current_blend (t : Spin) : Current r m (blend t h g) where
  ribbon := ((Ribbon.const t.1).smul a.ribbon).add ((Ribbon.const t.2).smul b.ribbon)
  zero := by
    change (∫ᶻ ψ, t.1 • h ψ + t.2 • g ψ ∂circleZ) = 0
    rw [integralZ_add,integralZ_smul,integralZ_smul,a.mean_zero,b.mean_zero,
      smul_zero,smul_zero,add_zero]

private theorem wisp_blend (n : 0 ≤ m) {t : Spin} (ht : High (rootW r m) t) :
    Wisp r m (blend t h g) :=
  ⟨current_blend a b t,fun ψ => ((ht.fst.price.smul (a.bound ψ)).add
    (ht.snd.price.smul (b.bound ψ))).mono (by price [n])⟩

private theorem stream_blend (n : 0 ≤ m) {α i j : K} (x : Tender m ℓ h α i) (y : Tender m ℓ g α j)
    {t : Spin} (ht : High (extendW m) t) :
    Stream r m ℓ α (blend ((i,j)*t) h g) := by
  refine ⟨current_blend a b _,fun u hu => ?_⟩
  change Price _ ((i*t.1) • h (α+ℓ*u) + (j*t.2) • g (α+ℓ*u))
  rw [mul_comm i,mul_comm j,mul_smul,mul_smul]
  exact ((ht.fst.price.smul (x.bound _ hu)).add (ht.snd.price.smul (y.bound _ hu))).mono
    (by price [n])

end

variable {x : Fold} {H G : Fold.Freqs} {k : Lane}

namespace Dance
variable (d : Dance r m ℓ x H G)
include d

theorem wisps {t : Spin} (ht : t ∈ Disc (rootW r m)) :
    Wisps r m (pulse H G t) :=
  ⟨wisp_blend d.left.1 d.right.1 d.spool.active.le (some_disc ht),
    wisp_blend d.left.2 d.right.2 d.spool.active.le (some_disc ht)⟩

theorem streams {t : Spin} (ht : t ∈ Disc (rootW r m)) (β : Spin) :
    Streams r m ℓ β (pulse H G t) :=
  ⟨d.spool.stream (d.wisps ht).1 _, d.spool.stream (d.wisps ht).2 _⟩

theorem speed {z : Spin} {i j : K} (a : k.tempStake m ℓ H z i) (b : k.tempStake m ℓ G z j)
    {t : Spin} (ht : t ∈ Disc (extendW m)) :
    Streams r m ℓ (k.spot z) (pulse H G ((i,j)*t)) :=
  ⟨stream_blend d.left.1 d.right.1 d.spool.active.le a.1 b.1 (some_disc ht),
   stream_blend d.left.2 d.right.2 d.spool.active.le a.2 b.2 (some_disc ht)⟩

/-! ## Application -/

variable [Rack]

private theorem apply_avg {p : ℝ} {F : Spin → Fold.Freqs → KC}
    {w : K → K} (hw : Hot w)
    (kl : ∀ J : Fold.Freqs, Wisps r m J → Lifts (fun z => F z J))
    (ka : ∀ (z : Spin) {J : K → Fold.Freqs}, Arc J →
      (∀ i ∈ delta, Streams r m ℓ (k.spot z) (J i)) → Arc (fun i => F z (J i)))
    (kp : ∀ (z : Spin) {c} {J : Fold.Freqs}, k.Budget m ℓ x z c →
      Streams r m ℓ (k.spot z) J → Price (p - tick m 83)
        ((w (z.1-z.2))⁻¹ • due c • F z J)) :
    Accord r m x H G p (fun t => avg (fun z => F z (pulse H G t))) := by
  have roll : Roll (rootW r m) (fun z t => F z (pulse H G t)) :=
    ⟨fun _ ht => kl _ (d.wisps ht),
     fun z _ a e => ka _ (arc_pulse a H G) (fun _ hi => d.streams (e hi) _)⟩
  have n := d.spool.active
  have temp (J : Fold.Freqs) (a : Fold.Allowed r m J) :
      Loan ℓ (Fold.pinching r m J) (k.tempStake m ℓ J) :=
    d.spool.loan_pair a.1.bound a.2.bound k.right_proj
  refine (rhythm_avg d.spool roll hw (d.spool.sheet_loan d.easy k) (temp _ d.left) (temp _ d.right)
    (by price [n]) (s := extendW m) (q := p - tick m 83) ?_).mono (by price [n])
  rintro z _ i j ⟨c,hc,rfl⟩ a b
  refine ⟨?_,fun t ht => by rw [mul_smul]; exact kp z hc (d.speed a b ht)⟩
  exact fun _ path e => ka z (arc_pulse (arc_speed path (i,j)) H G)
    (fun _ hi => d.speed a b (e hi))

variable [RibbonTheory]

theorem here {t : Spin} (ht : t ∈ Disc (rootW r m)) :
    (act x H G t).Easy r m ℓ :=
  d.spool.easy_wisps d.easy (d.wisps ht)

variable [QuadTheory] [CLogTheory]

theorem head_lane (g : k.Guard x) :
    Accord r m x H G 0 (fun t => k.head ℓ (act x H G t)) := by
  let F := fun z J => k.motif m ℓ (x.windBy J) z
  refine (d.apply_avg (k := k) (p := 0) (F := F) Hot.one
    (fun _ w => motif_lifts (d.spool.easy_wisps d.easy w) k d.spool.pos)
    (fun _ => d.spool.motif_arc d.easy) ?_).congr
      (fun _ ht => d.spool.motif_avg (d.here ht) k)
  intro z c J hc w
  rw [inv_one,one_smul]
  exact (d.spool.motif_price d.easy g w hc).mono (by price [d.spool.active])

theorem error_lane [EdgeTheory] (k : Lane) :
    Accord r m x H G r (fun t => k.entry r m ℓ (act x H G t) - k.head ℓ (act x H G t)) := by
  by_cases g : k.Guard x
  case neg =>
    have e : k = .wool := of_not_not fun h => g (fun g => (h g).elim)
    subst k
    refine (Rhythm.zero ..).congr ?_
    intro t ht; dsimp only
    rw [d.spool.patch_void (d.here ht) (k := .wool) g,Lane.head,sub_self]
  let F := fun z J => k.paddle r m ℓ x z J - k.motif m ℓ (x.windBy J) z
  have f (J : Fold.Freqs) (w : Wisps r m J) (z : Spin) :
      F z J = k.patch r m ℓ (x.windBy J) z - k.motif m ℓ (x.windBy J) z :=
    congrArg (· - _) (d.spool.paddle_eq d.easy g z w).symm
  have lifts J (w : Wisps r m J) : Lifts (fun z => F z J) := by
    simp only [f J w]
    have a := d.spool.easy_wisps d.easy w
    exact (d.spool.patch_swirl a k).lifts.sub (motif_lifts a k d.spool.pos)
  refine (d.apply_avg (k := k) (p := r) (d.spool.weight_hot k x.a.L x.b.L) lifts
    (fun _ {_} a w => (d.spool.paddle_arc d.easy g a w).sub (d.spool.motif_arc d.easy a w))
    (fun _ {_ _} hc w => d.spool.paddle_error w d.easy g d.paired hc)).congr ?_
  intro t ht
  simp only [f _ (d.wisps ht), avg_sub]
  rw [d.spool.patch_avg (d.here ht),d.spool.motif_avg (d.here ht)]

theorem discrepancy (k : Fabric) :
    Accord r m x H G r (fun t =>
      (act x H G t).table k ℓ - (Lane.silk k).head ℓ (act x H G t)) := by
  have n := d.spool.active
  have room := d.spool.room
  have a := pow_pos d.spool.pos 10
  refine Earn.rhythm (q := 10*r - 20*m) ⟨?_,?_⟩ (by price [room,n]) (by price [room,n]) ?_
  · intro _ p e
    have v := d.spool.voyage_wisps d.easy (arc_pulse p H G) (fun _ hi => d.wisps (e hi))
    exact (v.table_arc k).sub (v.tableClip_arc a k)
  · intro t ht
    rw [one_smul]
    exact table_approx (d.here ht) a (by zprice [d.spool.price]) k
  · price [room,n]

theorem main_term (k : Fabric) :
    Accord r m x H G 0 (fun t => (act x H G t).table k ℓ) :=
  (((d.discrepancy k).mono
    (show 0-loss m ≤ _ by price [d.spool.active,d.spool.room])).add
    (d.head_lane (k := .silk k) (by intro g; cases g))).congr (fun _ _ => sub_add_cancel ..)

theorem err_term [EdgeTheory] (k : Fabric) :
    Accord r m x H G r (fun t => (act x H G t).cut k ℓ - (act x H G t).table k ℓ) := by
  have e := (d.error_lane (.silk k)).sub (d.discrepancy k)
  cases k with
  | through => exact e.congr (fun _ _ => sub_sub_sub_cancel_right ..)
  | flat =>
    refine (e.add (d.error_lane .wool)).congr ?_
    intro t _
    dsimp only
    rw [sub_sub_sub_cancel_right,Lane.head,sub_zero,cut_eq r m,sub_add_eq_add_sub]

end Dance

/-! ## Comparing to beats -/

@[simp] theorem act_zero (x : Fold) (H G : Fold.Freqs) : act x H G 0 = x := by
  simp [act,pulse,Fold.windBy,Wing.windBy]

theorem act_left (x : Fold) (H G : Fold.Freqs) (s : Spin) (t : K) :
    act x H G (s + t • leftVec) = (act x H G s).windBy (t • H) := by
  have e : pulse H G (s + t • leftVec) = pulse H G s + t • H := by
    simp [leftVec,pulse,add_smul,add_right_comm]
  unfold act
  rw [e]
  simp [Fold.windBy,Wing.windBy,add_assoc]

theorem twist_act (x : Fold) (H G : Fold.Freqs) (f : Fold → KC) :
    twist leftVec (fun t => f (act x H G t)) = fun t => Fold.beat f H (act x H G t) := by
  funext t
  rw [twist,Fold.beat]
  exact difZ_congr_line (Filter.Eventually.of_forall fun _ => by rw [act_left,zero_add,smul_eq_mul,mul_one])

theorem cross_act (x : Fold) (H G : Fold.Freqs) (f : Fold → KC) :
    cross (fun t => f (act x H G t)) = Fold.beat (Fold.beat f H) G x := by
  rw [cross,twist_act,twist]
  conv => rhs; rw [Fold.beat]
  exact difZ_congr_line (Filter.Eventually.of_forall fun _ => by simp [act,pulse,rightVec])

structure BeatRate (x : Fold) (r m p : ℝ) (f : Fold → KC) : Prop where
  value : Save r (p-loss m) (x.Pinch r m) (f x)
  first {H : Fold.Freqs} : Fold.Allowed r m H →
    Save r (p-loss m) (x.Pinch r m ∨ Fold.pinching r m H) (Fold.beat f H x)
  mixed {H G : Fold.Freqs} : Fold.Allowed r m H → Fold.Allowed r m G →
    Save r (p-loss m) (x.Pinch r m ∨ Fold.pinching r m H ∨ Fold.pinching r m G)
      (Fold.beat (Fold.beat f H) G x)

private theorem beat_of_accord {f : Fold → KC} {p : ℝ}
    (h : ∀ H G, Fold.Allowed r m H → Fold.Allowed r m G →
      Accord r m x H G p (fun t => f (act x H G t))) :
    BeatRate x r m p f := by
  have a : Fold.Allows r m 0 := ⟨.zero, Price.zero,integralZ_zero _⟩
  have z : Fold.Allowed r m 0 := ⟨a,a⟩
  constructor
  · simpa only [act_zero] using (h 0 0 z z).base
  · intro H b; simpa only [first,twist_act,act_zero] using (h H H b b).one
  · intro H G b c; simpa only [cross_act] using (h H G b c).both

theorem Spool.beat [Rack] [RibbonTheory] [QuadTheory] [CLogTheory] [EdgeTheory]
    (l : Spool r m ℓ) (hx : x.Easy r m ℓ) (hm : x.Match) (k : Fabric) :
    BeatRate x r m 0 (fun z => z.table k ℓ) ∧
      BeatRate x r m r (fun z => z.cut k ℓ - z.table k ℓ) :=
  ⟨beat_of_accord (fun _ _ a b => Dance.main_term ⟨l,hx,hm,a,b⟩ k),
    beat_of_accord (fun _ _ a b => Dance.err_term ⟨l,hx,hm,a,b⟩ k)⟩

end

/-! ## Conclusion of weaving -/

section

open ZoomCalc Pack
open scoped ComplexConjugate

variable [Zoom] {r m : ℝ} {ℓ : K}

/-! ## Width slack -/

theorem spool_of_margin (h : Margin r m ℓ) (d : 0 < m) : Spool r m ℓ := by
  have a := h.margin
  unfold floss at a
  exact ⟨h.toPitch, by price [a,d], d⟩

variable {n : ℝ}

/-- Wider estimates are available with arbitrarily small extra loss. -/
structure Slack (r m : ℝ) (ℓ : K) (n : ℝ) : Prop where
  le : m ≤ n
  spool : Spool r n ℓ

theorem slack (h : Margin r m ℓ) {p : ℝ} (hp : 0 < p) :
    ∃ n, Slack r m ℓ n ∧ loss n ≤ floss m + p := by
  have e := h.margin
  unfold floss at e ⊢
  have a := h.nonneg
  obtain ⟨s,ds,b⟩ := exists_between
    (show 0 < min p r from lt_min hp (by price [e,a]))
  have p' := lt_of_lt_of_le b (min_le_left ..)
  have r' := lt_of_lt_of_le b (min_le_right ..)
  refine ⟨m+s/10^120,
    ⟨?_, ⟨⟨h.pos,h.price,?_,?_⟩,?_,?_⟩⟩,?_⟩ <;> price [e,a,ds,p',r']

namespace Slack
variable (s : Slack r m ℓ n)
include s

theorem leaf {x : Leaf} (h : x.Easy r m ℓ) : x.Easy r n ℓ :=
  ⟨h.toMild.mono s.le,h.amp.mono (neg_le_neg s.le)⟩

theorem wing {x : Wing} (h : x.Easy r m ℓ) : x.Easy r n ℓ :=
  ⟨s.leaf h.ketEasy,s.leaf h.braEasy⟩

theorem fold {x : Fold} (h : x.Easy r m ℓ) : x.Easy r n ℓ :=
  ⟨h.geometry,s.wing h.left,s.wing h.right⟩

theorem unequal {x y z t : Leaf} (h : Unequal r m ℓ x y z t) : Unequal r n ℓ x y z t :=
  ⟨s.leaf h.xEasy,s.leaf h.yEasy,s.leaf h.zEasy,s.leaf h.wEasy,fun ψ => (h.gap ψ).mono s.le⟩

theorem scatter {x y z t : Leaf} (h : Scatter r m ℓ x y z t) : Scatter r n ℓ x y z t :=
  ⟨s.unequal h.toUnequal,h.y_line,h.z_line,h.w_line,h.stamp_balance⟩

theorem allowed {H} (h : Fold.Allowed r m H) : Fold.Allowed r n H :=
  have boost {h} (e : Fold.Allows r m h) : Fold.Allows r n h :=
    ⟨e.ribbon.mono (by price [s.le]),e.bound.mono (neg_le_neg s.le),e.mean_zero⟩
  ⟨boost h.1,boost h.2⟩

theorem pinched {A : Type} [Prices A] {f : K → A}
    (h : Pinched r m f) : Pinched r n f :=
  have d : r-n ≤ r-m := by price [s.le]
  let ⟨_,a⟩ := h
  ⟨_,fun ψ => (a ψ).imp (·.mono d) (·.mono d)⟩

theorem pinch {x : Fold} (h : x.Pinch r m) : x.Pinch r n :=
  Or.imp (Or.imp s.pinched s.pinched) (Or.imp s.pinched s.pinched) h

theorem pinching {H} (h : Fold.pinching r m H) : Fold.pinching r n H :=
  ⟨s.pinched h.1,s.pinched h.2⟩

end Slack

theorem depth_of_slack (h : Margin r m ℓ) {p : ℝ} {loc : Prop} {x : KC}
    (g : ∀ n, Slack r m ℓ n → Save r (p-loss n) loc x) :
    DepthPrice r m p loc x :=
  ⟨Price.close fun q hq =>
      let ⟨n,s,e⟩ := slack h (sub_pos.mpr hq)
      (g n s).1.mono (by price [e]),
   fun b => Price.close fun q hq =>
      let ⟨n,s,e⟩ := slack h (sub_pos.mpr hq)
      ((g n s).2 b).mono (by price [e])⟩

theorem rates_of_slack (h : Margin r m ℓ) {p : ℝ} {f : Fold → KC} {x : Fold}
    (g : ∀ n, Slack r m ℓ n → BeatRate x r n p f) :
    x.Rates r m p f where
  value := depth_of_slack h (fun _ s => (g _ s).value.mono le_rfl s.pinch)
  first a := depth_of_slack h (fun _ s => ((g _ s).first (s.allowed a)).mono le_rfl
    (Or.imp s.pinch s.pinching))
  mixed a b := depth_of_slack h (fun _ s => ((g _ s).mixed (s.allowed a) (s.allowed b)).mono le_rfl
    (Or.imp s.pinch (Or.imp s.pinching s.pinching)))

/-! ## Shrinking arcs -/

def slow (v : ℝ) (t : K) := mon v * t

theorem slow_zero (v : ℝ) : slow v 0 = 0 := mul_zero _

theorem slow_high (v : ℝ) {t : K} (ht : t ∈ delta) : High v (slow v t) := by
  unfold slow
  zprice [mem_delta.mp ht]

variable {v : ℝ}

theorem slow_maps (hv : 0 < v) : Set.MapsTo (slow v) delta delta :=
  fun _ ht => (slow_high v ht).mono hv.le

section
variable {A : Type} [AddCommGroup A] [Module K A] [Prices A] [Arcs A] [Cart A] {f : K → A}

theorem arc_of_slow (h : ∀ v : ℝ, 0 < v → Arc (fun t => f (slow v t))) : Arc f := by
  refine Cart.arc_iff.mpr ?_
  intro i r hr p
  obtain ⟨v,hv,e⟩ := exists_between hr
  obtain ⟨P,g⟩ := Cart.arc_iff.mp (h v hv) i (r-v) (sub_pos.mpr e) p
  refine ⟨P.comp (Polynomial.C (mon v)⁻¹ * Polynomial.X),fun t ht => ?_⟩
  have k := g ((mon v)⁻¹ * t) (by zprice [ht])
  dsimp only at k
  rw [slow,mul_inv_cancel_left₀ (mon_pos v).ne'] at k
  rwa [Polynomial.eval_comp,Polynomial.eval_mul,Polynomial.eval_C,Polynomial.eval_X]

variable [ArcTheory]

theorem arc_slow (hv : 0 < v) (h : Arc f) : Arc (fun t => f (slow v t)) :=
  h.comp ((Arc.const _).mul .id) (slow_maps hv)

theorem gain_slow (hv : 0 < v) {p : ℝ} (a : Arc f)
    (h : ∀ t ∈ delta, Price p (f t - f 0)) {t : K} (ht : t ∈ delta) :
    Price (p+v) (f (slow v t) - f (slow v 0)) := by
  rw [slow_zero]
  have e := (a.sub (.const _)).price_sub h (slow_maps hv ht) zero_mem_delta
    (q := v) (by rw [sub_zero]; exact (slow_high v ht).price)
  simpa only [sub_self,sub_zero] using e

end

section
variable [ArcTheory] [RibbonTheory] (hv : 0 < v)
include hv

omit [RibbonTheory] in
private theorem slow_leaf {x : K → Leaf} (h : LeafPath x) :
    LeafPath (fun t => x (slow v t)) where
  line := ⟨arc_slow hv (f := fun i => (x i).L.frm.val) h.line.1,arc_slow hv h.line.2.1,arc_slow hv h.line.2.2⟩
  hel t ht := by rw [slow_zero]; exact h.hel _ (slow_maps hv ht)
  g ψ := arc_slow hv (h.g ψ)
  u ψ y := arc_slow hv (h.u ψ y)

variable {p q : ℝ} (d : q ≤ p+v)
include d

theorem slow_glides {x : K → Leaf} (g : Glides p x)
    (h : ∀ i ∈ delta, (x i).Easy r m ℓ) :
    Glides q (fun t => x (slow v t)) := by
  have a : LeafPath x := g.arc
  refine ⟨slow_leaf hv a,fun _ ht => (gain_slow hv (f := fun i => (x i).L.frm.val) a.line.1 g.frame ht).mono d,
    fun _ ht => (gain_slow hv a.line.2.1 g.time ht).mono d,
    fun _ ht => (gain_slow hv a.line.2.2 g.rad ht).mono d,
    fun _ ht ψ => (gain_slow hv (a.g ψ) (fun _ hi => g.slope _ hi ψ) ht).mono d, ?_⟩
  intro t ht ψ
  have ribbon i hi := (h i hi).carrier.ribbon
  have u := arc_ribbon_deriv ribbon a.g ψ
  have e {i j : K} (hi : i ∈ delta) (hj : j ∈ delta) :
      difZ ((x i).g - (x j).g) ψ 1 = difZ (x i).g ψ 1 - difZ (x j).g ψ 1 :=
    ((ribbon _ hi).holAt ψ).difZ_sub ((ribbon _ hj).holAt ψ) _
  rw [e (slow_maps hv ht) (slow_maps hv zero_mem_delta)]
  exact (gain_slow hv u (fun i hi => by rw [← e hi zero_mem_delta]; exact g.lip _ hi ψ) ht).mono d

theorem slow_motion {x : K → Fold} (g : Fold.Motion x p)
    (h : ∀ i ∈ delta, (x i).Easy r m ℓ) :
    Fold.Motion (fun t => x (slow v t)) q where
  aket := slow_glides hv d g.aket (fun _ hi => (h _ hi).left.ketEasy)
  abra := slow_glides hv d g.abra (fun _ hi => (h _ hi).left.braEasy)
  bket := slow_glides hv d g.bket (fun _ hi => (h _ hi).right.ketEasy)
  bbra := slow_glides hv d g.bbra (fun _ hi => (h _ hi).right.braEasy)
  steer := by
    rw [slow_zero]
    exact Or.imp_right (Or.imp (fun g _ hi => g _ (slow_maps hv hi))
      (Or.imp (fun g _ hi => g _ (slow_maps hv hi)) (fun g _ hi => g _ (slow_maps hv hi)))) g.steer

end

/-! ## Conclusion -/

section
variable [Rack] [RibbonTheory] [EdgeTheory] [CLogTheory] [QuadTheory]
    (h : Margin r m ℓ)
include h

theorem woven (k : Fabric) : Woven r m ℓ k where
  prices hx hm :=
    ⟨rates_of_slack h (fun _ s => (s.spool.beat (s.fold hx) hm k).1),
     rates_of_slack h (fun _ s => (s.spool.beat (s.fold hx) hm k).2)⟩
  arc {x} hx g := by
    have get v (hv : 0 < v) :
        Arc (fun t => (x (slow v t)).cut k ℓ) ∧
          Arc (fun t => (x (slow v t)).table k ℓ) := by
      obtain ⟨n,s,e⟩ := slack h hv
      have y : Voyage r n ℓ (fun t => x (slow v t)) :=
        ⟨s.spool,fun _ ht => s.fold (hx _ (slow_maps hv ht)),
          slow_motion hv (by price [e,s.spool.active]) g hx⟩
      exact ⟨y.cut_arc k,y.table_arc k⟩
    exact ⟨arc_of_slow (fun _ hv => (get _ hv).1),arc_of_slow (fun _ hv => (get _ hv).2)⟩
  mirror hx hm a b i j :=
    depth_of_slack h (fun _ s => (s.spool.cut_mirror (s.fold hx) hm a b i j k).mono
      (by price [s.spool.active]) s.pinch)
  flip hx ne :=
    depth_of_slack h (fun _ s => (s.spool.cut_flip (s.fold hx) ne k).mono
      (by price [s.spool.active]) s.pinch)
  split a := fun g y z t ne =>
    let ⟨_,s,_⟩ := slack h one_pos
    s.spool.split (s.unequal a) g y z t ne k
  scatter a :=
    depth_of_slack h (fun _ s => (s.spool.scatter (s.scatter a) k).mono
      (by price [s.spool.active])
      (Or.imp s.pinched (Or.imp s.pinched (Or.imp s.pinched s.pinched))))
  arc_scatter a x y z w := by
    apply arc_of_slow
    intro v hv
    obtain ⟨n,s,e⟩ := slack h hv
    have d : glideCost n ≤ floss m + v := by price [e,s.spool.active]
    exact s.spool.arc_scatter
      (fun _ ht => s.scatter (a _ (slow_maps hv ht)))
      (slow_glides hv d x fun _ hi => (a _ hi).xEasy)
      (slow_glides hv d y fun _ hi => (a _ hi).yEasy)
      (slow_glides hv d z fun _ hi => (a _ hi).zEasy)
      (slow_glides hv d w fun _ hi => (a _ hi).wEasy) k

end

omit [Zoom] in
theorem weave [Rack] [RibbonTheory] [EdgeTheory] [CLogTheory] [QuadTheory] :
    WeaveTheory :=
  ⟨woven⟩

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Wave.Mem.Stitch.weave

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Mem.Stitch
