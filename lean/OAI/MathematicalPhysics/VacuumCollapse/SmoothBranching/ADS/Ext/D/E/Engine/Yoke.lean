module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Engine.ArraySeat
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.DSL.Theory

/-!
# Two operations and full Fourier modes
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Engine.Yoke

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

/-!
## Pinning the pulse harmonic

In this folder we connect G-wave operations to the slot engine (ADS
dann; cf. F.D). Here we project to one soft-clock harmonic and give
a bounded-band reconstruction rule. Even for reconstruction we can
work without assuming a uniform analytic width for the original.
-/

section
open ZoomCalc
open scoped Classical ArrayFast

attribute [local instance 1001] AddCommGroup.toAddCommMonoid

variable [Request] [Design] [Forecast] [Size] [Zoom]

variable {m : Menu}

abbrev tone (y : Film m) (a : Air) (k : Spool m) : K4 → KC :=
  Clock.mode (fun p => y (a,p)) k

structure Bare (y : Film m) : Prop where
  lifts : Lifts y
  loop (a) (x) : PeriodicZ (fun k => y (a, k, x))

variable {y z : Film m}

theorem bare {w : ℝ} (h : Film.Regular w y) : Bare y :=
  ⟨h.width.lifts, h.loop⟩

theorem Bare.zero : Bare (0 : Film m) :=
  ⟨.const _, fun _ _ _ _ _ => rfl⟩

theorem Bare.point (h : Bare y) (a x) :
    Lifts (fun θ => y (a, θ, x)) :=
  (LiftsOn.pair (.const a) (.pair .id (.const x))).post h.lifts

theorem Bare.ext [FourierTheory] (hy : Bare y) (hz : Bare z)
    (h : ∀ a k, CartInt k → tone y a k = tone z a k) : y = z := by
  funext ⟨a,θ,x⟩
  exact congrFun (fourierCoeffZ_inj (hy.point a x) (hy.loop a x)
    (hz.point a x) (hz.loop a x) (fun k hk => congrFun (h a k hk) x)) θ

@[simp] theorem tone_zero (a) (k : Spool m) : tone 0 a k = 0 :=
  funext fun _ => fourierCoeffZ_zero _

theorem Bare.exists_tone [FourierTheory] (hy : Bare y) (ne : y ≠ 0) :
    ∃ a x k, CartInt k ∧ tone y a k x ≠ 0 := by
  by_contra! hn
  exact ne (hy.ext Bare.zero fun a k hk => by
    rw [tone_zero]
    exact funext fun x => hn a x k hk)

/-- A support condition on full modes. -/
def Only (p : Spool m → Prop) (y : Film m) : Prop :=
  ∀ ⦃a x k⦄, CartInt k → tone y a k x ≠ 0 → p k

abbrev Pure (η : K) : Film m → Prop :=
  Only (fun k => chi k = η)

/-! ## Slide and projection -/

variable [Place.Socket] {η : K}

def slide (y : Film m) (t : K) : Film m :=
  fun (a,θ,x) => y (a, θ + enc 0 0 t, x)

def pin (y : Film m) (η : K) : Film m :=
  fun p => fourierCoeffZ (fun t => slide y t p) η

theorem seat_slide (y : Film m) (t a r x) :
    seat (slide y t) (a,r,x) = seat y (a,r+t,x) := by
  funext l
  simp only [seat, slide, ← enc_add, add_zero]

theorem regular_slide {w : ℝ} (h : Film.Regular w y) (t) :
    Film.Regular w (slide y t) := by
  have e : slide y t = fun p => y (p + (0, enc 0 0 t, 0)) := by
    funext ⟨a,k,x⟩
    simp [slide]
  refine ⟨?_, fun a x k j hj => ?_⟩
  · rw [e]
    refine ⟨(LiftsOn.id.add (.const _)).post h.width.lifts, ?_⟩
    exact fun p _ hg hm => h.width.hol (p + (0, enc 0 0 t, 0))
      (hg.add (.const _)) (fun _ ht => by
        simpa only [mem_disc, add_sub_add_right_eq_sub] using hm ht)
  · simpa only [slide, add_right_comm k j] using h.loop a x (k + enc 0 0 t) j hj

private theorem slide_lifts (hy : Bare y) :
    Lifts (Function.uncurry (slide y)) :=
  (LiftsOn.id.snd.fst.pair (.pair (LiftsOn.id.snd.snd.fst.add
    (liftsOn_enc (.const _) (.const _) (.fst .id))) (.snd (.snd (.snd .id))))).post hy.lifts

variable [FourierTheory]

private theorem pin_lifts (hy : Bare y) : Lifts (Function.uncurry (pin y)) := by
  exact liftsOn_fourierCoeffZ (f := fun p t => slide y t p.2)
    ((LiftsOn.id.snd.pair LiftsOn.id.fst.snd).post (slide_lifts hy)) (.fst .id)

theorem Bare.pin (hy : Bare y) (η : K) : Bare (pin y η) := by
  refine ⟨((LiftsOn.const η).pair .id).post (pin_lifts hy), ?_⟩
  intro a x k j hj
  have : (fun t => slide y t (a,k+j,x)) = fun t => slide y t (a,k,x) := by
    funext t
    simpa only [slide, add_right_comm k j] using hy.loop a x (k + enc 0 0 t) j hj
  exact congrArg (fun f => fourierCoeffZ f η) this

theorem spec (hy : Bare y) (a) {k} (hk : CartInt k) (hη : IntK η) :
    tone (pin y η) a k = if chi k = η then tone y a k else 0 := by
  funext x
  let f t θ := slide y t (a,θ,x)
  change fourierCoeffZ (fun θ => fourierCoeffZ (fun t => f t θ) η) k = _
  have hf : Lifts (Function.uncurry f) :=
    (LiftsOn.id.fst.pair ((LiftsOn.const _).pair (.pair (.snd .id) (.const _)))).post (slide_lifts hy)
  have e : (fun t => fourierCoeffZ (f t) k) = fun t => waveZ (chi k) t • tone y a k x := by
    funext t
    have hw : waveZ k (enc 0 0 t) = waveZ (chi k) t := by
      unfold waveZ
      conv_lhs => rw [← enc_decode k, pairZ_enc]
      rw [pairZ_zero_right, pairZ_zero_right, zero_add, zero_add, pairZ_k]
    rw [← hw]
    exact fourierCoeffZ_translate (hy.point a x) (hy.loop a x) _ hk
  have he := (fourierCoeffZ_prod' (hf.restrict _) (η,k)).symm.trans
    (fourierCoeffZ_prod (hf.restrict _) (η,k))
  dsimp only [Function.uncurry] at he
  rw [he, e, fourierCoeffZ_waveZ_smul _ (cartInt_k.mpr (cartInt_decode.mp hk).2.2)
    (cartInt_k.mpr hη), eq_comm (a := η)]
  split <;> rfl

theorem pin_spec (hy : Bare y) (hη : IntK η)
    {a x k} (hk : CartInt k) (ne : tone (pin y η) a k x ≠ 0) :
    chi k = η ∧ tone y a k x ≠ 0 := by
  rw [spec hy a hk hη] at ne
  split at ne
  · exact ⟨‹_›, ne⟩
  · exact (ne rfl).elim

theorem pure_pin (hy : Bare y) (hη : IntK η) : Pure η (pin y η) :=
  fun _ _ _ hk ne => (pin_spec hy hη hk ne).1

theorem Only.pin {p} (h : Only p y) (hy : Bare y) (hη : IntK η) :
    Only p (pin y η) :=
  fun _ _ _ hk ne => h hk (pin_spec hy hη hk ne).2

theorem Pure.price {w : ℝ} (h : Pure η y) (hy : Film.Regular w y) (ne : y ≠ 0) :
    Price (-w) η := by
  obtain ⟨a,x,k,hk,hn⟩ := (bare hy).exists_tone ne
  rw [← h hk hn]
  exact (price_decode.mp (hy.freq hk hn)).2.2

/-! ## Reconstruction -/

variable [IntegrationTheory] {P : Space (Site (Fin (G.dim m)))}

omit [FourierTheory] in
theorem pin_mem (h : P.Stable) (hy : Bare y) (hs : ∀ t, P (slide y t)) (η : K) :
    P (pin y η) := by
  change Hull.Stable _ at h
  unfold pin
  simp only [fourierCoeffZ_apply]
  exact h.integral (μ := unitZ) (F := fun t _ => waveZ (-η) t • slide y t)
    (fun _ => (LiftsOn.pairZ (.const _) (.fst .id)).wave.mul ((slide_lifts hy).restrict _))
    (fun t _ => h.smul _ (f := fun _ => slide y t) (hs t))

/-- Synthesize a field from all its pulse harmonics, under an
analytic width condition only on the individual harmonics. -/
theorem collect (h : P.Stable) (hy : Bare y)
    {w : ℝ} (hu : ∀ z, P z → Film.Regular w z)
    (hp : ∀ η, IntK η → P (pin y η)) : P y := by
  let b := |mon (-w-1)|
  suffices y = fun p => ∫ᶻ η, pin y η p ∂gridBoxZ (-b) b by
    rw [this]
    change Hull.Stable _ at h
    exact h.integral (F := fun η _ => pin y η)
      (fun _ => (pin_lifts hy).restrict _) (fun η he => hp η (mem_gridBoxZ_set_k.mp he).1)
  funext p
  have bound (η : K) (hη : CartInt η) (ne : pin y η p ≠ 0) : Price (-w) η :=
    let h₁ := cartInt_k.mp hη
    (pure_pin hy h₁).price (hu _ (hp η h₁)) (fun he => ne (congrFun he p))
  have per : PeriodicZ (fun t => slide y t p) := by
    intro t u hu
    have eu : enc (m := m) 0 0 (t+u) = enc 0 0 t + enc 0 0 u := by
      rw [← enc_add, zero_add, zero_add]
    simp only [slide, eu, ← add_assoc]
    exact hy.loop _ _ _ _ (cartInt_enc.mpr ⟨.zero, .zero, cartInt_k.mp hu⟩)
  have hs := congrFun (synthZ_fourierCoeffZ
    ((LiftsOn.id.pair (.const p)).post (slide_lifts hy)) per ⟨_, bound⟩) 0
  have h0 : slide y 0 p = y p := by simp [slide]
  simp only [synthZ_apply, waveZ_zero_right, one_smul, Function.uncurry, h0] at hs
  refine hs.symm.trans (gridZ_eq_gridBoxZ
    ((LiftsOn.id.pair (.const p)).post (pin_lifts hy)) ?_)
  intro η hη ne
  exact mem_gridBoxZ_set_k.mpr ⟨cartInt_k.mp hη,
    abs_le.mp (((bound η hη ne).high (by linarith)).abs_lt (ExactPrice.mon (-w - 1)).low).le⟩

end

/-!
## Earlier-wave edges: full modes and locality for short scales
-/

open ZoomCalc DSL

variable [Zoom]
variable {w l cost : ℝ} {p : Palette Unit (Fin 3)} (v : p.Vision w l cost)
variable {u : Move} (hu : u.Legal p.band)
include v hu

abbrev send (p : Palette Unit (Fin 3)) (u : Move) (a : Air) := u.op (p.rule () a)

theorem send_zero (a) : send p u a 0 = 0 := by
  have h : p.act u 0 = 0 := (v.normal_act hu).map_zero (fun _ => .const _)
  exact funext fun x => congrFun (congrFun h ()) (a,x)

section
variable [Request] [Design] [Forecast] [Size] {m : Menu} {y : Film m}

def sendAll (p : Palette Unit (Fin 3)) (u : Move) (y : Film m) : Film m :=
  fun (a,θ,x) => send p u a (fun z => y (a,θ,z)) x

theorem send_bare (h : Bare y) : Bare (sendAll p u y) := by
  refine ⟨?_, fun a x θ k hk =>
    congrFun (congrArg (send p u a) (funext fun z => h.loop a z θ k hk)) x⟩
  let f : Sheet Unit (fun _ : Unit => Fin (G.dim m)) (Fin 3) :=
    fun _ (θ,a,x) => y (a,θ (),x)
  have hf : Hull.Good f := fun _ =>
    (LiftsOn.id.snd.fst.pair (((LiftsOn.id.fst).apply ()).pair (.snd (.snd .id)))).post h.lifts
  have g := (v.normal_edge hu.mem_edges).good hf ()
  exact ((LiftsOn.pi (fun _ => LiftsOn.id.snd.fst)).pair
    (LiftsOn.id.fst.pair (.snd (.snd .id)))).post g

theorem send_mode [ClockTheory] [IntegrationTheory] (h : Bare y) (a k) :
    tone (sendAll p u y) a k = send p u a (tone y a k) := by
  let f (θ : Spool m) : Ground Unit (Fin 3) := fun _ z => y (z.1,θ,z.2)
  let F θ := waveZ (-k) θ • f θ
  have hf : Lifts (fun z : Spool m × Air × K4 => f z.1 () z.2) :=
    (LiftsOn.id.snd.fst.pair (LiftsOn.id.fst.pair (.snd (.snd .id)))).post h.lifts
  have hF : Lifts (fun z : Spool m × Air × K4 => F z.1 () z.2) :=
    (LiftsOn.pairZ (.const _) (.fst .id)).wave.mul hf
  have hθ (θ) : Hull.Good (F θ) :=
    fun _ => ((LiftsOn.const θ).pair .id).post hF
  have hb : Hull.bary unitZ F =
      fun _ => Clock.mode (fun z => f z.1 () z.2) k :=
    funext fun _ => funext fun _ => (fourierCoeffZ_apply ..).symm
  have g : Hull.Good (Hull.bary unitZ F) := by
    rw [hb]
    exact fun _ => Clock.lifts_mode hf k
  have hm := (v.normal_act hu).map_bary (fun _ => hF.restrict _) (fun θ _ => hθ θ) g
  have he : (fun θ => p.act u (F θ)) = fun θ => waveZ (-k) θ • p.act u (f θ) :=
    funext fun θ => (v.normal_act hu).map_smul _
      (fun _ => ((LiftsOn.const θ).pair .id).post hf) (hθ θ)
  rw [he, hb] at hm
  funext x
  rw [tone, Clock.mode, fourierCoeffZ_apply]
  exact congrFun (congrFun hm.2.symm ()) (a,x)

end

/-! ## Short moves -/

variable [ChartTheory]

theorem short {r : ℝ} (hr : w ≤ r) (hl : 0 ≤ r + l)
    (hs : High (r + l + w) u.scale)
    {f : K4 → KC} {a x} (hn : send p u a f x ≠ 0) :
    ∃ y ∈ disc r x, f y ≠ 0 := by
  let c := p.chart () a
  let b := p.warp () a
  have hc := (v.chart ()).rich a
  change c.push _ _ x ≠ 0 at hn
  unfold Chart.push at hn
  have pad : Visible (c.pad x) := ⟨_,left_ne_zero_of_mul hn⟩
  obtain ⟨j,_,hn⟩ := Finset.exists_ne_zero_of_sum_ne_zero (right_ne_zero_of_mul hn)
  have hshare : 0 < c.share j x := by
    refine lt_of_le_of_ne (hc.toLegal.share j x).1 ?_
    intro he
    rw [← he, KC.ofK_zero, zero_mul] at hn
    exact hn rfl
  let m := c.back j x
  have hm : Visible (c.light m) := (hc.light_back pad.pos hshare).symm ▸ pad
  have he : c.pos m = x := hc.pos_back pad.pos hshare
  let n := b.bend m
  have hn := right_ne_zero_of_mul hn
  unfold Move.onChart Move.slope ChirpPair.edge at hn
  by_contra! hy
  refine hn ?_
  refine (integralZ_congr' (g := fun _ => 0) ?_).trans (integralZ_zero _)
  intro y _
  by_contra ne
  have bound : |y - n.2| ≤ 2 * u.scale := hu.disk.bound hu.scale (left_ne_zero_of_mul ne)
  have ny : (a,n.1,y) ∈ disc (r+l+w) (a,n) := by
    simp only [mem_disc, high_prod_iff, Prod.fst_sub, Prod.snd_sub, sub_self]
    refine ⟨.zero,.zero,?_⟩
    simpa only [zero_add] using
      ((Price.ofNat 2).mul_high hs).of_abs_le (bound.trans (le_abs_self _))
  have hny := (v.warp ()).maps_unbend hl _ ny
  have em : b.unbend n = m := ((v.warp ()).rich a).toLegal.unbend_bend m
  change _ ∈ disc _ (a,b.unbend n) at hny
  rw [em] at hny
  have hpos : c.pos (b.unbend (n.1,y)) ∈ disc r (c.pos m) :=
    (mem_disc.mp ((v.chart ()).maps_embark hr hm hny)).snd
  rw [he] at hpos
  exact ne (mul_eq_zero_of_right _ (mul_eq_zero_of_right _ (hy _ hpos)))

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Engine.Yoke
