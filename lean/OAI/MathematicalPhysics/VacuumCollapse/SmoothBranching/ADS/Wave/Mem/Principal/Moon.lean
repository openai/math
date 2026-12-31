module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Mem.Principal.Fix

/-!
# Sharp linear comparison

Reflecting proof, membrane estimates; assembling `LinearTheory`.
Here we finish the sharp part of linear inversion: in an ordinary
chamber, compare a parameterized family of solutions to a reference
solution with some entries vanishing. Around this reference, good
coefficient precision is needed only in a subset of the coefficients.
Error estimates for the live tray can be made regular in the parameter,
and some of the estimates gain an additional inverse-gap factor. We
also keep an estimate for detuning (also on a test lane), even when
the test frequency is high. These are for use in the precision
estimates for probe responses.

* `Tray.view`, `Tray.dusk`: gauges and subspace for inversion in
  this setting.
* `Tray.Dark.alarm`: recovering a detuning bound from live estimates
  and mass row bounds.
* `dusk_solve`: transporting arc estimates through inversion.
* `Moon.glow`: putting these together with the comparison to the
  reference.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Mem.Principal

set_option autoImplicit false

@[expose] public section
noncomputable section

section
open ZoomCalc Ultra

open scoped ZoomCalc.KGrow
open Pack Hart
open Classical

set_option genSizeOf false
set_option genInjectivity false
set_option linter.unusedSectionVars false

variable [Request] [Design] [Block] [Loom] [Selection] [Limit] [Hart.Theory]
variable [ArcTheory] [IntegrationTheory] [GenericTheory] [KIPTheory] [SobTheory]
  [FogTrapTheory] [QuadTheory] [ElemTheory] [GalTheory] [CLogTheory]
  [Tied] [ModeTheory] [LinChangeTheory] [FourierTheory]

variable {T : Troupe} {U : Tray T} {l : Bool} {i : Clr} {A B D : K} {z y : Vars}

local notation "L" => T.castOnly

namespace Tray

/-- Testing the live slots; in particular no need for
control of the wave in a satellite. Even if testing on a larger
tray. -/
def view (T : Troupe) (A B : K) : Screen Vars :=
  let row := Screen.all fun i => Screen.all fun _ : T.Live i =>
    ((Screen.all fun j => Screen.all fun ψ =>
     ((Screen.scale ⟨⟨fun x => x.m i j ψ,fun _ _ => rfl⟩,fun _ _ => rfl⟩ B).and
       (Screen.scale ⟨⟨fun x => x.f i j ψ,fun _ _ => rfl⟩,fun _ _ => rfl⟩ B)).and
       (Screen.wave ⟨⟨fun x => x.u i j ψ,fun _ _ => rfl⟩,fun _ _ => rfl⟩ A)).and
       (Screen.scale ⟨⟨fun x => x.nu i,fun _ _ => rfl⟩,fun _ _ => rfl⟩ A) : Screen Vars)
  let pin := Screen.all fun i => Screen.all fun _ : T.Pin i => Screen.all fun k =>
    Screen.scale ⟨⟨fun x : Vars => x.geo i k,fun _ _ => rfl⟩,fun _ _ => rfl⟩ A
  row.and (pin.and (Screen.scale ⟨⟨Vars.b,fun _ _ => rfl⟩,fun _ _ => rfl⟩ A))

structure Dark (U : Tray T) (z : Vars) : Prop where
  room : U.Room 1 z
  zero {i : Clr} : T.Live i → z.energy i = 0

theorem eadd (x y : Vars) (i) : (x+y).energy i = x.energy i + y.energy i := by
  unfold Vars.energy
  rw [←Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun _ _ => integralZ_add ..

theorem esmul (x : Vars) (c : K) (i) : (c • x).energy i = c • x.energy i := by
  unfold Vars.energy
  rw [Finset.smul_sum]
  exact Finset.sum_congr rfl fun _ _ => integralZ_smul ..

def dusk (U : Tray T) : Submodule K Vars where
  carrier := {z | U.Dark z}
  zero_mem' := ⟨.zero,fun _ => by simp [Vars.energy]; exact integralZ_zero _⟩
  add_mem' {x y} (h : U.Dark x) (g : U.Dark y) :=
    ⟨h.room.add g.room,fun hi => by simp [eadd,h.zero hi,g.zero hi]⟩
  smul_mem' c _ (h : U.Dark _) :=
    ⟨h.room.smul _,fun hi => by simp [esmul,h.zero hi]⟩

end Tray
open Principal.Tray

variable {P R : Type} [Reps P R] {s : Spot P}

theorem Money.view {w : P → Vars} (h : Money L s 0 A B A w)
    (r : Bool) {t} (ht : t ∈ delta) :
    (view T A B).valid s.b (w (s.see r t)) := by
  refine ⟨fun i hi => ⟨fun j ψ => ⟨⟨(h.m hi j).val r ht _,(h.f hi j).val r ht _⟩,?_⟩,
    (h.nu hi).val r ht 0⟩,fun _ hi k => (h.geo hi k).val r ht 0,h.b.val r ht 0⟩
  have g := (((h.u hi j).curl (ψ - s.tilt r t)).tr r).pristine.cap ht
  simp only [Spot.view,sub_add_cancel] at g
  exact g

section
variable (e : ∀ r t, s.tilt r t = 0)
include e

theorem straight_gem {f : K → K} (l : Lifts f) (p : PeriodicAngle f)
    (h : ∀ ψ, f ψ ≲ₖ[s.b] A) : Gem s A (fun _ => f) where
  lifts := LiftsOn.id.snd.post l
  per _ := p
  streak ψ := by
    unfold Spot.view
    simp only [e,add_zero]
    exact .const (by rw [Cart.size_k]; kgrow [h ψ])

theorem straight_orb {u : K → Orbital} (k : Laced 1 u)
    (h : ∀ ψ, SchwartzCap s.b A (u ψ)) : Orb s 0 A (fun _ => u) where
  per _ := k.periodic
  clear :=
    let g : Laced 0 u := ⟨k.periodic,k.lifts,fun ψ => (h ψ).band⟩
    (clearL g).comp (.snd .id) (fun _ _ => trivial)
  curl ψ := by
    unfold Spot.view
    simp only [e,add_zero]
    exact ⟨fun _ => .of_fog (.const (h ψ)),by simp; exact .zero⟩

theorem straight_token {c} (h : c ≲ₖ[s.b] A) : Token s A (fun _ => c) :=
  straight_gem e (.const _) (.const _) (fun _ => h)

theorem straight_money (r : U.Room 1 z) (h : (view T A B).valid s.b z) :
    Money L s 0 A B A (fun _ => z) where
  m hi j := straight_gem e (r.lm _ _) (r.pm _ _) (fun ψ => ((h.1 _ hi).1 j ψ).1.1)
  f hi j := straight_gem e (r.lf _ _) (r.pf _ _) (fun ψ => ((h.1 _ hi).1 j ψ).1.2)
  u hi j := straight_orb e (r.lace _ _) (fun ψ => ((h.1 _ hi).1 j ψ).2)
  nu hi := straight_token e (h.1 _ hi).2
  geo hi k := straight_token e (h.2.1 _ hi k)
  b := straight_token e h.2.2

end

section
variable {p : Camp T}

theorem Tray.Answer.dark_iff (a : U.Answer p l y z) :
    U.Dark z ↔ ∀ i, T.Live i → y.nu i = 0 := by
  rw [←a.eq]
  constructor
  · intro h i hi; rw [mark_nu _ _ _ _ (U.earn hi)]; exact h.zero hi
  · intro h
    exact ⟨a.room,fun hi => (U.mark_nu p l z (U.earn hi)).symm.trans (h _ hi)⟩

theorem Tray.Dark.income (h : U.Dark z) {b} [Wispy b] (hb : haze ≤ b)
    (o : T.primary = false) (t : p.Pace D)
    (a : U.Answer p l y z)
    (m : (view T A A).valid b y) :
    (view T A (A*p.eps)).valid b z := by
  let r : Slide b := ⟨0,0,.zero⟩
  have u := straight_money (s := r.test hb) (by rintro (_|_) <;> intros <;> rfl)
    (a.data t.toStandard) m
  have g := a.dark_iff.mp h
  exact ((cast_estimate (hb := hb) (r := r) o t
    (by change D*0 ≲ₖ[b] 0; rw [mul_zero]) .zero a
    { u with nu := fun hi => by rw [g _ hi]; exact .zero }).2 g).view false zero_mem_delta

end

section
variable {p : P → Camp T} {w : P → Vars}

theorem Tray.Dark.spend (h : ∀ x, U.Dark (w x))
    (m : Money L s 0 A (A*(p s.eye).eps) A w)
    (r : Scene s p ∨ (∀ x, (w x).m = 0 ∧ (w x).f = 0)) :
    Spend L s p 0 A w where
  toMoney := m
  scene := r
  levy hi j := Gem.zero.congr fun x _ => by
    dsimp only
    rw [(h x).room.energy,(h x).zero hi,zero_div]
  off hi x := (h x).room.geo_off hi

theorem Money.clip_live (h : Money L s 0 A A A w) :
    Money L s 0 A A A (fun x => U.clip (w x)) where
  m hi j := by simp only [clip_m _ _ (U.earn hi)]; exact h.m hi j
  f hi j := by simp only [clip_f _ _ (U.earn hi)]; exact h.f hi j
  u hi j := by simp only [clip_u _ _ (U.earn hi)]; exact h.u hi j
  nu hi := by simp only [clip_nu _ _ (U.earn hi)]; exact h.nu hi
  geo := h.geo
  b := h.b

def Camp.soundoff (p : Camp T) (z : Vars) := p.pitchfork z.m z.f (p.tangent z.u)

namespace Spend
variable (h : Spend T.castOnly s p 0 A w) (a : Shade s p) (o : T.primary = false)
include h a o

theorem send : Money L s 0 A A A (fun x => U.mark (p x) l (w x)) := by
  have r := h.mark a (.live a o) l
  rw [one_pow,mul_one] at r
  exact (money_clip.mp (r.mono .rfl .rfl (by kgrow [a.eye.eps,s.hb]))).clip_live

theorem soundoff (hi : T.Play i) : Gem s A (fun x => (p x).soundoff (w x) i) := by
  have b := Market.live a o
  have c := h.card a b
  exact (((c.split a b.toFare h.leg hi (.inr fun _ => a.gate hi)).mono
    (by kgrow [T.pit_small i])).add (c.critical a i)).congr fun _ _ => sub_add_cancel ..

end Spend
end

section
variable {p : Camp T}

/-- In the mass row, knowing the rate terms `g`, we can recover
the detuning increment `v`, since the frequency increment `f`
has mean zero. -/
theorem bell (a : p.Standard)
    (o : T.primary = false) (hi : T.Play i) {v : K} {f g : K → K}
    (r : RoundTrip f) (u : integralZ circleZ f = 0)
    (s : Gem stillSkid.spot (T.pit i) (fun _ ψ => p.raised i ψ - p.star i))
    (k : Gem stillSkid.spot B (fun _ => g))
    (e : ∀ ψ, f ψ * p.raised i ψ = v - g ψ) :
    v ≲ₖ[haze] B := by
  have t := (T.ord o i).2.1
  by_contra h
  have w : Gem stillSkid.spot (v * p.eps) (fun _ => f) := still_gem r.2 r.1 fun ψ => by
    have q := a.raised hi ψ
    rw [Camp.gap,t] at q
    kgrow [q,h,e ψ,still_bound k ψ,a.eps_ne]
  have b := still_bound (w.mul s).mean 0
  have c := still_bound k.mean 0
  rw [show (fun ψ => f ψ * (p.raised i ψ - p.star i)) =
    fun ψ => v - g ψ - f ψ * p.star i from funext fun ψ => by rw [mul_sub,e ψ],
    integralZ_sub,integralZ_sub,integralZ_mul_const,u,zero_mul,sub_zero,circleZ_const] at b
  kgrow [h,b,c,t,a.eps]

theorem Tray.Dark.alarm (h : U.Dark z) (o : T.primary = false) (t : p.Pace D)
    (a : U.Answer p l y z)
    (m : (view T A A).valid haze y)
    (hi : U.has i) (k : ∀ ψ, y.m i 0 ψ ≲ₖ[haze] A) :
    z.nu i ≲ₖ[haze] A * p.F i := by
  have w : Scene stillSkid.spot (fun _ => p) :=
    (Camp.joint_const _ _ t.toStandard).skid _ t (by change D*0 ≲ₖ[haze] 0; rw [mul_zero])
  have r := Dark.spend (fun _ => h)
    (straight_money (by rintro (_|_) <;> intros <;> rfl) a.room
      (h.income le_rfl o t a m)) (.inl w)
  have b := U.play hi
  have g := a.data t.toStandard
  refine bell t.toStandard o b ⟨h.room.pf i 0,h.room.lf _ _⟩ (h.room.mean _ _) (w.strum b)
    ((((r.soundoff w.toShade o b).sub r.b).sub
      (still_gem (g.lm _ _) (g.pm _ _) k)).mul (w.f b).toGem) ?_
  intro ψ
  rw [←a.eq,U.mark_m _ _ _ hi,Camp.massRow,Camp.soundoff]
  field_simp [(t.f_pos b ψ).ne']
  ring

end

/-! ### Comparing the operators along an arc -/

variable {n : ℕ}

set_option backward.isDefEq.respectTransparency.types false in
theorem orb_lit {u : K → K → Orbital} (k : ∀ t, Laced 1 (u t))
    (h : ∀ ψ, FogCap haze n A (fun t => u t ψ)) :
    Orb (litSpot n) 0 A (fun d => u d.time) where
  per d := (k _).periodic
  clear := ice_clear fun (d : Dial) =>
    ⟨(k _).periodic,(k _).lifts,fun ψ => ((h ψ).cap d.mem).band⟩
  curl ψ := by
    refine ⟨fun i => .of_fog ((h ψ).congr ?_),?_⟩
    · intro t ht
      change u t ψ = u _ (ψ+0)
      rw [add_zero,dialTime _ _ ht]
    · change Track _ _ _ _ (fun t => u _ (ψ+0) - u _ (ψ+0))
      simp only [Dial.time,litSpot,arcSpot,sub_self]
      exact .zero

theorem mist_money {w : K → Vars} (r : ∀ t, U.Room 1 (w t))
    (h : (view T A B).mist haze n w) :
    Money L (litSpot n) 0 A B A (fun d => w d.time) where
  m hi j := dialGem _ (fun t _ => (r t).lm _ _) (fun t _ => (r t).pm _ _)
    (fun ψ => ((h.1 _ hi).1 j ψ).1.1)
  f hi j := dialGem _ (fun t _ => (r t).lf _ _) (fun t _ => (r t).pf _ _)
    (fun ψ => ((h.1 _ hi).1 j ψ).1.2)
  u hi j := orb_lit (fun t => (r t).lace _ _) (fun ψ => ((h.1 _ hi).1 j ψ).2)
  nu hi := dialToken _ (h.1 _ hi).2
  geo hi k := dialToken _ (h.2.1 _ hi k)
  b := dialToken _ h.2.2

theorem Screen.congr (u : Screen Vars) {v w : K → Vars} (h : u.mist haze n v)
    (e : Set.EqOn v w delta) : u.mist haze n w := by
  rw [mist_iff] at h ⊢
  exact ⟨fun a b i => (h.1 a b i).congr fun _ ht => congrArg a (e ht),
    fun a b i => (h.2 a b i).congr fun _ ht => congrArg a (e ht)⟩

variable {e : K} {he : e ≲ₖ[haze] 1}

section
local notation "σ" => arcSpot n he

theorem Gem.line {f : Dial → K → K} (h : Gem σ A f) (b ψ) :
    Fog haze n A (fun t => f (tick b t) ψ) :=
  ((h.streak ψ).fog b).congr fun _ _ => congrArg _ (add_zero ψ)

theorem Orb.line {u} (h : Orb σ 0 A u) (b ψ) :
    FogCap haze n A (fun t => u (tick b t) ψ) :=
  ((h.curl ψ).tr b).pristine.congr fun _ _ => congrArg _ (add_zero ψ)

theorem Money.line {w} (h : Money L σ 0 A A A w) (b) :
    (Tray.view T A A).mist haze n (fun t => w (tick b t)) :=
  ⟨fun _ hi => ⟨fun j ψ => ⟨⟨(h.m hi j).line b ψ,(h.f hi j).line b ψ⟩,(h.u hi j).line b ψ⟩,
    (h.nu hi).line b 0⟩,fun _ hi k => (h.geo hi k).line b 0,h.b.line b 0⟩

theorem Gem.wake {f : Dial → K → K} (h : Gem σ A f) (ψ) :
    Fog haze n (e*A) (fun t => f (tick true t) ψ - f (tick false t) ψ) :=
  (h.streak ψ).diff.congr fun _ _ => congrArg₂ _ (congrArg _ (add_zero ψ))
    (congrArg _ (add_zero ψ))

theorem Orb.wake {u} (h : Orb σ 0 A u) (ψ) :
    FogCap haze n (e*A) (fun t => u (tick true t) ψ - u (tick false t) ψ) :=
  (h.curl ψ).diff.pristine.congr fun _ _ => congrArg₂ _ (congrArg _ (add_zero ψ))
    (congrArg _ (add_zero ψ))

theorem Money.wake {w} (h : Money L σ 0 A A A w) :
    (Tray.view T (e*A) (e*A)).mist haze n
      (fun t => w (tick true t) - w (tick false t)) :=
  ⟨fun _ hi => ⟨fun j ψ => ⟨⟨(h.m hi j).wake ψ,(h.f hi j).wake ψ⟩,(h.u hi j).wake ψ⟩,
    (h.nu hi).wake 0⟩,fun _ hi k => (h.geo hi k).wake 0,h.b.wake 0⟩

end

theorem view_mono {b} {B'}
    (h : (view T A B).valid b z)
    (k : ∀ i, T.Live i → B ≲ₖ[b] B') :
    (view T A B').valid b z :=
  ⟨fun i hi => ⟨fun j ψ =>
    let u := (h.1 _ hi).1 j ψ
    ⟨⟨KBound.trans u.1.1 (k i hi),KBound.trans u.1.2 (k i hi)⟩,u.2⟩,
    (h.1 _ hi).2⟩,h.2⟩

theorem Scene.balance {p : P → Camp T} (a : Scene s p) (hi : T.Play i)
    (b) {t} (ht : t ∈ delta) :
    (p (s.see b t)).eps ≐ₖ[s.b] (p s.eye).eps := by
  have e := (a.star hi).val' b ht 0
  have d := a.std (s.see b t)
  have f := d.star hi
  unfold Camp.gap at f e
  kgrow [f,e,d.eps_ne,a.eye.eps_ne,s.hb,T.pit_pos i]

/-- Passing an estimate on the live slots of the data to a
solution with vanishing live energy increments. Between these
gauges (with the gain in mass and frequency on the solution side)
we have both forward and backward bounds, so in the variable
inverse argument we can estimate the whole operator, not needing
to subtract any constant part. -/
theorem dusk_solve {p : K → Camp T} {x w : K → Vars}
    (o : T.primary = false)
    (a : Scene (litSpot n) (fun d => p d.val.2))
    (f : ∀ t, ∃ D, (p t).Pace D)
    (r : ∀ t ∈ delta, U.Dark (x t))
    (eq : ∀ t ∈ delta, U.mark (p t) l (x t) = w t)
    (m : (view T A A).mist haze n w) :
    (view T A (A*(p 0).eps)).mist haze n x := by
  refine Screen.solve U.dusk _ _ (fun t => U.marking (p t) l) 0 r eq m ?_ ?_
  · intro b hb t ht z (hz : U.Dark z) h
    have : Wispy b := by rcases hb with rfl|rfl <;> infer_instance
    have u : haze ≤ b := by rcases hb with rfl|rfl; exact haze_le_thin; exact le_rfl
    obtain ⟨D,k⟩ := f t
    exact view_mono (hz.income (l := l) u o k ⟨hz.room,rfl⟩ h)
      (fun i hi => KBound.rfl.mul ((a.balance hi.play false ht).1.mono u))
  · intro z (g : ∀ t, U.Dark (z t)) h
    have mh := mist_money (fun t => (g t).room) h
    have v := Dark.spend (p := fun (d : Dial) => p d.val.2) (fun (d : Dial) => g d.time)
      mh (.inl a)
    refine Screen.congr _ ((v.send (l := l) (U := U) a.toShade o).line false) ?_
    intro t ht
    change U.mark (p t) l (z (tick false t).time) = _ - 0
    rw [show (tick false t).time = t from ite_eq_left ht,sub_zero]
    rfl

theorem Money.sub {q C} {x y : P → Vars} (h : Money U s q A B C x)
    (g : Money U s q A B C y) : Money U s q A B C (fun b => x b - y b) where
  m hi j := (h.m hi j).sub (g.m hi j)
  f hi j := (h.f hi j).sub (g.f hi j)
  u hi j := (h.u hi j).sub (g.u hi j)
  nu hi := (h.nu hi).sub (g.nu hi)
  geo hi k := (h.geo hi k).sub (g.geo hi k)
  b := h.b.sub g.b

/-! ### Reference comparison -/

namespace Moon
variable {p : Dial → Camp T} {w : Dial → Vars} {v : Vars} {x : K → Vars}
variable (h : Moon U l n he p A w v x)
include h

local notation "σ" => arcSpot n he
local notation "d₀" => tick false 0

theorem money : Money L σ 0 A A A w where
  m hi := h.flash.m (U.earn hi)
  f hi := h.flash.f (U.earn hi)
  u hi := h.flash.u (U.earn hi)
  nu hi := (h.flash.nu (U.earn hi)).mono .zero
  geo := h.flash.geo
  b := h.flash.b

theorem no_energy (b) {t} (ht : t ∈ delta) (i) (hi : T.Live i) :
    (w (tick b t)).nu i = 0 := by
  have a : (w (tick b t)).nu i ≲ₖ[haze] 0 := (h.flash.nu (U.earn hi)).val b ht 0
  kgrow [a]

theorem base : U.Answer (p d₀) l (w d₀) v := h.reference _ zero_mem_delta

theorem dark : U.Dark v := h.base.dark_iff.mpr (h.no_energy false zero_mem_delta)

theorem valid : (view T A A).valid haze (w d₀) := h.money.view false zero_mem_delta

theorem spend : Spend L σ p 0 A (fun _ => v) := by
  obtain ⟨D,k⟩ := h.pace d₀
  have a := h.dark.income le_rfl h.ord k h.base h.valid
  exact Dark.spend (fun _ => h.dark) (straight_money (fun _ _ => rfl) h.dark.room a)
    (.inr fun _ => ⟨h.m,h.f⟩)

theorem bell (hi : U.has i) : Token σ (A*(p (σ).eye).F i) (fun _ => v.nu i) := by
  obtain ⟨D,k⟩ := h.pace d₀
  have a := h.dark.alarm h.ord k h.base h.valid hi
    (fun ψ => (h.flash.m hi 0).val false zero_mem_delta ψ)
  exact straight_token (fun _ _ => rfl) a

local notation "err" => fun d => w d - U.mark (p d) l v

/-- Bounding the residual for the reference solution, in the
slot picked out by `alarm`. Here a large detuning is absorbed by
dividing by the high frequency; terms with changes of speed aren't
needed, since we're plugging in a vanishing frequency increment. -/
theorem err_m (hi : U.has i) : Gem σ A (fun d => (err d).m i 0) := by
  change Gem σ A (fun d ψ => (w d).m i 0 ψ - (U.mark (p d) l v).m i 0 ψ)
  refine (h.flash.m hi _).sub ?_
  have b := U.play hi
  have n := ((h.bell hi).neg.div (h.shade.f b)).mono (N := A) (by kgrow [])
  refine (((h.spend.soundoff h.shade h.ord b).sub h.spend.b).add n).congr fun d ψ => ?_
  dsimp only
  rw [U.mark_m _ _ _ hi,Camp.massRow,Camp.soundoff,h.f]
  simp

theorem ground {t} (ht : t ∈ delta) : err (tick false t) = 0 :=
  sub_eq_zero.mpr (h.reference t ht).eq.symm

/-- The residual vanishes on the reference path; hence can
use the path difference estimate to get the gain. -/
theorem rise :
    (view T (e*A) (e*A)).mist haze n (fun t => err (tick true t)) := by
  have a : Money L σ 0 A A A err := h.money.sub (h.spend.send h.shade h.ord)
  exact Screen.congr _ a.wake fun t ht => sub_eq_self.mpr (h.ground ht)

theorem listen (hi : U.has i) (ψ) :
    (err (tick true 0)).m i 0 ψ ≲ₖ[haze] e*A := by
  have a : Cart.size ((err (tick true 0)).m i 0 ψ - (err (tick false 0)).m i 0 ψ)
      ≲ₖ[haze] e*A := ((h.err_m hi).wake ψ).bound zero_mem_delta
  rw [h.ground zero_mem_delta,Cart.size_k] at a
  change |(err (tick true 0)).m i 0 ψ - 0| ≲ₖ[haze] e*A at a
  rw [sub_zero] at a
  exact (KBound.of_abs_le (by simp)).trans a

theorem dusk_err {t} (ht : t ∈ delta) : U.Dark (x t - v) :=
  U.dusk.sub_mem ((h.solves t ht).dark_iff.mpr (h.no_energy true ht)) h.dark

theorem eq_err {t} (ht : t ∈ delta) :
    U.mark (p (tick true t)) l (x t - v) = err (tick true t) := by
  rw [mark_sub,(h.solves t ht).eq]

theorem bright :
    (view T (e*A) (e*A*(p (tick true 0)).eps)).mist haze n (fun t => x t - v) :=
  dusk_solve (p := fun t => p (tick true t)) h.ord h.scene (fun _ => h.pace _)
    (fun _ => h.dusk_err) (fun _ => h.eq_err) h.rise

theorem glow : Glow U n e p A v x where
  m hi j ψ := Fog.congr ((h.bright.1 _ hi).1 j ψ).1.1 (by intro _ _; simp [h.m])
  f hi j ψ := Fog.congr ((h.bright.1 _ hi).1 j ψ).1.2 (by intro _ _; simp [h.f])
  u hi j ψ := ((h.bright.1 _ hi).1 j ψ).2
  nu hi := by
    obtain ⟨D,k⟩ := h.pace (tick true 0)
    have r := h.dusk_err zero_mem_delta
    exact r.alarm h.ord k ⟨r.room,h.eq_err zero_mem_delta⟩
      (Screen.at_node _ h.rise zero_mem_delta) hi (h.listen hi)

end Moon

/-- Assemble principal inversion, using the venue results and
the sharper (ordinary, transverse) estimates. -/
theorem linearProvider [ChamberTheory] [VenueTheory] : LinearTheory where
  zero_static := Camp.automatic _
  head := VenueTheory.head
  arc := VenueTheory.arc
  joint := VenueTheory.joint
  page := VenueTheory.page
  unique := ChamberTheory.unique
  parity t c k h := h.parity t.toStandard (fun _ g => ChamberTheory.unique t c k g h)
  shift := Answer.shift
  flash := for_flash
  detune := for_detune
  carriers l _ _ o j t r m := (for_carriers o j t r m l).solution
  moon := Moon.glow

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Wave.Mem.Principal.linearProvider

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Mem.Principal
