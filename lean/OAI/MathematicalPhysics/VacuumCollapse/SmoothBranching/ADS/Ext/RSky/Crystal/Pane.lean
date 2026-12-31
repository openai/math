module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.RSky.Strings

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Glow.API
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseIntegrationAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseZPrice
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.RSky.Wage
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.RSky.CrystalMusic

/-!
# Pieces for the transport solvers

Mostly independent building blocks for solving the linear transport equations
in aperture chart normalization (ADS, `roptic`).

* Window bookkeeping, angular periods and primitives (`lilt`).
* The stationary opening value solver (`Opening`).
* General normal solver for a width-stable background transport (`Route.normal`).
* Solver by local forcing (`Stroke`).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.RSky.Crystal

set_option autoImplicit false

@[expose] public section
noncomputable section

open ZoomCalc Set

variable [Zoom]

/-- Scalar probe of a given width. -/
structure Tremor (w : ℝ) (x : K → K) : Prop where
  arc : Arc x
  high : ∀ t ∈ delta, High w (x t - x 0)

namespace Tremor
variable {w u : ℝ} {x y : K → K}

theorem const (a : K) : Tremor w (fun _ => a) :=
  ⟨.const _,fun _ _ => by rw [sub_self]; exact .zero⟩

theorem add (hx : Tremor w x) (hy : Tremor w y) : Tremor w (fun t => x t + y t) :=
  ⟨hx.arc.add hy.arc,fun t ht => by
    rw [add_sub_add_comm]
    exact (hx.high _ ht).add (hy.high _ ht)⟩

theorem sub (hx : Tremor w x) (hy : Tremor w y) : Tremor w (fun t => x t - y t) :=
  ⟨hx.arc.sub hy.arc,fun t ht => by
    rw [sub_sub_sub_comm]
    exact (hx.high _ ht).sub (hy.high _ ht)⟩

theorem congr (hx : Tremor w x) (e : EqOn x y delta) : Tremor w y :=
  ⟨hx.arc.congr e,fun t ht => by rw [← e ht,← e zero_mem_delta]; exact hx.high _ ht⟩

theorem mono (hx : Tremor w x) (h : u ≤ w) : Tremor u x :=
  ⟨hx.arc,fun _ ht => (hx.high _ ht).mono h⟩

theorem mul (hx : Tremor w x) {a : K} (ha : Price u a) :
    Tremor (w+u) (fun t => x t * a) :=
  ⟨hx.arc.mul (.const _),fun _ ht => by rw [← sub_mul]; exact (hx.high _ ht).mul_price ha⟩

end Tremor

/-- Rectangular probe. -/
structure Pass (w : WindowCost) (x : K → Label K) : Prop where
  c : Tremor w.cv (fun t => (x t).c)
  v : Tremor w.cv (fun t => (x t).v)
  θ : Tremor w.θ (fun t => (x t).θ)
  ψ : Tremor w.ψ (fun t => (x t).ψ)
  t : Tremor w.t (fun t => (x t).t)

namespace Pass
variable {w : WindowCost} {x : K → Label K}

theorem mk' (ha : Arc x) (h : w.sees x) : Pass w x :=
  ⟨⟨ha.fst,fun _ ht => (h _ ht).c⟩,
   ⟨ha.snd.fst,fun _ ht => (h _ ht).v⟩,
   ⟨ha.snd.snd.fst.fst,fun _ ht => (h _ ht).θ⟩,
   ⟨ha.snd.snd.fst.snd,fun _ ht => (h _ ht).ψ⟩,
   ⟨ha.snd.snd.snd,fun _ ht => (h _ ht).t⟩⟩

theorem arc (h : Pass w x) : Arc x :=
  h.c.arc.pair (h.v.arc.pair ((h.θ.arc.pair h.ψ.arc).pair h.t.arc))

theorem sees (h : Pass w x) : w.sees x := fun _ ht =>
  ⟨h.c.high _ ht,h.v.high _ ht,h.θ.high _ ht,h.ψ.high _ ht,h.t.high _ ht⟩

theorem const (a : Label K) : Pass w (fun _ => a) :=
  ⟨.const _,.const _,.const _,.const _,.const _⟩

theorem add {y} (hx : Pass w x) (hy : Pass w y) : Pass w (fun t => x t + y t) :=
  ⟨hx.c.add hy.c,hx.v.add hy.v,hx.θ.add hy.θ,hx.ψ.add hy.ψ,hx.t.add hy.t⟩

theorem of_disc (ha : Arc x)
    (h : ∀ t ∈ delta, High w.cv (x t - x 0))
    (hθ : w.θ ≤ w.cv) (hψ : w.ψ ≤ w.cv) (ht : w.t ≤ w.cv) : Pass w x :=
  mk' ha fun t ht' =>
    have d := h t ht'
    ⟨d.fst,d.snd.fst,d.snd.snd.fst.fst.mono hθ,d.snd.snd.fst.snd.mono hψ,
      d.snd.snd.snd.mono ht⟩

end Pass

/-- Rectangular schedule on a slab. -/
structure Pane (P : ScheduleZ (Label K)) (D : Set K) (w : WindowCost) : Prop where
  dom : P.dom = slab D
  probe : P.probe = w.sees

namespace Pane
variable {P : ScheduleZ (Label K)} {D : Set K} {w : WindowCost}

theorem mem (h : Pane P D w) {x} : x ∈ P.dom ↔ x.c ∈ D := by rw [h.dom]; rfl

theorem swap (h : Pane P D w) {x y} (hx : x ∈ P.dom) (e : y.c = x.c) : y ∈ P.dom :=
  h.mem.mpr (e ▸ h.mem.mp hx)

theorem pass (h : Pane P D w) {x} (hx : P.Trial x) : Pass w x :=
  .mk' hx.arc (h.probe ▸ hx.probe)

theorem trial (h : Pane P D w) {x} (hx : Pass w x) (hm : MapsTo x delta P.dom) :
    P.Trial x :=
  ⟨hx.arc,hm,h.probe ▸ hx.sees⟩

theorem openFee (h : Pane P D w)
    (buf : Buffered w.cv D)
    (rel : ∀ {x y d}, P.Pair x y → High w.cv d → P.rel (x+d) (y+d))
    (hθ : w.θ ≤ w.cv) (hψ : w.ψ ≤ w.cv) (ht : w.t ≤ w.cv) :
    P.Open w.cv := by
  have b : Buffered w.cv P.dom := fun _ hx _ hy =>
    h.mem.mpr (buf (h.mem.mp hx) (mem_disc.mpr (mem_disc.mp hy).fst))
  have add {x d} (hx : x ∈ P.dom) (hd : High w.cv d) : x+d ∈ P.dom :=
    b hx (mem_disc.mpr (by simpa))
  refine ⟨b,?_,?_,fun hxy hd => ⟨add hxy.left hd,add hxy.right hd,rel hxy hd⟩⟩
  · exact fun ha hx hax => h.trial
      (.of_disc hx (fun _ ht => mem_disc.mp ((disc_eq (hax zero_mem_delta)) ▸ hax ht)) hθ hψ ht)
      (fun _ ht => b ha (hax ht))
  · intro x y hx hy hxy
    have u := Pass.of_disc (hy.sub hx.arc)
      (fun t ht => (mem_disc.mp (hxy t ht)).sub (mem_disc.mp (hxy _ zero_mem_delta))) hθ hψ ht
    have hy : Pass w y := by simpa using u.add (h.pass hx)
    exact h.trial hy fun _ ht => b (hx.maps ht) (hxy _ ht)

end Pane

/-! ## Liftable intervals -/

/-- Oriented price-field integral. -/
def cup (a b : K) (f : K → K) : K := integralZ (boxZ a b) f

namespace cup
variable {f g : K → K} {a b : K}

theorem congr (h : ∀ x, f x = g x) : cup a b f = cup a b g := congrArg _ (funext h)

theorem const (a b c : K) : cup a b (fun _ => c) = (b-a) * c := by
  rw [cup,integralZ_const_boxZ,Cart.content_k,smul_eq_mul]

theorem sub (a b) (f g : K → K) :
    cup a b (fun x => f x - g x) = cup a b f - cup a b g :=
  integralZ_sub ..

theorem mul_const (a b) (f : K → K) (c) :
    cup a b (fun x => f x * c) = cup a b f * c :=
  integralZ_mul_const ..

variable [IntegrationTheory]

theorem add (hf : Lifts f) (a b c) : cup a b f + cup b c f = cup a c f :=
  boxZ_add_k (hf.mono (subset_univ _))

theorem self (hf : Lifts f) (a) : cup a a f = 0 :=
  (add_eq_left.mp (add hf a a a))

theorem shift (hf : Lifts f) (a b c) :
    cup a b (fun x => f (x+c)) = cup (a+c) (b+c) f :=
  boxZ_translate (hf.mono (subset_univ _))

theorem dif (hf : Lifts f) (a b) :
    HasDifZ (fun t => cup a t f) b 1 (f b) :=
  hasDifZ_primitive hf (subset_univ _) .univ

theorem lifts {X R : Type} [Reps X R] {s : Set X} {l r : X → K} {f : X → K → K}
    (hl : LiftsOn l s) (hr : LiftsOn r s)
    (hf : LiftsOn (fun z : X × K => f z.1 z.2) (s ×ˢ univ)) :
    LiftsOn (fun x => cup (l x) (r x) (f x)) s :=
  liftsOn_boxZ hl hr (hf.mono fun _ h => ⟨h.1,trivial⟩)

theorem arc (a b) {f : K → K → K} (hl : ∀ t ∈ delta, Lifts (f t))
    (ha : ∀ x ∈ uIcc a b, Arc (fun t => f t x)) :
    Arc (fun t => cup a b (f t)) :=
  arc_integralZ_finite (μ := boxZ a b)
    (by rw [boxZ_set_k]; exact ha)
    (fun _ ht => (hl _ ht).mono (subset_univ _))

theorem arc_move {f : K → K → K} (hl : ∀ t ∈ delta, Lifts (f t))
    {l r} {w} (ha : Tremor w l) (hb : Tremor w r)
    (h : ∀ z, Tremor w z → Arc (fun t => f t (z t))) :
    Arc (fun t => cup (l t) (r t) (f t)) := by
  refine arc_boxZ ha.arc hb.arc (fun _ ht => (hl _ ht).mono (subset_univ _)) fun x hx => h _ ?_
  rw [unitZ_set_k] at hx
  have hp := Price.one.of_le hx.1 hx.2
  exact ha.add (((hb.sub ha).mul hp).mono (add_zero _).symm.le)

variable [GenericTheory] {p q : ℝ}

theorem price_interval (hf : Lifts f) (h : Price p (b-a))
    (hp : ∀ x ∈ uIcc a b, Price q (f x)) : Price (p+q) (cup a b f) :=
  price_integralZ_finite (μ := boxZ a b)
    (by rw [boxZ_mass_k]; exact h)
    (hf.mono (subset_univ _))
    (by rw [boxZ_set_k]; exact hp)

theorem price (hf : Lifts f) (h : Price p (b-a))
    (hp : ∀ x, Price q (f x)) : Price (p+q) (cup a b f) :=
  price_interval hf h fun _ _ => hp _

theorem high (hf : Lifts f) (h : Price p (b-a))
    (hp : ∀ x ∈ uIcc a b, High q (f x)) : High (p+q) (cup a b f) :=
  high_integralZ_finite (μ := boxZ a b)
    (by rw [boxZ_mass_k]; exact h)
    (hf.mono (subset_univ _))
    (by rw [boxZ_set_k]; exact hp)

theorem mono (hf : Lifts f) (hg : Lifts g) (h : a ≤ b)
    (he : ∀ x ∈ Icc a b, f x ≤ g x) : cup a b f ≤ cup a b g :=
  integralZ_mono_finite (μ := boxZ a b)
    (by rw [boxZ_mass_k]; exact sub_nonneg.mpr h)
    (hf.mono (subset_univ _)) (hg.mono (subset_univ _))
    (by rw [boxZ_set_k,uIcc_of_le h]; exact he)

theorem high_length (hf : Lifts f) (h : High p (b-a))
    (hp : ∀ x, Price q (f x)) : High (p+q) (cup a b f) :=
  let ⟨_,hlt,h'⟩ := h
  ⟨_,add_lt_add_left hlt _,price hf h' hp⟩

theorem nonneg (hf : Lifts f) (h : a ≤ b) (hn : ∀ x, 0 ≤ f x) :
    0 ≤ cup a b f := by
  simpa [const] using mono (.const 0) hf h (fun _ _ => hn _)

theorem mono_domain (hf : Lifts f) (hn : ∀ x, 0 ≤ f x)
    {c d} (h : a ≤ c) (k : d ≤ b) : cup c d f ≤ cup a b f := by
  rw [← add hf a d b,← add hf a c d]
  exact (le_add_of_nonneg_left (nonneg hf h hn)).trans (le_add_of_nonneg_right (nonneg hf k hn))

end cup

/-! ## Periodicity -/

section
variable [IntegrationTheory] {f : K → K} {L : K}

private theorem int_const (hf : Lifts f) (per : ∀ x, f (x+1) = f x)
    {z} (hz : IntK z) : f z = f 0 := by
  have step {a b} (ha : IntK a) (hb : IntK b) (h : a ≤ b) : f b = f a := by
    rw [← sub_eq_zero,← gridBoxZ_telescope ha hb h (hf.mono (subset_univ _))]
    simp only [per,sub_self,integralZ_zero]
  rcases le_total 0 z with h|h
  · exact step .zero hz h
  · exact (step hz .zero h).symm

theorem full_period (hf : Lifts f) (per : ∀ x, f (x+L) = f x)
    {z} (hz : IntK z) (x) : f (x+L*z) = f x := by
  have hl : Lifts (fun z => f (x+L*z)) :=
    LiftsOn.post (.add (.const _) (.mul (.const _) .id)) hf
  simpa using int_const hl (fun z => by rw [mul_add,mul_one,← add_assoc,per]) hz

/-- Any periodic integrand with zero total has a periodic primitive. -/
theorem cup.period (hf : Lifts f) (per : ∀ x, f (x+L) = f x)
    (tot : cup 0 L f = 0) {z} (hz : IntK z) (x) :
    cup 0 (x+L*z) f = cup 0 x f :=
  full_period (f := fun x => cup 0 x f)
    (cup.lifts (.const _) .id (LiftsOn.id.snd.post hf))
    (fun y => by
      rw [← cup.add hf 0 L,tot,zero_add]
      simpa only [per,zero_add] using (cup.shift hf 0 y L).symm)
    hz x

end

theorem exists_reduce {L : K} (h : 0 < L) (x : K) :
    ∃ y ∈ Icc 0 L, ∃ z, IntK z ∧ x = y + L*z := by
  refine ⟨_,?_,_,IntK.floor (x / L),(sub_add_cancel ..).symm⟩
  refine ⟨sub_nonneg.mpr ((le_div_iff₀' h).mp (K.floor_le _)),?_⟩
  have e := (div_lt_iff₀' h).mp (K.lt_floor_add_one (x/L))
  rw [mul_add,mul_one] at e
  exact sub_le_iff_le_add'.mpr e.le

/-- Interval mean. -/
def avg (L : K) (f : K → K) : K := cup 0 L f * L⁻¹

namespace avg
variable {f g : K → K} {L : K}

theorem congr (h : ∀ x, f x = g x) : avg L f = avg L g := congrArg _ (funext h)

theorem const (h : 0 < L) (c) : avg L (fun _ => c) = c := by
  rw [avg,cup.const,sub_zero,mul_comm L,mul_assoc,mul_inv_cancel₀ h.ne',mul_one]

theorem sub (L) (f g : K → K) :
    avg L (fun x => f x - g x) = avg L f - avg L g := by
  rw [avg,cup.sub,sub_mul]; rfl

theorem center (h : 0 < L) (f : K → K) :
    cup 0 L (fun x => f x - avg L f) = 0 := by
  rw [cup.sub,cup.const,sub_zero,avg,mul_comm,mul_assoc,inv_mul_cancel₀ h.ne',mul_one,sub_self]

variable [IntegrationTheory]

theorem lifts {X R : Type} [Reps X R] {s : Set X} {f : X → K → K}
    (hf : LiftsOn (fun z : X × K => f z.1 z.2) (s ×ˢ univ)) :
    LiftsOn (fun x => avg L (f x)) s :=
  (cup.lifts (.const _) (.const _) hf).mul (.const _)

theorem arc {f : K → K → K} (hl : ∀ t ∈ delta, Lifts (f t))
    (ha : ∀ x, Arc (fun t => f t x)) :
    Arc (fun t => avg L (f t)) :=
  (cup.arc _ _ hl (fun _ _ => ha _)).mul (.const _)

variable [GenericTheory] {p q : ℝ}

theorem price (hf : Lifts f) (h : ExactPrice p L) (hp : ∀ x, Price q (f x)) :
    Price q (avg L f) :=
  ((cup.price hf (a := 0) (b := L) (by rw [sub_zero]; exact h.price) hp).mul h.inv.price).mono
    (by rw [add_comm p,add_assoc,add_neg_cancel,add_zero])

theorem mono (hf : Lifts f) (hg : Lifts g) (h : 0 < L) (he : ∀ x, f x ≤ g x) :
    avg L f ≤ avg L g :=
  mul_le_mul_of_nonneg_right (cup.mono hf hg h.le (fun _ _ => he _)) (inv_nonneg.mpr h.le)

theorem mem (hf : Lifts f) (h : 0 < L) {a b} (he : ∀ x, f x ∈ Icc a b) :
    avg L f ∈ Icc a b :=
  ⟨(const h _).ge.trans (mono (.const _) hf h fun _ => (he _).1),
   (mono hf (.const _) h fun _ => (he _).2).trans (const h _).le⟩

end avg

/-- Centered primitive. -/
def lilt (L : K) (f : K → K) (t : K) : K :=
  cup 0 t (fun x => f x - avg L f)

namespace lilt
variable [IntegrationTheory] {f : K → K} {L : K}

theorem zero (hf : Lifts f) : lilt L f 0 = 0 :=
  cup.self (hf.sub (.const _)) _

theorem period (hf : Lifts f) (per : ∀ x, f (x+L) = f x)
    (h : 0 < L) {z} (hz : IntK z) (x) :
    lilt L f (x+L*z) = lilt L f x :=
  cup.period (hf.sub (.const _)) (fun _ => by rw [per]) (avg.center h f) hz x

theorem dif (hf : Lifts f) (t) :
    HasDifZ (lilt L f) t 1 (f t - avg L f) :=
  cup.dif (hf.sub (.const _)) _ _

theorem lifts {X R : Type} [Reps X R] {s : Set X} {f : X → K → K} {b : X → K}
    (hf : LiftsOn (fun z : X × K => f z.1 z.2) (s ×ˢ univ))
    (hb : LiftsOn b s) :
    LiftsOn (fun x => lilt L (f x) (b x)) s :=
  cup.lifts (.const _) hb (hf.sub ((avg.lifts hf).comp LiftsOn.id.fst (fun _ h => h.1)))

theorem arc {f : K → K → K} (hl : ∀ t ∈ delta, Lifts (f t))
    {w b} (ha : ∀ z, Tremor w z → Arc (fun t => f t (z t))) (hb : Tremor w b) :
    Arc (fun t => lilt L (f t) (b t)) :=
  cup.arc_move (fun _ ht => (hl _ ht).sub (.const _)) (.const _) hb fun z hz =>
    (ha z hz).sub (avg.arc hl fun _ => ha _ (.const _))

variable [GenericTheory] {p q : ℝ}

theorem price' (hf : Lifts f) (per : ∀ x, f (x+L) = f x)
    (h : 0 < L) (hL : Price p L) (hp : ∀ x, Price q (f x - avg L f)) (t) :
    Price (p+q) (lilt L f t) := by
  obtain ⟨_,⟨h₁,h₂⟩,_,hz,rfl⟩ := exists_reduce h t
  rw [period hf per h hz]
  exact cup.price (hf.sub (.const _)) (by rw [sub_zero]; exact hL.of_le h₁ h₂) hp

theorem price (hf : Lifts f) (per : ∀ x, f (x+L) = f x)
    (h : 0 < L) (hL : ExactPrice p L) (hp : ∀ x, Price q (f x)) (t) :
    Price (p+q) (lilt L f t) :=
  price' hf per h hL.price (fun _ => (hp _).sub (avg.price hf hL hp)) t

end lilt

/-! ## Label arithmetic -/

theorem extL {x y : Label K} (c : x.c = y.c) (v : x.v = y.v)
    (θ : x.θ = y.θ) (ψ : x.ψ = y.ψ) (t : x.t = y.t) : x = y :=
  Prod.ext c (Prod.ext v (Prod.ext (Prod.ext θ ψ) t))

/-- Projection simplification. Keeps notation for the slots intact. -/
theorem lab :
    (∀ x y : Label K, x+y = (x.c+y.c,x.v+y.v,(x.θ+y.θ,x.ψ+y.ψ),x.t+y.t)) ∧
    (∀ x y : Label K, x-y = (x.c-y.c,x.v-y.v,(x.θ-y.θ,x.ψ-y.ψ),x.t-y.t)) ∧
    (∀ (a : K) (x : Label K), a • x = (a*x.c,a*x.v,(a*x.θ,a*x.ψ),a*x.t)) ∧
    (0 : Label K) = (0,0,(0,0),0) ∧
    (∀ x : Label K,
      (∀ t, x.atT t = (x.c,x.v,(x.θ,x.ψ),t)) ∧
      (∀ θ ψ, x.atAng θ ψ = (x.c,x.v,(θ,ψ),x.t)) ∧
      (∀ c, x.atC c = (c,x.v,(x.θ,x.ψ),x.t)) ∧
      (∀ v, x.atV v = (x.c,v,(x.θ,x.ψ),x.t))) ∧
    (∀ (c v θ ψ t : K),
      Label.c (c,v,(θ,ψ),t) = c ∧ Label.v (c,v,(θ,ψ),t) = v ∧
      Label.θ (c,v,(θ,ψ),t) = θ ∧ Label.ψ (c,v,(θ,ψ),t) = ψ ∧ Label.t (c,v,(θ,ψ),t) = t) :=
  ⟨fun _ _ => rfl,fun _ _ => rfl,fun _ _ => rfl,rfl,
    fun _ => ⟨fun _ => rfl,fun _ _ => rfl,fun _ => rfl,fun _ => rfl⟩,
    fun _ _ _ _ _ => ⟨rfl,rfl,rfl,rfl,rfl⟩⟩

abbrev drift (θ ψ t : K) : Label K := (0,0,(θ,ψ),t)

theorem drift_eq (θ ψ t : K) :
    drift θ ψ t = θ • Label.dθ + ψ • Label.dψ + t • Label.dt := by
  simp only [Label.dθ,Label.dψ,Label.dt,lab,mul_zero,mul_one,add_zero,zero_add]

/-! ## Transport of charges -/

abbrev Board := ScheduleZ (Label K)

theorem slice_lower {A : Type} [Prices A] {P : Board} {p q} {f : Label K → A} {c}
    (h : Slice P p f c) (e : q ≤ p) : Slice P q f c :=
  fun _ hx hc => (h _ hx hc).mono e

section
variable [ArcTheory] {P : Board} {w p : ℝ} {f : Note}

theorem dif_drift {x} (hf : HolAt f x) (θ ψ t) :
    difZ f x (drift θ ψ t) =
      θ * difZ f x Label.dθ + ψ * difZ f x Label.dψ + t * difZ f x Label.dt := by
  rw [drift_eq,hf.difZ_dir_add,hf.difZ_dir_add,
    hf.difZ_dir_smul,hf.difZ_dir_smul,hf.difZ_dir_smul]
  rfl

theorem cash_drift {x c} (hf : Wage P f) (hp : Slice P p f c)
    (ho : P.Open w) (hx : x ∈ P.dom) (hc : x.c = c)
    {θ ψ t} (hθ : Price 0 θ) (hψ : Price 0 ψ) (ht : Price 0 t) :
    Price (p-w) (difZ f x (drift θ ψ t)) := by
  have hd : Price 0 (drift θ ψ t) := .pair .zero (.pair .zero (.pair (hθ.pair hψ) ht))
  have hs : Price w (mon (- -w) • drift θ ψ t) := by
    simpa using (Price.mon (- -w)).smul hd
  exact price_difZ_of_arc_scaled ((hf.hol ho hx).line hs)
    (fun _ hr => hp _ (ho.buffered hx (mapsTo_line_disc _ hs hr))
      (by simp only [drift,lab,hc,mul_zero,add_zero]))

variable [TransferTheory] [FilterTheory]

theorem wage_drift (ho : P.Open w) (hf : Wage P f)
    {θ ψ t : Note} (hθ : Wage P θ) (hψ : Wage P ψ) (ht : Wage P t) :
    Wage P (fun x => difZ f x (drift (θ x) (ψ x) (t x))) :=
  ((hθ.mul (hf.dif ho _)).add (hψ.mul (hf.dif ho _)) |>.add (ht.mul (hf.dif ho _))).congr
    fun _ hx => (dif_drift (hf.holAt ho hx) _ _ _).symm

end

section
variable {X : Type} [Add X] [SMul K X] {x v : X}

/-- One-dimensional chain rule, not requiring holomorphicity. -/
theorem chain {f : X → K} {g : K → K} {a b}
    (hf : HasDifZ f x v a) (hg : HasDifZ g (f x) 1 b) :
    HasDifZ (fun x => g (f x)) x v (a*b) := by
  have e := hf.limZ_value.sub (.const (f x))
  rw [sub_self] at e
  refine hasDifZ_iff_limZ.mpr ((hf.limZ.smul (hg.limZ_slopeZ.comp e.tendsto)).congr ?_)
  exact .of_forall fun t => by
    beta_reduce -- slope
    rw [smul_assoc,smul_slopeZ,smul_eq_mul (f _ - _),mul_one,add_sub_cancel]

theorem cup.endpoints [IntegrationTheory] {f} (hf : Lifts f) {a b : X → K} {a' b'}
    (ha : HasDifZ a x v a') (hb : HasDifZ b x v b') :
    HasDifZ (fun x => cup (a x) (b x) f) x v (b' * f (b x) - a' * f (a x)) := by
  have z : (fun x => cup (a x) (b x) f) =
      (fun x => cup 0 (b x) f - cup 0 (a x) f) :=
    funext fun _ => (sub_eq_of_eq_add' (add hf ..).symm).symm
  rw [z]
  exact (chain (g := fun t => cup 0 t f) hb (cup.dif hf 0 _)).sub
    (chain (g := fun t => cup 0 t f) ha (cup.dif hf 0 _))

end

/-! ## The first solver: stationary, longitude invariant

In the initial regime all scalar sources are already longitude invariant;
the only fast variable is the orbit circle itself. The transport primitive
is immediate. We spell this out for use on the opening chord.
-/

abbrev circle : K := 2 * K.pi
theorem circle_pos : 0 < circle := mul_pos zero_lt_two K.pi_pos
theorem circle_price : ExactPrice 0 circle := by zprice []

namespace Opening
variable {P : Board} {D : Set K} {w : WindowCost}

def spot (c t : K) : Label K := (c,0,(t + K.pi/2,0),0)
def trace (g : Note) (c t : K) : K := g (spot c t)
def V (g : Note) : Note :=
  fun x => lilt circle (trace g x.c) (x.θ - K.pi/2)
def M (g : Note) : Note :=
  fun x => avg circle (trace g x.c)

structure Ready (P : Board) (D : Set K) (w : WindowCost) (g : Note) : Prop where
  pane : Pane P D w
  rel {x y} : P.rel x y ↔ x.c = y.c ∧ IntK ((y.θ - x.θ)/circle)
  wage : Wage P g

namespace Ready
variable {g : Note} (h : Ready P D w g)
include h

theorem mem {x} (hx : x ∈ P.dom) (t) : spot x.c t ∈ P.dom := h.pane.swap hx rfl

theorem eval {x} (hx : x ∈ P.dom) :
    trace g x.c (x.θ - K.pi/2) = g x :=
  h.wage.eq ⟨h.mem hx _,hx,h.rel.mpr ⟨rfl,by
    simp only [spot,lab,sub_add_cancel,sub_self,zero_div]
    exact .zero⟩⟩

theorem per {x} (hx : x ∈ P.dom) (t) :
    trace g x.c (t+circle) = trace g x.c t :=
  (h.wage.eq ⟨h.mem hx t,h.mem hx (t+circle),h.rel.mpr ⟨rfl,by
    simp only [spot,lab,add_sub_add_right_eq_sub,add_sub_cancel_left,div_self circle_pos.ne']
    exact .one⟩⟩).symm

theorem joint : LiftsOn (fun z : Label K × K => trace g z.1.c z.2) (P.dom ×ˢ univ) :=
  h.wage.lifts.comp
    (.pair (LiftsOn.id.fst.fst) (.pair (.const _)
      (.pair (.pair (LiftsOn.id.snd.add (.const _)) (.const _)) (.const _))))
    (fun _ hz => h.mem hz.1 _)

theorem lifts {x} (hx : x ∈ P.dom) : Lifts (trace g x.c) :=
  h.joint.comp (.pair (.const x) .id) fun _ _ => ⟨hx,trivial⟩

theorem arc {x z} (hx : P.Trial x) (hz : Tremor w.θ z) :
    Arc (fun t => trace g (x t).c (z t)) :=
  h.wage.arc (h.pane.trial
    ⟨(h.pane.pass hx).c,.const _,hz.add (.const _),.const _,.const _⟩
    (fun _ ht => h.mem (hx.maps ht) _))

variable [IntegrationTheory]

theorem wageM : Wage P (M g) where
  lifts := avg.lifts h.joint
  arc hx := avg.arc (fun _ ht => h.lifts (hx.maps ht)) fun _ => h.arc hx (.const _)
  eq hxy := by rw [M,M,(h.rel.mp hxy.rel).1]

theorem wageV : Wage P (V g) where
  lifts := lilt.lifts h.joint (LiftsOn.id.snd.snd.fst.fst.sub (.const _))
  arc hx := lilt.arc (fun _ ht => h.lifts (hx.maps ht)) (fun _ => h.arc hx)
    ((h.pane.pass hx).θ.sub (.const _))
  eq {x y} hxy := by
    obtain ⟨hc,hz⟩ := h.rel.mp hxy.rel
    rw [V,V,← hc,← lilt.period (h.lifts hxy.left) (h.per hxy.left) circle_pos hz,
      mul_div_cancel₀ _ circle_pos.ne']
    rw [show x.θ - K.pi/2 + (y.θ - x.θ) = y.θ - K.pi/2 by abel]

theorem anchor {x} (hx : x ∈ P.dom) : V g x.anchor = 0 := by
  simp only [V,lab,sub_self]
  exact lilt.zero (h.lifts hx)

theorem dif {x} (hx : x ∈ P.dom) (f : Note) :
    difZ (V g) x (f.X x) = f.ω x * (g x - M g x) := by
  have d := (lilt.dif (L := circle) (h.lifts hx) (x.θ - K.pi/2)).dir_smul (f.ω x)
  rw [h.eval hx,smul_eq_mul,mul_one] at d
  exact (d.congr_line (.of_forall fun t => by
    simp only [V,Note.X,lab,mul_zero,add_zero,smul_eq_mul]
    rw [sub_add_eq_add_sub])).difZ

theorem cash [GenericTheory] {p c} (hp : Slice P p g c) :
    Slice P p (V g) c ∧ Slice P p (M g) c :=
  ⟨fun _ hx hc =>
    (lilt.price (h.lifts hx) (h.per hx) circle_pos circle_price
      (fun _ => hp _ (h.mem hx _) hc) _).mono (zero_add _).ge,
   fun _ hx hc => avg.price (h.lifts hx) circle_price fun _ => hp _ (h.mem hx _) hc⟩

end Ready

/-- Chord solution. -/
theorem solve [IntegrationTheory] [GenericTheory] [ArcTheory]
    (pane : Pane P D w)
    (rel : ∀ x y, P.rel x y ↔ x.c = y.c ∧ IntK ((y.θ - x.θ)/circle))
    {f r : Note} (hw : Wage P f.ω)
    (toric : ∀ x ∈ P.dom, Note.toric f.ω x)
    (hω : ∀ x ∈ P.dom, ExactPrice 0 (f.ω x)) (hr : Wage P r) :
    ∃ v l : Note, Wage P v ∧ Wage P l ∧
    (∀ x ∈ P.dom, difZ v x (f.X x) + l x = r x ∧ l.toric x ∧ v x.anchor = 0) ∧
    (∀ p c, Slice P p r c → Slice P p v c ∧ Slice P p l c) := by
  let g : Note := fun x => r x / f.ω x
  have h : Ready P D w g := ⟨pane,rel _ _,hr.div hw hω⟩
  refine ⟨V g,fun x => f.ω x * M g x,h.wageV,hw.mul h.wageM,
    fun x hx => ⟨?_,fun θ ψ => ?_,h.anchor hx⟩,?_⟩
  · beta_reduce
    rw [h.dif hx,mul_sub,sub_add_cancel]
    exact mul_div_cancel₀ _ (hω _ hx).ne_zero
  · exact congrArg (· * M g x) (toric _ hx θ ψ)
  · intro p c hp
    have pg : Slice P p g c := by
      intro x hx hc
      unfold g
      zprice [hp _ hx hc,hω _ hx]
    obtain ⟨v,m⟩ := h.cash pg
    exact ⟨v,fun _ hx hc => ((hω _ hx).price.mul (m _ hx hc)).mono (zero_add _).ge⟩

end Opening

/-! ## Normal solve on one schedule -/

abbrev Sail := K → Label K → Label K

/-- A flow realizing the transport, at a possibly variable speed.
Probe stability through times of price zero. -/
structure Route (P : Board) (f k : Note) (R : Sail) : Prop where
  lifts : LiftsOn (fun z : K × Label K => R z.1 z.2) (univ ×ˢ P.dom)
  maps (t) : MapsTo (R t) P.dom P.dom
  c {x} (hx : x ∈ P.dom) (t) : (R t x).c = x.c
  zero {x} (hx : x ∈ P.dom) : R 0 x = x
  add {x} (hx : x ∈ P.dom) (t u) : R (t+u) x = R t (R u x)
  rate : Wage P k
  range {x} (hx : x ∈ P.dom) : k x ∈ Icc 1 12
  dif {x} (hx : x ∈ P.dom) : HasDifZ (fun t => R t x) 0 1 (k x • f.X x)
  pair {x y} (h : P.Pair x y) (t) : P.Pair (R t x) (R t y)
  trial {x t} (h : P.Trial x) (ht : Price 0 t) : P.Trial (fun u => R t (x u))

namespace Route
variable {P : Board} {f k : Note} {R : Sail} (h : Route P f k R)

section Chain
include h
variable {x : Label K}

theorem pos (hx : x ∈ P.dom) : 0 < k x := zero_lt_one.trans_le (h.range hx).1

theorem price (hx : x ∈ P.dom) : Price 0 (k x) :=
  (show Price 0 (12 : K) by zprice []).of_le (h.pos hx).le (h.range hx).2

/-- To calculate transport derivatives it suffices to restrict along the flow. -/
theorem along [ArcTheory]
    {A S : Type} [Reps A S] [AddCommGroup A] [Module K A] [Prices A] [Arcs A] [Cart A]
    {g : Label K → A} {w} (ho : P.Open w) (hg : Wage P g) (hx : x ∈ P.dom)
    {a} (hd : HasDifZ (fun t => g (R t x)) 0 1 (k x • a)) :
    difZ g x (f.X x) = a := by
  have he := hg.holAt ho hx
  have t := ((h.dif hx).comp (g := g) (by rw [h.zero hx]; exact he)).uniq hd
  beta_reduce at t
  rw [h.zero hx,he.difZ_dir_smul] at t
  exact smul_right_injective _ (h.pos hx).ne' t

end Chain

open scoped Matrix

def pack {A : Type} (x : A × A) : Fin 2 → A := ![x.1,x.2]

theorem pack_wage {A B : Type} [Reps A B] [Arcs A] {v : Label K → A × A}
    (hv : Wage P v) : Wage P (fun x => pack (v x)) where
  lifts := .pi (Fin.forall_fin_two.mpr ⟨hv.lifts.fst,hv.lifts.snd⟩)
  arc hx := Fin.forall_fin_two.mpr ⟨(hv.arc hx).fst,(hv.arc hx).snd⟩
  eq hxy := congrArg pack (hv.eq hxy)

def rep (m : NM) : Glow.Mat := Matrix.of (pack (pack m.star.1,pack m.star.2))

theorem rep_wage {m : Label K → NM} (hm : Wage P m) : Wage P (fun x => rep (m x)) :=
  pack_wage ((pack_wage (hm.snd.fst.pair hm.fst.fst.neg)).pair
    (pack_wage (hm.snd.snd.pair hm.fst.snd.neg)))

def get (v : Glow.Vec) : NK := (v 0,v 1)

theorem mul_rep (m : NM) (v : Glow.Vec) :
    get (rep m *ᵥ v) = m.star.mul (get v) := by
  simp only [get,Matrix.mulVec,dotProduct,Fin.sum_univ_two]
  rfl

private theorem inv_sqrt_mem :
    (K.sqrt 27)⁻¹ ∈ Icc (0.1 : K) 0.25 := by
  have hs := K.sq_sqrt (by norm_num : (0:K) ≤ 27)
  have hp := K.sqrt_pos.mpr (by norm_num : (0:K) < 27)
  have lb : (4:K) ≤ K.sqrt 27 := le_of_sq_le_sq (by rw [hs];norm_num) hp.le
  have ub : K.sqrt 27 ≤ 10 := le_of_sq_le_sq (by rw [hs];norm_num) (by norm_num)
  exact ⟨by simpa only [one_div,show (10:K)⁻¹ = 0.1 by norm_num] using one_div_le_one_div_of_le hp ub,
    by simpa only [one_div,show (4:K)⁻¹ = 0.25 by norm_num] using one_div_le_one_div_of_le (by norm_num) lb⟩

theorem near [GenericTheory] {k : K} (hk : k ∈ Icc 1 12)
    {m : NM} (hm : Cart.size (m - NM.diag) ≤ 1e-12) :
    Glow.Near (k • rep m) := by
  let b : K := (K.sqrt 27)⁻¹
  obtain ⟨bl,bu⟩ := (inv_sqrt_mem : b ∈ _)
  have kp := zero_le_one.trans hk.1
  have bp : 0 ≤ b := (by norm_num : (0:K) ≤ 0.1).trans bl
  have bb : (1e-12 : K) ≤ b/100 := le_trans
    (by norm_num : (1e-12 : K) ≤ 0.1/100) (by gcongr)
  have e {x y} (i) (hx : x = Cart.coord (m - NM.diag) i) (hy : |y| = |k*x|) :
      |y| ≤ k*b/100 := by
    rw [hy,abs_mul,abs_of_nonneg kp,hx,mul_div_assoc]
    exact mul_le_mul_of_nonneg_left ((Cart.abs_coord_le_size _ i).trans (hm.trans bb)) kp
  refine ⟨k*b,⟨?_,?_⟩,?_,?_,?_,?_⟩
  · exact le_trans (by norm_num : (0.05:K) ≤ 1*0.1) (mul_le_mul hk.1 bl (by norm_num) kp)
  · exact (mul_le_mul hk.2 bu bp (by norm_num)).trans (by norm_num)
  · change |k*m.2.1| ≤ _
    refine e (x := m.2.1 - b*0) (.inr (.inl ())) rfl ?_
    exact congrArg _ (by ring)
  · change |k * -m.1.1 - k*b/3| ≤ _
    refine e (x := m.1.1 - b*(-1/3)) (.inl (.inl ())) rfl ?_
    rw [← abs_neg]
    exact congrArg _ (by ring)
  · change |k*m.2.2 - 3*(k*b)| ≤ _
    refine e (x := m.2.2 - b*3) (.inr (.inr ())) rfl ?_
    exact congrArg _ (by ring)
  · change |k * -m.1.2| ≤ _
    refine e (x := m.1.2 - b*0) (.inl (.inr ())) rfl ?_
    rw [← abs_neg]
    exact congrArg _ (by ring)

include h

theorem wageGlow [Glow.Theory] {a g}
    (ha : Wage P a) (hg : Wage P g)
    (hp : ∀ x ∈ P.dom, Price 0 (g x))
    (r : Glow.ReadyOn R a g P.dom) : Wage P (Glow.glow R a g) where
  lifts := Glow.lifts_glow r
  arc hx := Glow.arc_glow _ r hx.maps hp
    (fun _ ht => ha.arc (h.trial hx ht))
    (fun _ ht => hg.arc (h.trial hx ht))
  eq hxy := Glow.green_congr
    (fun t _ => ha.eq (h.pair hxy t))
    (fun t _ => hg.eq (h.pair hxy t))
    (Glow.ready_trajectory r hxy.left)

theorem normal [Glow.Theory] [ArcTheory] [GenericTheory]
    {b} (ho : P.Open b)
    {m : Label K → NM} (hm : Wage P m)
    (hn : ∀ x ∈ P.dom, Cart.size (m x - NM.diag) ≤ 1e-12)
    {e : Label K → NK} (he : Wage P e) (hp : ∀ x ∈ P.dom, Price 0 (e x)) :
    ∃ v : Label K → NK, Wage P v ∧
    (∀ x ∈ P.dom, difZ v x (f.X x) + (m x).star.mul (v x) = e x) ∧
    (∀ p c, Slice P p e c → Slice P p v c) := by
  let a := fun x => k x • rep (m x)
  let g := fun x => k x • pack (e x)
  have ha : Wage P a := h.rate.smul (rep_wage hm)
  have hg : Wage P g := h.rate.smul (pack_wage he)
  have pg {p x} (hx : x ∈ P.dom) (pe : Price p (e x)) : Price p (g x) :=
    ((h.price hx).smul (show Price p (pack (e x)) from
      Fin.forall_fin_two.mpr ⟨pe.fst,pe.snd⟩)).mono (zero_add p).ge
  have r : Glow.ReadyOn R a g P.dom :=
    ⟨h.lifts.mono (fun _ hx => ⟨trivial,hx.2⟩),
      fun _ _ => h.maps _,fun _ hx => h.zero hx,fun _ _ _ _ _ hx => h.add hx _ _,
      ha.lifts,hg.lifts,fun _ hx => near (h.range hx) (hn _ hx)⟩
  have w := h.wageGlow ha hg (fun _ hx => pg hx (hp _ hx)) r
  let v := fun x => get (Glow.glow R a g x)
  have hv : Wage P v :=
    ⟨(w.lifts.apply 0).pair (w.lifts.apply 1),
     fun hx => ((w.arc hx).apply 0).pair ((w.arc hx).apply 1),
     fun hxy => congrArg get (w.eq hxy)⟩
  refine ⟨v,hv,fun x hx => ?_,fun p c pe x hx hc => ?_⟩
  · apply eq_sub_iff_add_eq.mp
    apply h.along ho hv hx
    have d := Glow.hasDifZ_glow r hx
    refine ((d.apply 0).pair (d.apply 1)).congr_value ?_
    dsimp only [a]
    rw [Matrix.smul_mulVec]
    rw [smul_sub]
    unfold v
    rw [← mul_rep]
    rfl
  · have z : Price p (Glow.glow R a g x) :=
      Glow.price_green (Glow.ready_trajectory r hx) fun _ _ =>
        pg (h.maps _ hx) (pe _ (h.maps _ hx) ((h.c hx _).trans hc))
    exact (z.apply 0).pair (z.apply 1)

end Route

/-! ## Solver with local forcing

Suppose we may force in a patch, and this patch is hit from every point
within a fixed time `L`. We distribute a correction along all the forward
hits, by normalized fraction of time in the patch; then we use a second
integral to write an explicit primitive. This arrangement also makes
widths easy to control — there is no need to lift a choice of return time.
-/

namespace Stroke

def share (R : Sail) (L : K) (g : Note) : Note :=
  fun x => cup 0 L (fun t => g (R t x))

/-- At fixed forward time `s`, the primitive. -/
def inner (R : Sail) (g a : Note) (s : K) : Note :=
  fun x => cup (-s) 0 (fun u => g (R (s+u) x) * a (R u x))

def V (R : Sail) (L : K) (g a : Note) : Note :=
  fun x => cup 0 L (fun s => inner R g a s x)

def W (R : Sail) (L : K) (g a : Note) : Note :=
  fun x => cup 0 L (fun s => a (R (-s) x)) * g x

structure Ready (P : Board) (f g : Note) (R : Sail) (w : ℝ) (L : K) : Prop where
  route : Route P f (fun _ => 1) R
  wage : Wage P g
  range {x} (hx : x ∈ P.dom) : g x ∈ Icc 0 1
  hit {x} (hx : x ∈ P.dom) : ∃ t ∈ Icc 0 L, 0.5 ≤ g (R t x)
  time : 2 * mon (2*w) ≤ L
  price : Price (-w) L
  slow {x s t} (hx : x ∈ P.dom) (hd : Price (2*w) (s-t)) :
    High 0 (g (R s x) - g (R t x))
  trial {x t} (h : P.Trial x) (ht : Price (-w) t) : P.Trial (fun u => R t (x u))
  slip {x} (h : P.Trial x) : ∀ u ∈ delta, Price (3*w) (g (x u) - g (x 0))

namespace Ready
variable {P : Board} {f g : Note} {R : Sail} {w : ℝ} {L : K} (h : Ready P f g R w L)
include h

theorem nonneg : 0 ≤ L := (mul_pos zero_lt_two (mon_pos _)).le.trans h.time

theorem pg {x} (hx : x ∈ P.dom) : Price 0 (g x) :=
  Price.one.of_le (h.range hx).1 (h.range hx).2

theorem pt {t} (ht : t ∈ uIcc 0 L) : Price (-w) t := by
  rw [uIcc_of_le h.nonneg] at ht
  exact h.price.of_le ht.1 ht.2

omit h in
theorem pu {s t : K} (hs : Price (-w) s) (ht : t ∈ uIcc (-s) 0) : Price (-w) t := by
  rcases le_total (-s) 0 with e|e
  · rw [uIcc_of_le e] at ht
    exact hs.neg.of_abs_le (by
      rw [abs_of_nonpos ht.2,abs_of_nonpos e]
      exact neg_le_neg ht.1)
  · rw [uIcc_of_ge e] at ht
    exact hs.neg.of_le ht.1 ht.2

variable {A B : Type} [Reps A B] {s : Set A} {x : A → Label K} {t : A → K} {a : Note}

theorem lift (ha : Wage P a) (hx : LiftsOn x s) (ht : LiftsOn t s)
    (hm : MapsTo x s P.dom) :
    LiftsOn (fun z => a (R (t z) (x z))) s :=
  ha.lifts.comp (h.route.lifts.comp (ht.pair hx) (fun _ hz => ⟨trivial, hm hz⟩))
    (fun _ hz => h.route.maps _ (hm hz))

theorem shift (ha : Wage P a) {t} (ht : Price (-w) t) : Wage P (fun x => a (R t x)) where
  lifts := h.lift ha .id (.const _) (mapsTo_id _)
  arc hx := ha.arc (h.trial hx ht)
  eq hxy := ha.eq (h.route.pair hxy _)

theorem liftG {x} (hx : x ∈ P.dom) : Lifts (fun t => g (R t x)) :=
  h.lift h.wage (.const _) .id (fun _ _ => hx)

variable [IntegrationTheory]
omit h in
theorem wageCup {p q} {a : K → Note}
    (hl : LiftsOn (fun z : Label K × K => a z.2 z.1) (P.dom ×ˢ univ))
    (hw : ∀ t ∈ uIcc p q, Wage P (a t)) :
    Wage P (fun x => cup p q (fun t => a t x)) where
  lifts := cup.lifts (.const _) (.const _) hl
  arc hx := cup.arc p q
    (fun _ ht => hl.comp (.pair (.const _) .id) (fun _ _ => ⟨hx.maps ht,trivial⟩))
    (fun _ ht => (hw _ ht).arc hx)
  eq hxy := integralZ_congr (by rw [boxZ_set_k]; exact fun _ ht => (hw _ ht).eq hxy)

theorem shareWage : Wage P (share R L g) :=
  wageCup (h.lift h.wage LiftsOn.id.fst LiftsOn.id.snd (fun _ hz => hz.1))
    (fun _ ht => h.shift h.wage (h.pt ht))

theorem wageW (ha : Wage P a) : Wage P (W R L g a) :=
  Wage.mul
    (wageCup (h.lift ha LiftsOn.id.fst LiftsOn.id.snd.neg (fun _ hz => hz.1))
      (fun _ ht => h.shift ha (h.pt ht).neg))
    h.wage

theorem liftInner (ha : Wage P a) (hx : LiftsOn x s) (ht : LiftsOn t s)
    (hm : MapsTo x s P.dom) :
    LiftsOn (fun z => inner R g a (t z) (x z)) s := by
  have m : MapsTo (fun z => x z.1) (s ×ˢ (univ : Set K)) P.dom := fun _ hz => hm hz.1
  have l : LiftsOn (fun z => x z.1) (s ×ˢ (univ : Set K)) :=
    hx.comp LiftsOn.id.fst (fun _ hz => hz.1)
  exact cup.lifts ht.neg (.const _)
    ((h.lift h.wage l ((ht.comp LiftsOn.id.fst (fun _ hz => hz.1)).add LiftsOn.id.snd) m).mul
      (h.lift ha l LiftsOn.id.snd m))

theorem wageInner (ha : Wage P a) {t} (ht : Price (-w) t) :
    Wage P (inner R g a t) :=
  wageCup
    ((h.lift h.wage LiftsOn.id.fst (.add (.const _) LiftsOn.id.snd) (fun _ hz => hz.1)).mul
      (h.lift ha LiftsOn.id.fst LiftsOn.id.snd (fun _ hz => hz.1)))
    (fun _ hu => (h.shift h.wage (ht.add (pu ht hu))).mul (h.shift ha (pu ht hu)))

theorem wageV (ha : Wage P a) : Wage P (V R L g a) :=
  wageCup (h.liftInner ha LiftsOn.id.fst LiftsOn.id.snd (fun _ hz => hz.1))
    (fun _ ht => h.wageInner ha (h.pt ht))

theorem difInner (ha : Wage P a) {x} (hx : x ∈ P.dom) (s t) :
    HasDifZ (fun t => inner R g a s (R t x)) t 1
      (g (R (s+t) x) * a (R t x) - a (R (-s+t) x) * g (R t x)) := by
  let e := fun u => g (R (s+u) x) * a (R u x)
  have hl : Lifts e :=
    (h.lift h.wage (.const _) (.add (.const _) .id) (fun _ _ => hx)).mul
      (h.lift ha (.const _) .id (fun _ _ => hx))
  have eq : (fun t => inner R g a s (R t x)) = (fun t => cup (-s+t) t e) := by
    funext t
    rw [inner]
    have r := cup.shift hl (-s) 0 t
    rw [zero_add] at r
    rw [← r]
    exact cup.congr fun u => by rw [← h.route.add hx,← h.route.add hx,add_assoc]
  rw [eq]
  refine (cup.endpoints hl (.add (.const _) .id) .id).congr_value ?_
  simp only [e,zero_add,one_mul,add_neg_cancel_left]
  rw [mul_comm (g (R t _))]

theorem difV (ha : Wage P a) {x} (hx : x ∈ P.dom) :
    HasDifZ (fun t => V R L g a (R t x)) 0 1
      (share R L g x * a x - W R L g a x) := by
  let b := fun t s => g (R (s+t) x) * a (R t x) - a (R (-s+t) x) * g (R t x)
  have eq : cup 0 L (b 0) = share R L g x * a x - W R L g a x := by
    simp only [b,add_zero,h.route.zero hx]
    rw [cup.sub,cup.mul_const,cup.mul_const]
    rfl
  rw [← eq]
  refine hasDifZ_integralZ (μ := boxZ 0 L) (g := b) .univ ?_ ?_
    (fun t _ s _ => h.difInner ha hx s t)
  · exact h.liftInner ha
      (h.route.lifts.comp (.pair LiftsOn.id.fst (.const _)) (fun _ _ => ⟨trivial,hx⟩))
      LiftsOn.id.snd (fun _ _ => h.route.maps _ hx)
  · exact ((h.lift h.wage (.const _) (LiftsOn.id.snd.add LiftsOn.id.fst) (fun _ _ => hx)).mul
      (h.lift ha (.const _) LiftsOn.id.fst (fun _ _ => hx))).sub
      ((h.lift ha (.const _) (LiftsOn.id.snd.neg.add LiftsOn.id.fst) (fun _ _ => hx)).mul
        (h.lift h.wage (.const _) LiftsOn.id.fst (fun _ _ => hx)))

variable [GenericTheory]

theorem pricing (ha : Wage P a) {p c} (hp : Slice P p a c) :
    Slice P (p-w-w) (V R L g a) c ∧ Slice P (p-w) (W R L g a) c := by
  have m {x} (hx : x ∈ P.dom) (hc : x.c = c) (t) : Price p (a (R t x)) :=
    hp _ (h.route.maps _ hx) ((h.route.c hx t).trans hc)
  have lp : Price (-w) (L-0) := (sub_zero L).symm ▸ h.price
  rw [show p-w-w = -w+(-w+(0+p)) by abel,show p-w=(-w+p)+0 by abel]
  constructor
  · intro x hx hc
    refine cup.price_interval (h.liftInner ha (.const x) .id (fun _ _ => hx)) lp (fun s hs => ?_)
    exact cup.price
      ((h.lift h.wage (.const _) (.add (.const _) .id) (fun _ _ => hx)).mul
        (h.lift ha (.const _) .id (fun _ _ => hx)))
      (.sub .zero (h.pt hs).neg)
      (fun _ => (h.pg (h.route.maps _ hx)).mul (m hx hc _))
  · intro x hx hc
    exact (cup.price (h.lift ha (.const _) (.neg .id) (fun _ _ => hx))
      lp (fun _ => m hx hc _)).mul (h.pg hx)

/-- Rent denominator lower bound. -/
theorem low {x} (hx : x ∈ P.dom) : Low (2*w) (share R L g x) := by
  obtain ⟨t,⟨t0,tL⟩,ht⟩ := h.hit hx
  let d := mon (2*w)
  have d0 : 0 < d := mon_pos _
  have dP := Price.mon (2*w)
  obtain ⟨r,r0,rt,tr,rl⟩ : ∃ r, 0 ≤ r ∧ r ≤ t ∧ t ≤ r+d ∧ r+d ≤ L := by
    rcases le_total d t with e|e
    · exact ⟨t-d,sub_nonneg.mpr e,sub_le_self _ d0.le,(sub_add_cancel ..).ge,
        (sub_add_cancel ..).le.trans tL⟩
    · have dl : d ≤ L := (le_add_of_nonneg_left d0.le).trans ((two_mul d).ge.trans h.time)
      exact ⟨0,le_rfl,t0,by simpa using e,by simpa using dl⟩
  have dp : Price (2*w) (t-r) :=
    dP.of_le (sub_nonneg.mpr rt) (sub_le_iff_le_add'.mpr tr)
  have loc (s) (hs : s ∈ Icc r (r+d)) : 0.25 ≤ g (R s x) := by
    have ds := dP.of_le (sub_nonneg.mpr hs.1) (sub_le_iff_le_add'.mpr hs.2)
    have z := ds.sub dp
    rw [sub_sub_sub_cancel_right] at z
    have j := (h.slow hx z).abs_lt (b := 0.25) (by zprice [])
    rw [abs_of_pos (by norm_num : (0:K) < 0.25),abs_lt] at j
    linarith only [j.1,ht]
  have z := (cup.mono (.const _) (h.liftG hx) (le_add_of_nonneg_right d0.le) loc).trans
    (cup.mono_domain (h.liftG hx) (fun _ => (h.range (h.route.maps _ hx)).1) r0 rl)
  rw [cup.const,add_sub_cancel_left] at z
  unfold share
  unfold d at z
  zprice +sign [z]

theorem slow_share {x} (hx : P.Trial x) {t} (ht : t ∈ delta) :
    Price (2*w) (share R L g (x t) - share R L g (x 0)) := by
  unfold share
  rw [← cup.sub,show 2*w = -w + 3*w by ring]
  exact cup.price_interval ((h.liftG (hx.maps ht)).sub (h.liftG (hx.maps zero_mem_delta)))
    (.sub h.price .zero)
    (fun _ hs => h.slip (h.trial hx (h.pt hs)) t ht)

variable [ArcTheory]

theorem rent : Wage P (fun x => (share R L g x)⁻¹) where
  lifts := h.shareWage.lifts.inv (fun _ hx => (h.low hx).ne_zero)
  arc hx := (h.shareWage.arc hx).inv_of_price_sub (fun _ ht => h.slow_share hx ht)
    (h.low (hx.maps zero_mem_delta))
  eq hxy := congrArg Inv.inv (h.shareWage.eq hxy)

/-- Forcing solve. -/
theorem solve {r : Note} (hr : Wage P r) {b} (ho : P.Open b) :
    ∃ v l : Note, Wage P v ∧ Wage P l ∧
    (∀ x ∈ P.dom, difZ v x (f.X x) + l x = r x ∧ (g x = 0 → l x = 0)) ∧
    (∀ p c, Slice P p r c → Slice P (p-4*w) v c ∧ Slice P (p-3*w) l c) := by
  let a := fun x => (share R L g x)⁻¹ * r x
  have ha : Wage P a := h.rent.mul hr
  refine ⟨_,_,h.wageV ha,h.wageW ha,fun x hx => ⟨?_,fun hg => by rw [W,hg,mul_zero]⟩,?_⟩
  · apply eq_sub_iff_add_eq.mp
    apply h.route.along ho (h.wageV ha) hx
    refine (h.difV ha hx).congr_value ?_
    dsimp only [a]
    rw [mul_inv_cancel_left₀ (h.low hx).ne_zero,one_smul]
  · intro p c hp
    have pa : Slice P (-(2*w)+p) a c :=
      fun _ hx hc => (h.low hx).inv.mul (hp _ hx hc)
    rw [show p-4*w = -(2*w)+p-w-w by ring,show p-3*w = -(2*w)+p-w by ring]
    exact h.pricing ha pa

end Ready
end Stroke

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.RSky.Crystal
