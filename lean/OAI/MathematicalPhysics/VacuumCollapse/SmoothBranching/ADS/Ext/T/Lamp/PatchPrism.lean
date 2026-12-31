module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.Lamp.PatchGlow
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.KHullTheory
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Silo.Tabs.BinderPassportTabs

/-!
# Probes of the sharp class

Testing membership of the sharp class on a private disk as a
geometry predicate in the WKB engine. Shines is equivalent,
given liftability, to passing a Tabs family of tests. Further
it forms a stable hull condition.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.Lamp

set_option autoImplicit false

@[expose] public section
noncomputable section

open ZoomCalc Luma Silo Silo.Tabs

variable [Request] [Design] [Block]

local notation "State₂" => KV 2 × KV 4

/-- Test of equality. -/
abbrev equalizer : Scale where
  I := Bool
  dom := Set.univ
  o := false
  ok f := f true = f false

/-- Test for standard frequencies. -/
abbrev chorus : Scale where
  I := KV 2
  dom := Set.univ
  o := 0
  ok := Trig

variable (l : Lamp) (D : Set (KV 2))

inductive InProbe : Probe (Fin 2) → Prop where
| yaw {Z u c} (ψ) (hz : Z ∈ D) (hu : Arc u) (hc : Set.MapsTo u delta (disc 0 c)) :
    InProbe (ray (fun t => l.state Z 0 (u t) ψ))
| sharp {z} (u ψ) (hz : Curve z) (hm : Set.MapsTo z delta D) :
    InProbe (ray (fun t => l.state (z t) 0 u (ψ - turn l.wind (z t))))
| still {Z} (t u ψ) (hz : Z ∈ D) :
    InProbe ⟨equalizer, fun i => l.state Z (cond i t 0) u ψ⟩
| soft {Z} (u ψ) (hz : Z ∈ D) (hn : ¬Ring Z) :
    InProbe ⟨equalizer, fun i => l.state Z 0 u (cond i ψ 0)⟩
| chord {Z} (u) (hz : Z ∈ D) :
    InProbe ⟨chorus, l.state Z 0 u⟩

/-- Family of probes. To test also a width, union with `iso`. -/
abbrev probes : Weather (Fin 2) := {p | InProbe l D p}

theorem equalizer_blue {f : Bool → KC} : equalizer.blue f ↔ f true = f false :=
  KC.ext_iff.symm

theorem equalizer_legal : equalizer.Legal where
  root := trivial
  congr h e := funext (fun x => @e x trivial) ▸ h
  const _ := rfl
  add := congrArg₂ _
  mul := congrArg₂ _
  post _ hf := equalizer_blue.mpr (congrArg _ hf.1)

theorem chorus_blue {f : KV 2 → KC} : chorus.blue f ↔ Trig f := by
  refine ⟨?_, fun h => ⟨h.re, h.linear KC.imₗ⟩⟩
  intro h
  refine .of_coord ?_
  change ∀ b : Bool, _
  rintro (_|_)
  · exact h.1
  · exact h.2

theorem cue_probes {f : State₂ → KC} :
    Cue (l.probes D) f ↔ Lifts f ∧ l.Shines D f := by
  constructor
  · intro h
    refine ⟨h.lifts, ?_, ?_, fun u => ?_⟩
    · exact fun hz t u ψ => equalizer_blue.mp (h.passes _ (InProbe.still t u ψ hz))
    · exact fun hz _ ψ _ hu hc => h.ray (InProbe.yaw ψ hz hu hc)
    exact ⟨fun hz => chorus_blue.mp (h.passes _ (InProbe.chord u hz)),
      fun hz hn ψ => equalizer_blue.mp (h.passes _ (InProbe.soft u ψ hz hn)),
      fun hz hm ψ => h.ray (InProbe.sharp u ψ hz hm)⟩
  rintro ⟨hl, h⟩
  refine ⟨hl, fun p hp => ?_⟩
  cases hp with
  | yaw ψ hz hu hc => exact h.slow hz _ ψ hu hc
  | sharp u ψ hz hm => exact (h.reg u).arc hz hm ψ
  | still t u ψ hz => exact equalizer_blue.mpr (h.still hz t u ψ)
  | soft u ψ hz hn => exact equalizer_blue.mpr ((h.reg u).soft hz hn ψ)
  | chord u hz => exact chorus_blue.mpr ((h.reg u).trig hz)

section

variable [ArcTheory] [IntegrationTheory] [FourierTheory]

theorem chorus_legal : chorus.Legal where
  root := trivial
  congr h e := funext (fun x => @e x trivial) ▸ h
  const := Trig.const
  add := Trig.add
  mul := Trig.mul
  post hu hf := chorus_blue.mpr (Trig.post hf.1 hu (fun _ => hf.2.1 _ trivial))

theorem probes_valid : Weather.Valid (l.probes D) := by
  intro p hp
  cases hp with
  | yaw | sharp => exact arc_legal
  | still | soft => exact equalizer_legal
  | chord => exact chorus_legal

end

/-! ## Stability -/

section
open Hull

variable [HullTheory] {β : Type}

variable {l D}
variable {P : (β → State₂ → KC) → Prop} {f : (β → State₂ → KC)}

private theorem through_eq (hf : Hull P f) {b : β} {x y : State₂}
    (h : ∀ g, P g → g b x = g b y) : f b x = f b y :=
  (hf.elim (stable_eqAt b x b y) (fun g hg k => ⟨k, h g hg⟩)).2

private theorem through_arc (hf : Hull P f) {b : β} {x : K → State₂} (hx : Arc x)
    (h : ∀ g, P g → Arc (fun t => g b (x t))) : Arc (fun t => f b (x t)) :=
  (hf.elim (stable_arc b hx) (fun g hg k => ⟨k, h g hg⟩)).2

variable [IntegrationTheory]

private theorem through_trig (hf : Hull P f) {b : β} {x : KV 2 → State₂} (hx : Lifts x)
    (h : ∀ g, P g → Trig (fun ψ => g b (x ψ))) : Trig (fun ψ => f b (x ψ)) := by
  refine trig_iff.mpr ⟨(hf.lifts b).comp hx (fun _ _ => trivial),
    fun ψ k hk => through_eq hf (fun g hg => (h g hg).periodic _ _ hk),
    fun k hk hn => ?_⟩
  let T (g : (β → State₂ → KC)) (_ : Unit) (_ : K) := fourierCoeffZ (fun ψ => g b (x ψ)) k
  have nt : IsNormal T := by
    unfold T
    simp only [fourierCoeffZ_apply, smul_eq_mul]
    exact normal_kernel (k := fun _ _ ψ => waveZ (-k) ψ) (u := fun _ _ => x) unitZ (fun _ => b)
      (fun _ => ((LiftsOn.const _).pairZ LiftsOn.id.snd).wave)
      (fun _ => hx.comp LiftsOn.id.snd (fun _ _ => trivial))
  by_contra hs
  have he : T f = 0 := by
    refine hf.mapElim stable_eq_zero nt (fun g hg _ => funext fun _ => funext fun _ => ?_)
    exact of_not_not fun hm => hs ((h g hg).limited hk hm)
  exact hn (congrFun (congrFun he ()) 0)

variable [ArcTheory] [ElemTheory]

omit [IntegrationTheory] [HullTheory] in
private theorem unwrap {z : K → KV 2} (iw : CartInt l.wind) (hz : Curve z)
    (hm : Set.MapsTo z delta D) (ψ : KV 2) :
    ∃ y, Arc y ∧ ∀ p : KV 2 → KV 2 → KC, Luma.Reg l.wind D p →
      ∀ t ∈ delta, p (z t) (ψ - turn l.wind (z t)) = p (z t) (y t) := by
  by_cases hr : Ring (z 0)
  · let a t := angle (z 0) + sweep (z 0) (z t)
    refine ⟨fun t => ψ - twist l.wind (a t), ?_, fun p h t ht =>
      h.branch iw (hm ht) (polar_next hr.exact (hz.friend ht).close) ψ⟩
    have ha : Arc a := (Arc.const _).add (hol_sweep hr.exact hz.arc
      (fun _ ht => (hz.friend ht).close))
    simp only [twist, div_eq_mul_inv]
    exact (Arc.const _).sub ((ha.mul (.const _)).smul (.const _))
  exact ⟨fun _ => 0, .const _, fun _ h t ht => h.soft (hm ht) (mt (hz.ring_iff ht).mp hr) _⟩

theorem shines_hull (iw : CartInt l.wind) (hc : ∀ Z ∈ D, Shadows (l.mer Z) 0)
    (hf : Hull P f) {b : β} (h : ∀ g, P g → l.Shines D (g b)) : l.Shines D (f b) where
  still hz t u ψ := through_eq hf (fun g hg => (h g hg).still hz t u ψ)
  slow hz u ψ _ ha ma := through_arc hf
    (arc_state (.const _) (fun _ _ => hc _ hz) (.const _) ha ma (.const _))
    (fun g hg => (h g hg).slow hz u ψ ha ma)
  reg u := {
    trig := fun hz => through_trig hf ((LiftsOn.id.sub (.const _)).pair (.const _))
      (fun g hg => ((h g hg).reg u).trig hz)
    soft := fun hz hn ψ => through_eq hf (fun g hg => ((h g hg).reg u).soft hz hn ψ)
    arc := by
      intro z hz hm ψ
      obtain ⟨y, ha, e⟩ := unwrap iw hz hm ψ
      have hx : Arc (fun t => l.state (z t) 0 u (y t)) :=
        arc_state hz.arc (fun _ ht => hc _ (hm ht)) (.const _) (.const _)
          (fun _ _ => mem_disc_self) ha
      refine (through_arc hf (b := b) hx ?_).congr
        (fun t ht => through_eq hf (fun g hg => (e _ ((h g hg).reg u) t ht).symm))
      intro g hg
      have hr := (h g hg).reg u
      exact (hr.arc hz hm ψ).congr (fun t ht => e _ hr t ht)
  }

theorem stable_shines (iw : CartInt l.wind) (hc : ∀ Z ∈ D, Shadows (l.mer Z) 0) :
    Stable (fun f : β → State₂ → KC => Good f ∧ ∀ b, l.Shines D (f b)) :=
  (Hull.stable (P := fun f => ∀ b, l.Shines D (f b))).congr fun _ =>
    ⟨fun hf => ⟨hf.good, fun b => shines_hull iw hc hf (fun _ hg => hg b)⟩,
      fun h => Hull.mem h.2 h.1⟩

end

/-! ## Probes with width and extra spectator -/

local notation "Sky" => Fin 3 → K
local notation "State₃" => Sky × KV 4

def hue (v : Sky) : KV 2 := vec2 (v 0) (v 1)

def addSeat (t : K) (φ : KV 2) : Sky := vec3 (φ 0) (φ 1) t

def raise (t : K) (x : State₂) : State₃ := (addSeat t x.1, x.2)

abbrev raised (t : K) (p : Probe (Fin 2)) : Probe (Fin 3) :=
  ⟨p.scale, fun i => raise t (p.visit i)⟩

inductive ColorTest (w : ℝ) : Probe (Fin 3) → Prop where
| basic {p} (hp : p ∈ iso w) : ColorTest w p
| chroma (t : K) {p} (hp : p ∈ probes l D) : ColorTest w (raised t p)
| tie {u v} (x : KV 4) (h : hue u = hue v) :
    ColorTest w ⟨equalizer, fun i => (cond i u v, x)⟩

abbrev spectrum (w : ℝ) : Weather (Fin 3) := {p | ColorTest l D w p}

theorem iso_subset_spectrum (w) : iso w ⊆ spectrum l D w := fun _ => .basic

theorem spectrum_valid [ArcTheory] [IntegrationTheory] [FourierTheory] (w) :
    Weather.Valid (spectrum l D w) := by
  intro p hp
  cases hp with
  | basic h => exact iso_valid _ _ h
  | chroma _ h => exact probes_valid l D _ h
  | tie => exact equalizer_legal

@[simp] theorem hue_addSeat (t : K) (φ : KV 2) : hue (addSeat t φ) = φ := ext2 rfl rfl

theorem raise_lifts (t) : Lifts (raise t) := by
  refine LiftsOn.pair (.pi (fun i => ?_)) LiftsOn.id.snd
  fin_cases i
  · exact LiftsOn.id.fst.apply 0
  · exact LiftsOn.id.fst.apply 1
  · exact LiftsOn.const t

def lower (x : State₃) : State₂ := (hue x.1, x.2)

theorem lower_lifts : Lifts lower := by
  refine LiftsOn.pair (.pi (fun i => ?_)) LiftsOn.id.snd
  fin_cases i
  · exact LiftsOn.id.fst.apply 0
  · exact LiftsOn.id.fst.apply 1

@[simp] theorem lower_raise (t) (x : State₂) : lower (raise t x) = x := by
  rw [lower, raise, hue_addSeat]

variable {A R : Type} [AddCommGroup A] [Module K A] [Arcs A] [Reps A R]

structure Spectrum (w : ℝ) (f : State₃ → A) : Prop where
  wide : UniformZ w f
  shines (t) : l.Shines D (fun x => f (raise t x))
  tie {u v} : hue u = hue v → ∀ x, f (u,x) = f (v,x)

variable {l D} {w : ℝ}

theorem cue_spectrum {f : State₃ → KC} : Cue (l.spectrum D w) f ↔ Spectrum l D w f := by
  constructor
  · intro h
    exact {
      wide := h.uniform (iso_subset_spectrum ..)
      shines := fun t => ((cue_probes l D).mp
        ⟨h.lifts.comp (raise_lifts _) (fun _ _ => trivial),
          fun p hp => h.passes _ (ColorTest.chroma t hp)⟩).2
      tie := fun k x => equalizer_blue.mp (h.passes _ (ColorTest.tie x k)) }
  intro h
  refine ⟨h.wide.lifts, fun p hp => ?_⟩
  cases hp with
  | basic hp => exact (cue_iso.mpr h.wide).passes p hp
  | chroma t hp =>
    exact ((cue_probes l D).mpr ⟨h.wide.lifts.comp (raise_lifts _) (fun _ _ => trivial),
      h.shines t⟩).passes _ hp
  | tie x k => exact equalizer_blue.mpr (h.tie k x)

section

omit [AddCommGroup A] [Module K A]

theorem uniform_raise {f : State₃ → A} (h : UniformZ w f) (t) :
    UniformZ w (fun x => f (raise t x)) where
  lifts := h.lifts.comp (raise_lifts _) (fun _ _ => trivial)
  hol x := by
    refine (h.hol (raise t x)).comp (.pair (hol_pi_iff.mpr (fun i => ?_)) Hol.id.snd) ?_
    · fin_cases i
      · exact Hol.id.fst.apply 0
      · exact Hol.id.fst.apply 1
      · exact Hol.const t
    · intro y hy
      change High _ _ at hy
      refine High.pair (high_pi_iff.mpr (fun i => ?_)) hy.snd
      fin_cases i
      · exact hy.fst.apply 0
      · exact hy.fst.apply 1
      · show High _ (t - t)
        rw [sub_self]
        exact .zero

theorem uniform_lower {f : State₂ → A} (h : UniformZ w f) :
    UniformZ w (fun x => f (lower x)) where
  lifts := h.lifts.comp lower_lifts (fun _ _ => trivial)
  hol x := by
    refine (h.hol (lower x)).comp (.pair (hol_pi_iff.mpr (fun i => ?_)) Hol.id.snd) ?_
    · fin_cases i
      · exact Hol.id.fst.apply 0
      · exact Hol.id.fst.apply 1
    · intro y hy
      change High _ _ at hy
      refine High.pair (high_pi_iff.mpr (fun i => ?_)) hy.snd
      fin_cases i
      · exact hy.fst.apply 0
      · exact hy.fst.apply 1

end

theorem spectrum_of_lower {f : State₂ → A} (hw : UniformZ w f) (hf : l.Shines D f) :
    Spectrum l D w (fun x => f (lower x)) where
  wide := uniform_lower hw
  shines t := by simpa
  tie h x := by simp [lower, h]

namespace Spectrum

variable {f g : State₃ → A}

theorem recover (hf : Spectrum l D w f) (t) (x : State₃) :
    f (raise t (lower x)) = f x :=
  hf.tie (hue_addSeat ..) _

theorem mono (hf : Spectrum l D w f) {r : ℝ} (hr : w ≤ r) :
    Spectrum l D r f where
  wide := ⟨hf.wide.lifts, fun _ => (hf.wide.hol _).mono (fun _ h => High.mono h hr)⟩
  shines := hf.shines
  tie := hf.tie

theorem restrict (hf : Spectrum l D w f) {D' : Set (KV 2)} (h : D' ⊆ D) :
    Spectrum l D' w f where
  wide := hf.wide
  shines t := (hf.shines t).mono h
  tie := hf.tie

theorem zero : Spectrum l D w (fun _ => (0 : A)) :=
  ⟨⟨.const _, fun _ => .const _⟩, fun _ => .zero, fun _ _ => rfl⟩

theorem const [FourierTheory] (a : A) : Spectrum l D w (fun _ => a) :=
  ⟨⟨.const _, fun _ => .const _⟩, fun _ => .const a, fun _ _ => rfl⟩

theorem pi {ι : Type} [Finite ι]
    {A R : ι → Type} [∀ i, AddCommGroup (A i)] [∀ i, Module K (A i)] [∀ i, Arcs (A i)]
    [∀ i, Reps (A i) (R i)]
    {f : State₃ → ∀ i, A i} (h : ∀ i, Spectrum l D w (fun x => f x i)) :
    Spectrum l D w f where
  wide := ⟨.pi (fun i => (h i).wide.lifts), fun x => hol_pi_iff.mpr (fun i => (h i).wide.hol x)⟩
  shines t := .pi fun i => (h i).shines t
  tie k x := funext (fun i => (h i).tie k x)

variable {B S : Type} [AddCommGroup B] [Module K B] [Arcs B] [Reps B S]

theorem pair {g : State₃ → B} (hf : Spectrum l D w f) (hg : Spectrum l D w g) :
    Spectrum l D w (fun x => (f x, g x)) where
  wide := ⟨hf.wide.lifts.pair hg.wide.lifts, fun x => (hf.wide.hol x).pair (hg.wide.hol x)⟩
  shines t := (hf.shines t).pair (hg.shines t)
  tie k x := congrArg₂ _ (hf.tie k x) (hg.tie k x)

variable [Prices A] [Cart A] [AddCommGroup R] [Module ℝ R] [RepsCart A R]
variable [Prices B] [Cart B] [AddCommGroup S] [Module ℝ S] [RepsCart B S]

theorem linear (hf : Spectrum l D w f) (L : A →ₗ[K] B) : Spectrum l D w (fun x => L (f x)) where
  wide := ⟨hf.wide.lifts.linear L, fun x => (hf.wide.hol x).linear L⟩
  shines t := (hf.shines t).linear L
  tie k x := congrArg L (hf.tie k x)

theorem of_coord (h : ∀ i, Spectrum l D w (fun x => Cart.coord (f x) i)) :
    Spectrum l D w f := by
  simpa using (pi h).linear Cart.coord.symm.toLinearMap

theorem via_kc (h : ∀ L : A →ₗ[K] KC, Spectrum l D w (fun x => L (f x))) :
    Spectrum l D w f := by
  refine of_coord (fun i => ?_)
  simpa using
    (h ((Algebra.linearMap K KC).comp ((LinearMap.proj i).comp Cart.coord.toLinearMap))).linear KC.reₗ

theorem add (hf : Spectrum l D w f) (hg : Spectrum l D w g) :
    Spectrum l D w (fun x => f x + g x) :=
  (hf.pair hg).linear (LinearMap.fst .. + LinearMap.snd ..)

theorem sub (hf : Spectrum l D w f) (hg : Spectrum l D w g) :
    Spectrum l D w (fun x => f x - g x) :=
  (hf.pair hg).linear (LinearMap.fst .. - LinearMap.snd ..)

theorem neg (hf : Spectrum l D w f) : Spectrum l D w (fun x => -f x) :=
  hf.linear (-LinearMap.id)

theorem sum {ι : Type*} {V : Finset ι} {f : ι → State₃ → A}
    (h : ∀ i ∈ V, Spectrum l D w (f i)) :
    Spectrum l D w (fun x => ∑ i ∈ V, f i x) := by
  classical
  induction V using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact .zero
  | @insert i V hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self ..)).add (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

variable {C T : Type} [AddCommGroup C] [Module K C] [Arcs C] [Reps C T]
variable [Prices C] [Cart C] [AddCommGroup T] [Module ℝ T] [RepsCart C T]

variable [ArcTheory] [FourierTheory]

theorem bilinear {g : State₃ → B} (hf : Spectrum l D w f) (hg : Spectrum l D w g)
    (L : A →ₗ[K] B →ₗ[K] C) :
    Spectrum l D w (fun x => L (f x) (g x)) where
  wide :=
    ⟨(Hol.id.fst.bilinear Hol.id.snd L).lifts_univ.comp (hf.pair hg).wide.lifts
      (fun _ _ => trivial), fun x => (hf.wide.hol x).bilinear (hg.wide.hol x) L⟩
  shines t := (hf.shines t).bilinear (hg.shines t) L
  tie k x := congrArg₂ (fun a b => L a b) (hf.tie k x) (hg.tie k x)

theorem smul {s : State₃ → K} (hs : Spectrum l D w s) (hf : Spectrum l D w f) :
    Spectrum l D w (fun x => s x • f x) := hs.bilinear hf (LinearMap.lsmul K A)

theorem mul {f g : State₃ → K} (hf : Spectrum l D w f) (hg : Spectrum l D w g) :
    Spectrum l D w (fun x => f x * g x) := hf.smul hg

theorem cmul {f g : State₃ → KC} (hf : Spectrum l D w f) (hg : Spectrum l D w g) :
    Spectrum l D w (fun x => f x * g x) := hf.bilinear hg (LinearMap.mul K KC)

omit [AddCommGroup R] [Module ℝ R] [RepsCart A R] in
theorem shift [AxK.Theory] [ElemTheory] (hf : Spectrum l D w f) (h : l.Ready D w)
    {x : KV 4} (hx : High w x) :
    Spectrum l D w (fun p => f (p.1, p.2+x)) where
  wide := {
    lifts := hf.wide.lifts.comp (LiftsOn.id.fst.pair (LiftsOn.id.snd.add (.const _)))
      (fun _ _ => trivial)
    hol := fun p => (hf.wide.hol p).comp (Hol.id.fst.pair (Hol.id.snd.add (.const _)))
      (fun q k => by
        change High _ _ at k
        exact k.fst.pair (disc_subset k.snd (add_mem_disc hx))) }
  shines t := (hf.shines t).shift h (fun _ _ _ _ => (uniform_raise hf.wide t).hol _) hx
  tie k _ := hf.tie k _

open Filter

omit [AddCommGroup R] [Module ℝ R] [RepsCart A R] in
theorem lim [IntegrationTheory] {ι : Type} {F : Filter ι} [F.NeBot] [F.IsCountablyGenerated]
    {f : ι → State₃ → A}
    (hf : ∀ᶠ i in F, Spectrum l D w (f i)) (hl : Lifts g)
    (hc : ∀ x, LimZ F (fun i => f i x) (g x)) :
    Spectrum l D w g where
  wide := ⟨hl, fun x _ ha ma => arc_of_limZ (hf.mono fun _ h => h.wide.hol x ha ma)
    (fun _ _ => hc _)⟩
  shines t := .of_limZ (hf.mono fun _ h => h.shines t) (fun _ _ _ _ _ => hc _)
  tie k x := (hc _).uniq ((hc _).congr (hf.mono fun _ h => (h.tie k x).symm))

theorem post [IntegrationTheory] (hf : Spectrum l D w f)
    {a : A} {r : ℝ} {G : A → B}
    (hg : Hol G (disc r a)) (m : ∀ x, f x ∈ disc r a) :
    Spectrum l D w (fun x => G (f x)) where
  wide := ⟨hg.lifts_disc.comp hf.wide.lifts (fun _ _ => m _),
    fun x => hg.comp (hf.wide.hol x) (fun _ _ => m _)⟩
  shines t := shines_of_glows ((hf.shines t).glows.post hg (fun _ _ _ _ => m _))
    (fun _ hz _ _ _ => congrArg G ((hf.shines t).still hz _ _ _))
  tie k x := congrArg G (hf.tie k x)

end Spectrum

section

open Hull

variable [HullTheory] [ArcTheory] [ElemTheory] [IntegrationTheory] {β : Type}

theorem stable_spectrum (h : l.Ready D w) :
    Stable (fun f : β → State₃ → KC => ∀ b, Spectrum l D w (f b)) := by
  refine (Hull.stable (P := fun f => ∀ b, Spectrum l D w (f b))).congr fun f => ⟨?_,
    fun k => Hull.mem k (fun b => (k b).wide.lifts)⟩
  intro hf b
  exact {
    wide := hf.elim (stable_uniform w) (fun _ k _ i => (k i).wide) b
    shines := fun t => (hf.mapElim (stable_shines h.integral (fun _ => h.mer))
      (normal_pull id (fun _ => raise_lifts t))
      (fun _ k _ => ⟨fun i => (uniform_raise (k i).wide t).lifts, fun i => (k i).shines t⟩)).2 b
    tie := fun k x => (hf.elim (stable_eqAt b _ b _) (fun _ p g => ⟨g, (p b).tie k x⟩)).2 }

end

namespace Spectrum

variable [Prices A] [Cart A]

variable [ArcTheory] [IntegrationTheory] [FourierTheory]

/-- Composition rule at occurrence scale `p`. A smallness assumption
is needed for spectator variation; for example exponentiating a phase
with order-one coupled oscillations could destroy ordinary lattice spectrum. -/
theorem local_post {B S : Type} [AddCommGroup B] [Module K B] [Arcs B] [Prices B] [Cart B]
    [Reps B S] {f : State₃ → A} {G : A → B} {p : ℝ}
    (hf : Spectrum l D w f) (pf : ∀ x, Price p (f x))
    (small : ∀ Z ∈ D, ∀ u v v', f (v, l.X Z 0 u) ∈ disc p (f (v', l.X Z 0 u)))
    (hl : LiftsOn G (Set.range f)) (ha : ∀ x, Hol G (disc p (f x))) :
    Spectrum l D w (fun x => G (f x)) := by
  have arc (x : K → State₃) (h : Arc (fun t => f (x t))) : Arc (fun t => G (f (x t))) :=
    ha (x 0) h (fun _ hi => h.high_sub_zero (fun _ _ => (pf _).sub (pf _)) hi)
  exact {
    wide := ⟨hl.comp hf.wide.lifts (fun _ _ => Set.mem_range_self _),
      fun x a aa ma => arc a (hf.wide.hol x aa ma)⟩
    tie := fun k x => congrArg G (hf.tie k x)
    shines := fun t => {
      still := fun hz _ _ _ => congrArg G ((hf.shines t).still hz _ _ _)
      slow := fun hz u ψ _ aa ma => arc _ ((hf.shines t).slow hz u ψ aa ma)
      reg := fun u => {
        trig := fun {Z} hz => (((hf.shines t).reg u).trig hz).post (ha (0, l.X Z 0 u))
          (fun _ => small _ hz u _ _)
        soft := fun hz hn ψ => congrArg G (((hf.shines t).reg u).soft hz hn ψ)
        arc := fun h hm ψ => arc _ (((hf.shines t).reg u).arc h hm ψ) } } }

theorem phase [ElemTheory] {f : KV 4 → K}
    (hf : Spectrum l D w (fun x => f x.2))
    (pf : ∀ x, Price 0 (f x)) {ξ : K} (hξ : Price 0 ξ) :
    Spectrum l D w (fun x => KC.phase (ξ * f x.2)) := by
  have h := (Spectrum.const ξ).mul hf
  exact h.local_post (p:=0) (fun _ => by simpa using hξ.mul (pf _))
    (fun _ _ _ _ _ => mem_disc_self) LiftsOn.id.phase (fun _ => hol_phase _)

end Spectrum

/-! ## Differentiation -/

@[simp] theorem hue_add (φ ψ : Sky) : hue (φ + ψ) = hue φ + hue ψ :=
  ext2 rfl rfl

theorem addSeat_plus (ψ : KV 2) (t : K) (v : Sky) :
    addSeat t ψ + v = addSeat (t + v 2) (ψ + hue v) :=
  by funext i; fin_cases i <;> rfl

namespace Spectrum

variable [FourierTheory] {f : State₃ → A}

theorem translate (hf : Spectrum l D w f) (v : Sky) :
    Spectrum l D w (fun p => f (p.1+v,p.2)) where
  tie h x := hf.tie (by simp [h]) x
  wide := {
    lifts := hf.wide.lifts.comp ((LiftsOn.id.fst.add (.const _)).pair LiftsOn.id.snd)
      (fun _ _ => trivial)
    hol := fun x => (hf.wide.hol (x.1+v,x.2)).comp ((Hol.id.fst.add (.const _)).pair Hol.id.snd)
      (fun y hy => by
        change High _ _ at hy
        change High _ ((_,_) - (_,_))
        rw [Prod.mk_sub_mk, add_sub_add_right_eq_sub]
        exact hy) }
  shines t := shines_of_glows ({
    reg := fun u => ((hf.shines (t+v 2)).reg u).translate (hue v)
    slow := fun hz u ψ => (hf.shines (t+v 2)).slow hz u (ψ+hue v)
  } : Glows _ _ (fun Z u ψ => f (raise (t+v 2) (l.state Z 0 u (ψ+hue v)))))
    (fun _ hz s u ψ => by
      refine Eq.trans ?_ ((hf.shines (t+v 2)).still hz s u (ψ+hue v))
      simp [profile, raise, state, addSeat_plus, add_sub_right_comm])

variable [ArcTheory] [HullTheory] [IntegrationTheory] [ElemTheory] [AxK.Theory]
open Filter

private theorem dif_kc {f : State₃ → KC}
    (hf : Spectrum l D w f) (h : l.Ready D w) (v : State₃) :
    Spectrum l D w (fun x => difZ f x v) := by
  refine Spectrum.lim ?_ ?_ (fun x => ((show HolAt f x from ⟨_,hf.wide.hol x⟩).hasDifZ v).limZ)
  · obtain ⟨p,hp⟩ := exists_price v.2
    filter_upwards [show disc (w-p) 0 ∈ puncturedZ (0 : K)
      from mem_inf_of_left (disc_mem_nhdsZ _)] with t ht
    have ht : High (w-p) t := by simpa using (show High _ _ from ht)
    have hx : High w (t • v.2) := by simpa using ht.smul_price hp
    exact (Spectrum.const t⁻¹).smul (((hf.translate (t • v.1)).shift h hx).sub hf)
  exact ((stable_spectrum h (β:=Unit)).normalOn_difZ v
    (fun _ hh _ => (hh _).wide)).good (f:=fun _ => f) (fun _ => hf) ()

variable [Prices A] [Cart A] [AddCommGroup R] [Module ℝ R] [RepsCart A R]

theorem dif (hf : Spectrum l D w f) (h : l.Ready D w) (v : State₃) :
    Spectrum l D w (fun x => difZ f x v) := by
  refine via_kc (fun L => ?_)
  have e : ∀x, difZ (fun x => L (f x)) x v = L (difZ f x v) :=
    fun x => HolAt.difZ_linear ⟨_,hf.wide.hol x⟩ L v
  exact funext e ▸ (hf.linear L).dif_kc h v

theorem dif_spacetime (hf : Spectrum l D w f) (h : l.Ready D w) (v : KV 4) :
    Spectrum l D w (fun p => difZ (fun y => f (p.1, y)) p.2 v) := by
  have e : ∀p, difZ f p (0,v) = difZ (fun y => f (p.1, y)) p.2 v := by
    rintro ⟨x,y⟩
    have k : HasDifZ f (x,y) (0,v) = HasDifZ (fun y => f (x,y)) y v := by
      funext
      simp [HasDifZ]
    rw [difZ, difZ, k]
  exact funext e ▸ hf.dif h _

end Spectrum

/-! ## Entries and matrices -/

namespace Spectrum
open scoped Matrix ComplexConjugate
variable [Prices A] [Cart A] [AddCommGroup R] [Module ℝ R] [RepsCart A R]

theorem apply {ι : Type} [Finite ι] {f : State₃ → ι → A}
    (h : Spectrum l D w f) (i : ι) : Spectrum l D w (fun x => f x i) :=
  h.linear (LinearMap.proj i)

theorem ofK {f : State₃ → K}
    (h : Spectrum l D w f) : Spectrum l D w (fun x => (f x : KC)) :=
  h.linear (Algebra.linearMap K KC)

theorem re {f : State₃ → KC}
    (h : Spectrum l D w f) : Spectrum l D w (fun x => (f x).re) :=
  h.linear KC.reₗ

theorem im {f : State₃ → KC}
    (h : Spectrum l D w f) : Spectrum l D w (fun x => (f x).im) :=
  h.linear KC.imₗ

theorem conjKC {f : State₃ → KC}
    (h : Spectrum l D w f) : Spectrum l D w (fun x => conj (f x)) :=
  h.linear (starLinearEquiv K (A := KC)).toLinearMap

section
variable {m n : Type} [Finite m] [Finite n] {f : State₃ → Matrix m n A}

theorem matrix (h : ∀ i j, Spectrum l D w (fun x => f x i j)) : Spectrum l D w f :=
  (pi (fun i => pi (h i))).linear (Matrix.ofLinearEquiv K).toLinearMap

theorem entry (h : Spectrum l D w f) (i j) : Spectrum l D w (fun x => f x i j) :=
  h.linear (Matrix.entryLinearMap K A i j)

theorem transpose (h : Spectrum l D w f) : Spectrum l D w (fun x => (f x)ᵀ) :=
  matrix (fun i j => h.entry j i)

end

variable [ArcTheory] [FourierTheory]

section
variable {B S : Type} [CommRing B] [Algebra K B] [Prices B] [Arcs B] [Cart B]
variable [Reps B S] [AddCommGroup S] [Module ℝ S] [RepsCart B S]
variable {m n r : Type} [Fintype n]

theorem matMul [Finite m] [Finite r] {f : State₃ → Matrix m n B} {g : State₃ → Matrix n r B}
    (hf : Spectrum l D w f) (hg : Spectrum l D w g) :
    Spectrum l D w (fun x => f x * g x) :=
  matrix (fun i j => sum fun k _ => (hf.entry i k).bilinear (hg.entry k j) (LinearMap.mul K B))

theorem mulVec [Finite m] {f : State₃ → Matrix m n B} {g : State₃ → n → B}
    (hf : Spectrum l D w f) (hg : Spectrum l D w g) :
    Spectrum l D w (fun x => f x *ᵥ g x) :=
  hf.bilinear hg (Matrix.mulVecBilin K K)

theorem prod {ι : Type*} {v : Finset ι} {f : ι → State₃ → B}
    (h : ∀ i ∈ v, Spectrum l D w (f i)) : Spectrum l D w (fun x => ∏ i ∈ v, f i x) := by
  classical
  induction v using Finset.induction_on with
  | empty => simp only [Finset.prod_empty]; exact .const _
  | @insert i v hi ih =>
    simp only [Finset.prod_insert hi]
    exact (h i (Finset.mem_insert_self ..)).bilinear
      (ih fun j hj => h j (Finset.mem_insert_of_mem hj)) (LinearMap.mul K B)

theorem det [DecidableEq n] {f : State₃ → Matrix n n B} (hf : Spectrum l D w f) :
    Spectrum l D w (fun x => (f x).det) := by
  simp only [Matrix.det_apply']
  exact sum fun _ _ => (Spectrum.const _).bilinear
    (prod fun _ _ => hf.entry ..) (LinearMap.mul K B)

end

end Spectrum

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.Lamp
