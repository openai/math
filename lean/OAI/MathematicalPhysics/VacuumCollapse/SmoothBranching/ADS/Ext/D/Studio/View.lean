module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.Studio.Era
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Score.Core
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.KHullTheory
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.Studio.Sync
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Lucid.Scope
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseLift
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseArcBasic

/-!
# Optics for the studio

Optical laws in the WKB station calculation (ADS D). The effective Hamiltonian,
its angular grammar, and its compatibility with programs and prices. A
`View` adds to a studio:

* a common family of backdrop fields (angular coefficients),
* averaging devices.

As with studio vacuum calculations, qualitative claims about the angular
field can be tested on any appropriate tape. In particular the *thin*
Hamiltonian is produced with no angular-decorated coefficients except
at the root, where the calculation tensors with backdrop fields; this
factors through `Color` below. Importantly, though these claims concern the
surrogate, the algorithms produce a full Hamiltonian as well and price
their difference.

Compare studio mint/pricing for details on the surrogate. We implement
a simple surrogate here: it's enough to keep through marker-count 1,
unlike in the vacuum equation where the *whole bare term* must be
reinserted.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.Studio

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open ZoomCalc Avg Lucid
open Raw (PriceOn)
open OpticK (Phase)
open scoped Classical ComplexConjugate

variable [Zoom] [Request] [Design] [Forecast]
variable {σ β ρ : Type}

/-- The momentum domain used throughout the studio calculation.
No spacetime restriction. -/
def rim (y : Year) : Port :=
  {z | Price (-(y.x * c 70)) z.2 ∧ Low (y.x * c 70) z.2}

theorem wide_rim (y : Year) : Wide (y.x * c 70) (rim y) := by
  have p : 0 ≤ y.x * c 70 := mul_nonneg y.pos.le (Nat.cast_nonneg _)
  intro z hz w hw
  have h : High (y.x * c 70) (w.2 - z.2) := (mem_disc.mp hw).snd
  exact ⟨(add_sub_cancel z.2 w.2) ▸ hz.1.add (h.price.mono (neg_le_self p)),
    (add_sub_cancel z.2 w.2) ▸ hz.2.add h⟩

structure View (s : Studio) where
  back : Set (Sky → OH)
  rig : Sky → Avg.Rig s.tune.key

namespace View

variable {s : Studio} (v : s.View)

section
variable [Finite σ] (t : s.Take σ)

/-- Effective Hamiltonian. -/
def ham : Series (s.Tag σ) OH :=
  ⟨fun d => freeze ((v.rig t.sky).cut (Score.principal (t := s.tune) t.h) Set.univ d) 0⟩

/-- Full evaluation. -/
def H : OH :=
  (v.ham t).eval s.cap

/-- Surrogate. -/
def H1 : OH :=
  ∑ d ∈ (MI.cap s.cap).filter s.Keep, v.ham t d

end

/-! ## Angular grammar -/

section
variable (y : Year) (π : Seat β ρ → Sky) (P : Strip β ρ → Prop)

/-- Angular collage atom: a backdrop times a tape field. -/
def Atom (w : Backdrop β ρ) : Prop :=
  ∃ b ∈ v.back, ∃ f, P f ∧
    w = fun i z => b (π (i, z.1)) z.2 * f i (z.1, z.2.1)

/-- Collage on the domain. -/
def Color (w : Seat β ρ → OH) : Prop :=
  Shade (fun _ => over (rim y)) (Hull (v.Atom π P)) (fun i z => w (i, z.1) z.2)

namespace Color

variable {v y π P} {P' : Strip β ρ → Prop} {f g : Seat β ρ → OH}

theorem bound (hf : v.Color y π P f) :
    ∃ p, ∀ i, PriceOn (rim y) p (f i) := by
  obtain ⟨p,h⟩ := Shade.bound hf
  exact ⟨_, fun i z hz => h i.1 (i.2,z) hz⟩

theorem approx (hf : v.Color y π P f) (p : ℝ) :
    ∃ b, Hull (v.Atom π P) b ∧ ∀ i, PriceOn (rim y) p (f i - Backdrop.slice b i) := by
  obtain ⟨b,hb,h⟩ := Shade.approx hf p
  exact ⟨_, hb, fun i z hz => h i.1 (i.2,z) hz⟩

theorem mono (hf : v.Color y π P f) (h : ∀ g, P g → P' g) :
    v.Color y π P' f :=
  Shade.mono hf (fun _ hw =>
    hw.mono fun _ ⟨b,hb,g,hg,r⟩ => ⟨b,hb,g,h g hg,r⟩)

theorem congr (hf : v.Color y π P f) (e : ∀ i, Set.EqOn (f i) (g i) (rim y)) :
    v.Color y π P g :=
  Shade.congr hf fun _ _ hz => e _ hz

theorem zero : v.Color y π P 0 :=
  Shade.of_mem (p := 0) Hull.zero (fun _ => .zero)

theorem add (hf : v.Color y π P f) (hg : v.Color y π P g) :
    v.Color y π P (f + g) :=
  Shade.add hf hg (fun _ _ => Hull.add)

theorem smul (hf : v.Color y π P f) (r : KC) :
    v.Color y π P (r • f) := by
  obtain ⟨q,hq⟩ := exists_price r
  obtain ⟨t,ht⟩ := hf.bound
  refine ⟨⟨q+t, fun _ _ hz => hq.mul (ht _ _ hz)⟩, fun p => ?_⟩
  obtain ⟨b,hb,h⟩ := Shade.approx hf (p - q)
  refine ⟨r • b, hb.smul _, fun i z hz => ?_⟩
  change Price _ (r * _ - r * _)
  rw [← mul_sub, ← add_sub_cancel q p]
  exact hq.mul (h i z hz)

theorem neg (hf : v.Color y π P f) : v.Color y π P (-f) := by
  simpa only [neg_smul, one_smul] using hf.smul (-1)

theorem sub (hf : v.Color y π P f) (hg : v.Color y π P g) :
    v.Color y π P (f - g) :=
  (sub_eq_add_neg f g).symm ▸ hf.add hg.neg

theorem sum {ι : Type*} {l : Finset ι} {F : ι → Seat β ρ → OH}
    (h : ∀ i ∈ l, v.Color y π P (F i)) : v.Color y π P (∑ i ∈ l, F i) := by
  induction l using Finset.induction_on with
  | empty => rw [Finset.sum_empty]; exact zero
  | insert i l hi ih =>
    rw [Finset.sum_insert hi]
    exact add (h i (Finset.mem_insert_self ..)) (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

end Color
end

/-! ## Comparison with optical grammars

Here we connect colors with the clocked `Lucid.tint`. We can go
through full closed hulls: the simpler tensor expression for colors
benefits from freezing clocks by a normal map, and in the reverse
direction by insertion of silent clocks. The latter lets us
reuse the test criteria for tint. -/

def film (π : Seat β ρ → Sky) : Ether β ρ :=
  fun c => ∃ b ∈ v.back, c = fun i z => b (π (i, z.1)) z.2

namespace Color

variable {v} [Finite ρ] {π : Seat β ρ → Sky} {P : Strip β ρ → Prop}
variable {y : Year} {f : Seat β ρ → OH}
variable [HullTheory]

section
variable {α : Type} {ι : α → Type} [Finite α] [∀ a, Finite (ι a)]

theorem of_tint {A : Ether β ρ} {P' : DSL.Sheet β ι ρ → Prop} {w : Seat β ρ → GO ι}
    (hw : tint A P' (fun _ => rim y) w) (θ : Clocks ι)
    (ha : ∀ c, A c → v.film π c)
    (hp : ∀ g, P' g → P (fun b z => g b (θ,z))) :
    v.Color y π P (fun i => freeze (w i) θ) := by
  obtain ⟨p,hp0⟩ := hw.bound
  refine ⟨⟨p, fun i z hz => hp0 (i,z.1) (x := (θ,z.2)) hz⟩, fun q => ?_⟩
  obtain ⟨k,hk,hq⟩ := Shade.approx hw q
  refine ⟨fun i z => k i (θ,z), ?_, fun i z hz => hq i (θ,z) hz⟩
  have n : Hull.IsNormal (fun m : Vista β ι ρ => fun i z => m i (θ,z)) :=
    Hull.normal_pull id (u := fun _ z => (θ,z)) (fun _ => .pair (.const θ) .id)
  refine Hull.map hk n (fun m hm hgood => Hull.mem ?_ (n.good hgood))
  obtain ⟨c,g,hc,hg,rfl⟩ := hm
  obtain ⟨b,hb,rfl⟩ := ha _ hc
  exact ⟨b,hb,_,hp _ hg,rfl⟩

theorem tint_of (hf : v.Color y π P f) :
    tint (v.film π) (fun g : DSL.Sheet β ι ρ => ∃ p, P p ∧ g = fun i z => p i z.2)
        (fun _ => rim y) (fun i => inert (f i)) := by
  obtain ⟨p,hp⟩ := Shade.bound hf
  refine ⟨⟨p, fun i z hz => hp i z.2 hz⟩, fun q => ?_⟩
  obtain ⟨k,hk,hq⟩ := Shade.approx hf q
  refine ⟨fun i z => k i z.2, ?_, fun i z hz => hq i z.2 hz⟩
  have n : Hull.IsNormal (fun m : Backdrop β ρ => (fun i z => m i z.2 : Vista β ι ρ)) :=
    Hull.normal_pull id (u := fun _ => Prod.snd) (fun _ => LiftsOn.id.snd)
  refine Hull.map hk n (fun m hm hg => Hull.mem ?_ (n.good hg))
  obtain ⟨b,hb,p,hp,rfl⟩ := hm
  exact ⟨_, _, ⟨b,hb,rfl⟩, ⟨p,hp,rfl⟩, rfl⟩

end

variable [LucidTheory]

theorem lifts (hf : v.Color y π P f) (i : β) :
    LiftsOn (fun z : Screen ρ => f (i,z.1) z.2) (over (rim y)) := by
  have h := hf.tint_of (ι := s.tune.key) |>.lifts i
  exact h.comp (.pair (.const 0) .id) (fun _ hz => hz)

/-- Analyticity test, including spectator variables. -/
theorem arc (hf : v.Color y π P f) (i : β) {u : K → Screen ρ}
    (hu : Arc u) (hm : Set.MapsTo u delta (over (rim y)))
    (back : ∀ b ∈ v.back, Arc (fun t => b (π (i,(u t).1)) (u t).2))
    (tape : ∀ g, P g → Arc (fun t => g i ((u t).1,(u t).2.1))) :
    Arc (fun t => f (i,(u t).1) (u t).2) :=
  hf.tint_of (ι := s.tune.key) |>.arc (b := i) (.pair (.const 0) hu) (fun _ ht => hm ht)
    (by rintro _ ⟨b,hb,rfl⟩; exact back b hb)
    (by rintro _ ⟨g,hg,rfl⟩; exact tape g hg)

theorem zeroAt (hf : v.Color y π P f) {i : Seat β ρ} {z : Phase 4}
    (hz : z ∈ rim y) (h : ∀ g, P g → g i.1 (i.2,z.1) = 0) :
    f i z = 0 :=
  hf.tint_of (ι := s.tune.key) |>.zeroAt (b := i) (θ := 0) hz
    (by rintro _ ⟨g,hg,rfl⟩; exact h g hg)

theorem eqAt (hf : v.Color y π P f) {i j : Seat β ρ} {z z' : Phase 4}
    (hz : z ∈ rim y) (hz' : z' ∈ rim y)
    (back : ∀ b ∈ v.back, b (π i) z = b (π j) z')
    (tape : ∀ g, P g → g i.1 (i.2,z.1) = g j.1 (j.2,z'.1)) :
    f i z = f j z' :=
  hf.tint_of (ι := s.tune.key) |>.eqAt (b := i) (b' := j) (θ := 0) (θ' := 0) hz hz'
    (by rintro _ ⟨b,hb,rfl⟩; exact back b hb)
    (by rintro _ ⟨g,hg,rfl⟩; exact tape g hg)

omit [LucidTheory] in
/-- Demodulation test. Neither path nor modulation need be analytic. -/
theorem arc_mul [ScopeTheory] (hf : v.Color y π P f) (i : β) {u : K → Screen ρ} {m : K → KC}
    (hm : Set.MapsTo u delta (over (rim y)))
    (back : ∀ b ∈ v.back, Arc (fun t => b (π (i,(u t).1)) (u t).2))
    (tape : ∀ g, P g → Arc (fun t => m t * g i ((u t).1,(u t).2.1))) :
    Arc (fun t => m t * f (i,(u t).1) (u t).2) :=
  hf.tint_of (ι := s.tune.key) |>.arc_mul (b := i) (u := fun t => (0,u t)) (m := m)
    (fun _ ht => hm ht)
    (by rintro _ ⟨b,hb,rfl⟩; exact back b hb)
    (by rintro _ ⟨g,hg,rfl⟩; exact tape g hg)

omit [LucidTheory] in
/-- Variant of `Color.arc` without any analyticity requirement on the path. -/
theorem arc_any [ScopeTheory] (hf : v.Color y π P f) (i : β) {u : K → Screen ρ}
    (hm : Set.MapsTo u delta (over (rim y)))
    (back : ∀ b ∈ v.back, Arc (fun t => b (π (i,(u t).1)) (u t).2))
    (tape : ∀ g, P g → Arc (fun t => g i ((u t).1,(u t).2.1))) :
    Arc (fun t => f (i,(u t).1) (u t).2) := by
  simpa only [one_mul] using hf.arc_mul (m := fun _ => 1) i hm back (by simp only [one_mul]; exact tape)

end Color

/-! ## Certification -/

variable (y : Year) (j k : Year.Rank)

/-- Well with spectators. -/
def WideShow (r : ℝ) (f : Seat β ρ → OH) : Prop :=
  ∀ b, Well r (over (rim y)) (fun z : Screen ρ => f (b,z.1) z.2)

/-- Optical counterpart of `Studio.Fancy`. -/
structure Flashy (drive rich : Set s.Stamp) : Prop extends s.Fancy y k drive rich where
  flesh_ham {a g f} : (s.single a g f).Fine →
    ∀ {d}, d.size ≤ s.cap → ∀ {z}, z ∈ rim y →
      v.ham (s.single a g f) d z ≠ 0 → s.Flesh drive rich d

/-- Positive homogeneity of degree two. -/
def Euler (h : OH) : Prop :=
  ∀ {c : K}, 0 < c → ∀ {x p}, (x,p) ∈ rim y → (x,c•p) ∈ rim y →
    h (x,c•p) = (c^2) • h (x,p)

/-- Optical laws for a studio. -/
structure Halo (drive : Set s.Stamp) : Prop extends s.Mint y j drive where
  back_uniform : ∃ w, ∀ b ∈ v.back, UniformZ w (Function.uncurry b)
  backdrop : ∀ b ∈ v.back, Well (y.x * c 72) (over (rim y)) (Function.uncurry b)

  head_ham {σ : Type} [Finite σ] {t : s.Take σ} :
    t.Fine → Set.EqOn (v.ham t 0) (Score.Q (s.venue t.sky)) (rim y)
  joint_ham {σ β ρ : Type} [Finite σ] [Finite ρ] {r : s.Scene σ β ρ} :
    r.Fine → Mild (fun i => (r i).sky) →
      ∀ {d}, d.size ≤ s.cap → WideShow y (y.x * c 195) (fun i => v.ham (r i) d)
  color {σ β ρ : Type} [Finite σ] [Finite ρ] {π} {P} {r : s.Scene σ β ρ} :
    s.Deck π P → r.Script π P →
      ∀ {d}, d ∈ s.thin σ → v.Color y π (P d) (fun i => v.ham (r i) d)

  pair_ham {σ : Type} [Finite σ] {t t' : s.Take σ} :
    t.Fine → t'.Fine → t.Pair t' →
      ∀ {d}, d.size ≤ s.cap → ∀ {z}, z ∈ rim y →
        conj (v.ham t d z) = v.ham t' (s.flip d) z
  euler_ham {σ : Type} [Finite σ] {t : s.Take σ} :
    t.Fine → ∀ {d}, d.size ≤ s.cap → Euler y (v.ham t d)

  flashy : v.Flashy y j drive s.txn
  price_ham {σ : Type} [Finite σ] {t : s.Take σ} {p} :
    t.Fine → t.Paid p →
      ∀ {d}, d.size ≤ s.cap → d ≠ 0 → PriceOn (rim y) (p d) (v.ham t d)
  lip_ham {σ : Type} [Finite σ] {t t' : s.Take σ} {p e} :
    t.Fine → t'.Fine → t.Paid p → t'.Paid p → t.Shift t' p e →
      ∀ {d}, d.size ≤ s.cap → PriceOn (rim y) (p d + e) (v.ham t d - v.ham t' d)
  H_price {σ : Type} [Finite σ] {t : s.Take σ} :
    t.Fine → t.Warm y → s.Symm t.g →
      PriceOn (rim y) (gain y j) (v.H t - Score.Q t.g0)

/-! ## Width and angular transmission -/

variable {y j k}

theorem WideShow.sum {I : Type*} {l : Finset I} {F : I → Seat β ρ → OH} {r : ℝ}
    (h : ∀ i ∈ l, WideShow y r (F i)) :
    WideShow y r (fun b => ∑ i ∈ l, F i b) := by
  intro b
  simp only [Finset.sum_apply]
  exact {
    lifts := .sum (fun i hi => (h i hi b).lifts)
    hol := fun z hz => .sum (fun i hi => (h i hi b).hol z hz)
  }

theorem WideShow.seat {r : ℝ} {f : Seat β ρ → OH} (h : WideShow y r f)
    (i : Seat β ρ) :
    Well r (rim y) (f i) where
  lifts := (h i.1).lifts.comp (.pair (.const i.2) .id) (fun _ hz => hz)
  hol z hz :=
    ((h i.1).hol (i.2,z) hz).comp (.pair (.const i.2) .id) (by
      rw [disc_prod r (i.2,z)]
      exact fun _ hz => ⟨mem_disc_self, hz⟩)

section

variable {v}
variable [Finite ρ] {π : Seat β ρ → Sky}

omit [Request] [Design] [Forecast] in
private theorem sky_disc (m : Mild π) (b : β)
    {p : ℝ} {x z : ρ → K} (hz : z ∈ disc p x) :
    π (b,z) ∈ disc p (π (b,x)) := by
  rw [mem_disc, high_pi_iff]
  intro i
  obtain ⟨c,v,hv,e⟩ := m b i
  rw [Pi.sub_apply,e,e,add_sub_add_left_eq_sub,← Finset.sum_sub_distrib]
  refine High.sum fun j _ => ?_
  rw [← sub_mul]
  exact add_zero p ▸ ((mem_disc.mp hz).apply j).mul_price (hv.apply j)

omit [Request] [Design] [Forecast] in
private theorem sky_arc (m : Mild π) (b : β) {u : K → ρ → K} (hu : Arc u) :
    Arc (fun t => π (b,u t)) := by
  rw [arc_pi_iff]
  intro i
  obtain ⟨c,v,_,e⟩ := m b i
  simp only [e]
  exact (Arc.const c).add (.sum fun j _ => ((arc_pi_iff.mp hu) j).mul (.const _))

/-- Transfer widths on a tape, for instance to sharpen widths at kept degrees.
`back` is available as `Halo.backdrop` at width `y.x*c 72`. -/
theorem Color.wide [HullTheory] [LucidTheory]
    {P : Strip β ρ → Prop} {f : Seat β ρ → OH} (hf : v.Color y π P f) (m : Mild π)
    {q r : ℝ} (hr : y.x * c 70 ≤ r) (hq : q ≤ r)
    (back : ∀ b ∈ v.back, Well q (over (rim y)) (Function.uncurry b))
    (tape : ∀ g, P g → ∀ b z, Hol (g b) (disc r z)) :
    WideShow y r f := by
  intro i
  refine ⟨hf.lifts i, fun z hz u hu hm => ?_⟩
  rw [disc_prod] at hm
  apply hf.arc i hu (fun _ ht => wide_rim y _ hz (disc_anti hr (hm ht).2))
  · intro b hb
    apply (back b hb).hol (π (i,z.1),z.2) hz ((sky_arc m i hu.fst).pair hu.snd)
    intro t ht
    rw [disc_prod]
    exact ⟨disc_anti hq (sky_disc m i (hm ht).1), disc_anti hq (hm ht).2⟩
  · intro g hg
    apply tape g hg i (z.1,z.2.1) (hu.fst.pair hu.snd.fst)
    intro t ht
    rw [disc_prod]
    exact ⟨(hm ht).1, mem_disc.mpr (mem_disc.mp (hm ht).2).fst⟩

end

namespace Halo

variable {v} {drive : Set s.Stamp} (h : v.Halo y j drive)
variable [Finite σ]
include h

section

variable [Finite ρ] {r : s.Scene σ β ρ}

theorem joint_H (hf : r.Fine) (hm : Mild (fun i => (r i).sky)) :
    WideShow y (y.x * c 195) (fun i => v.H (r i)) :=
  WideShow.sum (fun _ hd => h.joint_ham hf hm (MI.mem_cap.mp hd))

theorem joint_H1 (hf : r.Fine) (hm : Mild (fun i => (r i).sky)) :
    WideShow y (y.x * c 195) (fun i => v.H1 (r i)) :=
  WideShow.sum (fun _ hd => h.joint_ham hf hm (MI.mem_cap.mp (Finset.mem_filter.mp hd).1))

/-- Transfer color to the whole surrogate, if all degrees on the tape
map into a common class. -/
theorem color_H1 {π P} {Q : Strip β ρ → Prop} (deck : s.Deck π P) (hr : r.Script π P)
    (mono : ∀ d ∈ s.thin σ, ∀ g, P d g → Q g) :
    v.Color y π Q (fun i => v.H1 (r i)) := by
  unfold H1
  let F (d) (i) := v.ham (r i) d
  have h' : v.Color y π Q (∑ d ∈ (MI.cap s.cap).filter s.Keep, F d) := by
    refine Color.sum fun d hd => ?_
    obtain ⟨hd,hk⟩ := Finset.mem_filter.mp hd
    have ht : d ∈ s.thin σ := ⟨MI.mem_cap.mp hd,hk⟩
    exact (h.color deck hr ht).mono (mono d ht)
  exact h'.congr fun i => by rw [Finset.sum_apply]; exact fun _ _ => rfl

end

variable {t t' : s.Take σ}

omit h [Finite σ] [Request] [Design] [Forecast] in
private theorem solo_mild (t : s.Take σ) : Mild (fun i => (t.solo i).sky) :=
  fun _ j => ⟨t.sky j, 0, Price.zero, fun _ => by simp [Take.solo]⟩

theorem well_ham (ht : t.Fine) {d} (hd : d.size ≤ s.cap) :
    Well (y.x * c 195) (rim y) (v.ham t d) :=
  (h.joint_ham ht.solo (solo_mild t) hd).seat ((),0)

theorem well_H (ht : t.Fine) : Well (y.x * c 195) (rim y) (v.H t) :=
  (h.joint_H ht.solo (solo_mild t)).seat ((),0)

theorem well_H1 (ht : t.Fine) : Well (y.x * c 195) (rim y) (v.H1 t) :=
  (h.joint_H1 ht.solo (solo_mild t)).seat ((),0)

/-! ## Conjugation and scaling -/

section

variable (ht : t.Fine) (ht' : t'.Fine) (pair : t.Pair t')
include ht ht' pair

theorem pair_H {z} (hz : z ∈ rim y) :
    conj (v.H t z) = v.H t' z := by
  have map d (hd : d ∈ MI.cap s.cap) : s.flip (σ := σ) d ∈ MI.cap s.cap := by
    rw [MI.mem_cap, h.size_flip]
    exact MI.mem_cap.mp hd
  simp only [H, Series.eval, Finset.sum_apply, map_sum]
  exact Finset.sum_nbij' _ _ map map (fun _ _ => h.flip_twice _) (fun _ _ => h.flip_twice _)
    (fun _ hd => h.pair_ham ht ht' pair (MI.mem_cap.mp hd) hz)

theorem pair_H1 {z} (hz : z ∈ rim y) :
    conj (v.H1 t z) = v.H1 t' z := by
  have map d (hd : d ∈ (MI.cap s.cap).filter s.Keep) :
      s.flip (σ := σ) d ∈ (MI.cap s.cap).filter s.Keep := by
    simp only [Finset.mem_filter, MI.mem_cap] at hd ⊢
    rwa [h.size_flip, h.keep_flip]
  simp only [H1, Finset.sum_apply, map_sum]
  exact Finset.sum_nbij' _ _ map map (fun _ _ => h.flip_twice _) (fun _ _ => h.flip_twice _)
    (fun _ hd => h.pair_ham ht ht' pair (MI.mem_cap.mp (Finset.mem_filter.mp hd).1) hz)

end

theorem euler_H (ht : t.Fine) : Euler y (v.H t) := by
  intro c hc x p hz hz'
  simp only [H, Series.eval, Finset.sum_apply, Finset.smul_sum]
  exact Finset.sum_congr rfl fun _ hd => h.euler_ham ht (MI.mem_cap.mp hd) hc hz hz'

theorem euler_H1 (ht : t.Fine) : Euler y (v.H1 t) := by
  intro c hc x p hz hz'
  simp only [H1, Finset.sum_apply, Finset.smul_sum]
  exact Finset.sum_congr rfl fun _ hd =>
    h.euler_ham ht (MI.mem_cap.mp (Finset.mem_filter.mp hd).1) hc hz hz'

/-! ## Pricing -/

variable {a : Sky} {g : MF} {f f' : s.Program} {p : ℝ}

theorem base_ham (ht : t.Fine) (wt : t.Warm y) {d} (hd : d.size ≤ s.cap) (hn : d ≠ 0) :
    PriceOn (rim y) (s.base y d) (v.ham t d) :=
  h.price_ham ht (h.paid wt) hd hn

/-- Price over the head in warm calls, through the base slope. -/
theorem head_price (ht : t.Fine) (wt : t.Warm y) :
    PriceOn (rim y) (slope y) (v.H t - Score.Q (s.venue t.sky)) ∧
    PriceOn (rim y) (slope y) (v.H1 t - Score.Q (s.venue t.sky)) := by
  have claim (l : Finset (MI (s.Tag σ))) (hz : 0 ∈ l) (hl : l ⊆ MI.cap s.cap) :
      PriceOn (rim y) (slope y) ((∑ d ∈ l, v.ham t d) - Score.Q (s.venue t.sky)) := by
    intro z hm
    rw [Pi.sub_apply, Finset.sum_apply, ← h.head_ham ht hm, ← Finset.sum_erase_eq_sub hz]
    refine Price.sum fun d hd => ?_
    obtain ⟨hn,hd⟩ := Finset.mem_erase.mp hd
    refine (h.base_ham ht wt (MI.mem_cap.mp (hl hd)) hn z hm).mono ?_
    exact le_mul_of_one_le_right (slope_pos y).le (Nat.one_le_cast.mpr (MI.size_pos.mpr hn))
  have hz : (0 : MI (s.Tag σ)) ∈ MI.cap s.cap := MI.mem_cap.mpr s.down_domain.zero
  exact ⟨claim _ hz le_rfl, claim _ (Finset.mem_filter.mpr ⟨hz,s.keep_zero⟩) (Finset.filter_subset ..)⟩

omit h in
private theorem price_sub
    (hp : ∀ d, d.size ≤ s.cap → PriceOn (rim y) p (v.ham t d - v.ham t' d)) :
    PriceOn (rim y) p (v.H t - v.H t') ∧ PriceOn (rim y) p (v.H1 t - v.H1 t') := by
  constructor
  · rw [H, H, Series.eval, Series.eval, ← Finset.sum_sub_distrib]
    intro z hz; rw [Finset.sum_apply]
    exact Price.sum (fun d hd => hp d (MI.mem_cap.mp hd) z hz)
  · rw [H1, H1, ← Finset.sum_sub_distrib]
    intro z hz; rw [Finset.sum_apply]
    exact Price.sum (fun d hd => hp d (MI.mem_cap.mp (Finset.mem_filter.mp hd).1) z hz)

theorem step_price (ht : t.Fine) (wt : t.Warm y) (ht' : t'.Fine) (wt' : t'.Warm y)
    (step : t.Step t' p) :
    PriceOn (rim y) (p - s.fee) (v.H t - v.H t') ∧ PriceOn (rim y) (p - s.fee) (v.H1 t - v.H1 t') :=
  price_sub (fun _ hd => (zero_add (p - s.fee)) ▸ h.lip_ham ht ht' (h.paid_zero wt)
    (h.paid_zero wt') step.shift hd)

/-! ### Single-program pricing -/

section

variable {d : MI (s.Tag Unit)} {A : Set s.Stamp}

theorem ham_blank (ht : (s.single a g f).Fine)
    (hA : Disjoint s.wave A) (hf : ∀ i, s.stamp i ∈ A → f i = 0)
    (hd : d.size ≤ s.cap) (hz : 0 < s.count A d) :
    Set.EqOn (v.ham (s.single a g f) d) 0 (rim y) := by
  have hn : d ≠ 0 := by rintro rfl; exact hz.ne (s.count_zero A).symm
  intro z hm
  refine zero_of_price (fun p => ?_)
  obtain ⟨q,pay,hq⟩ := pay_blank ht hA hf hz p
  exact (h.price_ham ht pay hd hn z hm).mono hq

theorem ham_change (ht : (s.single a g f).Fine) (ht' : (s.single a g f').Fine)
    (hf : ∀ i, s.stamp i ∉ A → f i = f' i)
    (hd : d.size ≤ s.cap) (hz : s.count A d = 0) :
    Set.EqOn (v.ham (s.single a g f) d) (v.ham (s.single a g f') d) (rim y) := by
  intro z hm
  refine eq_of_price (fun p => ?_)
  obtain ⟨q,e,pay,pay',shift,hq⟩ := pay_change ht ht' hf hz p
  exact (h.lip_ham ht ht' pay pay' shift hd z hm).mono hq

end

theorem single_H1_zero (ht : (s.single a g 0).Fine) :
    Set.EqOn (v.H1 (s.single a g 0)) (v.H (s.single a g 0)) (rim y) := by
  intro z hz
  rw [H1,H,Series.eval, Finset.sum_apply, Finset.sum_apply]
  refine Finset.sum_subset (Finset.filter_subset ..) (fun d hd hn => ?_)
  have hk : ¬s.Keep d := fun hk => hn (Finset.mem_filter.mpr ⟨hd,hk⟩)
  exact h.ham_blank ht h.distinct (fun _ _ => rfl) (MI.mem_cap.mp hd)
    (zero_lt_one.trans (lt_of_not_ge hk)) hz

section

variable {rich : Set s.Stamp} (r : v.Flashy y k drive rich)
variable (ht : (s.single a g f).Fine)
include r ht

theorem price_high_ham (bid : s.Bid y k drive a g f) {d} (hd : d.size ≤ s.cap) (hk : ¬s.Keep d) :
    PriceOn (rim y) (s.base y d + 60 * y.p k) (v.ham (s.single a g f) d) := by
  have hn : d ≠ 0 := by rintro rfl; exact hk s.keep_zero
  intro z hz
  by_cases e : v.ham (s.single a g f) d z = 0
  · rw [e]; exact Price.zero
  exact (h.price_ham ht (h.quote_bid r.toFancy bid) hd hn z hz).mono
    (h.quote_high (r.flesh_ham ht hd hz e) hk)

theorem drop_H (bid : s.Bid y k drive a g f) :
    PriceOn (rim y) (60 * y.p k) (v.H (s.single a g f) - v.H1 (s.single a g f)) := by
  intro z hz
  rw [H,H1,Series.eval, ← Finset.sum_filter_add_sum_filter_not _ s.Keep,
    add_sub_cancel_left, Finset.sum_apply]
  refine Price.sum fun d hd => ?_
  obtain ⟨hd,hk⟩ := Finset.mem_filter.mp hd
  exact (h.price_high_ham r ht bid (MI.mem_cap.mp hd) hk z hz).mono
    (le_add_of_nonneg_left (mul_nonneg (slope_pos y).le (Nat.cast_nonneg _)))

variable (wt : (s.single a g f).Warm y)
variable (ht' : (s.single a g f').Fine) (wt' : (s.single a g f').Warm y)
include wt ht' wt'

-- Same group argument as in Mint.price_program_coeff (vacuum component).

private theorem group {p bonus : ℝ} {A : Set s.Stamp}
    (same : ∀ i, s.stamp i ∉ A → f i = f' i)
    (delta : ∀ i, s.stamp i ∈ A → Price (p - bonus) (f i - f' i))
    {d} (hd : d.size ≤ s.cap)
    (wage : s.Flesh drive rich d → 0 < s.count A d →
      s.base y d + cool y + bonus ≤ s.quote y j k drive rich (cool y) (cool y) d) :
    PriceOn (rim y) (s.base y d + p) (v.ham (s.single a g f) d - v.ham (s.single a g f') d) := by
  intro z hm
  rw [Pi.sub_apply]
  by_cases he : v.ham (s.single a g f) d z = v.ham (s.single a g f') d z
  · rw [he, sub_self]; exact Price.zero
  have hz : 0 < s.count A d := Nat.pos_of_ne_zero fun e => he (h.ham_change ht ht' same hd e hm)
  have hf : s.Flesh drive rich d := by
    by_cases hf : v.ham (s.single a g f) d z = 0
    · exact r.flesh_ham ht' hd hm (fun e => he (hf.trans e.symm))
    exact r.flesh_ham ht hd hm hf
  have shift : (s.single a g f).Shift (s.single a g f')
      (s.quote y j k drive rich (cool y) (cool y)) (p - bonus - cool y) := by
    apply h.quote_shift r.toFancy (by rw [sub_self]; exact Price.zero)
    intro i
    rw [ask, ite_self, add_sub_cancel]
    by_cases hi : s.stamp i ∈ A
    · exact delta i hi
    rw [same i hi, sub_self]; exact Price.zero
  exact (h.lip_ham ht ht' (h.quote_warm r.toFancy wt) (h.quote_warm r.toFancy wt')
    shift hd z hm).mono (by linarith only [wage hf hz])

variable (delta : ∀ i, Price (p - s.ask drive (23.999*y.p k) (1.999*y.cheap j) i) (f i - f' i))
include delta

/-- Program premium, using separate prices for the two kinds of slots. -/
theorem price_program_ham {d} (hd : d.size ≤ s.cap) :
    PriceOn (rim y) (s.base y d + p) (v.ham (s.single a g f) d - v.ham (s.single a g f') d) := by
  let u : s.Program := fun i => if s.stamp i ∈ drive then f' i else f i
  have wu : (s.single a g u).Warm y := {
    g := wt.g
    f := by
      intro i; change Price _ (if _ then _ else _)
      split
      · exact wt'.f i
      · exact wt.f i }
  have hu : (s.single a g u).Fine := {
    head := ht.head
    g_uniform := ht.g_uniform
    g_bounded := ht.g_bounded
    f_bounded := fun i => ⟨_,wu.f i⟩
    f_uniform := by
      intro i; change UniformZ _ (if _ then _ else _)
      split
      · exact ht'.f_uniform i
      · exact ht.f_uniform i }
  rw [← sub_add_sub_cancel _ (v.ham (s.single a g u) d)]
  apply Raw.PriceOn.add
  · refine h.group r ht wt hu wu (fun i hi => (ite_eq_right hi).symm) ?_ hd
      (h.quote_drive le_rfl le_rfl)
    intro i hi
    simpa only [u, ask, ite_eq_left hi] using delta i
  · refine h.group r hu wu ht' wt' ?_ ?_ hd (h.quote_mark le_rfl le_rfl)
    · intro i hi
      exact ite_eq_left (by_contra fun he => hi ⟨⟨_,rfl⟩,he⟩)
    · intro i hi
      simpa only [u, ask, ite_eq_right hi.2] using delta i

theorem price_program_H :
    PriceOn (rim y) p (v.H (s.single a g f) - v.H (s.single a g f')) ∧
    PriceOn (rim y) p (v.H1 (s.single a g f) - v.H1 (s.single a g f')) :=
  price_sub (fun _ hd => (h.price_program_ham r ht wt ht' wt' delta hd).mono
    (le_add_of_nonneg_left (mul_nonneg (slope_pos y).le (Nat.cast_nonneg _))))

end

theorem H1_price (ht : (s.single a g f).Fine) (wt : (s.single a g f).Warm y)
    (hs : s.Symm (s.single a g f).g) :
    PriceOn (rim y) (gain y j) (v.H1 (s.single a g f) - Score.Q g) := by
  have wu : (s.single a g 0).Warm y := { wt with f := fun _ => Price.zero }
  have hu : (s.single a g 0).Fine := {
    ht with
    f_uniform := fun _ => ⟨.const 0, fun _ => .const 0⟩
    f_bounded := fun i => ⟨_,wu.f i⟩ }
  have wf : ∀ i, Price (gain y j - s.ask drive (23.999*y.p j) (1.999*y.cheap j) i)
      (f i - (0 : s.Program) i) := by
    intro i
    rw [Pi.zero_apply, sub_zero]
    apply (wt.f i).mono
    rw [ask]
    split <;> dsimp only [gain,cool] <;>
      linarith only [hot_pos y, hot_cheap y j, cheap_p y j]
  apply (h.price_program_H h.flashy ht wt hu wu wf).2.sub_trans
  have e := h.H_price hu wu hs
  rw [single_g0 _ _ _ _ h.cap_pos] at e
  intro z hz
  rw [Pi.sub_apply, h.single_H1_zero hu hz]
  exact e z hz

end Halo

end View

namespace View

variable {s : Studio} {v : s.View} {y : Year}

/-! ## Sync

As in `Studio.Sync`, here for optics. Independent assumption, not bundled
with vacuum Sync (though typically available together). -/

open Rotate (Iso)
open scoped Matrix

variable [Finite σ]

section

variable (v y)

structure CovOut (t t' : s.Take σ) (i : Iso) : Prop where
  ham {d} : d.size ≤ s.cap → ∀ {z}, z ∈ rim y →
    v.ham t d z = v.ham t' d (i.pos z.1, i.m *ᵥ z.2)

structure Sync (a b : Sky) (i : Iso) : Prop where
  resp {σ : Type} [Finite σ] {t t' : s.Take σ} :
    t.Fine → t'.Fine → t.sky = a → t'.sky = b → t.Cov t' i → v.CovOut y t t' i

def Rotates : Prop :=
  ∀ a b : Sky, v.Sync y (still a + b) b a.turn

def Repeats (d : Sky) : Prop :=
  ∀ a : Sky, v.Sync y (d + a) a .ident

end

-- Same proof as in R.Silo.Binder.Passport.Facing

omit [Request] [Design] [Forecast] in
private theorem price_m (i : Iso) : Price 0 i.m := by
  intro j k
  refine Price.one.of_abs_le (sq_le_sq.mp ?_)
  calc
    i.m j k ^ 2 ≤ ∑ a, i.m a k ^ 2 :=
      Finset.single_le_sum (f := fun a => i.m a k ^ 2)
        (fun _ _ => sq_nonneg _) (Finset.mem_univ j)
    _ = (i.mᵀ * i.m) k k := by simp only [pow_two, Matrix.mul_apply, Matrix.transpose_apply]
    _ = 1^2 := by rw [i.orth, Matrix.one_apply_eq, one_pow]

theorem iso_mem_rim (i : Iso) {z} (hz : z ∈ rim y) :
    (i.pos z.1, i.m *ᵥ z.2) ∈ rim y := by
  constructor
  · simpa only [zero_add] using (price_m i).mulVec hz.1
  · rintro ⟨p,hp,h⟩
    refine hz.2 ⟨p,hp,?_⟩
    simpa only [Iso.m_symm, Matrix.mulVec_mulVec, Iso.orth, Matrix.one_mulVec, zero_add]
      using (price_m i.symm).mulVec h

variable {i j : Iso} {a b : Sky} {t t' t'' : s.Take σ}

theorem CovOut.H (h : v.CovOut y t t' i) {z} (hz : z ∈ rim y) :
    v.H t z = v.H t' (i.pos z.1, i.m *ᵥ z.2) := by
  rw [View.H, View.H, Series.eval, Series.eval, Finset.sum_apply, Finset.sum_apply]
  exact Finset.sum_congr rfl fun _ hd => h.ham (MI.mem_cap.mp hd) hz

theorem CovOut.H1 (h : v.CovOut y t t' i) {z} (hz : z ∈ rim y) :
    v.H1 t z = v.H1 t' (i.pos z.1, i.m *ᵥ z.2) := by
  rw [View.H1, View.H1, Finset.sum_apply, Finset.sum_apply]
  exact Finset.sum_congr rfl fun _ hd => h.ham (MI.mem_cap.mp (Finset.mem_filter.mp hd).1) hz

theorem CovOut.symm (h : v.CovOut y t t' i) : v.CovOut y t' t i.symm where
  ham hd _ hz := by
    rw [h.ham hd (iso_mem_rim i.symm hz)]
    rw [Iso.pos_pos_symm, Matrix.mulVec_mulVec, Iso.m_symm, Iso.orth', Matrix.one_mulVec]

theorem CovOut.trans (h : v.CovOut y t t' i) (h' : v.CovOut y t' t'' j) :
    v.CovOut y t t'' (i.trans j) where
  ham hd _ hz := by
    rw [h.ham hd hz, h'.ham hd (iso_mem_rim i hz), Iso.pos_trans, Matrix.mulVec_mulVec]
    rfl

theorem Sync.symm (h : v.Sync y a b i) : v.Sync y b a i.symm where
  resp ht ht' hb ha c := (h.resp ht' ht ha hb (i.symm_symm ▸ c.symm)).symm

theorem Sync.single {g g' : MF} {f f' : s.Program}
    (h : v.Sync y a b i) (vac : s.Sync a b i)
    (ht : (s.single a g f).Fine) (ht' : (s.single b g' f').Fine)
    (hg : g = i.pull g') (hf : ∀ l x, f l x = f' l (i.pos x)) :
    v.CovOut y (s.single a g f) (s.single b g' f') i :=
  h.resp ht ht' rfl rfl (vac.cov_single hg hf)

theorem Sync.trans_ident_left {c : Sky}
    (h : v.Sync y a b .ident) (vac : s.Sync a b .ident) (h' : v.Sync y b c i) :
    v.Sync y a c i where
  resp {σ _ t t'} ht ht' ha hc cov := by
    have hv : s.venue t.sky = s.venue b := by rw [ha, vac.venue, Iso.pull_ident]
    let u : s.Take σ := ⟨b,t.g,t.f⟩
    have fine : u.Fine := { ht with head := ht.head.trans hv }
    have left := h.resp ht fine ha rfl ⟨(Take.Cov.refl t).g,(Take.Cov.refl t).f⟩
    have right := h'.resp fine ht' rfl hc ⟨cov.g,cov.f⟩
    have e : Iso.ident.trans i = i := by
      apply Iso.ext
      · rw [Iso.m_trans, Iso.m_ident, mul_one]
      rw [Iso.a_trans, Iso.pos, Iso.a_ident, Matrix.mulVec_zero, zero_add]
    exact e ▸ left.trans right

theorem Sync.trans_ident_right {c : Sky}
    (h : v.Sync y a b i) (h' : v.Sync y b c .ident) (vac : s.Sync b c .ident) :
    v.Sync y a c i := by
  have v' := vac.symm
  have h'' := h'.symm
  rw [Iso.symm_ident] at v' h''
  simpa only [Iso.symm_symm] using (h''.trans_ident_left v' h.symm).symm

theorem Repeats.add (ha : v.Repeats y a) (hb : v.Repeats y b) (vac : s.Repeats a) :
    v.Repeats y (a + b) := by
  intro c
  rw [add_assoc]
  exact (ha _).trans_ident_left (vac _) (hb _)

theorem Repeats.neg (ha : v.Repeats y a) : v.Repeats y (-a) := by
  intro c
  simpa only [Iso.symm_ident, add_neg_cancel_left] using (ha (-a + c)).symm

namespace Rotates

variable (h : v.Rotates y)
include h

theorem repeats_zero : v.Repeats y 0 := by
  intro a
  simpa only [still_zero, Sky.turn_zero] using h 0 a

theorem rest (a : Sky) : v.Sync y a (.rest (a 2)) a.turn := by
  have e : still a + Sky.rest (a 2) = a := by
    funext x
    simp only [Pi.add_apply, still, Sky.rest]
    split
    · rename_i hx
      rw [hx, zero_add]
    · rw [add_zero]
  simpa only [e] using h a (.rest (a 2))

theorem wind (vac : s.Rotates) {w : Wind s} (ht : (w.take (still a + b)).Fine)
    (ht' : (w.take b).Fine) :
    v.CovOut y (w.take (still a + b)) (w.take b) a.turn :=
  (h a b).resp ht ht' rfl rfl (vac.wind_cov ..)

theorem wind_rest (vac : s.Rotates) {w : Wind s} (ht : (w.take a).Fine)
    (ht' : (w.take (.rest (a 2))).Fine) :
    v.CovOut y (w.take a) (w.take (.rest (a 2))) a.turn :=
  (h.rest a).resp ht ht' rfl rfl (vac.wind_rest_cov ..)

end Rotates
end View

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.Studio
