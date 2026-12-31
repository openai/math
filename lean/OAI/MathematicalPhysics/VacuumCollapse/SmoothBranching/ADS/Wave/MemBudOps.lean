module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.MemCellar
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.MachineFitTheory
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WaveLatticeEven
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Price

/-!
# Operations in a cell

Reflecting proof, KT calculus. Utility lemmas.

* `Fits` algebra on buds and augmented variables, including transport.
* Joint liftability.
* Consequences of `CellarTheory`, especially linearity of backward KT systems.

We work at admissible tier exponents. "Up" means toward bigger exponents (looser
bandwidth restrictions).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave

set_option autoImplicit false

public section
noncomputable section

open ZoomCalc Mem

variable [Request] [Design] [Block] [Loom]
variable {C D : Canopy} {pr e e' : Bool} {p q : ℝ}

/-! ## Decks -/

namespace Canopy.Mobile

theorem zero : C.Mobile p 0 := fun h => (h rfl).elim

variable {x y : K}

theorem add (hx : C.Mobile p x) (hy : C.Mobile p y) : C.Mobile p (x + y) := by
  by_cases h : x = 0
  · rwa [h, zero_add]
  exact fun _ => hx h

theorem smul (hx : C.Mobile p x) (a : K) : C.Mobile p (a • x) :=
  fun h => hx fun e => h (by rw [e, smul_zero])

theorem mono (hx : C.Mobile p x) (hp : p ≤ q) : C.Mobile q x :=
  fun h => ⟨(hx h).1, (hx h).2.mono hp⟩

end Canopy.Mobile

theorem DeckOK.buffered (h : DeckOK C pr p) (he : e ≤ pr) : C.Buffered e p :=
  ⟨h.tier, ⟨pr, h.valid.basic, he⟩, h.valid.fits, h.drop⟩

theorem DeckOK.up (h : DeckOK C pr p) (hp : p ≤ q) (hq : q ≤ 1.1) :
    DeckOK C pr q :=
  { h with tier := ⟨h.tier.1.trans hp, hq⟩, drop := h.drop.mono hp }

/-! ## Buds -/

namespace Bud.Fits

variable {x y : Bud}

theorem extend [FitKit.Core] (hx : x.Fits C e p) (he : e ≤ e') : x.Fits C e' p :=
  ⟨hx.lam, hx.W, hx.X.extend he⟩

theorem mono (hx : x.Fits C e p) (hp : p ≤ q) : x.Fits C e q :=
  ⟨hx.lam.mono hp, ⟨hx.W.even, hx.W.reg.weaken hp⟩, hx.X.mono hp⟩

variable [FitKit.Core]

theorem transport (hx : x.Fits C e p) (hc : C.Buffered e p) (hd : D.Buffered e p)
    (hm : C.Matched D) : x.Fits D e p :=
  let ⟨_, hb, _⟩ := hc.base
  ⟨hm.mobile hb hc.tier hx.lam, hx.W, hx.X.transport hc hd hm⟩

theorem zero : Fits C e p 0 := ⟨.zero, .zero, .zero⟩

theorem add (hx : x.Fits C e p) (hy : y.Fits C e p) : Fits C e p (x + y) :=
  ⟨hx.lam.add hy.lam, hx.W.add hy.W, hx.X.add hy.X⟩

theorem smul (hx : x.Fits C e p) (a : K) : Fits C e p (a • x) :=
  ⟨hx.lam.smul a, hx.W.smul a, hx.X.smul a⟩

theorem neg (hx : x.Fits C e p) : Fits C e p (-x) := by
  simpa only [neg_one_smul] using hx.smul (-1)

theorem sub (hx : x.Fits C e p) (hy : y.Fits C e p) : Fits C e p (x - y) := by
  rw [sub_eq_add_neg]; exact hx.add hy.neg

end Bud.Fits

namespace Mem.Aux.Fits

variable {x y : Aux}

theorem mono (hx : x.Fits C e p) (hp : p ≤ q) : x.Fits C e q :=
  Bud.Fits.mono hx hp

variable [FitKit.Core]

theorem extend (hx : x.Fits C e p) (he : e ≤ e') : x.Fits C e' p :=
  Bud.Fits.extend hx he

theorem zero : Fits C e p 0 :=
  Bud.Fits.zero

theorem add (hx : x.Fits C e p) (hy : y.Fits C e p) : Fits C e p (x + y) :=
  Bud.Fits.add hx hy

theorem smul (hx : x.Fits C e p) (a : K) : Fits C e p (a • x) :=
  Bud.Fits.smul hx a

theorem neg (hx : x.Fits C e p) : Fits C e p (-x) :=
  Bud.Fits.neg hx

theorem sub (hx : x.Fits C e p) (hy : y.Fits C e p) : Fits C e p (x - y) :=
  Bud.Fits.sub hx hy

end Mem.Aux.Fits

/-! ## Liftable families -/

variable {A R B S : Type} [Reps A R] [Reps B S] {U : Set A} {V : Set B}

-- Companion to Sheaf.Joint.compJ etc.; suffix to avoid shadowing dot
-- notation for LiftsOn.

namespace Sheaf.Joint

variable {x y : A → Sheaf}

theorem congrJ (hx : Joint x U) (g : Set.EqOn x y U) : Joint y U :=
  hx.congr fun _ h => congrFun (congrFun (g h.1) _) _

theorem zeroJ : Joint (fun _ => 0) U := LiftsOn.const 0

theorem glue₂J {P Q : A → Prop}
    (hp : DetectOn U P) (hq : DetectOn U Q) (hc : ∀ a ∈ U, P a ∨ Q a)
    (h : Joint x {a | a ∈ U ∧ P a}) (g : Joint x {a | a ∈ U ∧ Q a}) :
    Joint x U :=
  LiftsOn.glue₂
    (hp.comp (.fst .id) (fun _ h => h.1))
    (hq.comp (.fst .id) (fun _ h => h.1))
    (fun _ h => hc _ h.1)
    (h.mono fun _ hp => ⟨⟨hp.1.1, hp.2⟩, hp.1.2⟩)
    (g.mono fun _ hp => ⟨⟨hp.1.1, hp.2⟩, hp.1.2⟩)

end Sheaf.Joint

namespace Bud.Joint

variable {x y : A → Bud}

theorem zero : Joint (fun _ => 0) U :=
  ⟨.const _, .const _, .const _, .const 0, .const _, .zeroJ⟩

theorem add (hx : Joint x U) (hy : Joint y U) : Joint (fun a => x a + y a) U :=
  ⟨hx.lam.add hy.lam, hx.b.add hy.b, hx.w.add hy.w, hx.W.add hy.W,
    hx.nu.add hy.nu, hx.X.addJ hy.X⟩

theorem smul (hx : Joint x U) {a : A → K} (ha : LiftsOn a U) :
    Joint (fun t => a t • x t) U :=
  ⟨ha.smul hx.lam, ha.smul hx.b, ha.smul hx.w,
    (ha.comp (.fst .id) fun _ h => h).smul hx.W, ha.smul hx.nu, hx.X.smulJ ha⟩

theorem sub (hx : Joint x U) (hy : Joint y U) : Joint (fun a => x a - y a) U :=
  ⟨hx.lam.sub hy.lam, hx.b.sub hy.b, hx.w.sub hy.w, hx.W.sub hy.W,
    hx.nu.sub hy.nu, hx.X.subJ hy.X⟩

theorem neg (hx : Joint x U) : Joint (fun a => -x a) U := by
  simpa only [zero_sub] using zero.sub hx

theorem comp (hx : Joint x U) {f : B → A} (hf : LiftsOn f V) (hm : Set.MapsTo f V U) :
    Joint (fun t => x (f t)) V :=
  ⟨hx.lam.comp hf hm, hx.b.comp hf hm, hx.w.comp hf hm,
    hx.W.comp (.pair (hf.comp (.fst .id) fun _ h => h) (.snd .id)) fun _ h => hm h,
    hx.nu.comp hf hm, hx.X.compJ hf hm⟩

theorem mono (hx : Joint x U) {V : Set A} (hv : V ⊆ U) : Joint x V :=
  hx.comp .id hv

theorem congr (hx : Joint x U) (g : Set.EqOn x y U) : Joint y U :=
  ⟨hx.lam.congr fun _ h => congrArg Bud.lam (g h), hx.b.congr fun _ h => congrArg Bud.b (g h),
    hx.w.congr fun _ h => congrArg Bud.w (g h),
    hx.W.congr fun _ h => congrFun (congrArg Bud.W (g h)) _,
    hx.nu.congr fun _ h => congrArg Bud.nu (g h), hx.X.congrJ fun _ h => congrArg Bud.X (g h)⟩

theorem glue₂ {P Q : A → Prop}
    (hp : DetectOn U P) (hq : DetectOn U Q) (hc : ∀ a ∈ U, P a ∨ Q a)
    (h : Joint x {a | a ∈ U ∧ P a}) (g : Joint x {a | a ∈ U ∧ Q a}) :
    Joint x U :=
  ⟨.glue₂ hp hq hc h.lam g.lam, .glue₂ hp hq hc h.b g.b, .glue₂ hp hq hc h.w g.w,
    .glue₂ (hp.comp (.fst .id) (fun _ h => h)) (hq.comp (.fst .id) (fun _ h => h))
      (fun _ h => hc _ h) h.W g.W,
    .glue₂ hp hq hc h.nu g.nu, .glue₂J hp hq hc h.X g.X⟩

end Bud.Joint

namespace Mem.Aux.Joint

variable {x z : A → Aux}

theorem zero : Joint (fun _ => 0) U :=
  ⟨.zero, .const _, .const _⟩

theorem add (hx : Joint x U) (hz : Joint z U) : Joint (fun a => x a + z a) U :=
  ⟨hx.y.add hz.y, hx.geo.add hz.geo, hx.phase.add hz.phase⟩

theorem smul (hx : Joint x U) {a : A → K} (ha : LiftsOn a U) :
    Joint (fun t => a t • x t) U :=
  ⟨hx.y.smul ha, ha.smul hx.geo, ha.smul hx.phase⟩

theorem sub (hx : Joint x U) (hz : Joint z U) : Joint (fun a => x a - z a) U :=
  ⟨hx.y.sub hz.y, hx.geo.sub hz.geo, hx.phase.sub hz.phase⟩

theorem neg (hx : Joint x U) : Joint (fun a => -x a) U := by
  simpa only [zero_sub] using zero.sub hx

theorem comp (hx : Joint x U) {f : B → A} (hf : LiftsOn f V) (hm : Set.MapsTo f V U) :
    Joint (fun t => x (f t)) V :=
  ⟨hx.y.comp hf hm, hx.geo.comp hf hm, hx.phase.comp hf hm⟩

theorem mono (hx : Joint x U) {V : Set A} (hv : V ⊆ U) : Joint x V :=
  hx.comp .id hv

theorem congr (hx : Joint x U) (g : Set.EqOn x z U) : Joint z U :=
  ⟨hx.y.congr fun _ h => congrArg Aux.y (g h), hx.geo.congr fun _ h => congrArg Aux.geo (g h),
    hx.phase.congr fun _ h => congrArg Aux.phase (g h)⟩

theorem glue₂ {P Q : A → Prop}
    (hp : DetectOn U P) (hq : DetectOn U Q) (hc : ∀ a ∈ U, P a ∨ Q a)
    (h : Joint x {a | a ∈ U ∧ P a}) (g : Joint x {a | a ∈ U ∧ Q a}) :
    Joint x U :=
  ⟨.glue₂ hp hq hc h.y g.y, .glue₂ hp hq hc h.geo g.geo, .glue₂ hp hq hc h.phase g.phase⟩

end Mem.Aux.Joint

namespace Mem.Stem.Joint

variable {x y : A → Stem}

theorem comp (hx : Joint x U) {f : B → A} (hf : LiftsOn f V) (hm : Set.MapsTo f V U) :
    Joint (fun t => x (f t)) V :=
  ⟨hx.bud.comp hf hm, hx.frm.comp hf hm, hx.flag.comp hf hm, hx.τ.comp hf hm, hx.b.comp hf hm,
    hx.f_lifts.comp (.pair (hf.comp (.fst .id) fun _ h => h) (.snd .id)) fun _ h => hm h⟩

theorem mono (hx : Joint x U) {V : Set A} (hv : V ⊆ U) : Joint x V :=
  hx.comp .id hv

theorem glue₂ {P Q : A → Prop}
    (hp : DetectOn U P) (hq : DetectOn U Q) (hc : ∀ a ∈ U, P a ∨ Q a)
    (h : Joint x {a | a ∈ U ∧ P a}) (g : Joint x {a | a ∈ U ∧ Q a}) :
    Joint x U :=
  ⟨.glue₂ hp hq hc h.bud g.bud, .glue₂ hp hq hc h.frm g.frm, .glue₂ hp hq hc h.flag g.flag,
    .glue₂ hp hq hc h.τ g.τ, .glue₂ hp hq hc h.b g.b,
    .glue₂ (hp.comp (.fst .id) (fun _ h => h)) (hq.comp (.fst .id) (fun _ h => h))
      (fun _ h => hc _ h) h.f_lifts g.f_lifts⟩

theorem congr (hx : Joint x U) (g : Set.EqOn x y U) : Joint y U := by
  refine ⟨hx.bud.congr ?_, hx.frm.congr ?_, hx.flag.congr ?_, hx.τ.congr ?_,
    hx.b.congr ?_, hx.f_lifts.congr ?_⟩ <;>
  intro t h <;> beta_reduce <;> rw [g h]

end Mem.Stem.Joint

/-! ## Stems -/

namespace Mem.Stem

variable {s : Stem}

theorem Ready.matched {t : Stem}
    (hs : s.Ready pr p) (ht : t.Ready e q) (h : Price 10 (s.chart - t.chart)) :
    s.can.Matched t.can := by
  refine ⟨?_, h.2.1, fun _ _ => h.2.2.2.1 _, fun _ _ => h.2.2.2.2.1 _,
    fun _ _ => h.2.2.2.2.2 _⟩
  funext i
  have hf : Price 10 (s.can.flag i - t.can.flag i) := h.2.2.1 i
  have hlt : |s.can.flag i - t.can.flag i| < 1 := by
    simpa only [mon_zero] using (hf.high (show 0 < (10:ℝ) by norm_num)).abs_lt_mon
  have h₁ := hs.deck.valid.basic.flag_int i
  have h₂ := ht.deck.valid.basic.flag_int i
  rw [abs_lt] at hlt
  rcases lt_trichotomy (s.can.flag i) (t.can.flag i) with g | g | g
  · linarith only [h₁.add_one_le h₂ g, hlt.1]
  · exact g
  · linarith only [h₂.add_one_le h₁ g, hlt.2]

theorem Ready.up (h : s.Ready pr p) (hp : p ≤ q) (hq : q ≤ auxTop) :
    s.Ready pr q :=
  { h with
    top := hq
    deck := h.deck.up hp (hq.trans (by unfold auxTop; price []))
    fits := h.fits.mono hp }

variable [Through]

theorem Perfect.up (h : s.Perfect pr p) (hp : p ≤ q) (hq : q ≤ auxTop) :
    s.Perfect pr q where
  toReady := h.toReady.up hp hq
  solved := h.solved
  kit he hl hr := h.kit he hl (hp.trans hr)

namespace Perfect

variable {lock : Bool}

theorem atKit (h : s.Perfect pr p) (he : e ≤ pr) (hl : lock ≤ !pr) :
    s.Kit pr e lock p :=
  h.kit he hl le_rfl h.top

variable [CellarTheory] [FitKit.Core]

theorem back_add (h : s.Perfect pr p) (he : e ≤ pr) (hl : lock ≤ !pr)
    {a b : Aux} (ha : a.Fits s.can e p) (hb : b.Fits s.can e p) :
    s.back pr lock (a + b) = s.back pr lock a + s.back pr lock b := by
  have k := h.atKit he hl
  have h' := k.back_out ((k.back ha).add (k.back hb))
  rwa [(CellarTheory.exam h.toReady he).out_add _ (k.back ha) (k.back hb),
    k.out_back ha, k.out_back hb] at h'

theorem back_smul (h : s.Perfect pr p) (he : e ≤ pr) (hl : lock ≤ !pr)
    {a : Aux} (ha : a.Fits s.can e p) (t : K) :
    s.back pr lock (t • a) = t • s.back pr lock a := by
  have k := h.atKit he hl
  have h' := k.back_out ((k.back ha).smul t)
  rwa [(CellarTheory.exam h.toReady he).out_smul _ (k.back ha), k.out_back ha] at h'

theorem back_zero (h : s.Perfect pr p) (hl : lock ≤ !pr) :
    s.back pr lock 0 = 0 := by
  simpa only [zero_smul] using h.back_smul le_rfl hl Aux.Fits.zero 0

end Perfect

end Mem.Stem

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave
