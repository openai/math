module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.Metre.Acoustics
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.Profile.Slice

/-!
# Soft sectors, slicing and the cost of a debt

Here we establish the main operations on the reports of the
response and its variations relevant to the effective
iteration. These are the angular parts of the argument.

* `smog` (errors at angle zero-frequency), `blur` (averaged over
  the visitor angles), and their interaction with shifts and
  integrals; soft regularity of the errors (`Mist`).
* `Taut` (slice constraint): transfer through variations, integrals.
  Also a larger package of constraints `Mood`, including the
  foam vanishing condition.
* `Studio.pay`: for a direction with missing mean in the first
  variation, get improved first-order control, then pay for
  a debt to **fourth** order in its divergence test. This
  combines the slice relation with the Bianchi arguments of
  `Metre.Acoustics`.
* `fog` as a function of command: angle-mean errors of the
  response, a canvas for variation calculus in its own right.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.Metre

set_option autoImplicit false
set_option genInjectivity false
set_option genSizeOf false

@[expose] public section
noncomputable section

section
open ZoomCalc Profile Bell Respond
open scoped FastAdd Quick

variable [Zoom]
variable {I I₀ : Type} [Reps I I₀] {P : Pad I} {L : I → Label K}
variable {d : Day} {c : Concert} {l : Label K} {p : ℝ}

/-! ## Mean and regularity -/

abbrev weather {F : Type} (R : Report F) (θ : Ang) : Smog F :=
  (R.E θ, R.O θ)

section

variable {F : Type} [AddCommGroup F] [Module K F] [Prices F] [Arcs F] [Cart F]
variable (R S : Report F)

def vapor : Report F →ₗ[K] Smog F where
  toFun := smog
  map_add' _ _ := Prod.ext (map_add average ..) (map_add average ..)
  map_smul' _ _ := Prod.ext (map_smul average ..) (map_smul average ..)

theorem smog_add : smog (R + S) = smog R + smog S :=
  map_add vapor ..

theorem smog_sub : smog (R - S) = smog R - smog S :=
  map_sub vapor ..

theorem smog_smul (a : K) : smog (a • R) = a • smog R :=
  map_smul vapor ..

theorem smog_sum {J} (s : Finset J) (f : J → Report F) :
    smog (∑ j ∈ s, f j) = ∑ j ∈ s, smog (f j) :=
  map_sum vapor ..

theorem smog_zero : smog (0 : Report F) = 0 :=
  map_zero vapor

variable [Batched F]

theorem smog_weather : smog R = batch unitZ (weather R) :=
  Prod.ext
    (funext fun x => (batch_integral unitZ (fun θ => R.E θ x)).symm)
    (funext fun x => (batch_integral unitZ (fun θ => R.O θ x)).symm)

end

section
variable (R : Report KC)

theorem smog_re : smog (Tint.re R) = Tint.re (smog R) := by
  rw [smog_weather, smog_weather R, re_batch]
  rfl

theorem smog_im : smog (Tint.im R) = Tint.im (smog R) := by
  rw [smog_weather, smog_weather R, im_batch]
  rfl

theorem smog_bar : smog (Tint.bar R) = Tint.bar (smog R) := by
  rw [smog_weather, smog_weather R, bar_batch]
  rfl

theorem smog_cmul (a : KC) : smog (a • R) = a • smog R := by
  rw [smog_weather, smog_weather R, ← batch_cmul]
  rfl

def vaporKC : Report KC →ₗ[KC] Smog KC where
  toFun := smog
  map_add' := smog_add
  map_smul' _ _ := smog_cmul ..

end

variable [Profile.Theory]
variable {F F₀ : Type} [AddCommGroup F] [Module K F] [Prices F] [Arcs F] [Cart F]
  [Reps F F₀] [AddCommGroup F₀] [Module ℝ F₀] [RepsCart F F₀]

namespace Skein

section
variable {X X₀ : Type}
  [AddCommGroup X] [Module K X] [Prices X] [Arcs X] [Cart X] [Reps X X₀]
  [AddCommGroup X₀] [Module ℝ X₀] [RepsCart X X₀] {M : Mesh X}
  {a : I → Profile.Prism X} {f : I → Ang → X → F}

theorem lift_angle (h : Stitch P M a p f) (u : Sound P M a)
    (n : ∀ i ∈ P.s, ∀ θ x, x ∉ M.s → f i θ x = 0) (x) :
    LiftsOn (fun t => f t.1 t.2 x) (P.s ×ˢ Set.univ) := by
  by_cases m : x ∈ M.s
  · exact (h.lift u).comp (.pair (.fst .id) (.pair (.snd .id) (.const x)))
      fun _ ht => ⟨ht.1,trivial,m⟩
  · exact (LiftsOn.const 0).congr fun _ ht => (n _ ht.1 _ _ m).symm

theorem torus_angle (h : Stitch P M a p f) (u : Sound P M a)
    {i} (hi : i ∈ P.s) (n : ∀ θ x, x ∉ M.s → f i θ x = 0) (x) :
    Torus (fun θ => f i θ x) := by
  by_cases m : x ∈ M.s
  · exact h.torus u hi m
  · rw [funext fun θ => n θ x m]
    exact .const _

end

variable {f : I → Report F} {R : Report F}

theorem lift_E (h : Skein d c P L p f) (u : Rig d c P L) (x) :
    LiftsOn (fun t => (f t.1).E t.2 x) (P.s ×ˢ Set.univ) :=
  (lift_angle h.ice u.ice (fun _ i => (h.neutral _ i).ice) x).snd.fst

theorem torus_E (h : Spun d c l p R) (u : Rigged d c l) (x) :
    Torus (fun θ => R.E θ x) :=
  torus_angle h.ice.snd.fst u.ice (Set.mem_univ 0)
    (fun _ _ e => congrArg (fun y => y.2.1) (h.off.ice _ _ e)) x

theorem lift_ξ (h : Skein d c P L p f) (u : Rig d c P L) (x) :
    LiftsOn (fun t => (f t.1).ξ t.2 x) (P.s ×ˢ Set.univ) :=
  (lift_angle h.ice u.ice (fun _ i => (h.neutral _ i).ice) x).snd.snd

theorem torus_ξ (h : Spun d c l p R) (u : Rigged d c l) (x) :
    Torus (fun θ => R.ξ θ x) :=
  torus_angle h.ice.snd.snd u.ice (Set.mem_univ 0)
    (fun _ _ e => congrArg (fun y => y.2.2) (h.off.ice _ _ e)) x

theorem lift_O (h : Skein d c P L p f) (u : Rig d c P L) (x) :
    LiftsOn (fun t => (f t.1).O t.2 x) (P.s ×ˢ Set.univ) :=
  (lift_angle h.reel u.reel (fun _ i => (h.neutral _ i).reel) x).snd

theorem torus_O (h : Spun d c l p R) (u : Rigged d c l) (x) :
    Torus (fun θ => R.O θ x) :=
  torus_angle h.reel.snd u.reel (Set.mem_univ 0)
    (fun _ _ e => congrArg Prod.snd (h.off.reel _ _ e)) x

variable [IntegrationTheory]

theorem smog_shift (h : Spun d c l p R) (u : Rigged d c l) (δ) :
    smog (R.shift δ) = smog R :=
  Prod.ext (funext fun x => (h.torus_E u x).avg_translate δ)
    (funext fun x => (h.torus_O u x).avg_translate δ)

variable [GenericTheory]

theorem smog_price (h : Spun d c l p R) (u : Rigged d c l) :
    Price p (smog R) :=
  ⟨fun x => price_avg (h.torus_E u x).lift fun θ => (h.price.2.1 θ x).2.1,
   fun x => price_avg (h.torus_O u x).lift fun θ => (h.price.2.2 θ x).2⟩

variable [Batched F]

omit [IntegrationTheory] [GenericTheory] in
theorem weather_laced (h : Skein d c P L p f) (u : Rig d c P L) :
    Laced (Function.uncurry fun i => weather (f i)) (P.s ×ˢ unitZ.set) :=
  (Laced.prod_iff.mpr
    ⟨Laced.pi_iff.mpr fun x => Laced.lifts_iff.mpr (h.lift_E u x),
     Laced.pi_iff.mpr fun x => Laced.lifts_iff.mpr (h.lift_O u x)⟩).mono (s := P.s ×ˢ Set.univ)
      fun _ h => ⟨h.1,trivial⟩

theorem smog_laced (h : Skein d c P L p f) (u : Rig d c P L) :
    Laced (fun i => smog (f i)) P.s := by
  simp only [smog_weather]
  exact laced_batch (h.weather_laced u)

theorem smog_batch {μ : MeasureZ I} [μ.Finite]
    (h : Skein d c (.loose μ.set) L p f)
    (u : Rig d c (.loose μ.set) L) :
    smog (batch μ f) = ∫ᴮ i, smog (f i) ∂μ := by
  simp only [smog_weather]
  exact (batch_swap (μ := μ) (h.weather_laced u)).symm

end Skein

/-- Soft regularity at a chosen mesh rate. -/
structure Mist (d : Day) (r p : ℝ) (f : Smog K) : Prop where
  E : Fringe (Mesh.wall r (d.booth.Ice d.ret)).pad p f.1
  O : Fringe (Mesh.disc r (d.booth.Reel d.ret)).pad p f.2

namespace Mist
omit [Profile.Theory]

variable {r q : ℝ} {f g : Smog K}

theorem mono (h : Mist d r p f) (b : q ≤ p) : Mist d r q f :=
  ⟨h.E.mono b, h.O.mono b⟩

theorem zero : Mist d r p (0 : Smog K) :=
  ⟨.zero,.zero⟩

theorem add (h : Mist d r p f) (k : Mist d r p g) : Mist d r p (f+g) :=
  ⟨h.E.add k.E, h.O.add k.O⟩

end Mist

theorem Skein.mist [IntegrationTheory] {R : Report K}
    (h : Spun d c l p R) (u : Rigged d c l) :
    Mist d c.rate p (smog R) :=
  ⟨(h.ice.snd.fst.average u.ice).fixLeft (Set.mem_univ 0),
   (h.reel.snd.average u.reel).fixLeft (Set.mem_univ 0)⟩

/-! ## Blurring the visitor angles -/

omit [Profile.Theory] in
theorem blur_batch (R : Report K) :
    blur R = ∫ᴮ δ, R.shift (keep visitors δ) ∂unitZ :=
  Report.ext
    (funext fun θ => funext fun x =>
      (batch_integral unitZ (fun δ => R.1 (θ + keep visitors δ) x)).symm)
    (funext fun θ => funext fun x =>
      (batch_integral unitZ (fun δ => R.2.1 (θ + keep visitors δ) x)).symm)
    (funext fun θ => funext fun x =>
      (batch_integral unitZ (fun δ => R.2.2 (θ + keep visitors δ) x)).symm)

namespace Skein

omit [Profile.Theory] in
theorem can_keep {X : Type} (a : Profile.Prism X) (δ) :
    a.CanShift (keep visitors δ) := by
  intro p _ _
  simp [clk_apply, keep_apply, visitors, Pin.layer]

theorem visitor {f : I → Report K}
    (h : Skein d c P L p f) (u : Rig d c P L)
    {δ : I → Ang} (hd : P.Map air.pad (fun i => keep visitors (δ i))) :
    Skein d c P L p (fun i => (f i).shift (keep visitors (δ i))) where
  yard := h.yard.translate u.yard hd fun _ _ => can_keep _ _
  ice := h.ice.translate u.ice hd fun _ _ => can_keep _ _
  reel := h.reel.translate u.reel hd fun _ _ => can_keep _ _
  neutral i k := {
    yard := fun _ => (h.neutral i k).yard _
    ice := fun _ => (h.neutral i k).ice _
    reel := fun _ => (h.neutral i k).reel _
  }

omit [Profile.Theory] in
theorem keep_map {s : Set Ang} : (Pad.loose s).Map air.pad (keep visitors) :=
  .loose (.linear .id _) fun _ _ => trivial

theorem blurred [IntegrationTheory] {f : I → Report K}
    (h : Skein d c P L p f) (u : Rig d c P L) :
    Skein d c P L p (fun i => blur (f i)) := by
  simp only [blur_batch]
  exact (((h.reindex .left).visitor (u.reindex .left)
    (δ := fun t => t.2) (keep_map.comp .right)).collect
    (μ := unitZ) (L := L) (q := 0) (by rw [unitZ_mass]; exact .one)).mono (by rw [zero_add])

theorem smog_blur [IntegrationTheory] [GenericTheory] {R : Report K}
    (h : Spun d c l p R) (u : Rigged d c l) :
    smog (blur R) = smog R := by
  rw [blur_batch, (h.family.visitor u.family (δ := fun t => t) keep_map).smog_batch u.family]
  simp only [h.smog_shift u, batch_const, unitZ_mass, one_smul]

end Skein

/-! ## Angle push-through -/

variable [GenericTheory] [IntegrationTheory]
variable {μ : MeasureZ I}

section

omit [Profile.Theory]
variable [μ.Finite] [Batched F] {f : I → Ang → F}

theorem avg_batch
    (h : LiftsOn (Function.uncurry f) (μ.set ×ˢ Set.univ)) :
    avg (batch μ f) = ∫ᴮ i, avg (f i) ∂μ := by
  simp only [avg_apply, ← batch_integral]
  exact (batch_swap (μ := μ) (ν := unitZ)
    ((Laced.lifts_iff.mpr h).mono fun _ k => ⟨k.1,trivial⟩)).symm

theorem proj_batch
    (h : LiftsOn (Function.uncurry f) (μ.set ×ˢ Set.univ)) (s θ) :
    Profile.proj s (batch μ f) θ = ∫ᴮ i, Profile.proj s (f i) θ ∂μ :=
  avg_batch (μ := μ) (f := fun i δ => f i (θ + keep s δ))
    (h.comp (.pair (.fst .id) (.add (.const _) (.linear (.snd .id) (keep s))))
      fun _ ht => ⟨ht.1,trivial⟩)

theorem slice_batch
    (h : LiftsOn (Function.uncurry f) (μ.set ×ˢ Set.univ)) (s θ) :
    slice s (batch μ f) θ = ∫ᴮ i, slice s (f i) θ ∂μ := by
  classical
  induction s using Signal.wf.induction with
  | h s ih =>
    simp only [slice_eq_apply s]
    rw [proj_batch h, batch_sub, batch_sum]
    exact congrArg (_ - ·) (Finset.sum_congr rfl fun t ht =>
      ih t (Finset.mem_filter.mp ht).2)

end

/-! ## Slice constraint -/

/-- Satisfying the linear slice relation. -/
abbrev Taut (d : Day) (R : Report K) :=
  Respond.Sliced d (d.booth.Ice d.ret) R.E R.ξ

namespace Taut

open scoped Matrix

def slack (x : KV 4) : Report K →ₗ[K] KV 4 where
  toFun R := avg (fun θ => R.ξ θ x)
  map_add' R S := map_add avg (fun θ => R.ξ θ x) (fun θ => S.ξ θ x)
  map_smul' z R := map_smul avg z (fun θ => R.ξ θ x)

def knot (s : Signal) (θ : Ang) (x : KV 4) (v : KV 4) :
    Report K →ₗ[K] Sq 4 K where
  toFun R := sectionOf s R.E θ x + EE.sym v (sectionOf s R.ξ θ x)
  map_add' R S := by
    change sectionOf s (R.E + S.E) _ _ + EE.sym _ (sectionOf s (R.ξ + S.ξ) _ _) = _
    rw [map_add, map_add]
    simp only [Pi.add_apply, (EE.sym_linear v).map_add]
    exact add_add_add_comm ..
  map_smul' z R := by
    change sectionOf s (z • R.E) _ _ + EE.sym _ (sectionOf s (z • R.ξ) _ _) = _
    rw [map_smul, map_smul]
    simp only [Pi.smul_apply, (EE.sym_linear v).map_smul, RingHom.id_apply, smul_add]

variable {R S : Report K}

section
omit [Profile.Theory] [IntegrationTheory] [GenericTheory]

theorem test :
    Taut d R ↔ (∀ x ∈ d.booth.Ice d.ret, slack x R = 0) ∧
      (∀ s : Signal, s ≠ .low → ∀ θ, ∀ x ∈ d.booth.Ice d.ret,
        knot s θ x (d.g x *ᵥ d.stem s x) R = 0) :=
  ⟨fun h => ⟨h.zero,h.jump⟩, fun h => ⟨h.1,h.2⟩⟩

theorem taut_zero : Taut d 0 :=
  test.mpr ⟨fun _ _ => map_zero _, fun _ _ _ _ _ => map_zero _⟩

theorem add (h : Taut d R) (k : Taut d S) : Taut d (R + S) := by
  rw [test] at *
  exact ⟨fun _ hx => by rw [map_add, h.1 _ hx, k.1 _ hx, add_zero],
    fun _ hs _ _ hx => by rw [map_add, h.2 _ hs _ _ hx, k.2 _ hs _ _ hx, add_zero]⟩

theorem smul (h : Taut d R) (z : K) : Taut d (z • R) := by
  rw [test] at *
  exact ⟨fun _ hx => by rw [map_smul, h.1 _ hx, smul_zero],
    fun _ hs _ _ hx => by rw [map_smul, h.2 _ hs _ _ hx, smul_zero]⟩

end

omit [GenericTheory] in
theorem shift (h : Taut d R) (g : Spun d c l p R) (u : Rigged d c l)
    (δ) : Taut d (R.shift δ) where
  zero x hx := ((g.torus_ξ u x).avg_translate δ).trans (h.zero x hx)
  jump s hs θ x hx := by
    change sectionOf s (fun ρ => R.E (ρ+δ)) θ x +
      EE.sym _ (sectionOf s (fun ρ => R.ξ (ρ+δ)) θ x) = 0
    rw [sectionOf_translate, sectionOf_translate]
    exact h.jump s hs _ x hx

theorem collect [μ.Finite] {f : I → Report K}
    (h : Skein d c (.loose μ.set) L p f)
    (u : Rig d c (.loose μ.set) L)
    (k : ∀ i ∈ μ.set, Taut d (f i)) :
    Taut d (batch μ f) where
  zero x hx :=
    (avg_batch (f := fun i θ => (f i).ξ θ x) (h.lift_ξ u x)).trans
      (batch_vanish fun i hi => (k i hi).zero x hx)
  jump s hs θ x hx := by
    let b := (EE.sym_linear (d.g x *ᵥ d.stem s x)).mk' _
    change slice s (∫ᴮ i, (fun δ => (f i).E δ x) ∂μ) θ +
      b (slice s (∫ᴮ i, (fun δ => (f i).ξ δ x) ∂μ) θ) = _
    rw [slice_batch, slice_batch, Passes.linear b μ, ← batch_add]
    · exact batch_vanish fun i hi => (k i hi).jump s hs θ x hx
    · exact h.lift_ξ u x
    · exact h.lift_E u x

def rack (d : Day) (c : Concert) (l : Label K) : Submodule K (Report K) where
  carrier := {R | R ∈ d.roll c l ∧ Taut d R}
  zero_mem' := ⟨(d.roll c l).zero_mem, taut_zero⟩
  add_mem' h k := ⟨(d.roll c l).add_mem h.1 k.1, h.2.add k.2⟩
  smul_mem' z _ h := ⟨(d.roll c l).smul_mem z h.1, h.2.smul z⟩

theorem knot_price (u : Rigged d c l) (h : Spun d c l p R)
    {q a : ℝ} {v : KV 4} (hv : Price a v) (hq : q ≤ p) (ha : q ≤ a+p)
    (s θ x) : Price q (knot s θ x v R) :=
  ((price_slice (h.torus_E u x).lift (fun δ => (h.price.2.1 δ x).2.1) s θ).mono hq).add
    (fun i j => by
      have k := price_slice (h.torus_ξ u x).lift (fun δ => (h.price.2.1 δ x).2.2) s θ
      exact (((hv i).mul (k j)).mono ha).add
        (((k i).mul (hv j)).mono (ha.trans (add_comm ..).le)))

theorem solid (u : Rigged d c l) : Solid (rack d c l) := by
  intro R h
  have r : R ∈ d.roll c l := Skein.solid_roll fun q => by
    obtain ⟨_,k,b⟩ := h q
    exact ⟨_,k.1,b⟩
  have approx (q) : ∃ S, Taut d S ∧ Spun d c l q (R - S) := by
    obtain ⟨S,k,b⟩ := h q
    exact ⟨S,k.2,Skein.of_price ((d.roll c l).sub_mem r k.1)
      (by rw [← neg_sub]; exact b.neg)⟩
  refine ⟨r,test.mpr ⟨?_,?_⟩⟩
  · intro x hx
    refine zero_of_price fun q => ?_
    obtain ⟨S,k,b⟩ := approx q
    have m : Price q (slack x (R - S)) :=
      price_avg (b.torus_ξ u x).lift fun δ => (b.price.2.1 δ x).2.2
    rwa [map_sub, (test.mp k).1 x hx, sub_zero] at m
  · intro s hs θ x hx
    obtain ⟨a,v⟩ := exists_price (d.g x *ᵥ d.stem s x)
    refine zero_of_price fun q => ?_
    obtain ⟨S,k,b⟩ := approx (max q (q-a))
    have m := knot_price u b v (le_max_left ..)
      (sub_le_iff_le_add'.mp (le_max_right ..)) s θ x
    rwa [map_sub, (test.mp k).2 s hs θ x hx, sub_zero] at m

end Taut

theorem Studio.taut_scroll [Respond.Theory] (s : Studio d c l) :
    Scroll (d.scale c l) d.tickCost 0 (d.act c l) (Taut.rack d c l) :=
  ⟨s.scroll.toCanvas,Taut.solid s.rig, fun h => ⟨s.scroll.mem h, (s.works.reply h).sliced⟩⟩

end

section
open ZoomCalc Profile Bell Respond
open scoped FastAdd Quick

variable [Zoom]
variable {I I₀ : Type} [Reps I I₀] {P : Pad I} {L : I → Label K}
variable {d : Day} {c : Concert} {l : Label K}
variable {p q r : ℝ} {e h : K} {R S : Report K}

/-! ## Mood -/

/-- Linear constraints on a report. Notably the residual obeys the
slice relation, vanishes in the prescribed foam, and the optical
error is soft. -/
structure Mood (d : Day) (h : K) (R : Report K) : Prop where
  tiled : R.Tiled d
  lofty : R.Lofty d
  muffled : R.Muffled d h
  taut : Taut d R

namespace Mood

theorem zero : Mood d h 0 :=
  ⟨Report.wired_tiled.zero,Report.wired_lofty.zero,
    Report.wired_muffled.zero,Taut.taut_zero⟩

theorem add (a : Mood d h R) (b : Mood d h S) : Mood d h (R + S) :=
  ⟨Report.wired_tiled.add a.tiled b.tiled,
   Report.wired_lofty.add a.lofty b.lofty,
   Report.wired_muffled.add a.muffled b.muffled,
   a.taut.add b.taut⟩

/-- Optical sector is soft. -/
theorem O (a : Mood d h R) (θ) {z} (hz : z ∈ d.booth.Reel d.ret) :
    R.O θ z = (smog R).2 z := by
  change _ = avg (fun δ => R.O δ z)
  rw [funext fun δ => a.muffled.soft δ θ z hz, avg_const]

theorem E_tile (a : Mood d h R) :
    Tiles d.booth.trueSpace (smog R).1 := by
  rw [smog_weather]
  exact wired_tiles unitZ fun θ _ _ hv x =>
    congrArg (fun z => z.2.1) (a.tiled.ice θ hv x)

theorem O_tile (a : Mood d h R) :
    Tiles d.booth.trueOpt (smog R).2 := by
  rw [smog_weather]
  exact wired_tiles unitZ fun θ _ _ hv x =>
    congrArg Prod.snd (a.tiled.reel θ hv x)

theorem O_lofted (a : Mood d h R) :
    Lofted (d.booth.Reel d.ret) (smog R).2 := by
  rw [smog_weather]
  exact wired_lofted unitZ fun θ _ _ i _ j k =>
    congrArg Prod.snd (a.lofty θ i j k)

theorem E_symm (a : Mood d h R) {x} (hx : x ∈ d.booth.Ice d.ret) :
    ((smog R).1 x).IsSymm := by
  rw [smog_weather, Matrix.IsSymm.ext_iff]
  exact fun i j => batch_congr (f := fun θ => R.E θ x j i)
    fun θ _ => (a.muffled.symm θ x hx).apply i j

theorem E_foam (a : Mood d h R) {x} (hx : x ∈ d.booth.Ice d.ret) (hf : x ∈ Foam h) :
    (smog R).1 x = 0 := by
  rw [smog_weather]
  exact batch_vanish fun θ _ => a.muffled.foam θ x hx hf

end Mood

theorem foam_or_sea {x} (hx : x ∈ d.booth.Ice e) (b : 1/8 ≤ h) :
    x ∈ Foam h ∨ x ∈ d.booth.Sea e := by
  rcases le_total (z x) (1/8 * wallUnit) with g | g
  · exact .inl (foam_mono b (mem_foam g))
  · exact .inr (mem_sea hx g)

theorem Quiet.ice (k : Quiet d e p R)
    (n : d.booth.Ice e ⊆ d.booth.Ice d.ret)
    (a : Mood d h R) (b : 1/8 ≤ h) :
    ∀ θ, ∀ x ∈ d.booth.Ice e, Price p (R.E θ x) := by
  intro θ x hx
  rcases foam_or_sea hx b with g | g
  · rw [a.muffled.foam θ x (n hx) g]; exact .zero
  · exact k θ x g

variable [Profile.Theory] [IntegrationTheory]

theorem Mood.shift (a : Mood d h R) (g : Spun d c l p R) (u : Rigged d c l) (δ) :
    Mood d h (R.shift δ) where
  tiled := ⟨fun _ => a.tiled.yard _, fun _ => a.tiled.ice _, fun _ => a.tiled.reel _⟩
  lofty _ := a.lofty _
  muffled := ⟨fun _ => a.muffled.symm _, fun _ => a.muffled.foam _,
    fun _ _ => a.muffled.soft _ _⟩
  taut := a.taut.shift g u δ

variable [GenericTheory]

theorem Mood.collect {μ : MeasureZ I} [μ.Finite] {f : I → Report K}
    (k : Skein d c (.loose μ.set) L p f)
    (u : Rig d c (.loose μ.set) L)
    (m : ∀ i ∈ μ.set, Mood d h (f i)) :
    Mood d h (batch μ f) where
  tiled := Report.wired_tiled μ fun _ i => (m _ i).tiled
  lofty := Report.wired_lofty μ fun _ i => (m _ i).lofty
  muffled := Report.wired_muffled μ fun _ i => (m _ i).muffled
  taut := Taut.collect k u fun _ i => (m _ i).taut

/-! ## Mood of the response and its variations -/

abbrev Depth (h : K) : Prop := h ∈ Set.Icc (1/4) 1

namespace Studio
open scoped RealArith

variable [Respond.Theory]
variable (s : Studio d c l) {W v : Cmd K}
variable (b : Depth h) (g : Ordered d c l W) (m : W.Poetic d h)
include s b g m

omit [IntegrationTheory] [GenericTheory] in
theorem mood : Mood d h (d.act c l W) where
  tiled := (s.works.reply g).tiled m.tiled
  lofty := (s.works.reply g).lofty m.lofty
  muffled := (s.day.relay_muffled s.hk s.valid b).sends g m.foamy
  taut := (s.works.reply g).sliced

variable [ArcTheory]
variable (hv : Allowed d c l q v) (n : v.Poetic d h)
include hv n

theorem mood_d1 : Mood d h (difZ (d.act c l) W v) where
  tiled := (s.day.relay_tiled s.hk s.valid).d1 g hv.space m.tiled n.tiled
  lofty := (s.day.relay_lofty s.hk s.valid).d1 g hv.space m.lofty n.lofty
  muffled := (s.day.relay_muffled s.hk s.valid b).d1 g hv.space m.foamy n.foamy
  taut := (s.taut_scroll.dif_mem g hv.space).2

theorem mood_d2 : Mood d h (difZ2 (d.act c l) W v v) where
  tiled := (s.day.relay_tiled s.hk s.valid).d2 g hv.space hv.space m.tiled n.tiled n.tiled
  lofty := (s.day.relay_lofty s.hk s.valid).d2 g hv.space hv.space m.lofty n.lofty n.lofty
  muffled := (s.day.relay_muffled s.hk s.valid b).d2
    g hv.space hv.space m.foamy n.foamy n.foamy
  taut := ((s.taut_scroll.step hv.fits).dif_mem g hv.space).2

section

omit hv n
variable {z : Cmd KC}

theorem mood_debt (hz : Allowed d c l q z) (k : z.Poetic d h) :
    Mood d h (debt (d.act c l) W z) := by
  obtain ⟨k₁,k₂⟩ := Cmd.dyed_poetic.mp k
  rw [debt, (s.day.triad s.hk s.valid g).re_var2_bar hz.pigment]
  exact (s.mood_d2 b g m hz.re k₁).add (s.mood_d2 b g m hz.im k₂)

end

/-! ## Paying down a debt

A direction with missing mean enjoys a stronger test on its debt.
This is the second use of feedback. First use the improved divergence
estimate to rescue the full first variation. Then inject that *back*
into the second divergence estimate.
-/

variable [SpoolTheory] [ElemTheory] [PorchTheory]

theorem pay_direction (he : Aperture d e)
    (no : smog (difZ (d.act c l) W v) = 0)
    (k : Quiet d e p (d.act c l W)) :
    (∀ θ, ∀ x ∈ d.booth.Ice e,
      Price (p + q - 3*d.tickCost) ((difZ (d.act c l) W v).E θ x)) ∧
    Echo d e (desk (d.act c l W)) (p + q + q - 5*d.tickCost)
      (difZ2 (d.act c l) W v v) := by
  have t := s.mood_d1 b g m hv n
  have a := s.echo_d1 he g hv k le_rfl
  have f := s.rescue he g (s.day.skein_d1 s.hk s.valid.visible g hv)
    t.muffled.symm t.taut (fun x _ => by
      change Price _ ((smog _).1 x)
      rw [no]
      exact Price.zero) a
  rw [show p+q-2*d.tickCost-d.tickCost = p+q-3*d.tickCost by rarith] at f
  exact ⟨f.ice (s.narrower he) t (le_trans (by norm_num) b.1),
    s.echo_d2 he g hv k f le_rfl⟩

omit hv n

theorem pay (he : Aperture d e)
    {z : Cmd KC} (hz : Allowed d c l q z) (j : z.Poetic d h)
    (no : smog (var1 (d.act c l) W z) = 0)
    (k : Quiet d e p (d.act c l W)) :
    (∀ θ, ∀ x ∈ d.booth.Ice e,
      Price (p + q - 3*d.tickCost) ((var1 (d.act c l) W z).E θ x)) ∧
    Echo d e (desk (d.act c l W)) (p + q + q - 5*d.tickCost)
      (debt (d.act c l) W z) := by
  obtain ⟨j₁,j₂⟩ := Cmd.dyed_poetic.mp j
  have no₁ := smog_re (var1 (d.act c l) W z)
  have no₂ := smog_im (var1 (d.act c l) W z)
  rw [no,Tint.re_zero,var1,tint,Tint.re_pack] at no₁
  rw [no,Tint.im_zero,var1,tint,Tint.im_pack] at no₂
  obtain ⟨p₁,k₁⟩ := s.pay_direction b g m hz.re j₁ he no₁ k
  obtain ⟨p₂,k₂⟩ := s.pay_direction b g m hz.im j₂ he no₂ k
  constructor
  · intro θ x hx
    change Price _ (Tint.pack
      ((difZ (d.act c l) W (Tint.re z)).E θ x)
      ((difZ (d.act c l) W (Tint.im z)).E θ x) : Sq 4 KC)
    rw [Tint.price_iff (A := Sq 4 K),Tint.re_pack,Tint.im_pack]
    exact ⟨p₁ θ x hx,p₂ θ x hx⟩
  · rw [debt,(s.day.triad s.hk s.valid g).re_var2_bar hz.pigment]
    exact k₁.add k₂ s he
      (s.day.skein_d2 s.hk s.valid.visible g hz.re hz.re)
      (s.day.skein_d2 s.hk s.valid.visible g hz.im hz.im)

end Studio

end

open ZoomCalc Profile Bell Respond
open scoped FastAdd Quick

variable [Zoom]

/-! ## Taylor of the angle-mean errors -/

theorem Scroll.listen_space [ArcTheory] {A B C : Type} [AddCommGroup A] [Module K A]
    [AddCommGroup B] [Module K B] [Prices B] [Arcs B] [Tested B] [PriceComplete B]
    [AddCommGroup C] [Module K C] [Prices C] [Arcs C] [Tested C]
    {s : Scale A} {r p m : ℝ} {f : A → B} {V} {L : B → C}
    (h : Scroll s r p f V) (k : Mic V m L) :
    Canvas s r (p-m) (fun x => L (f x)) where
  price hx := k.listens (h.mem hx) (h.price hx)
  arc hx hv := Tested.arc fun M j => by
    have mk : Mic V m (fun b => M (L b)) := {
      add := fun a b => by rw [k.add a b, map_add]
      smul := fun _ a => by rw [k.smul _ a, map_smul]
      listens := fun a b => j.price (k.listens a b) }
    exact (h.listen mk).arc hx hv

theorem smog_pack (R S : Report K) :
    smog (Tint.pack R S : Report KC) = Tint.pack (smog R) (smog S) := by
  apply Tint.ext
  · rw [← smog_re,Tint.re_pack,Tint.re_pack]
  · rw [← smog_im,Tint.im_pack,Tint.im_pack]

/-- Angle-mean error. -/
def fog (d : Day) (c : Concert) (l : Label K) (W : Cmd K) :=
  smog (d.act c l W)

namespace Studio

variable [Profile.Theory] [IntegrationTheory] [GenericTheory]
variable {d : Day} {c : Concert} {l : Label K} (s : Studio d c l)
include s

theorem mic_smog : Mic (d.roll c l) 0 smog where
  add _ _ := smog_add ..
  smul _ _ := smog_smul ..
  listens h a := by rw [sub_zero]; exact (Skein.of_price h a).smog_price s.rig

variable [Respond.Theory] [ArcTheory]

theorem fog_canvas : Canvas (d.scale c l) d.tickCost 0 (fog d c l) :=
  sub_zero (0 : ℝ) ▸ s.scroll.listen_space s.mic_smog

variable {W : Cmd K} (h : Ordered d c l W)
include h

theorem fog_triad : Triadic (fog d c l) W (d.scale c l).space :=
  s.fog_canvas.triadic h.fits

theorem smog_v1 {z} (hz : z ∈ d.palette c l) :
    smog (var1 (d.act c l) W z) = var1 (fog d c l) W z := by
  rw [var1,tint,smog_pack]
  exact congrArg₂ _ (s.scroll.dif s.mic_smog h hz.1).symm
    (s.scroll.dif s.mic_smog h hz.2).symm

theorem smog_v2 {v w} (hv : v ∈ d.palette c l) (hw : w ∈ d.palette c l) :
    smog (var2 (d.act c l) W v w) = var2 (fog d c l) W v w := by
  have e {a b} (ha : a ∈ (d.scale c l).space) (hb : b ∈ (d.scale c l).space) :
      smog (difZ (fun y => difZ (d.act c l) y b) W a) =
        difZ2 (fog d c l) W a b :=
    (s.scroll.listen_iter s.mic_smog h 2 (v := ![a,b])
      (by intro i; fin_cases i; exact ha; exact hb)).symm
  rw [var2,tint2,smog_pack,smog_add,smog_sub]
  rw [e hv.1 hw.1, e hv.1 hw.2, e hv.2 hw.1, e hv.2 hw.2]
  rfl

theorem smog_v3 {u v w}
    (hu : u ∈ d.palette c l) (hv : v ∈ d.palette c l) (hw : w ∈ d.palette c l) :
    smog (var3 (d.act c l) W u v w) = var3 (fog d c l) W u v w := by
  have e {a b z} (ha : a ∈ (d.scale c l).space)
      (hb : b ∈ (d.scale c l).space) (hz : z ∈ (d.scale c l).space) :
      smog (difZ (fun y => difZ (fun t => difZ (d.act c l) t z) y b) W a) =
        difZ3 (fog d c l) W a b z :=
    (s.scroll.listen_iter s.mic_smog h 3 (v := ![a,b,z])
      (by intro i; fin_cases i; exact ha; exact hb; exact hz)).symm
  rw [var3,tint3,smog_pack]
  simp only [smog_add,smog_sub,e,hu.1,hu.2,hv.1,hv.2,hw.1,hw.2]
  rfl

theorem smog_debt {z} (hz : z ∈ d.palette c l) :
    smog (debt (d.act c l) W z) =
      Tint.re (var2 (fog d c l) W z (Tint.bar z)) := by
  rw [debt,smog_re,s.smog_v2 h hz (bar_mem_pigment hz)]

end Studio

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.Metre
