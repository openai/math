module

import OAI.MathematicalPhysics.VacuumCollapse.IVEastRebase
import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Ha.Wiring
import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Ha.StabPBWindLabel
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ha.IVTaylorDefs
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.Stabilization.East

open scoped Names

open_stabilization_methods

open Stabilization

/-!
# Locality of a station on a region containing the channels

Everything here concerns whole-line fields; we use only algebraic
congruences and the supports of the sensor inputs. No PDE or causal
propagation yet.
-/

set_option autoImplicit false
noncomputable section
open SmoothBranching
open scoped VacuumCollapse.Extensions.Matrix
open Stabilization.Branching

open Set Filter SmoothBranching.Ultra Stabilization.Branching.Ultra SmoothBranching.Ha Stabilization.Branching.Ha SmoothBranching.EAlg Stabilization.Branching.EAlg SmoothBranching.Ground Stabilization.Branching.Ground SmoothBranching.Micro Stabilization.Branching.Micro
open scoped Topology ContDiff ENat Matrix Matrix.Norms.Elementwise
open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Elementwise

sb_fix_matrix

local notation "U" => Ground (Ten ℝ)

local notation "X" => Vec ℝ

variable {W : Set (V 4)}

def SameOn (W : Set (V 4)) {E : Type} (u v : Ground E) : Prop :=
  ∀ ⦃t x⦄, tx t x ∈ W → u t x = v t x

namespace SameOn

variable {E : Type} {u v : Ground E}

theorem eqOn (h : SameOn W u v) :
    EqOn u.uncurry v.uncurry W :=
  fun _ hz => h (by rwa [tx_sp])

theorem of_eqOn (h : EqOn u.uncurry v.uncurry W) :
    SameOn W u v :=
  fun _ _ hz => by simpa only [uncurry_tx] using h hz

theorem symm (h : SameOn W u v) : SameOn W v u :=
  fun _ _ hz => (h hz).symm

end SameOn

theorem jets_core {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {u v : Ground E} {K : Set (V 3)}
    (hk : sp ⁻¹' K ⊆ closure (interior (sp ⁻¹' K)))
    (hu : Profile 2 u) (hv : Profile 2 v)
    (he : ∀ t, ∀ x ∈ K, u t x = v t x) :
    SameOn (sp ⁻¹' K) u.j2 v.j2 := by
  refine SameOn.of_eqOn ((EqOn.closure ?_ (hu.j2 (k := 0)).cd.continuous
    (hv.j2 (k := 0)).cd.continuous).mono hk)
  rw [uncurry_j2, uncurry_j2]
  intro z hz
  apply WJ.j2_congr
  exact (isOpen_interior.eventually_mem hz).mono fun _ h => he _ _ (interior_subset h : _ ∈ sp ⁻¹' K)

/-- Same channels; fields and settings agree through
the orders needed by the reduced wave residual. -/
structure Germ (W : Set (V 4)) (s : Setup) (u : U) (s' : Setup) (u' : U) : Prop where
  locus : s.locus ⊆ W
  channels : ∃ b, s' = {s with localS := b}
  jets : SameOn W u.j2 u'.j2
  settings : SameOn W s.localS.j1 s'.localS.j1

namespace Germ

variable {s s' : Setup} {u u' : U}
variable (h : Germ W s u s' u')
include h
variable (τ : ℝ)
local notation "e" => s.plain τ
local notation "f" => s'.plain τ

omit h in
theorem of_open {V : Set (SmoothBranching.V 4)} (hop : IsOpen V) (hs : s.locus ⊆ W) (hw : W ⊆ V)
    (hc : ∃ b, s' = {s with localS := b})
    (hu : SameOn V u u') (he : SameOn V s.localS s'.localS) :
    Germ W s u s' u' := by
  refine ⟨hs,hc,SameOn.of_eqOn ?_,SameOn.of_eqOn ?_⟩
  · rw [uncurry_j2, uncurry_j2]
    exact fun _ hz => WJ.j2_congr (hu.eqOn.eventuallyEq_of_mem (hop.mem_nhds (hw hz)))
  · rw [uncurry_j1, uncurry_j1]
    exact fun _ hz => WJ.j1_congr (he.eqOn.eventuallyEq_of_mem (hop.mem_nhds (hw hz)))

theorem symm : Germ W s' u' s u := by
  obtain ⟨_,rfl⟩ := h.channels
  exact ⟨h.locus, ⟨_,rfl⟩, h.jets.symm, h.settings.symm⟩

theorem jet : SameOn W u.j1 u'.j1 :=
  fun _ _ hz => congrArg Prod.fst (h.jets hz)

theorem field : SameOn W u u' :=
  fun _ _ hz => congrArg Prod.fst (h.jet hz)

theorem probe {n} : (e).probe n ⊆ W := by
  intro z hz
  apply h.locus
  have eq : (e).sensors = s.sensors := s.expand_sensors 0
  exact .inl (eq ▸ hz.2)

theorem collect {v v' : U} {c c' : Ground X} (hv : SameOn W v v') (hc : SameOn W c c') :
    (e).collect v c = (f).collect v' c' := by
  obtain ⟨_,rfl⟩ := h.channels
  exact Signals.at_ext fun _ =>
    (e).collect_congr (hv.eqOn.mono (h.probe τ)) (hc.eqOn.mono (h.probe τ))

theorem offset : (e).offset = (f).offset := by
  obtain ⟨_,rfl⟩ := h.channels
  rfl

theorem act : (e).act = (f).act := by
  obtain ⟨_,rfl⟩ := h.channels
  rfl

theorem base : SameOn W (e).envBase (f).envBase :=
  fun _ _ hz => Prod.ext (h.settings hz) rfl

variable (D : Doctrine)

theorem signals : D.signals e u = D.signals f u' := by
  rw [D.signals_eq, D.signals_eq, h.offset τ]
  refine congrArg₂ (· + ·) (h.collect τ h.field ?_) rfl
  intro t x hz
  rw [Doctrine.localC, Doctrine.localC, h.base τ hz, h.jet hz]

theorem env : SameOn W (D.env e u) (D.env f u') := by
  intro t x hz
  unfold Doctrine.env
  rw [h.signals τ D, (h.act τ)]
  exact congrArg₂ (· + ·) (h.base τ hz) rfl

theorem state : SameOn W (D.state e u) (D.state f u') :=
  fun _ _ hz => Prod.ext (h.env τ D hz) (h.jets hz)

theorem C : SameOn W ((e).C u) ((f).C u') :=
  fun _ _ hz => congrArg orthodox.C (Prod.ext (h.env τ orthodox hz) (h.jet hz))

theorem denv (v : U) : D.denv e u v = D.denv f u' v := by
  have ha : D.dsignals e u v = D.dsignals f u' v := by
    rw [D.dsignals_eq, D.dsignals_eq]
    refine h.collect τ (fun _ _ _ => rfl) (fun _ _ hz => ?_)
    rw [Doctrine.dlocalC, Doctrine.dlocalC, h.base τ hz, h.jet hz]
  exact (congr (h.act τ) ha :)

theorem d2env (v w : U) : D.d2env e u v w = D.d2env f u' v w := by
  have hc : SameOn W (D.d2localC e u v w) (D.d2localC f u' v w) := by
    intro t x hz
    rw [Doctrine.d2localC, Doctrine.d2localC, h.base τ hz, h.jet hz]
  have ha : D.d2signals e u v w = D.d2signals f u' v w :=
    Prod.ext rfl (Prod.ext
      (congrArg Signals.c (h.collect τ (v := 0) (v' := 0) (fun _ _ _ => rfl) hc) :) rfl)
  exact (congr (h.act τ) ha :)

theorem deval (v : U) : SameOn W (D.deval e u v) (D.deval f u' v) := by
  intro t x hz
  unfold Doctrine.deval Doctrine.devalξ
  rw [h.state τ D hz]
  have eq := h.denv τ D v
  unfold Doctrine.denv at eq
  rw [eq]

theorem d2eval (v w : U) : SameOn W (D.d2eval e u v w) (D.d2eval f u' v w) := by
  intro t x hz
  unfold Doctrine.d2eval
  rw [h.state τ D hz, h.denv τ D v, h.denv τ D w, h.d2env τ D]

theorem auxState : SameOn W ((e).auxState u) ((f).auxState u') :=
  fun _ _ hz => Prod.ext (h.env τ orthodox hz) (h.jet hz)

theorem aux (a : Aux) (w : Ground X) :
    SameOn W ((e).aux a u w) ((f).aux a u' w) := by
  have delay_eq : a.delay (e).setup = a.delay (f).setup := by
    obtain ⟨_,rfl⟩ := h.channels
    rfl
  intro t x hz
  unfold Scene.aux Scene.auxLC Aux.lc Scene.auxDelay
  rw [h.auxState τ hz, ← delay_eq,
    a.act_state_congr (s := (e).setup) (fun _ _ hs => h.auxState τ (h.locus (.inl hs))) (h.auxState τ hz)]

theorem recenter : SameOn W (s.recenter τ u).localS (s'.recenter τ u').localS := by
  intro t x hz
  rw [s.recenter_localS, s'.recenter_localS]
  simp only [Pi.add_apply, h.C τ hz]
  exact congrArg₂ (· + ·) (congrArg Prod.fst (h.settings hz)) rfl

omit h in
theorem of_rebase {V : Set (SmoothBranching.V 4)} (hop : IsOpen V) (hs : s.locus ⊆ W) (hw : W ⊆ V)
    (hu : SameOn V u u') :
    Germ W (s.rebase u) u (s.rebase u') u' :=
  have g : Germ V s u s u' :=
    of_open hop (hs.trans hw) Subset.rfl ⟨_,rfl⟩ hu (fun _ _ _ => rfl)
  of_open hop hs hw ⟨_,rfl⟩ hu (g.recenter 1)

omit h in
theorem of_recenter {K : Set (V 3)}
    (hk : sp ⁻¹' K ⊆ closure (interior (sp ⁻¹' K))) (hs : s.locus ⊆ sp ⁻¹' K)
    (hr : Profile 2 s.localS) (hr' : Profile 2 (s.recenter τ u').localS)
    (hz : ∀ t, ∀ x ∈ K, (s.plain τ).C u t x = 0)
    (hj : SameOn (sp ⁻¹' K) u.j2 u'.j2) :
    Germ (sp ⁻¹' K) s u (s.recenter τ u') u' := by
  have g : Germ (sp ⁻¹' K) s u s u' :=
    ⟨hs, ⟨_,rfl⟩, hj, fun _ _ _ => rfl⟩
  refine ⟨hs, ⟨_,rfl⟩, hj, fun _ _ hx => congrArg Prod.fst (jets_core hk hr hr' ?_ hx)⟩
  intro t x hx
  rw [← g.recenter τ (show tx t x ∈ sp ⁻¹' K by simpa using hx), s.recenter_localS]
  simp [hz t x hx, PDE.Ein.target]

variable {K : Set (V 3)} (hk : ∀ z, sp z ∈ K → z ∈ W)
include hk

theorem damped {P} (hd : (e).Damped P u K) : (f).Damped P u' K := by
  obtain ⟨d,hp,hc,hz⟩ := hd
  refine ⟨d,hp,hc,fun z hx => ?_⟩
  have hm := hk z hx
  unfold Scene.env
  rw [← (h.env τ orthodox).eqOn hm, ← (h.C τ).eqOn hm, ← h.field.eqOn hm]
  exact hz z hx

theorem armored {c} (ha : (e).Armored u K c) : (f).Armored u' K c := by
  intro a w hw hf he
  refine ha a w hw hf (fun t ht x hx => ?_)
  rw [h.aux τ a w (hk _ (by rwa [sp_tx]))]
  exact he t ht x hx

end Germ

end

end OAI.MathematicalPhysics.VacuumCollapse.Stabilization.East
