module

public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.StationAtelier
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.StationFlow
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.GaugeBox
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab

/-!
# Tuning workshops on fixed tape boxes

See `Atelier` for data. Specify genuine local charts with cube bounds
in both coordinate systems. Used in probes and genericity (Hp, Xp).
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

open SmoothBranching

open SmoothBranching.Ultra Filter Topology
open scoped SmoothBranching.FastInstances SmoothBranching.Weyl.Fast

variable {θ : Turf} {n : ℕ} {B : Finset Meter}

structure View.Boxed (w : Budget) (b : Hy Ultra.Box) (x : HC (View B)) : Prop where
  fst (i) : x.1 ≲g[w, (Page.gauge i).box b] 1
  snd : x.2 ≲g[w, Gauge.ofNorm.box b] 1

variable [Cusp.Engine]

structure Shot.Boxed (w : Budget) (b : Hy Ultra.Box) (t : HC (Shot θ n B)) : Prop where
  delta : t.delta ≲g[w, Gauge.ofNorm.box b] 1
  z : t.z ≲g[w, Gauge.ofNorm.box b] 1
  tape (i) : t.tape ≲g[w, (Page.gauge i).box b] 1
  xi : t.xi ≲g[w, slotGauge.box b] 1
  knobs : t.cmd.knobs ≲g[w, dialGauge.box b] 1
  u : t.u ≲g[w, (Ground.Iso (θ.S - 100) Set.univ).box b] 1
  v : t.v ≲g[w, (Ground.Iso θ.pitch Set.univ).box b] 1
  slots : t.slots ≲g[w, (Gauge.ofNorm.cube θ.pitch Set.univ).box b] 1
  rem : t.rem ≲g[w, (Ground.Wave θ.crown Set.univ).box b] 1

namespace Atelier

variable (a : Atelier θ n B)

structure Chart (s : Console θ) (R : ℝ) (U V : Set (View B)) : Prop extends
    a.Basic s R U V where
  level_cont : ContinuousOn a.level U
  release_cont : ContinuousOn a.release V
  cold : s.Cold
  routed : a.recipe.Routed s
  built : a.recipe.Built s n
  air {x} : x ∈ U → (a.play x).OnAir
  primitives : ∃ L > 0, ∀ x ∈ U, ∃ q : Page,
    Function.support q ⊆ Page.box L ∧ Page.long θ q = (a.play x).tape
  close {x : View B} {y : Hy (View B)} : x ∈ U → Near (𝓝 x) y →
    (a.play x).Close (a.play y).toConsole

  level_box {w} {b : Hy Ultra.Box} {x : HC (View B)} :
    Ev (b.dim ≤ 6) → Ev (b.At (x ∈ U)) → View.Boxed w b x →
    View.Boxed w b (a.level x)
  release_box {w} {b : Hy Ultra.Box} {x : HC (View B)} :
    Ev (b.dim ≤ 6) → Ev (b.At (x ∈ V)) → View.Boxed w b x →
    View.Boxed w b (a.release x)
  raw_box {w} {b : Hy Ultra.Box} {x : HC (View B)} :
    Ev (b.dim ≤ 6) → Ev (b.At (x ∈ V)) → View.Boxed w b x →
    Shot.Boxed w b (a.raw x)

variable {a} {s : Console θ} {R : ℝ} {U V : Set (View B)}

theorem Chart.play_box (h : a.Chart s R U V) {w} {b : Hy Ultra.Box} {x : HC (View B)}
    (hd : Ev (b.dim ≤ 6)) (hx : Ev (b.At (x ∈ U))) (hb : View.Boxed w b x) :
    Shot.Boxed w b (a.play x) :=
  h.raw_box hd (hx.mono fun hi _ hs => h.level (hi hs)) (h.level_box hd hx hb)

theorem Chart.play_cold (h : a.Chart s R U V) {x} (hx : x ∈ U) :
    (a.play x).Cold :=
  (h.cast x hx).cold h.cold

theorem Chart.play_built (h : a.Chart s R U V) {x} (hx : x ∈ U) :
    Page.Built θ (a.play x).tape :=
  h.primitives.elim fun L ⟨hL, hp⟩ => ⟨L, hL, (hp x hx).imp fun _ ⟨h₁, h₂⟩ => ⟨h₁, h₂.symm⟩⟩

theorem Chart.close_zero (h : a.Chart s R U V) {y : Hy (View B)} (hy : Near (𝓝 0) y) :
    s.Close (a.play y).toConsole := by
  have hh := h.close h.zero hy
  rw [h.play_zero] at hh
  exact hh

theorem Chart.restrict (h : a.Chart s R U V) {W : Set (View B)}
    (hw : W ⊆ U) (hop : IsOpen W) (hz : 0 ∈ W) :
    a.Chart s R W (V ∩ a.release ⁻¹' W) where
  board := h.board
  insert_eq := h.insert_eq
  seed := h.seed
  open_u := hop
  open_v := h.release_cont.isOpen_inter_preimage h.open_v hop
  zero := hz
  level _ hx := ⟨h.level (hw hx), by
    rw [Set.mem_preimage, h.release_level (hw hx)]
    exact hx⟩
  release _ hx := hx.2
  release_level _ hx := h.release_level (hw hx)
  level_release _ hx := h.level_release hx.1
  level_zero := h.level_zero
  play_zero := h.play_zero
  z x hx := h.z x (hw hx)
  cast x hx := h.cast x (hw hx)
  level_cont := h.level_cont.mono hw
  release_cont := h.release_cont.mono Set.inter_subset_left
  cold := h.cold
  routed := h.routed
  built := h.built
  air hx := h.air (hw hx)
  primitives := h.primitives.imp fun _ ⟨hl, hp⟩ => ⟨hl, fun _ hx => hp _ (hw hx)⟩
  close hx := h.close (hw hx)
  level_box hd hx := h.level_box hd (hx.mono fun hi _ hs => hw (hi hs))
  release_box hd hx := h.release_box hd (hx.mono fun hi _ hs => (hi hs).1)
  raw_box hd hx := h.raw_box hd (hx.mono fun hi _ hs => (hi hs).1)

/-- Shrink to enforce a property known for infinitesimal inputs. -/
theorem Chart.tighten (h : a.Chart s R U V) (p : View B → Prop)
    (hp : ∀ x : Hy (View B), Near (𝓝 0) x → Ev (p x)) :
    ∃ U' ⊆ U, ∃ V' ⊆ V, a.Chart s R U' V' ∧ ∀ x ∈ U', p x := by
  have he : ∀ᶠ x in 𝓝 0, p x := eventually_iff_near.mpr hp
  obtain ⟨W, hw, hop, hz⟩ := mem_nhds_iff.mp
    (inter_mem (h.open_u.mem_nhds h.zero) he)
  have hu : W ⊆ U := fun _ hx => (hw hx).1
  exact ⟨W, hu, _, Set.inter_subset_left, h.restrict hu hop hz, fun _ hx => (hw hx).2⟩

end Atelier

class DeskAtelierAPI [DeskService] : Prop where
  make {θ : Turf} {d : Desk θ} (h : d.Works) (hb : d.recipe.Built d.base d.n)
      (R : ℝ) (hR : 0 < R) :
    ∃ (a : Atelier θ d.n d.B) (U V : Set (View d.B)), a.recipe = d.recipe ∧
      a.Chart d.base R U V ∧
      (∀ x, a.play x = d.deck.play (a.feed d.base x.1) x.2) ∧
      (∀ x : Hy (View d.B), Near (𝓝 0) x → d.Flow (a.feed d.base x.1) x.2 (a.play x))
  nudge {θ : Turf} {d : Desk θ} (h : d.Works) (hb : d.recipe.Built d.base d.n)
      (p : Page) (hp : Page.Built θ p) (τ : Hy ℝ) (hτ : τ ≺ 1) :
    ∃ t : Hy (Shot θ d.n d.B),
      d.Flow (d.base.center (d.recipe.shift (τ • p))) 0 t ∧
      Ev (Page.Built θ t.tape) ∧ Ev (t.tape = τ • p + (d.recipe.play t.z t.delta).1)

end
end

end OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab
