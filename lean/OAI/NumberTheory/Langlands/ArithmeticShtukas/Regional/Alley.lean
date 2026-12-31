module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Config.LandDefs
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Regional.Pass
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Regional.Pass.Hot.TwinHue

/-!
# One map for all alleys in a campaign

Most year-weather conditions in either campaign at a regular room
require knowing only that its tags are common across venues and how
to locate its points in the original county. This interface avoids
having to unfold constructions of the campaigns themselves.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Regional

open LatticeModifications Supply Gig Latitude Clearance
open Filter Topology

variable {F : Type} [Field F] [NumberField F] {g : Config F}
variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Evaluators K]
variable {I : Type}

variable {δ : Nat.Primes} {l : g.setup.Scope δ}
variable {J : Type}

abbrev AlleyTerrain (l : g.setup.Scope δ) := Terrain l fun _ => g.slot l

structure Alley (v : LongVisit g K I) (x : Ramp g.clock I)
    (b : J → I) (T : J → AlleyTerrain l) : Prop where
  colors (j a) : (T j).colors a = g.clock.shift (-v.lag (b j)) (x.colors (b j) a)
  side (j a) : (T j).side a = false
  tags (j n m) : (T j).venue.tag n = (T j).venue.tag m

namespace Alley

variable {v : LongVisit g K I} {x : Ramp g.clock I} {T : J → AlleyTerrain l}

theorem reindex {H : Type} {b : J → I}
    (s : Alley v x b T) (r : H → J) : Alley v x (b ∘ r) (T ∘ r) :=
  ⟨fun _ => s.colors _, fun _ => s.side _, fun _ => s.tags _⟩

variable {p : Pass g K I} {Pr : Price g K} {U : UFrame I} {V : UFrame J}
variable {c : County g K I} {s : Sign} {fc : Col → g.clock.Color} {b : J → I}
variable (h : p.Hot Pr U c x s fc) (z : Alley p.v x b T) (hb : Tendsto b V.f U.f)
include z hb

theorem copies {X : s.pair.fx → ℚ} {Y : s.pair.fy → ℚ}
    (r : p.Red U x s fc X Y) :
    ∃ e : s.pair.fx ≃ s.pair.fy, (∀ a, X a = Y (e a)) ∧
      ∀ᶠ j in V.f, ∀ a : s.pair.fx, (T j).colors a = (T j).colors (e a) ∧
        (T j).side a = (T j).side (e a) := by
  obtain ⟨e,cop,ev⟩ := r.copies
  refine ⟨e,cop,(hb.eventually ev).mono ?_⟩
  intro j f a
  rw [z.colors, z.colors, f a, z.side, z.side]
  exact ⟨rfl,rfl⟩

include h

theorem match_hubs : ∀ᶠ j in V.f, (T j).colors s.left = (T j).colors s.right := by
  filter_upwards [hb.eventually h.shot.tunes.hubs] with j e
  change x.colors (b j) s.left = x.colors (b j) s.right at e
  rw [z.colors, z.colors, e]

theorem hues (a) (ha : a ∈ x.shape) :
    Tendsto (fun j => (T j).colors a) V.f (𝓝 (p.fold fc a)) := by
  simp_rw [z.colors]
  exact (h.folds a ha).comp hb

variable {t : AlleyTerrain l}
variable (cl : Terrain.Climate V x.shape T t)
include cl

theorem limit (a) (ha : a ∈ x.shape) : t.colors a = p.fold fc a :=
  tendsto_nhds_unique (cl.colors a ha) (z.hues h hb a ha)

theorem hub : t.colors s.left = p.hub s fc :=
  z.limit h hb cl _ h.shot.tunes.xm

theorem mild : Mild p.D s.pair.face t.colors :=
  h.mild.congr fun a ha => z.limit h hb cl a (h.subset ha)

theorem lush {X : s.pair.fx → ℚ} {Y : s.pair.fy → ℚ}
    (r : p.Red U x s fc X Y) :
    Lush p.D s.pair.fx t.colors X ∧ Lush p.D s.pair.fy t.colors Y :=
  ⟨r.left.congr fun a ha => z.limit h hb cl a (h.left_sub ha),
   r.right.congr fun a ha => z.limit h hb cl a (h.right_sub ha)⟩

end Alley

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Regional
