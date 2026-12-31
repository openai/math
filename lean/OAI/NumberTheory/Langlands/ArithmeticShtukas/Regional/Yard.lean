module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Current.BriefCurrent
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Regional.Alley
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Regional.Glade

/-!
# Geography common to the campaign angles in generic rooms
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Regional

open LatticeModifications Supply Gig Latitude Clearance
open Filter Topology

variable {F : Type} [Field F] [NumberField F] {g : Config F}
variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Evaluators K]
variable {I : Type}

variable {J : Type} {U : UFrame I} {V : UFrame J}
variable {S : Finset Nat.Primes} {Pr : Price g K} {b : U.Branch V} {r : Stage g.d.N}
variable {a : Glade g K} {x : Ramp g.clock I} {s : Sign} {fc : Col → g.clock.Color}

variable {δ : Nat.Primes} {l : g.setup.Scope δ}

theorem Glade.Hot.left_sub (h : a.Hot Pr S r U x s fc) : s.pair.fx ⊆ x.shape :=
  Finset.subset_union_left.trans h.subset

theorem Glade.Hot.right_sub (h : a.Hot Pr S r U x s fc) : s.pair.fy ⊆ x.shape :=
  Finset.subset_union_right.trans h.subset

structure Yard (x : Ramp g.clock I) (b : U.Branch V) (T : J → AlleyTerrain l) : Prop where
  colors : ∀ᶠ j in V.f, (T j).colors = x.colors (b.base j)
  side (j z) : (T j).side z = false
  tags (j n m) : (T j).venue.tag n = (T j).venue.tag m

namespace Yard

variable {T : J → AlleyTerrain l}
variable (h : a.Hot Pr S r U x s fc) (z : Yard x b T)
include z

theorem current :
    Current b x.shape (settlementSchedule 0 x) (fun j => (T j).sched) 0 := by
  apply Current.visit (l := 0) (by rw [sub_self]; exact tendsto_const_nhds)
  intro a _
  filter_upwards [z.colors] with j hj
  change g.clock.shift (-0) ((T j).colors a) = _
  rw [hj]
  try rfl

theorem copies {X : s.pair.fx → ℚ} {Y : s.pair.fy → ℚ} (e : a.Red U x s fc X Y) :
    ∃ f : s.pair.fx ≃ s.pair.fy, (∀ c, X c = Y (f c)) ∧
      ∀ᶠ j in V.f, ∀ c : s.pair.fx,
        (T j).colors c = (T j).colors (f c) ∧ (T j).side c = (T j).side (f c) := by
  obtain ⟨f,eq,ev⟩ := e.copies
  refine ⟨f,eq,?_⟩
  filter_upwards [z.colors, b.tendsto.eventually ev] with j hj h c
  rw [hj,z.side,z.side]
  exact ⟨h c,rfl⟩

include h

theorem match_hubs : ∀ᶠ j in V.f, (T j).colors s.left = (T j).colors s.right := by
  filter_upwards [z.colors,b.tendsto.eventually h.hubs] with j hj e
  rw [hj]
  exact e

theorem hues (c) (hc : c ∈ x.shape) :
    Tendsto (fun j => (T j).colors c) V.f (𝓝 (fc c)) :=
  ((h.paints c hc).comp b.tendsto).congr'
    (z.colors.mono fun _ e => congrFun e.symm _)

variable {t : AlleyTerrain l} (cl : Terrain.Climate V x.shape T t)
include cl

theorem limit (c) (hc : c ∈ x.shape) : t.colors c = fc c :=
  tendsto_nhds_unique (cl.colors c hc) (z.hues h c hc)

theorem hub : t.colors s.left = fc s.left :=
  z.limit h cl _ (h.left_sub s.left.2)

theorem mild : Mild a.D s.pair.face t.colors :=
  h.mild.congr fun c hc => z.limit h cl c (h.subset hc)

theorem lush {X : s.pair.fx → ℚ} {Y : s.pair.fy → ℚ}
    (e : a.Red U x s fc X Y) :
    Lush a.D s.pair.fx t.colors X ∧ Lush a.D s.pair.fy t.colors Y :=
  ⟨e.left.congr fun c hc => z.limit h cl c (h.left_sub hc),
   e.right.congr fun c hc => z.limit h cl c (h.right_sub hc)⟩

end Yard

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Regional
