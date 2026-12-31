module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Stage.Primed
public import OAI.NumberTheory.Langlands.BlochKato.TP.Local.Near.Stem
public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Spools.SpoolsWarp
public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.WarpCap
public import OAI.NumberTheory.Langlands.BlochKato.TP.Tower.Stone
import OAI.NumberTheory.Langlands.BlochKato.TP.Point.Length
import OAI.NumberTheory.Langlands.BlochKato.TP.Point.Stone
import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Fabric.CapStone

/-!
# Fabric en fête: vertical properties
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Local.Near

open Local Studio

open Function DC

structure Lucid (p : ℕ) {E : Point} (T : Tower E.R) : Prop where
  flat : T.Flat p
  stone : T.Stone

variable {K : Type} [Group K] [TopologicalSpace K] [IsTopologicalGroup K]
  [CompactSpace K] [MeasurableSpace K] [BorelSpace K]
variable {p : ℕ} [Fact p.Prime]
variable {S : Stage K} {T : Finset ℕ} {x y z : ℕ}
variable {c d : Paint K} {C : Set (Paint K)} {t : ℝ}
local notation:max "τ" x:arg => timer p (tack K x)
variable {L : List (ℝ →+o Paint K)}
local notation:max "X" => S.spools.warp p
local notation:max "F" m:arg => Warp.F (S.spools.warp p) m
local notation:max "Σ₀" M:arg => LiftChain.cycles M 0

abbrev Forum (S : Stage K) := S.Primed

namespace Forum
variable (w : Forum S)
include w

lemma weave (m) : Weave S (F m) :=
  ⟨w.loom _,w.boost _⟩


lemma flat (hc : Full T C) : ((X).slot C d).Flat p :=
  (w.vertical.warp_flat p).slot hc.forest.finite
    (fun m => (w.weave m).loom.reg hc.forest) d

lemma polish (hc : Full T C) (d m) : ((F m).slot C d).Polished :=
  w.perfect _ hc.forest.finite ((w.weave m).loom.reg hc.forest) d

lemma stone (hc : Full T C) : (Σ₀ ((X).slot C d)).Stone :=
  fun m => ((w.polish hc d m).stone 0).of_bijective
    (S.E.equivar_linearMap _) (((w.weave m).loom.pos.slot C d).bij)

lemma fin (hc : Full T C) (d m) : S.E.length (((F m).slot C d).cycles 0) ≠ ⊤ := by
  rw [S.E.length_equiv (.ofBijective _ (((w.weave m).loom.pos.slot C d).bij))]
  exact (w.polish hc d m).finite 0

lemma slot (hc : Full T C) (f : Float S T d) :
    Lucid p (Σ₀ ((X).slot C d)) :=
  ⟨(w.flat hc).cycles_flat 0 ((w.weave 1).upper hc f _ (by decide)),w.stone hc⟩

lemma cap (h : ∀ t, 0 ≤ t → Full T (panes L C t))
    (v : ((F 1).cap L C d).Van 1) :
    Lucid p (Σ₀ ((X).cap L C d)) where
  flat := ((X).flat_cap (fun t ht => w.flat (h t ht))).cycles_flat 0 v
  stone m := (F m).stone_cap _ _ _ _ (fun t ht => w.stone (h t ht) m)


lemma unary (hc : Stem x T C) (f : Float S T d) :
    Lucid p (Σ₀ ((X).cap [τ x] C d)) :=
  w.cap (fun _ ht => hc.full_timer ht) (hc.van (w.weave _) f)

lemma mix (ne : x ≠ y) (plan : Plan (τ x) (τ y) L) (f : Float S {x,y} d) :
    Lucid p (Σ₀ ((X).cap L ∅ d)) := by
  refine w.cap (T := {x,y}) ?_ ((w.weave _).van ne plan f)
  intro t ht
  rw [plan.panes]
  exact (Stem.leaf_one (.second ne ht)).full_timer ht

lemma zero : Float S T 0 := by
  refine ⟨.zero, fun i _ => ?_⟩
  simpa [Stage.bed] using (w.pos i).le

lemma nominal : Lucid p (Σ₀ ((X).slot ∅ 0)) :=
  w.slot Spindle.nil w.zero

lemma killed (m) (u : (F m).slot C d) : p^m • u = 0 := by
  obtain ⟨v,rfl⟩ := (F m).res_surj (Set.empty_subset C) d u
  have h : p^m • v = 0 := (w.flat Spindle.nil).killed m v
  rw [← map_nsmul, h, map_zero]

lemma dust (m) : Dusty (F m) (p^m) := by
  intro L C d
  ext u t ht
  rw [← nsmul_one]
  change ((F m).capEval _ _ _ t ht).f (p^m • u) = ((F m).capEval _ _ _ t ht).f 0
  rw [map_nsmul,w.killed,map_zero]

end Forum

end OAI.NumberTheory.Langlands.BlochKato.TP.Local.Near
