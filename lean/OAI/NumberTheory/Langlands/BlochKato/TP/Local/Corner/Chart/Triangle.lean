module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Local.Corner.Window
import OAI.NumberTheory.Langlands.BlochKato.TP.Point.Compact
import Mathlib.Tactic.Linarith
import Mathlib.LinearAlgebra.Projection

/-!
# Corner: total frequency decomposition

In a two-marker chart with diagonal readouts H, split at a total-frequency
threshold d. We must split without overlap to guarantee preservation properties
(for instance commutation with H at center zero).
To avoid boundary calculations, use the Point closure of the triangles
below d. The above-d piece is an intersection, and Stone length continuity
gives enough length to fill the remainder.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Local.Corner

variable {A : Type} [CommRing A] {ℓ : Lens A}

structure Chart (W : Window ℓ) where
  x : ℕ
  y : ℕ
  ne : x ≠ y
  H : A → Sweep W.E.R W.V
  line : LineJet W.P x y H

variable {W : Window ℓ}


namespace Chart
open Sweep
variable (C : Chart W)
local notation "X" => W.P.cut C.x
local notation "Y" => W.P.cut C.y
local notation "Rx" => W.P.read C.x
local notation "Ry" => W.P.read C.y

theorem sx : Sweeping X (aperture C.x) := W.j.cut C.x
theorem sy : Sweeping Y (aperture C.y) := W.j.cut C.y
theorem cc : (X).Compatible Y := W.j.compatible C.ne 0 0
theorem compat (a b) : (Rx a).Compatible (Ry b) := W.j.compatible C.ne a b
theorem smooth : (Y).Smooth := W.j.smooth C.y 0

abbrev B (d) := (X).below Y d
abbrev T (d) := (X).above Y d

theorem mono : Monotone C.B := (X).below_mono Y
theorem anti : Antitone C.T := (X).above_anti Y

variable {c d s t : ℝ} {v : W.V}

theorem rect (hx : v ∈ (X).low s) (hy : v ∈ (Y).low t) (hd : s+t ≤ d) :
    v ∈ C.B d := C.cc.below_rect C.sx C.sy hx hy hd

theorem low_x (h : v ∈ C.B d) : v ∈ (X).low d :=
  C.sy.low_of_below (C.cc.below_symm h)
theorem low_y (h : v ∈ C.B d) : v ∈ (Y).low d := C.sx.low_of_below h

theorem high_x (h : v ∈ (X).high d) : v ∈ C.T d :=
  C.cc.above_rect C.sx C.sy h (mem_high.mpr (C.sy.bot_apply le_rfl _)) (add_zero d).ge

theorem high_y (h : v ∈ (Y).high d) : v ∈ C.T d :=
  C.cc.above_rect C.sx C.sy (mem_high.mpr (C.sx.bot_apply le_rfl _)) h (zero_add d).ge

theorem clash (h : v ∈ C.B c) (k : v ∈ C.T d) (lt : c < d) : v = 0 := by
  apply C.sx.clip_steps (aperture_pos _).le (sub_pos.mpr lt) (P:=fun z => z = 0)
  · intro l u _ hlu _ gap
    have b := C.sx.band hlu v
    have res := C.sx.compatible.clip l u
    have lo := low_of_below (res.below (C.cc.clip l u) h) b.1
      (show c ≤ l + (c-l) by linarith only)
    have hi := high_of_above (res.above (C.cc.clip l u) k) b.2
      (show u + (c-l) ≤ d by linarith only [gap])
    exact (Y).kill lo hi
  · rintro _ _ rfl rfl
    exact zero_add _

private theorem fills (lt : c < d) : C.B d ⊔ C.T c = ⊤ := by
  apply top_unique
  intro v _
  apply C.sx.clip_steps (aperture_pos _).le (sub_pos.mpr lt) _ (Submodule.add_mem _)
  intro l u _ hlu _ gap
  have b := C.sx.band hlu v
  refine Submodule.mem_sup.mpr ⟨_,?_,_,?_,(Y).plus_rest (c-l) _⟩
  · exact C.rect ((C.cc.symm.atCut _).low b.2) (C.sy.low ..) (by linarith only [gap])
  · exact C.cc.above_rect C.sx C.sy ((C.cc.symm.rest _).high b.1)
      (C.sy.high ..) (by linarith only)

private theorem compact_T (d) : W.E.Compact (C.T d : Set W.V) := by
  have S := W.j.stone
  exact S.iInf fun _ => S.iInf fun t => S.iInf fun _ =>
    S.comap S (S.ker S (Y t)) _

private theorem compact_B (d) : W.E.Compact (C.B d : Set W.V) := by
  have S := W.j.stone
  refine S.iInf fun _ => S.iInf fun t => S.iInf fun _ => S.comap S ?_ _
  have e : (Y).low t = ((Y).rest t).ker := Submodule.ext fun _ => (Y).rest_zero.symm
  rw [e]
  exact S.ker S _

private def before (d : ℝ) := W.E.close (⨆ i : Set.Iio d, C.B i)

private theorem lt_before (lt : c < d) : C.B c ≤ C.before d :=
  le_trans (le_iSup (fun i : Set.Iio d => C.B i) ⟨_,lt⟩) (W.E.le_close _)

private theorem before_le (d) : C.before d ≤ C.B d :=
  W.j.stone.close_min (C.compact_B d) (iSup_le fun i => C.mono i.property.le)

private theorem partition (d) : IsCompl (C.before d) (C.T d) := by
  have S := W.j.stone
  have zero : C.before d ⊓ C.T d = ⊥ := by
    have z : (⨆ i : Set.Iio d, C.B i) ⊓ C.T d = ⊥ := by
      apply bot_unique
      intro v hv
      have m : Monotone (fun i : Set.Iio d => C.B i) := fun _ _ h => C.mono h
      obtain ⟨i,hi⟩ := (Submodule.mem_iSup_of_directed _ m.directed_le).mp hv.1
      exact C.clash hi hv.2 i.property
    rw [before, ← S.close_eq (C.compact_T d), ← Point.close_inf,z]
    exact S.close_eq W.E.compact_zero
  refine ⟨disjoint_iff.mpr zero,codisjoint_iff.mpr ?_⟩
  refine S.eq_of_length_le (S.sup (S.compact_close (W.finite _)) (C.compact_T d))
    (W.finite _) le_top ?_
  have e := W.E.length_sup_add_length_inf (C.before d) (C.T d)
  rw [zero,Point.length_bot,add_zero] at e
  have s : C.T d = ⨅ i : Set.Iio d, C.T i :=
    le_antisymm (le_iInf fun i => C.anti i.property.le) fun _ h =>
      C.smooth.above C.sy (fun _ lt => (Submodule.mem_iInf _).mp h ⟨_,lt⟩)
  have m : Antitone (fun i : Set.Iio d => C.T i) := fun _ _ h => C.anti h
  rw [e,s,S.length_iInf _ m.directed_ge (fun _ => C.compact_T _)
    (fun _ => le_top) (W.finite _), add_comm, ← tsub_le_iff_right]
  apply le_iInf
  intro i
  obtain ⟨_,l,r⟩ := exists_between (show (i:ℝ) < d from i.property)
  have e' : C.before d ⊔ C.T i = ⊤ := top_unique (by
    rw [← C.fills l]
    exact sup_le_sup_right (C.lt_before r) _)
  rw [tsub_le_iff_right,add_comm, ← Point.length_sup_add_length_inf,e']
  exact le_self_add

private theorem comm (d) {g : W.End}
    (b : ∀ c, C.B c ≤ (C.B c).comap g)
    (t : C.T d ≤ (C.T d).comap g) :
    Commute ((C.before d).projection _ (C.partition d)) g := by
  have h : C.before d ≤ (C.before d).comap g := by
    rw [before, ← Point.close_comap]
    exact W.E.close_mono (iSup_le fun i => (b i).trans
      (Submodule.comap_mono (le_iSup (fun i : Set.Iio d => C.B i) i)))
  show _ * _ = _ * _
  ext v
  rw [Module.End.mul_apply,Module.End.mul_apply]
  have p := C.partition d
  have e := Submodule.projection_apply_of_mem_right p (t (Submodule.sub_projection_mem p v))
  rw [map_sub,map_sub,sub_eq_zero] at e
  exact e.trans (Submodule.projection_apply_of_mem_left p (h (Submodule.projection_apply_mem p v)))

/-- Can split at a total frequency while respecting other cuts. -/
theorem split (d) :
    ∃ f : W.End,
      (∀ v, f v ∈ C.B d) ∧
      (∀ v, v - f v ∈ C.T d) ∧
      (∀ c, C.B c ≤ (C.B c).comap f) ∧
      (X).Respects f ∧ (Y).Respects f ∧ (C.H 0).Respects f := by
  have p := C.partition d
  have h := fun v => C.before_le d (Submodule.projection_apply_mem p v)
  refine ⟨_,h,Submodule.sub_projection_mem p,?_,?_,?_,?_⟩
  · intro c v hv
    rcases lt_or_ge c d with lt|le
    · rw [Submodule.mem_comap, Submodule.projection_apply_of_mem_left p (C.lt_before lt hv)]
      exact hv
    · exact C.mono le (h v)
  · intro t
    have x := C.sx.compatible.atCut t
    have y := C.cc.atCut t
    exact C.comm d (fun _ _ => x.below y) (fun _ => x.above y)
  · intro t
    have x := C.cc.symm.atCut t
    have y := C.sy.compatible.atCut t
    exact C.comm d (fun _ _ => x.below y) (fun _ => x.above y)
  · exact fun t => C.comm d (fun _ _ => C.line.below 0 t) (fun _ => C.line.above t)

end Chart

end OAI.NumberTheory.Langlands.BlochKato.TP.Local.Corner
