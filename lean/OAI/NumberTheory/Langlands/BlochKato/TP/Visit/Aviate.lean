module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Visit.TreeAPI
public import OAI.NumberTheory.Langlands.BlochKato.TP.Visit.Owns.OwnAPI
import OAI.NumberTheory.Langlands.BlochKato.TP.Gait.Desk.Valid.Frequent
public import OAI.NumberTheory.Langlands.BlochKato.TP.Sounds
public import OAI.NumberTheory.Langlands.BlochKato.TP.Capstone.X.API

/-!
# From a plain pair to any solution with frequent vanishing in one coordinate
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Visit

open Studio Filter Gait

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Stabilizers K]
  [MeasurableSpace K] [BorelSpace K] [SecondCountableTopology K] [HasContact K]
  {D : Cadre K} {dye : D.Pigment} {B : Braid D dye} {T : TanShift D.E}
  {J : Type} [Fintype J] {r : Echo.Radar K J} {d : Desk K}

theorem aviate
    (pl : d.Plays D r.S)
    (he : B.Endorsed T)
    (rend : Rendered D.b)
    (recov : Capstone.X.Recovery (d.orchestra B T r))
    (own : Owns B T r)
    (tree : Topples d B T r) :
    Apparent d B T r := by
  have rend' : Rendered d.b := pl.b.symm ▸ rend
  obtain ⟨y,_,by',vy⟩ := d.fresh rend' ∅
  obtain ⟨z,n,bz,vz⟩ := d.fresh rend' {y}
  have ne : y ≠ z := Ne.symm (by simpa using n)
  have wy : d.width y = 1 := by simp [Desk.width, by', vy]
  have wz : d.width z = 1 := by simp [Desk.width, bz, vz]
  intro A c x hx w hw fr
  let P : Finset ℕ := {y,z}
  have pc : 2 ≤ P.card := by simp [P,ne]
  -- Extend the solution.
  obtain ⟨v,tv,e⟩ := (recov.bijOn (A := A ∪ P) Finset.subset_union_left c).surjOn hw
  have hv := (recov.ready _).tame.mp tv
  -- Blindness.
  have xU : x ∈ A ∪ P := Finset.mem_union_left _ hx
  have vw : v x = w x := by
    rw [← e, Concerto.keep_apply, ite_eq_left hx]
  have b (j) : d.Blind B T x (fun k => v x k j) := by
    apply pl.toValid.of_frequent pl.b.symm he x
    · have hx' := (d.orchestra B T r).standard.stage_eval hv.1 x
      have l := ((d.orchestra B T r).standard.mem_tune.mp hx').2
      exact fun _ _ i => congrFun (l i) j
    · rw [vw]
      exact fr.mono (fun _ ⟨k,t,e⟩ => ⟨k,t,e j⟩)
  -- Transfer blindness, then restrict to the plain pair.
  have bp (i) (hi : i ∈ P) (j) :
      d.Blind B T i (fun k => (d.orchestra B T r).standard.keep P v i k j) := by
    rw [Concerto.keep_apply, ite_eq_left hi]
    exact own.own pl (Finset.mem_union_right A hi) xU tv b j
  have recP := recov.bijOn (A := A ∪ P) Finset.subset_union_right pc
  have g := recP.mapsTo tv
  have t := tree y z ne wy wz _ g (bp y (by simp [P])) (bp z (by simp [P]))
  have vz : v = 0 :=
    recP.injOn tv (Submodule.zero_mem _)
      (t.trans (map_zero _).symm)
  rw [← e, vz, map_zero]

end OAI.NumberTheory.Langlands.BlochKato.TP.Visit
