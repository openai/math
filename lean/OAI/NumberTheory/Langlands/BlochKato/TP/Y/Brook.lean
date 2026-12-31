module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Y.Ice

/-!
# Unary turn geometry for the width charges
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Y

open Pad Slot Filter

variable {K V : Type} [Group K] [TopologicalSpace K] [IsTopologicalGroup K]
  [CompactSpace K] [MeasurableSpace K] [BorelSpace K] [Zero V]

structure SingleTurn (w : Widths) (g : Turn V) : Prop where
  v : g.v = 0
  x : w.b g.x = 1
  z : w.b g.z = 1

variable {w : Widths} {h : V → ℝ}

theorem exists_singleTurn {x z : ℕ} (hx : w.b x = 1) (hz : w.b z = 1)
    (ne : x ≠ z) (u p : V) :
    ∃ g : Turn V, g.x = x ∧ g.z = z ∧ g.u = u ∧ g.w = p ∧ SingleTurn w g :=
  ⟨⟨x,x+z+1,z,u,0,p,by omega,ne,by omega⟩,rfl,rfl,rfl,rfl,rfl,hx,hz⟩

theorem SingleTurn.charge {g : Turn V} {m : ℕ} [NeZero m] (sg : SingleTurn w g)
    (hit : Paint h m g.w) (zero : h 0 = 0) (v j : Place ℚ) (b : ℝ)
    {r s : ℝ} (hs : 0 < s) (le : s ≤ 1+r) :
    ∀ᶠ t : ℝ in atTop, ∀ f,
      let A := Chart.little K
      let k := g.rim A w h f (0+r • tack K g.z j + t • wing K g.x v)
      Permit k (Fintype.card (J m)) 0 b (1+r) s ∧ k.f * (b*k.y) = b*f := by
  let A := Chart.little K
  let D (t : ℝ) := 0+r • tack K g.z j+t • wing K g.x v

  have x t : A.wide w (.inl g.x) (D t) = 1+t := by
    simp [D, A, Chart.wide, wing, -Chart.gw_inl,gw_tack, sg.x,g.xz]
  have y t : A.wide w (.inl g.y) (D t) = w.b g.y := by
    simp [D, A, Chart.wide, wing, -Chart.gw_inl,gw_tack, g.xy.symm,g.yz]
  have z t : A.wide w (.inl g.z) (D t) = 1+r := by
    simp [D, A, Chart.wide, wing, -Chart.gw_inl,gw_tack, sg.z,g.xz.symm]
  have ev : ∀ᶠ t in atTop, ∀ f, Permit (g.rim A w h f (D t)) (Fintype.card (J m)) 0 b (1+r) s := by
    refine permits hs le hit.count hit.weight (.inl ?_)
      (.inr ⟨by rw [sg.v,zero], Eventually.of_forall fun t => (w.b_pos _).trans_eq (y t).symm⟩)
      (Eventually.of_forall z)
    refine (tendsto_atTop_add_const_right _ (1-b) (tendsto_id (α := ℝ))).congr
      (fun t => ?_)
    simp [x]
    ring

  filter_upwards [ev] with t ht f
  refine ⟨ht f,?_⟩
  change A.rest w g.axes (D t) * f * (b * A.wide w _ (D t)) = b*f
  rw [y]
  unfold D wing
  rw [A.rest_add w ((on_tack K (by simp [Turn.axes]) _).smul t),
    A.rest_add w ((on_tack K (by simp [Turn.axes]) _).smul r), A.rest_zero]
  simp [Turn.axes,g.xy,g.xz,g.yz,sg.x,sg.z]
  field_simp [(w.b_pos g.y).ne']

end OAI.NumberTheory.Langlands.BlochKato.TP.Y
