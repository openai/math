module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Y.Permit
public import OAI.NumberTheory.Langlands.BlochKato.TP.Y.Tray

/-!
# The dummy axes of a blank turn
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Y

open Pad Slot Filter

variable {K V : Type} [Group K] [TopologicalSpace K] [IsTopologicalGroup K]
  [CompactSpace K] [MeasurableSpace K] [BorelSpace K] [Zero V]

structure Unlit (g : Turn V) (w : Widths) (d : Costs K) : Prop where
  u : g.u = 0
  v : g.v = 0
  x : 0 < (Chart.little K).wide w (.inl g.x) d
  y : 0 < (Chart.little K).wide w (.inl g.y) d
  z : (Chart.little K).wide w (.inl g.z) d = 1

variable {w : Widths} {d : Costs K} {h : V → ℝ}

theorem exists_unlit {z : ℕ} (hz : (Chart.little K).wide w (.inl z) d = 1) (p : V) :
    ∃ g : Turn V, g.z = z ∧ g.w = p ∧ Unlit g w d := by
  obtain ⟨n,hn⟩ := exists_supported d
  have pos (i : ℕ) (hi : n ≤ i) : 0 < (Chart.little K).wide w (.inl i) d := by
    have e : d.1 i = 0 := by_contradiction (hi.not_gt ∘ hn.1 i)
    rw [Chart.wide,Chart.gw_inl,e,map_zero,add_zero]
    exact w.pos _
  exact ⟨⟨n+z+1,n+z+2,z,0,0,p,by omega,by omega,by omega⟩,
    rfl,rfl,rfl,rfl,pos (n+z+1) (by omega),pos (n+z+2) (by omega),hz⟩

theorem Unlit.charge {g : Turn V} {m : ℕ} [NeZero m] (unlit : Unlit g w d)
    (hit : Paint h m g.w) (zero : h 0 = 0) (v : Place ℚ) {r s : ℝ} (hs : 0 < s) (le : s ≤ 1+r)
    (f : ℝ) :
    let A := Chart.little K
    let k := g.rim A w h f (d+r • tack K g.z v)
    Permit k (Fintype.card (J m)) 0 0 (1+r) s ∧
    k.f * (k.x*k.y) = A.vol w d * f := by
  intro A k
  let D := d+r • tack K g.z v
  have x : k.x = A.wide w (.inl g.x) d := by
    change A.wide _ _ D = _
    rw [Chart.wide_add,map_smul,gw_tack,ite_eq_right (by simpa using g.xz),smul_zero,add_zero]
  have y : k.y = A.wide w (.inl g.y) d := by
    change A.wide _ _ D = _
    rw [Chart.wide_add,map_smul,gw_tack,ite_eq_right (by simpa using g.yz),smul_zero,add_zero]
  have z : k.z = 1+r := by
    change A.wide _ _ D = _
    rw [Chart.wide_add,map_smul,gw_tack,ite_eq_left rfl,smul_eq_mul,mul_one,unlit.z]

  constructor
  · have ev : ∀ᶠ _t : ℝ in atTop, ∀ f,
        Permit (g.rim A w h f D) (Fintype.card (J m)) 0 0 (1+r) s := by
      refine permits hs le hit.count hit.weight
        (.inr ⟨by rw [unlit.u,zero],Eventually.of_forall fun _ => ?_⟩)
        (.inr ⟨by rw [unlit.v,zero],Eventually.of_forall fun _ => ?_⟩)
        (Eventually.of_forall fun _ => z)
      · rw [sub_zero]
        exact unlit.x.trans_eq x.symm
      · exact unlit.y.trans_eq y.symm
    exact ev.exists.choose_spec f
  · have e : k.f = A.rest w g.axes d * f :=
      congrArg (· * f) (A.rest_add w
        ((on_tack K (by simp [Turn.axes]) v).smul r) d)
    rw [x,y,e,A.vol_eq_rest w g.axes d, Turn.axes,
      Finset.prod_insert (by simp [g.xy,g.xz]),
      Finset.prod_insert (by simp [g.yz]),Finset.prod_singleton,
      unlit.z,max_eq_left unlit.x.le,max_eq_left unlit.y.le,max_eq_left zero_le_one]
    ring

end OAI.NumberTheory.Langlands.BlochKato.TP.Y
