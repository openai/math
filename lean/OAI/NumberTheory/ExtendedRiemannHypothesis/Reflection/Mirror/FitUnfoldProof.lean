module

public import OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.FitUnfoldPages
import OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.FitTheorem
import OAI.NumberTheory.ExtendedRiemannHypothesis.TensorRate.Restriction
import OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Labels

/-!
# Fitting for the two pages

Apply the fitting argument to unfold the two pages. See `UnfoldPages` for the statement.

We use twist price as the basis for both systems of bounds. Lower bounds will be generated
by the two page price prescriptions and the distance-2 value of the cross-page wire.
-/

open OAI.NumberTheory.Transcendence Tensor Schanuel TensorPrice

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror

open Fit Bounds

/-- The fitting step unfolding the two pages. -/
public theorem unfold_pages : UnfoldPages := by
  intro K _ nf S hc p pd t ht u hu
  let W := (Raw.edge K (page1 S tip) (page2 S tip) (Fin 2)).obj
  have Wne : W ≠ 0 := Raw.edge_ne _ _ _ _
  let L := ((single Wne 2).join (priced p (page1 S))).join (priced p (page2 S))
  let U : Bounds K (Pages S) :=
    { rel := fun x r => x ≠ 0 ∧ t x ≤ r
      ne := fun h => h.1
      one := ⟨one_ne_zero, ht.one.le⟩
      mul := fun hx hy => ⟨mul_ne_zero hx.1 hy.1, (ht.mul_le ..).trans (add_le_add hx.2 hy.2)⟩ }
  have tightL {z r} : L z r → t z = r := by
    rintro ⟨_, _, _, _,
      ⟨_, _, _, _, ⟨a, rfl, rfl⟩, ⟨x, hx, rfl, rfl⟩, rfl, rfl⟩,
      ⟨y, hy, rfl, rfl⟩, rfl, rfl⟩
    have na := pow_ne_zero a Wne
    rw [ht.mul_page2 (mul_ne_zero na (by simpa using hx)) hy, ht.mul_page1 na hx]
    unfold W
    rw [Raw.edge_pow, ht.wire]
    simp [bits_fun, bits_two, mul_comm (2 : ℝ)]
  have up {z r} (hz : L z r) : U z r := ⟨L.ne hz, (tightL hz).le⟩
  have consistent : Consistent L U :=
    fun _ _ _ _ hx hy h => ((tightL hx).symm.le.trans (ht.res h)).trans hy.2
  have page₁ {x} (hx : x ≠ 0) : L (Obj.map (page1 S) x) (p x) := left (right (has_priced hx))
  have page₂ {x} (hx : x ≠ 0) : L (Obj.map (page2 S) x) (p x) := right (has_priced hx)
  -- Shared control wire as an anchor
  obtain ⟨a, ha, b, hb, hab⟩ := hc.nontrivial
  let C := (Raw.edge K a b (Fin 2)).obj
  let A := Obj.map (page1 S) C
  have anchor : L A (p C) := page₁ (Raw.edge_ne _ _ _ _)
  have pos : 0 < p C := by
    change 0 < p.d _ _
    rw [pd]
    exact dist_pos.mpr hab
  let P : Page L U A (p C) :=
    ⟨Plane, inferInstance, p, page1 S, page₁, (fun hx => up (page₁ hx)), C, rfl, rfl⟩
  have eq : Obj.map (page2 S) C = A := by
    unfold A C
    rw [← Raw.map_obj, Raw.map_edge, ← Raw.map_obj, Raw.map_edge, page_eq ha, page_eq hb]
  let P' : Page L U A (p C) :=
    ⟨Plane, inferInstance, p, page2 S, page₂, (fun hx => up (page₂ hx)), C, eq, rfl⟩
  have target : U u (t u) := ⟨hu, le_rfl⟩
  have shared := page_eq hc.origin
  obtain ⟨q, _, qu, pages, tight⟩ := fit_prices nf L U consistent anchor pos target
    (page1 S 0) (by
      rintro (x | ⟨x, hx⟩)
      · exact Or.inr ⟨P, ⟨x, rfl⟩, 0, rfl⟩
      · exact Or.inr ⟨P', ⟨x, page2_of_notMem hx⟩, 0, shared.symm⟩)
  have q₁ : q.pull (page1 S) = p := pages P
  have q₂ : q.pull (page2 S) = p := pages P'
  refine ⟨q, q₁, q₂, ?_, qu⟩
  -- Sharpness for routing the cross-page wire through the origin
  let E := (Raw.edge K tip 0 (Fin 2)).obj
  let F := (Raw.edge K 0 tip (Fin 2)).obj
  have sum : p E + p F = 2 := by
    change p.d _ _ + p.d _ _ = _
    rw [pd]
    norm_num
  have e : L (Obj.map (page1 S) E) (p E) := page₁ (Raw.edge_ne _ _ _ _)
  have f : L (Obj.map (page2 S) F) (p F) := page₂ (Raw.edge_ne _ _ _ _)
  have route := up (L.mul e f)
  rw [sum] at route
  have lo : L W 2 := left (left has_single)
  have res : ((Obj.map (page1 S) E) * Obj.map (page2 S) F).Res W := by
    unfold E F
    rw [← Raw.map_obj, Raw.map_edge, ← Raw.map_obj, Raw.map_edge, shared]
    exact OAI.NumberTheory.ExtendedRiemannHypothesis.TensorRate.wiring.join ..
  change q W = 2
  rw [← tight lo route res, q.mul (L.ne e) (L.ne f), ← Price.pull_apply, ← Price.pull_apply,
    q₁, q₂, sum]

end OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror
