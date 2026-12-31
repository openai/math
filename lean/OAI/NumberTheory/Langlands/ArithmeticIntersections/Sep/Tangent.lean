module

public import OAI.NumberTheory.Langlands.Achievement
public import OAI.NumberTheory.Langlands.BT.AptAPI
public import OAI.NumberTheory.Langlands.RepeatBasic
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Sep.RoutingAPI
import OAI.NumberTheory.Langlands.BTIntervalCompleteness
import OAI.NumberTheory.Langlands.LMS.RepeatProject

/-! Achievement from endpoint movements via projection. -/

public section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Sep

open Langlands

open Langlands.Separation

private theorem interp_le {X : Type*} [MetricSpace X] [CAT0 X]
    {Y : Type*} [MetricSpace Y] [CAT0 Y] {f g : X → Y}
    (hf : Isometry f) (hg : Isometry g) {x y : X} (hy : f y = g y)
    {t : ℝ} (h₀ : 0 ≤ t) (h₁ : t ≤ 1) :
    dist (f (interp y x t)) (g (interp y x t)) ≤ t * dist (f x) (g x) := by
  rw [hf.interp, hg.interp]
  refine (dist_interp_interp_le _ _ _ _ h₀ h₁).trans_eq ?_
  rw [hy, dist_self, mul_zero, zero_add]

universe u

variable {C : Ac.{u}} [Tensor C] [Rows C] [QLinear C]
  {S : LMS C} {A : Row C} {L m : ℕ}
  {γ H c ε r : ℝ} {s : Finset (MatIso (Words L m) (Words L m))}
  {x : S (A.reps (Words L m))}

private theorem slot_le (i : Fin m) (y : S A)
    {t : ℝ} (h₀ : 0 ≤ t) (h₁ : t ≤ 1) :
    S.slotMove (interp (S.rep (Words L m) y) x t) i ≤ t * S.slotMove x i := by
  refine interp_le (S.isometry_tile (Bits L))
    ((S.isometry_gate (.ofEquiv (exchange (Bits L) i))).comp (S.isometry_tile _)) ?_ h₀ h₁
  rw [Function.comp_apply, S.tile_rep, S.gate_rep]

private theorem move_interp (hx : Movements S (4 * γ) c ε s r x) (y : S A)
    {t : ℝ} (h₀ : 0 ≤ t) (h₁ : t ≤ 1)
    (hs : t * S.switchMove x ≤ 4 * S.switchMove (interp (S.rep (Words L m) y) x t)) :
    Movements S γ c ε s (t * r) (interp (S.rep (Words L m) y) x t) where
  switch := by linarith [mul_le_mul_of_nonneg_left hx.switch h₀]
  slots := calc
    _ ≤ ∑ i, (t * S.slotMove x i) ^ 2 := by
      refine Finset.sum_le_sum fun i _ ↦ pow_le_pow_left₀ ?_ (slot_le i y h₀ h₁) _
      exact dist_nonneg
    _ ≤ _ := by
      simp only [mul_pow, ← Finset.mul_sum, mul_assoc]
      exact mul_le_mul_of_nonneg_left hx.slots (sq_nonneg _)
  motion g hg := by
    rw [mul_assoc]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (hx.motion g hg) h₀)
    exact interp_le isometry_id (S.isometry_gate g) (S.gate_rep g y).symm h₀ h₁

theorem geoConvex_Icc {X : Type*} [MetricSpace X] [CAT0 X]
    [Lattice X] [Ranked X] [BT X] [BTMetric X] [BT.Flat X]
    (a b : X) : GeoConvex (Set.Icc a b) := by
  intro x hx y hy t ht ht'
  exact ⟨by simpa using BT.interp_mono hx.1 hy.1 t, by simpa using BT.interp_mono hx.2 hy.2 t⟩

/-- Endpoint in a narrow window about a repetition. The achievement may
use a new base, but it stays in that window, at most doubling the shift needed. -/
theorem achievement [RepDescent.{u}] [BT.AptAPI.{u}]
    {z : S A} (hr : 0 < r) (hz : IsScalarBound 0 z)
    (hx : Movements S (4 * γ) c ε s r x)
    (lo : shift (S.rep (Words L m) z) (-(r*H/2)) ≤ x)
    (hi : x ≤ shift (S.rep (Words L m) z) (r*H/2)) :
    Achievement S γ H c ε s := by
  let b := S.rep (Words L m) z
  let a := r*H/2
  let box := Set.Icc (shift b (-a)) (shift b a)
  have hb : IsScalarBound 0 b := (S.scalarBound_rep_iff _).mpr hz
  have hs : ∀ v ∈ box, IsScalarBound 0 v := fun v hv ↦ hb.trans ⟨a,hv⟩
  have ho (g : MatIso (Words L m) (Words L m)) : S.gate g x ∈ box := by
    have h := (S.gate_le_gate g).mpr lo
    have h' := (S.gate_le_gate g).mpr hi
    rw [S.gate_shift, S.gate_rep] at h h'
    exact ⟨h,h'⟩
  have := BTMetric.rankCC (S (A.reps (Words L m)))
  have := BTMetric.orderClosedTopology (S (A.reps (Words L m)))
  obtain ⟨y, hy, hm⟩ := LMS.switch_from_rep isClosed_Icc (geoConvex_Icc ..) hs ho
  refine ⟨A, x, y, r, hr, (S.scalarBound_rep_iff _).mp (hs _ hy), hs _ hy, ?_, ?_, ?_⟩
  · have h := shift_mono_left (-(r*H)) hy.2
    simp only [shift_shift, show a + -(r*H) = -a by unfold a; ring] at h
    exact h.trans lo
  · have h := shift_mono_left (r*H) hy.1
    simp only [shift_shift, show -a + r*H = a by unfold a; ring] at h
    exact hi.trans h
  · exact fun t h h' ↦ move_interp hx y h h' (hm _ ⟨h,h'⟩)


@[expose] def slot (L : ℕ) (i : Fin m) :
    Words L m ≃ ({ j // j ≠ i } → Bits L) × Bits L :=
  (Equiv.piSplitAt i (fun _ ↦ Bits L)).trans (Equiv.prodComm ..)

private theorem kron {D E F G : Type}
    [Finite D] [Finite E] [Finite F] [Finite G] (e : D ≃ E) (f : F ≃ G) :
    MatIso.ofEquiv (e.prodCongr f) = (MatIso.ofEquiv e).kronecker (.ofEquiv f) := by
  classical
  apply MatIso.ext
  ext ⟨i,j⟩ ⟨k,l⟩
  by_cases h : j = f l <;> simp [MatIso.mat_ofEquiv_apply, h]

theorem slotMove_eq (x : S (A.reps (Words L m))) (i : Fin m) :
    S.slotMove x i = dist (S.tile (Words L m) x)
      (S.gate (.ofEquiv (cross (slot L i))) (S.tile (Words L m) x)) := by
  let D := Words L m
  let R := { j // j ≠ i } → Bits L
  let e := slot L i
  let pick := (e.prodCongr (Equiv.refl D)).trans (Equiv.prodAssoc ..)
  have m₁ : S.gate (.ofEquiv pick) (S.tile (Words L m) x) =
      S.tile R (S.tile (Bits L) x) := by
    unfold pick
    rw [MatIso.ofEquiv_trans, S.gate_trans, kron, MatIso.ofEquiv_refl, S.gate_tile,
      S.gate_refl, S.tile_tile]
  have aux (v : Words L m) (a : Bits L) :
      e.symm ((e v).1,a) = Function.update v i a := by
    ext j
    by_cases h : j = i
    · subst j
      simp [e, slot, Equiv.piSplitAt_symm_apply]
    · simp [e, slot, Equiv.piSplitAt_symm_apply, h]
  have m₂ : (cross (slot L i)).trans pick =
      pick.trans ((Equiv.refl R).prodCongr (exchange (Bits L) i)) := by
    apply Equiv.ext
    rintro ⟨u,v⟩
    change ((e (e.symm ((e u).1,(e v).2))).1, (e (e.symm ((e u).1,(e v).2))).2,
      e.symm ((e v).1,(e u).2)) = _
    rw [Equiv.apply_symm_apply, aux]
    rfl
  conv_rhs => rw [← S.dist_gate (.ofEquiv pick)]
  rw [m₁, ← S.gate_trans, ← MatIso.ofEquiv_trans, m₂, MatIso.ofEquiv_trans, S.gate_trans,
    kron, MatIso.ofEquiv_refl, m₁, S.gate_tile, S.dist_tile]
  rfl

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Sep
