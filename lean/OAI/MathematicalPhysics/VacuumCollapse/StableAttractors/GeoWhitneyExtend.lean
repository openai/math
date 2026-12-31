module

-- begin internal
import all OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Whitney
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoAtlasNear
-- end internal
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoWhitneyRound
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcFastAdditive

/-!
# One derivative regularity upgrade

Version of Whitney extension in the presence of short paths in the domain. Used
for bootstrapping regularity across local isometries by the connection formula.
-/

noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors

open Set Filter
open scoped Topology Accelerate FastAdditive
open Whitney -- internal

set_option autoImplicit false

-- begin internal

section

variable {d n : ℕ} {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {s : Set (X d)} {x : X d} {J : X d → Tape (Fin d) F n}

/-- Symmetry by realizing the field on the interior. -/
theorem actual_symm (hs : Thick s) (hx : x ∈ s) (h : ∀ᶠ y in 𝓝[s] x, Actual J y) :
    (J x).Symm := by
  have hc := tendsto_pi_nhds.mp
    ((h.self_of_nhdsWithin hx).cts.tendsto.mono_left (nhdsWithin_le_nhds (s := s)))
  intro w v hw
  refine tendsto_nhds_unique_of_frequently_eq (hc w) (hc v) ((hs.frequently_interior hx).mp ?_)
  filter_upwards [eventually_eventually_nhdsWithin.mpr h] with y hy hi
  rw [nhdsWithin_eq_nhds.mpr (mem_interior_iff_mem_nhds.mp hi)] at hy
  obtain ⟨hr, he⟩ := realize hy
  rw [← he]
  exact tape_symm hr hw

/-- Local realization on a thick round domain, given a field satisfying
the jet equations (ambient derivatives) at points in the domain. -/
theorem actual_reg (hs : Thick s) (hr : RoundAt s x) (h : ∀ᶠ y in 𝓝[s] x, Actual J y) :
    CNearAt n (fun y => (J y).value) s x := by
  obtain ⟨K, hK, cK, sK, L, hL, short⟩ :=
    hr.basis _ (h.and (eventually_eventually_nhdsWithin.mpr h))
  suffices hn : Nice K J by
    obtain ⟨_, _, ext⟩ := extension (X d) F n
    obtain ⟨f, hf, he, _⟩ := ext K J cK.isClosed hn
    exact ⟨f, Eventually.mono hK (fun _ hy => congrArg Tape.value (he hy)),
      Eventually.of_forall fun _ => hf.contDiffAt⟩
  have sym y (hy : y ∈ K) := actual_symm hs (sK hy).1 (sK hy).2.2
  refine ⟨sym, ?_⟩
  intro p hp ε hε
  -- Use paths where tapes stay close; paths need not lie in K.
  let b := ε / fee (X d) n L
  have hb : 0 < b := div_pos hε (fee_pos hL)
  obtain ⟨r, hr, hr'⟩ := Metric.continuousAt_iff.mp (sK hp).2.1.cts _ (half_pos hb)
  have hu : ∀ᶠ z : X d × X d in 𝓝 (p, p), L * dist z.1 z.2 + dist z.1 p < r :=
    ((continuous_const.mul (continuous_fst.dist continuous_snd)).add
      (continuous_fst.dist continuous_const)).continuousAt
      (gt_mem_nhds (show L * dist p p + dist p p < r by rwa [dist_self, mul_zero, add_zero]))
  obtain ⟨δ, hδ, sub⟩ := Metric.eventually_nhds_iff.mp hu
  refine ⟨δ, hδ, fun x hx y hy dx dy => ?_⟩
  obtain ⟨a⟩ := short x hx y hy
  rw [← mul_div_cancel₀ ε (fee_pos (E := X d) (n := n) hL).ne']
  apply a.endpoints (fun _ hz => hz.2.1) (sym x hx) hL hb.le
  intro w _ t ht
  have near {u} (hu : u ∈ span01) : dist (J (a.path u)) (J p) ≤ b/2 := by
    refine (hr' ?_).le
    exact (dist_triangle _ x p).trans_lt ((add_le_add_left (a.range_bound hu) _).trans_lt
      (@sub (x, y) (max_lt dx dy)))
  have dx := near zero_in
  rw [a.start] at dx
  exact (dist_le_pi_dist ..).trans ((dist_triangle_right _ _ (J p)).trans
    ((add_le_add (near ht) dx).trans_eq (add_halves b)))

end

-- end internal

/-- On a thick set with the local short-path property, a `C^1` function with `C^k`
derivative field is `C^{k+1}`, all regularity understood in the local extension sense. -/
public theorem cNearAt_succ {d k : ℕ} {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {s : Set (X d)} {x : X d} {f : X d → F}
    (hs : Thick s) (hx : x ∈ s) (hr : RoundAt s x) (hf : CNearAt 1 f s x)
    (hf' : CNearAt k (eDeriv s f) s x) : CNearAt (k+1) f s x := /-impl-/ by
  obtain ⟨g, he, hg⟩ := hf
  obtain ⟨D, hDe, hD⟩ := hf'
  have hgd := eventually_eDeriv_eq hs (mem_of_mem_nhdsWithin hx hg) he
  -- The candidate higher derivatives: use D in the last slot.
  let P i y := D y (axis (X d) i)
  let J (w : List (Fin d)) := match w.reverse with
    | [] => g
    | i :: r => pds r.reverse (P i)
  have snoc w i : J (w ++ [i]) = pds w (P i) := by
    simp only [J, List.reverse_append, List.reverse_singleton, List.singleton_append,
      List.reverse_reverse]
  let tapeJ : X d → Tape (Fin d) F (k+1) := fun y w => J w.val y
  refine (actual_reg hs hr (J := tapeJ) ?_).congr he.symm
  filter_upwards [hg, hD, hDe.trans hgd] with y hg hD hDy
  have aux (w) (hw : w.length ≤ k+1) :
      ContinuousAt (J w) y ∧
      (w.length < k+1 → DifferentiableAt ℝ (J w) y ∧ ∀ i, pd i (J w) y = J (i :: w) y) := by
    induction w using List.reverseRecOn with
    | nil =>
      refine ⟨hg.continuousAt, fun _ => ⟨hg.diff1, fun i => ?_⟩⟩
      change fderiv ℝ g y _ = D y _
      rw [hDy]
    | append_singleton w i =>
      rw [snoc]
      rw [List.length_append, List.length_singleton] at hw ⊢
      have hi : CAt k (P i) y := hD.clm_apply contDiffAt_const
      have ha := actual_tape hi
      let v : TapeIdx (Fin d) k := ⟨w, Nat.le_of_succ_le_succ hw⟩
      refine ⟨continuousAt_pi.mp ha.cts v, fun hl =>
        ⟨ha.diff v (Nat.le_of_lt_succ hl), fun j => ?_⟩⟩
      rw [← List.cons_append, snoc, pds_cons]
  exact ⟨continuousAt_pi.mpr fun w => (aux _ w.property).1,
    fun w hl => ((aux _ w.property).2 hl).1,
    fun w hl => ((aux _ w.property).2 hl).2⟩

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors
