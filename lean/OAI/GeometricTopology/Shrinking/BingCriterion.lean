module

public import OAI.GeometricTopology.Shrinking.BallMaps

/-! A relative form of Bing's shrinking criterion. -/

namespace OAI

@[expose] public section

namespace GeometricTopology.Shrinking

/-!
Strong shrinking argument for the favorable-model half of a disc comparison.
-/
open Set Function Topology TopologicalSpace Filter Metric
set_option autoImplicit false
noncomputable section

variable {X Y : Type*} [MetricSpace X] [MetricSpace Y] [CompactSpace X] [CompactSpace Y]
    {K : Set Y} {f : X → Y}

theorem exists_uniform_tube {f : X → Y} (v : Continuous f) {N : Set (X × Y)} (o : IsOpen N)
    (h : ∀ x, (x, f x) ∈ N) : ∃ ε > (0 : ℝ), ∀ x y, dist (f x) y < ε → (x, y) ∈ N := by
  let g (y : X × Y) := dist (f y.1) y.2
  have H : 0 ∉ g '' Nᶜ := by
    rintro ⟨⟨x, y⟩, t, r⟩; exact t (dist_eq_zero.mp (show dist (f x) y = 0 from r) ▸ h x)
  obtain ⟨ε, b, t⟩ := Metric.mem_nhds_iff.mp
    ((o.isClosed_compl.isCompact.image (show Continuous g from by unfold g; fun_prop)).isClosed.isOpen_compl.mem_nhds
    (x := 0) H)
  refine ⟨ε, b, fun x y u => ?_⟩
  by_contra d
  apply t (a := g (x, y)) _ ⟨(x, y), d, rfl⟩
  simpa [g] using u

/-- BingCondition shrinking condition in compact form. Conditions are relative to f ⁻¹' K. -/
def BingCondition (f : X → Y) (K : Set Y) : Prop :=
  ∀ ε > 0, ∃ p : X ≃ₜ X, (∀ x, f x ∈ K → p x = x) ∧ (∀ x, dist (f x) (f (p x)) < ε) ∧
    ∀ x y, f x = f y → dist (p x) (p y) < ε

theorem BingCondition.approximable (s : Surjective f) (c : Continuous f)
    (p : BingCondition f K) : ApproximableByHomeomorphisms f K := by
  let S : Set (X × Y) := {z | z.2 = f z.1 ∧ z.2 ∈ K}
  let B := {e : X ≃ₜ X // ∀ x, f x ∈ K → e x = x}
  let T : B := ⟨Homeomorph.refl _, fun _ _ => rfl⟩
  let R (v : B) : Set (X × Y) := {z | f (v.val z.1) = z.2}
  intro ε b
  let V := {z : X × Y | dist (f z.1) z.2 < ε}
  suffices D : ∃ r : CompactGraph (univ : Set X) (univ : Set Y), S ⊆ r.graph ∧ r.graph ⊆ V by
    obtain ⟨v, h, k⟩ := D
    refine ⟨((Homeomorph.Set.univ _).symm.trans v.map).trans (Homeomorph.Set.univ _), fun x t => ?_, ?_⟩
    · exact v.map_eq (x := ⟨x, mem_univ _⟩) (show v.rel x (f x) from
        h (show (x, f x) ∈ S from ⟨rfl, t⟩))
    · exact fun x => k (a := (x, _)) (v.graph_map ⟨x, mem_univ _⟩)
  refine relation_limit (K := S) (U := V) (R := R) (s := T)
    (fun v => isClosed_eq (c.comp (v.val.continuous.comp continuous_fst)) continuous_snd)
    (fun i x => ⟨f (i.val x), rfl⟩) (fun i y => (s.comp i.val.surjective) y)
    (fun i x h => by rcases x with ⟨x, y⟩; obtain ⟨v, g⟩ := h; obtain rfl : y = f x := v
                     change f (i.val x) = _; rw [i.prop x g])
    (isOpen_lt ((c.comp continuous_fst).dist continuous_snd) continuous_const)
    (fun x h => by obtain ⟨x, y⟩ := x; obtain rfl : y = f x := Eq.symm h; simpa [V] using b)
    ?left ?right
  case right => -- point relation already
    intro ε b i N o k
    refine ⟨i, k, fun x y v u z => ?_⟩
    have h : x = y := (show f (i.val v) = x from u).symm.trans z
    simpa [h] using b
  case left =>
    intro ε b i N o k
    obtain ⟨w, g, m⟩ := exists_uniform_tube (c.comp i.val.continuous) o (fun x => k (show (x, _) ∈ R i from rfl))
    obtain ⟨r, a, r'⟩ := Metric.uniformContinuous_iff.mp
      (CompactSpace.uniformContinuous_of_continuous i.val.symm.continuous) ε b
    obtain ⟨u, v, K, h⟩ := p (min r w) (lt_min a g)
    let j : B := ⟨i.val.trans u.symm, fun x t => by
      rw [Homeomorph.trans_apply, i.prop x t, u.symm_apply_eq.mpr]; exact (v x t).symm⟩
    refine ⟨j, ?_, ?_⟩
    · rintro ⟨x, y⟩ k; apply m
      obtain rfl : y = f (u.symm (i.val x)) := Eq.symm k
      change dist (f (i.val x)) (f (u.symm (i.val x))) < _
      simpa [dist_comm] using (K (u.symm (i.val x))).trans_le (min_le_right ..)
    intro x y z v t
    replace h := (h _ _ (show f (u.symm (i.val x)) = f (u.symm (i.val y)) from
      (show f (j.val x) = z from v).trans (Eq.symm t))).trans_le (min_le_left ..)
    simpa using r' h

omit [CompactSpace X] in
/-- Also extracting shrinks from any ApproximableByHomeomorphisms relative K (with or without the null-family property).
We reflect the order of composition here in the estimates on later shrinking steps. -/
theorem ApproximableByHomeomorphisms.bingCondition (p : ApproximableByHomeomorphisms f K) :
    BingCondition f K := by
  intro ε h
  obtain ⟨u, v, c⟩ := p (ε/2) (half_pos h)
  obtain ⟨a, t, b⟩ := Metric.uniformContinuous_iff.mp (CompactSpace.uniformContinuous_of_continuous
    u.symm.continuous) ε h
  obtain ⟨g, d, r⟩ := p (min ε a /2) (half_pos (lt_min h t))
  let G := g.trans u.symm
  have U (x) : u (G x) = g x := u.apply_symm_apply _
  refine ⟨G, fun x k => ?_, fun x => ?_, fun x y k => ?_⟩
  · exact u.injective (by rw [U, d _ k, v _ k])
  · have w := dist_triangle_right (f x) (f (G x)) (u (G x)); rw [U] at w
    have T := c (G x); rw [U] at T
    have J := r x
    have B := min_le_left ε a; linarith
  apply b
  change dist (g x) (g y) < a
  have i := dist_triangle_left (g x) (g y) (f x) -- verify
  have u := r y; rw [← k] at u
  have v := r x; linarith [min_le_right ε a]

end
end GeometricTopology.Shrinking

end

end OAI
