module
public import OAI.AlgebraicGeometry.FunctionFieldBSD.HermitianEndpoint.SteinerBundles.Generation
public import OAI.NumberTheory.Transcendence.Geo.Proj.AmpleAvoid
public import OAI.NumberTheory.Transcendence.Geo.Smooth.Dimension

/-! Three chart cover trivializing any finite set of lines. -/

@[expose] public section
noncomputable section

open TopologicalSpace _root_.AlgebraicGeometry CategoryTheory OAI.NumberTheory.Transcendence Filter

namespace OAI.AlgebraicGeometry.FunctionFieldBSD.Endpoint.Steiner

variable {X : Scheme.{0}}

def trivialOn (V : X.Opens) : Subgroup X.Line where
  carrier := {L | ∃ u : X.Rawˣ, L.RegOn V u.val}
  one_mem' := ⟨1, LineBundle.regOn_one _ _⟩
  mul_mem' := by rintro _ _ ⟨u, h⟩ ⟨v, k⟩; exact ⟨u*v, h.mul k⟩
  inv_mem' := by rintro _ ⟨u, h⟩; exact ⟨u⁻¹, h.inv⟩

lemma trivialOn_anti : Antitone (trivialOn (X:=X)) := by
  rintro U V le L ⟨u, h⟩; exact ⟨u, h.mono le⟩

lemma mem_trivialOn {L : X.Line} {s : X.Raw} (h : L.Reg s) :
    L ∈ trivialOn (X.unitOpen s) :=
  let ⟨u, ru, _⟩ := regular_unit (L:=L) (s:=s) (V:=X.unitOpen s) (fun x _ ↦ h x)
    (fun _ hx ↦ Scheme.isUnit_of_mem_unitOpen hx)
  ⟨u, ru⟩

variable [AlgebraicGeometry.IsNoetherian X] {L : X.Line}

omit [AlgebraicGeometry.IsNoetherian X] in
lemma around (amp : L.IsAmple) (M : X.Line) (S : Finset X) :
    ∃ V : X.Opens, (∀ x ∈ S, x ∈ V) ∧ M ∈ trivialOn V := by
  have h : ∀ x ∈ S, x ∈ (⊤ : X.Opens) := fun _ _ ↦ trivial
  obtain ⟨n, ⟨s, rs, _, hs, _⟩, t, rt, _, ht, _⟩ :=
    ((amp.eventually_avoid_finset M h).and (amp.eventually_avoid_finset 1 h)).exists
  rw [mul_one] at rt
  refine ⟨X.unitOpen s ⊓ X.unitOpen t, fun x hx ↦ ⟨hs x hx, ht x hx⟩, ?_⟩
  rw [← inv_mul_cancel_left (L^n) M]
  exact mul_mem (inv_mem (trivialOn_anti inf_le_right (mem_trivialOn rt)))
    (trivialOn_anti inf_le_left (mem_trivialOn rs))

-- Widen the cover_closed argument in OAI.NumberTheory.Transcendence.Geo.Proj.Normalization.
lemma cover_by_avoidance (P : X.Opens → Prop)
    (avoid : ∀ S : Finset X, ∃ V : X.Opens, P V ∧ ∀ x ∈ S, x ∈ V)
    {Z : Set X} (hz : IsClosed Z) {n : ℕ} (d : ∀ x ∈ Z, Order.height x < n) :
    ∃ U : Fin n → X.Opens, (∀ i, P (U i)) ∧ ∀ x ∈ Z, ∃ i, x ∈ U i := by
  induction n generalizing Z with
  | zero =>
    exact ⟨Fin.elim0, fun i ↦ i.elim0, fun x hx ↦ by simpa using d x hx⟩
  | succ n ih =>
    obtain ⟨S, hS, c, j, rfl⟩ := NoetherianSpace.exists_finite_set_isClosed_irreducible hz
    have := hS.to_subtype
    let g (i:S) := (j _ i.property).genericPoint
    obtain ⟨V, h, p⟩ := avoid (Set.finite_range g).toFinset
    have less : ∀ x ∈ (⋃₀ S) \ V, Order.height x < n := by
      rintro x ⟨⟨T, ht, hx⟩, hn⟩
      let y := g ⟨T, ht⟩
      have hy : IsGenericPoint y T := (j _ ht).isGenericPoint_genericPoint (c _ ht)
      have vy := p y ((Set.finite_range g).mem_toFinset.mpr (Set.mem_range_self _))
      have lt : x < y := lt_of_le_not_ge (hy.specializes hx) fun e ↦
        hn ((show x ⤳ y from e).mem_open V.isOpen vy)
      have l := lt_of_le_of_lt (Order.height_add_one_le lt) (d y ⟨T, ht, hy.mem⟩)
      rw [Nat.cast_succ] at l
      exact lt_of_not_ge fun ge ↦ l.not_ge (add_le_add ge le_rfl)
    obtain ⟨U, r, u⟩ := ih (hz.sdiff V.isOpen) less
    refine ⟨Fin.cons V U, Fin.cases h r, fun x hx ↦ ?_⟩
    by_cases hv : x ∈ V
    · exact ⟨0, hv⟩
    obtain ⟨i, hi⟩ := u x ⟨hx, hv⟩
    exact ⟨i.succ, hi⟩

lemma exists_family (sv : SV L) (amp : L.IsAmple)
    (dim : topologicalKrullDim X ≤ 2) {ι : Type} [Finite ι] (M : ι → X.Line) :
    ∃ U : Fin 3 → X.Opens, (∀ x, ∃ i, x ∈ U i) ∧ (∀ i, IsAffineOpen (U i)) ∧
      (∀ i j, M j ∈ trivialOn (U i)) ∧ Family U := by
  let P (V : X.Opens) := IsAffineOpen V ∧ (∀ j, M j ∈ trivialOn V) ∧
    ∃ n : ℕ, ∃ s : X.Raw, 0 < n ∧ (L^n).Reg s ∧ X.unitOpen s = V
  have avoid (S : Finset X) : ∃ V, P V ∧ ∀ x ∈ S, x ∈ V := by
    choose W h t using fun j ↦ around amp (M j) S
    have h' : (S : Set X) ⊆ ((⨅ j, W j) : X.Opens) := by
      rw [Opens.coe_iInf]
      exact Set.subset_iInter fun j ↦ h j
    obtain ⟨n, p, s, r, a, u, l⟩ :=
      ((eventually_gt_atTop 0).and (amp.eventually_avoid S.finite_toSet h')).exists
    exact ⟨_, ⟨a, fun j ↦ trivialOn_anti (l.trans (iInf_le _ j)) (t j), n, s, p, r, rfl⟩,
      fun _ hx ↦ u hx⟩
  obtain ⟨U, h, c⟩ := cover_by_avoidance P avoid isClosed_univ (n:=3) (fun x _ ↦
    (WithBot.coe_le_coe.mp ((Scheme.height_le_dim x).trans dim)).trans_lt (by decide))
  refine ⟨U, fun x ↦ c x trivial, fun i ↦ (h i).1, fun i ↦ (h i).2.1, ?_⟩
  choose n s p r e using fun i ↦ (h i).2.2
  let d := ∏ i, n i
  have pd : 0 < d := Finset.prod_pos fun i _ ↦ p i
  choose k hk using (show ∀ i, n i ∣ d from fun i ↦ Finset.dvd_prod_of_mem n (Finset.mem_univ i))
  have v : SV (L^d) := by
    intro A a
    obtain ⟨b, hb⟩ := eventually_atTop.mp (sv A a)
    refine eventually_atTop.mpr ⟨b, fun m ge ↦ ?_⟩
    rw [← pow_mul]
    exact hb _ (ge.trans (Nat.le_mul_of_pos_left _ pd))
  refine family v U (fun x ↦ c x trivial) (fun i ↦ s i ^ k i) (fun i ↦ ?_) (fun i ↦ ?_)
  · rw [hk i, pow_mul]; exact (r i).pow _
  · have : k i ≠ 0 := by intro he; rw [hk i, he, mul_zero] at pd; omega
    rw [X.unitOpen_pow _ this, e]

end OAI.AlgebraicGeometry.FunctionFieldBSD.Endpoint.Steiner
