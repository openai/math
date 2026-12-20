module

public import OAI.NumberTheory.Transcendence.Geo.Proj.AmpleProper
import OAI.NumberTheory.Transcendence.Geo.Proj.AmpleAvoid

/-!
# Noether normalization on projective schemes

Variant without requiring infinite field, by passing to a power
(compare `OAI.NumberTheory.Transcendence.Geo.Proj.Normalization`, whose proof we adapt).
-/

@[expose] public section
noncomputable section

open _root_.AlgebraicGeometry CategoryTheory Limits Filter TopologicalSpace

variable {X S : Scheme.{0}}

namespace AlgebraicGeometry.Scheme

-- Public copy from Normalization
theorem finite_generics [NoetherianSpace X] {Z : Set X} (hZ : IsClosed Z) :
    ∃ T : Set X, T.Finite ∧ T ⊆ Z ∧ ∀ x ∈ Z, ∃ y ∈ T, x ≤ y := by
  obtain ⟨S, hS, hc, hi, rfl⟩ := NoetherianSpace.exists_finite_set_isClosed_irreducible hZ
  have := hS.to_subtype
  let g (i : S) := (hi _ i.property).genericPoint
  have hg (i) : IsGenericPoint (g i) i.val :=
    (hi _ i.property).isGenericPoint_genericPoint (hc _ i.property)
  refine ⟨Set.range g, Set.finite_range _, ?_, ?_⟩
  · rintro _ ⟨i, rfl⟩
    exact ⟨i.val, i.property, (hg i).mem⟩
  · rintro x ⟨t, ht, hx⟩
    exact ⟨g ⟨t, ht⟩, Set.mem_range_self _, (hg ⟨t, ht⟩).specializes hx⟩


end AlgebraicGeometry.Scheme

namespace OAI.NumberTheory.Transcendence.LineBundle.IsAmple

variable {L : X.Line} [NoetherianSpace X]

theorem cover_closed (h : L.IsAmple)
    {Z : Set X} (hZ : IsClosed Z) {n : ℕ} (hd : ∀ x ∈ Z, Order.height x < n) :
    ∃ m : ℕ, 0 < m ∧ ∃ t : Fin n → X.Raw,
      (∀ i, (L ^ m).Reg (t i)) ∧ ∀ x ∈ Z, ∃ i, IsUnit (t i x) := by
  induction n generalizing Z with
  | zero =>
    exact ⟨1, by decide, Fin.elim0, fun i => i.elim0, fun x hx => by simpa using hd x hx⟩
  | succ n ih =>
    obtain ⟨T, hT, ht, hg⟩ := Scheme.finite_generics hZ
    obtain ⟨a, ha, s, hs, -, he, -⟩ := ((eventually_gt_atTop 0).and
      (h.eventually_avoid_finset 1 (S := hT.toFinset) (U := ⊤) (by simp))).exists
    rw [mul_one] at hs
    have h' (x) (hx : x ∈ Z \ X.unitOpen s) : Order.height x < n := by
      obtain ⟨y, hy, hxy⟩ := hg x hx.1
      have hlt : x < y := lt_of_le_not_ge hxy fun hn =>
        hx.2 ((show x ⤳ y from hn).mem_open (X.unitOpen s).isOpen (he _ (hT.mem_toFinset.mpr hy)))
      have hi := lt_of_le_of_lt (Order.height_add_one_le hlt) (hd _ (ht hy))
      rw [Nat.cast_succ] at hi
      exact lt_of_not_ge fun hn => hi.not_ge (add_le_add hn le_rfl)
    obtain ⟨b, hb, t, ht, hv⟩ := ih (hZ.sdiff (X.unitOpen s).isOpen) h'
    refine ⟨a*b, by positivity, Fin.cons (s ^ b) (fun i => t i ^ a), ?_, fun x hx => ?_⟩
    · refine Fin.cases ?_ ?_
      · rw [pow_mul]; exact hs.pow b
      · intro i; rw [pow_mul']; exact (ht i).pow a
    by_cases hu : x ∈ X.unitOpen s
    · exact ⟨0, (hs.mem_unitOpen.mp hu).pow b⟩
    obtain ⟨i, hi⟩ := hv x ⟨hx, hu⟩
    exact ⟨i.succ, hi.pow a⟩

theorem normalize (h : L.IsAmple) [IsAffine S] (f : X ⟶ S) [IsProper f]
    {d : ℕ} (hd : Order.krullDim X ≤ d) :
    ∃ m : ℕ, 0 < m ∧ ∃ g : X ⟶ S ⨯ PSpace (Fin (d+1)), g ≫ prod.fst = f ∧ IsFinite g ∧
      (g.lineMap (PSpace.relO1 S (Fin (d+1)))).Isomorphic (L ^ m) := by
  rw [Order.krullDim_eq_iSup_height] at hd
  obtain ⟨m, hm, t, ht, hv⟩ := h.cover_closed isClosed_univ (n := d+1) (fun x _ =>
    lt_of_le_of_lt (WithBot.coe_le_coe.mp (iSup_le_iff.mp hd x)) (by exact_mod_cast d.lt_succ_self))
  have gen : (L ^ m).Generates t := ⟨ht, fun x => hv x trivial⟩
  refine ⟨m, hm, prod.lift f gen.hom, prod.lift_fst .., gen.isFinite f (h.pow hm), ?_⟩
  unfold PSpace.relO1
  rw [← MonoidHom.comp_apply, ← Scheme.Hom.comp_lineMap, prod.lift_snd]
  exact gen.hom_lineMap

end OAI.NumberTheory.Transcendence.LineBundle.IsAmple
