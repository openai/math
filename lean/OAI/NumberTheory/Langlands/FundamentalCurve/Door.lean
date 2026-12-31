module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Standard.Deletion
public import OAI.NumberTheory.Langlands.FundamentalCurve.UnaryIdeal

import OAI.NumberTheory.Langlands.FundamentalCurve.Shadow.Stage.UnaryLocalizes

/-!
# Deleted locus as an open patch; all-prime-stage localization
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Scores
open Filter Topology

variable {G : Ground} {A : Arena G} {L : Type} {s : Scores A L} {a : Pattern G.Pt} {x : L}

/-- Compactness of support allows a common depth surplus. -/
theorem Pass.uniform_eventually (h : s.Pass a x) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ p ∈ a.carrier, ∀ᶠ q in 𝓝 p,
      (↑(a p + ε) : EReal) ≤ s.depth (A.inc q) x := by
  let P ε p := ∀ᶠ q in 𝓝 p, (↑(a p + ε) : EReal) ≤ s.depth (A.inc q) x
  have m {ε δ p} (e : ε ≤ δ) (hp : P δ p) : P ε p :=
    hp.mono fun _ => le_trans (EReal.coe_le_coe (by gcongr))
  refine a.isCompact.induction_on (p := fun K => ∃ ε > 0, ∀ p ∈ K, P ε p)
    ⟨1,one_pos,by simp⟩ ?_ ?_ ?_
  · rintro _ _ sub ⟨ε,pos,g⟩; exact ⟨ε,pos,fun _ hp => g _ (sub hp)⟩
  · rintro _ _ ⟨ε,e,i⟩ ⟨δ,d,j⟩
    exact ⟨_,lt_min e d,fun _ hp =>
      hp.elim (fun g => m (min_le_left ..) (i _ g)) (fun g => m (min_le_right ..) (j _ g))⟩
  · intro p hp
    obtain ⟨t,ht,g⟩ := h p hp
    obtain ⟨u,lu,ru⟩ := exists_between ht
    refine ⟨{q | P (t-u) q}, nhdsWithin_le_nhds ?_, _,sub_pos.mpr ru,fun _ h => h⟩
    exact ((a.upper p _ lu).and (eventually_eventually_nhds.mpr g)).mono fun q ⟨b,d⟩ =>
      d.mono fun _ => le_trans (EReal.coe_le_coe ((add_le_add b.le le_rfl).trans_eq
        (add_sub_cancel _ _)))

theorem Pass.uniform (h : s.Pass a x) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ p ∈ a.carrier, (↑(a p + ε) : EReal) ≤ s.depth (A.inc p) x := by
  obtain ⟨ε,pos,g⟩ := h.uniform_eventually
  exact ⟨ε,pos,fun p hp => (g p hp).self_of_nhds⟩

end OAI.NumberTheory.Langlands.FundamentalCurve.Scores

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Standard

open Sites Record.Chart Shadow PrimeSpectrum Filter Topology

variable {G : Ground} {A : Arena G} {k W : Type} [Field k] {P : Pool W}
  {d : Model k P}
  {E : Nat.Primes → Type}

namespace StageData

variable (D : StageData E A d) (R : G.Region)

/-- Pose at zero in a retained stage. -/
abbrev zero (S : Retained) : Kept E S := Kept.gen 0

/-- Unary ideal in the retained stage. -/
abbrev ideal (T) := (D.stage T).unaryIdeal (zero T) (D.sc.restrict R)

variable {D} {S T : Retained}
variable {R} (c : D.circles.Total R) (fin : (T \ S).Finite)
variable {x} (e : Door (D := D) S T x)

include e

theorem Door.mem : x ∈ D.ideal R T (.base _ (c.compactPart fin)) := by
  apply Ideal.subset_span
  rintro q ⟨p,hp,qc⟩
  obtain ⟨δ,d,b⟩ := e.pos p hp
  exact ⟨δ,d, ((c.openFiber p).eventually_mem qc).mono fun _ => b _⟩

omit e in
theorem passOf {y} (pass : (D.sc.restrict R).Pass (.base _ (c.compactPart fin)) y)
    {p} (hp : p ∈ T \ S) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ q, D.circles.over p q → ↑δ ≤ D.sc.depth q y := by
  obtain ⟨δ,d,b⟩ := pass.uniform
  simp only [Pattern.base_apply,zero_add] at b
  refine ⟨δ,d,fun q qc => ?_⟩
  obtain ⟨u,rfl⟩ := c.lift qc
  exact b _ ⟨p,hp,qc⟩

/-- A door cuts out the deleted-primes locus on the chart. -/
theorem Door.patch (h : D.Good) (i : S ⊆ T) :
    affD (D.ideal R T (.base _ (c.compactPart fin))) = basicOpen x := by
  apply le_antisymm _ (basicOpen_le_affD (e.mem c fin))
  rw [← affD_span_singleton, affD_le_iff]
  refine Ideal.span_le.mpr fun y pass => ?_
  obtain ⟨g,r,k⟩ := e.inv
  have u := h.isUnit ((D.del_read i x).trans r) k
  obtain ⟨z,ez⟩ := isUnit_iff_exists_inv.mp u
  obtain ⟨n,w,ew⟩ := h.clear i fin y (fun _ => passOf c fin pass) z
  refine ⟨n,Ideal.mem_span_singleton.mpr ⟨w,D.del_injective i ?_⟩⟩
  rw [map_mul,map_pow,ew,mul_left_comm,ez,mul_one]

omit e

/-- Open-substack assertion of fc:standard:deletion. Given the unary
ideal patch for the whole deleted set on stage T, the map of presentations
is an equivalence onto that patch. -/
theorem Good.opens [(D.sc.restrict R).Gates d] (h : D.Good) (i : S ⊆ T)
    (U : (D.stage T).stack.Patch)
    (hU : U.on (D.stage T).origin = affD (D.ideal R T (.base _ (c.compactPart fin))))
    (t : Record.TransportOne (D.delete i).recordMap) :
    Onto t.push (fun y => U.on y = ⊤) := by
  obtain ⟨x,e⟩ := h.door c fin
  exact (h.immersion i fin e U (hU.trans (e.patch c fin h i))).onto t

/-- Complete stage. -/
abbrev complete (D : StageData E A d) := D.stage Set.univ

include c

theorem strict (x) : (D.sc.restrict R).Strict (D.read Set.univ x) :=
  ⟨(D.ok _ _).rat, fun q => by
    obtain ⟨_,h⟩ := c.covers q
    exact (D.ok _ _).retained (Set.mem_univ _) h⟩

theorem Good.isUnit_of_tan [A.Top] [D.sc.Regular] (h : D.Good)
    {x} (u : ∀ p, IsUnit ((D.sc.restrict R).tan p (D.read Set.univ x))) : IsUnit x := by
  obtain ⟨p⟩ := R.nonempty.to_subtype
  obtain ⟨g,e⟩ := (D.sc.restrict R).isUnit_of_tan ((strict c x).strictAt _) (u p)
  have s : (D.sc.restrict R).Strict ↑g := e.symm ▸ strict c x
  exact h.isUnit e.symm (okOfStrict c ⟨((D.sc.restrict R).unit _).rat s.rat,fun q =>
    (((D.sc.restrict R).strictAt_inv_iff (s.strictAt q)).mpr (e.symm ▸ u q)).ok⟩)

omit c in
private theorem patBound (U : Pattern G.Pt) : ∃ b, ∀ q, U q ≤ b := by
  obtain ⟨b,e⟩ := (U.upper.upperSemicontinuousOn _).bddAbove_of_isCompact U.isCompact
  refine ⟨max b 0,fun q => ?_⟩
  by_cases g : q ∈ U.carrier
  · exact le_max_of_le_left (e ⟨q,g,rfl⟩)
  · exact le_max_of_le_right (Pattern.of_notMem g).le

theorem Good.dvd_gate (h : D.Good) {F U x y}
    (gate : D.complete.Gate (zero _) (D.sc.restrict R) F U x)
    (pass : (D.sc.restrict R).Pass U (D.read Set.univ y)) : x ∣ y := by
  obtain ⟨_,g,e,i,_⟩ := gate
  obtain ⟨b,hb⟩ := patBound U
  obtain ⟨δ,d,j⟩ := pass.uniform
  have r := (D.sc.unit g).rat (e ▸ (D.ok _ x).rat)
  refine h.dvd e ⟨r,by simp,fun _ _ => ⟨-b,fun q hq => ?_⟩⟩
    (fun _ _ => ⟨δ,d,fun q hq => ?_⟩)
  · obtain ⟨u,rfl⟩ := c.lift hq
    apply le_trans _ (i u)
    rw [← EReal.coe_neg]
    exact EReal.coe_le_coe (neg_le_neg (hb u))
  · obtain ⟨u,rfl⟩ := c.lift hq
    by_cases g : u ∈ U.carrier
    · right
      apply le_trans _ (D.sc.mul.depth _ r (D.ok _ y).rat)
      simpa only [← EReal.coe_neg,← EReal.coe_add,neg_add_cancel_left] using!
        add_le_add (i u) (j u g)
    · left; simpa [Pattern.of_notMem g] using! i u

theorem Good.localizes [G.Top] [A.Top] [D.sc.Regular] [(D.sc.restrict R).Gates d]
    (h : D.Good) : D.complete.Localizes (zero _) (D.sc.restrict R) where
  strict := strict c
  injective := D.injective _
  isUnit := h.isUnit_of_tan c
  gate :=
    have := show Scores.Play (D.scope.models Set.univ (zero Set.univ)) (D.sc.restrict R) from
      inferInstanceAs (Scores.Play d _)
    D.complete.gate_of_local (strict c) (by
      intro _ _ _ _ hF hU sub hl ht
      obtain ⟨_,_,x,_,g,e,s⟩ := h.fresh_local (S := Set.univ) c hF hU sub hl ht ∅
        (by simpa using lt_of_le_of_lt zero_le P.large)
      exact ⟨x,g,e,s⟩)
  dvd := h.dvd_gate c

end StageData
end OAI.NumberTheory.Langlands.FundamentalCurve.Standard
