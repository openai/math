module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Structure
public import OAI.NumberTheory.Langlands.FundamentalCurve.Weather.Bearing
public import OAI.NumberTheory.Langlands.FundamentalCurve.FactorDeck

/-!
# Comparison under wire restriction
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.WireClass

open ArithmeticIntersections Arith WireSys

variable {R : Arith} [R.NeutralTensor] {W : WireClass R}
  {G : Type} [Group G] [TopologicalSpace G] {D : R.wires.SubRightAct G}
  {i : Map (W.deck D.sub).H (D.sub.horiz false).R}

/-- Data for wire comparison. -/
structure Focus (D : R.wires.SubRightAct G) {W : WireClass R}
    (i : Map (W.deck D.sub).H (D.sub.horiz false).R) : Prop where
  comm : Commutes (W' := .all) (V := D.sub) i
  bright : D.Bright
  st : D.Structured
  spin : W.Spin D

namespace Focus

variable (h : Focus D i)
include h

variable {X : W.N} {p q : (W.ofN X).Cut}

theorem shade_eq (x : D.Spec) (hp : W.Has D.sub p) (hq : W.Has D.sub q) :
    W.shade D.sub (x.restrict i) p q =
    all.shade D.sub x (X := W.toN X) p q := by
  obtain ⟨y,rfl⟩ := h.st.lift (D.sub.horiz false).realize.toMap x
  erw [show _ = W.down D.sub y from h.comm y]
  exact (h.spin.shade_down y hp hq).trans (h.bright.shade_down y (X := W.toN X)
    (p := p) (q := q) hp hq).symm

theorem answer (x : D.Spec) :
    W.Answer D.sub (x.restrict i) p q ↔ D.Answer x (X := W.toN X) p q := by
  constructor
  · intro a
    exact ⟨a.has,a.clear, (congrArg₂ (· + ·)
      (h.shade_eq x a.has a.has') (h.shade_eq x a.has' a.has)).symm.trans a.zero⟩
  · intro a
    have hp : W.Has D.sub p := a.has
    have hq : W.Has D.sub q := a.has'
    exact ⟨hp,a.clear, (congrArg₂ (· + ·)
      (h.shade_eq x hp hq) (h.shade_eq x hq hp)).trans a.zero⟩

variable [IntervalAPI]

theorem act (z : G) (x : D.Spec) :
    (D.actPoint z x).restrict i = h.spin.act z (x.restrict i) := by
  apply h.spin.shade_ext
  intro X p q hp hq
  rw [h.shade_eq _ hp hq, h.spin.shade_act z _ hp hq, h.bright.actPoint,
      h.bright.shade_act z x (p := p) (q := q) (X := W.toN X) hp hq]
  exact (h.shade_eq x (X := X) (p := D.eval z (X := W.toN X) p) (q := D.eval z (X := W.toN X) q)
    (D.eval_mem z (X := W.toN X) p) (D.eval_mem z (X := W.toN X) q)).symm

omit [IntervalAPI] in
theorem clear [ClearAPI] (x : D.Pt) :
    (W.deck D.sub).Clear (x.toPoint.restrict i) := by
  rw [← h.spin.rings_iff]
  intro X p hp
  exact ⟨_,(h.answer _).mpr (h.st.answer h.bright x (X := W.toN X) (p := p) hp)⟩

variable [HavePointCore] [ClearAPI]

theorem same (sh : Shells h.spin.act)
    (inj : Function.Injective (Point.restrict i)) : W.Same D := by
  have surj := sh.lift i
  refine ⟨?_, fun _ _ => sh.maximal, fun _ => sh.ratio, ?_⟩
  · let f := Equiv.ofBijective (Point.restrict i) ⟨inj,surj⟩
    let e : D.Spec ≃ₜ W.space D.sub :=
      Continuous.homeoOfEquivCompactToT2 (f := f) (Point.continuous_restrict i)
    refine ⟨e,h.comm,fun x => ?_,?_,?_⟩
    · change (x.restrict i).IsGeneric ↔ _
      refine ⟨fun g => Point.isGeneric_iff.mpr (inj ?_), fun g => g.restrict i⟩
      rw [Point.isGeneric_iff.mp g,Point.isGeneric_iff.mp (Point.isGeneric_generic.restrict i)]
    · intro z x X
      change (D.actPoint z x).restrict i X = _
      rw [h.act]
      rfl
    · intro x X p hp
      have a := h.spin.wsp (h.clear x) (X := X) (p := p) hp
      exact a.unique h.spin.toBody ((h.answer _).mpr
        (h.st.answer h.bright x (X := W.toN X) (p := p) hp))
  · intro y ny
    obtain ⟨x,rfl⟩ := surj y
    exact h.clear ⟨x,fun g => ny (g.restrict i)⟩

end Focus
end OAI.NumberTheory.Langlands.FundamentalCurve.WireClass

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Weather

open ArithmeticIntersections Arith Filter Topology
open scoped Ac

variable {R : Arith} [Ambient R] {P : PrimePlaces R} {L : ℝ} {t : Tape P L}
    {G : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G] [BorelSpace G]
    [IsTopologicalGroup G] [CompactSpace G] {l : t.Label G} {s : Sample P G}
    (h : Weather l s)

open WireSys SubRightAct

variable {H : Type} [Group H] [TopologicalSpace H]
  {E : R.wires.SubRightAct H} {K : Subgroup (TimeGroup G)}
  (d : Bearing s E K) {W : WireClass R}
  [IntervalAPI] [HaveRestricts] [T2Space G] [SecondCountableTopology G]
  [CampBudget] [TotalKit R]

include h d

theorem Bearing.injective (near : Bearing.Near l E K) (wt : W.HasTape t)
    {i : Map (W.deck E.sub).H (E.sub.horiz false).R} (f : WireClass.Focus E i) :
    Function.Injective (Point.restrict i) := by
  intro x y e
  by_cases g : x.IsGeneric ∧ y.IsGeneric
  · rw [Point.isGeneric_iff.mp g.1,Point.isGeneric_iff.mp g.2]
  obtain ⟨z,r⟩ : ∃ z : E.Pt, x.restrict i = z.toPoint.restrict i :=
    (not_and_or.mp g).elim (fun n => ⟨⟨x,n⟩,rfl⟩) (fun n => ⟨⟨y,n⟩,e⟩)
  apply d.equal h
  intro U o k
  obtain ⟨a,m,c,t⟩ := near U o k
  refine ⟨a,m,c,(t.and_eventually (eventually_ge_atTop 0)).mono (fun w g n => ?_)⟩
  have wn := wt g.2
  have hp := g.1 n
  have az := f.st.answer f.bright z hp
  have aw := (f.answer z.toPoint (X := wn.inN) (p := l.kernel w a)).mpr az
  exact ⟨_,(f.answer _).mp (r.symm ▸ aw),(f.answer _).mp ((e.symm.trans r).symm ▸ aw)⟩

variable [BasedUniqueAPI] [ResolutionAPI false] [BasedLiftAPI false]
  [HavePointCore] [ClearAPI]

theorem Bearing.same (near : Bearing.Near l E K) (wt : W.HasTape t)
    (r : W.Spin E) (sh : Shells r.act) : W.Same E := by
  obtain ⟨i,c⟩ := WireClass.exists_commutes (W' := .all) (fun _ => W.neutral)
    (le_refl E.sub)
  have f : WireClass.Focus E i := ⟨c, d.bright, d.cod h, r⟩
  exact f.same sh (d.injective h near wt f)

omit d in
theorem same (sD : s.D.Structured) (wt : W.HasTape t) : W.Same s.D := by
  have d : Bearing s s.D ⊥ :=
    ⟨sD,h.bright,sD.toSeparated,le_rfl,isCompact_singleton, by
      intro z hz X p hp
      rw [show z = 1 from hz]; exact s.D.eval_one hp⟩
  refine d.same h ?_ wt (h.spin W) (h.shells wt)
  intro U o k
  obtain ⟨b,_,p,s,_⟩ := h.small 0 U (o.mem_nhds (k rfl)) 1 one_pos
  exact ⟨b,p,(subset_tsupport _).trans s, ((eventually_ge_atTop 0).mono
    (fun _ hw => h.kernel_mem b hw)).frequently⟩

end OAI.NumberTheory.Langlands.FundamentalCurve.Weather
