module

public import OAI.NumberTheory.Langlands.BlochKato.Price.Arcs.Conclusion
public import OAI.NumberTheory.Langlands.BlochKato.Price.SpaceAPI
public import OAI.NumberTheory.Langlands.BlochKato.Price.TwoPositions.Theorems
public import OAI.NumberTheory.Langlands.BlochKato.Price.Realizer
public import OAI.NumberTheory.Langlands.BlochKato.Price.Trim.Chain
import OAI.NumberTheory.Langlands.BlochKato.Price.Arcs.SegmentProof
import OAI.NumberTheory.Langlands.BlochKato.Price.ChainProof
import OAI.NumberTheory.Langlands.BlochKato.Price.Post

/-!
# The arc action
-/

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.Price

open scoped Ac

section

variable {O K : Type} [CommRing O] [CommRing K] [Algebra O K]
  {C : Venue O} {T : Set ℝ} {P Q : Pre O K T}

private def Route.after (R : Route C P) (F : P.Hom Q) : Route C Q where
  A i h := (R.A i h).seq (F.carry i)
  B i h := (R.B i h).seq (F.carry i)
  linearA i h := (R.linearA i h).seq (F.linear_carry i)
  linearB i h := (R.linearB i h).seq (F.linear_carry i)
  pair h := (R.pair h).after F
  cap m a b X := F.site m (R.cap m a b X)
  cap_fits m a b X := by
    have l := congrArg (F.site m) (R.cap_fits m a b X).1
    have r := congrArg (F.site m) (R.cap_fits m a b X).2
    rw [(F.site m).mul, (F.site m).e] at l
    rw [(F.site m).mul, (F.site m).t] at r
    exact ⟨l, r⟩
  contract h g X := by
    have e := congrArg F.map (R.contract h g X)
    rw [F.act, F.t, F.map_pads] at e
    exact e

end

variable {k : Type} [NormedField k] [IsUltrametricDist k]

variable {C : Venue (o k)} {T : Set ℝ} {φ p : Profile k ℝ} {s : ℝ}

public lemma Room.Hosts.after {D E : Room k T} {r} (h : D.Hosts C r s)
    (F : D.Hom E) : E.Hosts C r s := by
  obtain ⟨R, price⟩ := h
  refine ⟨R.after F.toHom, ?_⟩
  intro i j l X Y f
  exact (F.preserves _).trans (price l f)

namespace Arcs

variable [SpaceAPI] [PathAPI]

private lemma perfect_path (r : Rank C) (hs : 0 < s) (pay : r.Pays s)
    (hT : Knots T) :
    ∃ (D : Room k T) (R : Route C D.toPre), D.Perfect ∧ R.Extends D.charge r s := by
  obtain ⟨E, R, e⟩ := PathAPI.ground C r hs pay hT.sub hT.zero hT.one
  obtain ⟨D, perfect, F, _⟩ := PhaseAPI.perfect E ⟨_, hT.zero⟩
  refine ⟨D, R.after F.toHom, perfect, ?_, ?_⟩
  · exact fun h X => (F.preserves _).trans (e.dim h X)
  · exact fun z o _ _ f => (F.preserves _).trans (e.long z o f)

variable [VenueRealizer]

private lemma launch (base : BasePhase φ s) (r : Rank C) (pay : r.Pays s)
    (full : r.profile 0 1 s = φ) (hT : Knots T) :
    ∃ (D : Room k T) (R : Route C D.toPre),
      D.Perfect ∧ Piece φ s T D.profile ∧ R.Extends D.charge r s := by
  obtain ⟨D, R, perfect, e⟩ := perfect_path r base.pos pay hT
  have lt : (⟨0, hT.zero⟩ : T) < ⟨1, hT.one⟩ := Subtype.mk_lt_mk.mpr zero_lt_one
  have le : r.profile 0 1 s ≤ D.profile.cut {0, 1} :=
    (VenueRealizer.occurs (R.pair lt) (R.linearA _ _) r base.pos
      (fun _ _ f => e.long hT.zero hT.one f)).2
  rw [full] at le
  have endphase : (D.profile.cut {0, 1}).Phase {0, 1} := by
    simpa using perfect.space.phase (p := {0, 1})
      (by simp [Active, Set.insert_subset_iff, hT.zero, hT.one])
  refine ⟨D, R, perfect, ⟨perfect.space, (base.phase.eq_of_le endphase.1 le).symm, ?_⟩, e⟩
  intro i j hi hj h
  rw [Profile.dist_eq, D.profile_width (by simp [Set.insert_subset_iff, hi, hj])]
  have l : (⟨i, hi⟩ : T) < ⟨j, hj⟩ := h
  exact R.width D.charge l r (e.dim l)

open TwoPositions

private lemma segment (law : SegmentLaw k) (classify : Classification) (base : BasePhase φ s) :
    ∃! p, Segment φ s p := by
  obtain ⟨D, e⟩ := base.phase.1
  have w := base.dist
  rw [← e, Profile.dist_eq, D.profile_width (by simp)] at w
  obtain ⟨C, r, pay, full⟩ :=
    (classify zero_ne_one base.pos φ).mp ⟨D, w, e⟩
  obtain ⟨E, _, -, seg, -⟩ := launch base r pay full knots
  exact ⟨_, seg, fun _ h => (face law seg h knots).trans seg.space.cut⟩

variable [Trim.TrimAPI]

private lemma realize (law : SegmentLaw k) (common : CommonExtensions)
    (base : BasePhase φ s) (seg : Segment φ s p)
    (r : Rank C) (occ : r.Occurs 0 1 s φ) (hT : Knots T) :
    ∃ D : Room k T, D.Hosts C r.trim s ∧ D.Perfect ∧ D.profile = p.cut T := by
  obtain ⟨V, v, pay, full, all⟩ :=
    (common zero_ne_one base.pos Unit (fun _ => C) (fun _ => r) (fun _ => occ.1)).2
      φ base.phase (fun _ => occ.2)
  obtain ⟨F, l, keeps, -⟩ := all ()
  obtain ⟨D, R, perfect, piece, e⟩ := launch base v pay full hT
  exact ⟨D, ⟨R.before F l, (e.before F l keeps).prices hT base.pos⟩, perfect,
    face law seg piece hT⟩

private lemma subarc (law : SegmentLaw k) (common : CommonExtensions)
    (base : BasePhase φ s) (seg : Segment φ s p)
    (r : Rank C) (occ : r.Occurs 0 1 s φ) {i j} (h : Trim.Cut i j) :
    Subarc r p s i j := by
  have lt := h.2.1
  have hi : i ∈ knotsAll := ⟨h.1, lt.le.trans h.2.2⟩
  have hj : j ∈ knotsAll := ⟨h.1.trans lt.le, h.2.2⟩
  have l : (⟨i, hi⟩ : knotsAll) < ⟨j, hj⟩ := lt
  have pos := mul_pos base.pos (sub_pos.mpr lt)
  obtain ⟨D, ⟨R, price⟩, -, e⟩ := realize law common base seg r occ knots
  have short := VenueRealizer.occurs (R.pair l) (R.linearA _ _) (r.trim i j) pos (price l)
  rw [e, seg.space.cut] at short
  have phase : (p.cut {i, j}).Phase {i, j} := by
    simpa using seg.space.phase (p := {i, j})
      (by simp [Active, Set.insert_subset_iff, hi, hj])
  have action := Trim.TrimAPI.action C
  have trim := action.isTrim r h
  refine ⟨phase, short, trim.dim, fun f => ⟨action.le r h f, trim.candidate.cover f⟩, ?_⟩
  intro L V v hv
  let U (a : Option L) := a.elim C V
  let u (a : Option L) : Rank (U a) := by
    cases a with
    | none => exact r.trim i j
    | some b => exact v b
  have hu (a : Option L) : (u a).Occurs i j (s * (j - i)) (p.cut {i, j}) := by
    cases a
    · exact short
    · exact hv _
  obtain ⟨E, d, pay, -, all⟩ :=
    (common lt.ne pos (Option L) U u (fun a => (hu a).1)).2 _ phase (fun a => (hu a).2)
  obtain ⟨F, lv, keeps, -⟩ := all none
  refine ⟨E, d, pay, ⟨F, lv, keeps⟩, fun b => ?_⟩
  obtain ⟨G, lg, kg, -⟩ := all (some b)
  exact ⟨G, lg, kg⟩

public theorem arc_of_segment (law : SegmentLaw k) (classify : Classification)
    (common : CommonExtensions) : ArcLaw k where
  segment base := segment law classify base
  prescribed _ _ seg _ _ _ _ hq := prescribed law seg hq
  action {_ s} base p seg C r occ := by
    refine ⟨(Trim.TrimAPI.action _).whole _, fun h => subarc law common base seg r occ h,
      fun h => realize law common base seg r occ h, ?_⟩
    intro T hT v long dims
    have chosen (h : ∀ i ∈ T, ∀ j ∈ T, i < j → v i j = r.trim i j) :
        ∃ D : Room k T, D.Hosts C v s ∧ D.Perfect ∧ D.profile = p.cut T := by
      obtain ⟨D, ⟨R, price⟩, good⟩ := realize law common base seg r occ hT
      refine ⟨D, ⟨R, ?_⟩, good⟩
      intro i j l
      rw [h _ i.2 _ j.2 l]
      exact price l
    refine ⟨⟨?_, fun h => ?_⟩, chosen⟩
    · rintro ⟨D, R, price⟩ i hi j hj l
      have chain := price.chain hT base.pos
        (fun i j lt => by rw [long]; exact dims _ i.2 _ j.2 lt)
      rw [Trim.TrimAPI.eq_trim chain hi hj l, long]
    · obtain ⟨D, H, -⟩ := chosen h
      exact ⟨D, H⟩

end Arcs
end OAI.NumberTheory.Langlands.BlochKato.Price
