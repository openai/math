module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Hedge.Sail
public import OAI.NumberTheory.Langlands.FundamentalCurve.TowerAPI
public import OAI.NumberTheory.Langlands.BaseAmbient
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Hedge.Cut
import OAI.NumberTheory.Langlands.Base.Dual.DualArtin
import all OAI.NumberTheory.Langlands.FundamentalCurve.Valid

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Hedge

open ArithmeticIntersections Arith FundamentalCurve

variable {B E : Base} [B.Valid] [E.Valid] {r : Reversal B.R E.R}

/-! Two reflections on covers give level coherence. -/

section

variable [TransitionAPI]
variable {G : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G]
  [BorelSpace G] [IsCompactLie G]
  {H : Type} [Group H] [TopologicalSpace H] [MeasurableSpace H]
  [BorelSpace H] [IsCompactLie H]
  {m : PrimeMotion B.P G} {n : PrimeMotion E.P G}

private theorem transition_turn {m' : PrimeMotion B.P H} {n' : PrimeMotion E.P H}
    (hm : m.IsLevel) (hn : n.IsLevel) (a : Aligned r m.D n.D)
    (hm' : m'.IsLevel) (hn' : n'.IsLevel) (a' : Aligned r m'.D n'.D)
    {f : TimeGroup G →ₜ* TimeGroup H} :
    m.Transition m' f ↔ n.Transition n' f := by
  rw [hm.transition_iff hm', hn.transition_iff hn',
    Aligned.respects_le (a'.actor f.toMonoidHom) a]

private lemma eq_of_le {m' : PrimeMotion B.P G} (hm : m.IsLevel) (hm' : m'.IsLevel)
    (h : m.D ≤ m'.D) : m.D = m'.D := by
  have hu : m'.Transition m (.id _) :=
    (hm'.transition_iff hm).mpr ⟨(PrimeMotion.Transition.id m).toTimePreserving, h⟩
  exact ((hu.quotient hm' hm).eq_comp_of_injective (fun _ _ h => h)).symm

variable [LevelCoverAPI] [CoverRealizationAPI]

private theorem Sail.level_turn (s : Sail) (h : B.Dual E r) (hm : m.IsLevel) :
    ∃ y : PrimeMotion E.P G, y.IsLevel ∧ y.retained ∈ Filter.cofinite ∧ Aligned r m.D y.D := by
  obtain ⟨F, hF, a⟩ := s.cover h hm.cover
  obtain ⟨y, hy, ry, le⟩ := CoverRealizationAPI.realize _ F hF
  refine ⟨y, hy, ry, ?_⟩
  obtain ⟨D, hD, b⟩ := s.cover h.symm hy.cover
  obtain ⟨x, hx, -, le'⟩ := CoverRealizationAPI.realize _ D hD
  have lo := (Aligned.respects_le a b.symm).mpr le
  have eq := eq_of_le hm hx (lo.trans le')
  have eq' : D = m.D := le_antisymm (le'.trans_eq eq.symm) lo
  rw [← eq']
  exact b.symm

end

/-! Metric completion commutes with turning. -/

section

private lemma eval_dist {C : Ac} [Tensor C] {S : WireSys C} {G : Type} [Group G]
    (a : S.SubRightAct G) (g : G) {X : C} {p q : S.pred X}
    (hp : a.sub.mem p) (hq : a.sub.mem q) :
    dist (a.eval g p) (a.eval g q) = dist p q := by
  erw [a.eval_of_mem g hp, a.eval_of_mem g hq,
    a.sub.incl.dist_app, (a.action.act g).dist_app]
  rfl

variable [TowerCompletionAPI]
variable {T : Tower B} [T.Valid] {ξ : Back T E} [(turn T ξ).Valid]

private lemma mem_turn (a : ∀ q, Aligns r (T.motion q).D (ξ q).D)
    {X : B.R.N} (p : B.R.wires.pred X) :
    (turn T ξ).D.sub.mem (starCut r p) ↔ T.D.sub.mem p := by
  rw [(turn T ξ).complete.completedBy.mem_iff, T.complete.completedBy.mem_iff,
    Metric.mem_closure_iff, Metric.mem_closure_iff]
  constructor
  · intro h ε hε
    obtain ⟨z, ⟨q, hz⟩, hd⟩ := h ε hε
    obtain ⟨y, rfl⟩ := starCut_surjective r z
    exact ⟨y, ⟨q, ((a q).mem y).mp hz⟩, (dist_starCut r p y).symm.trans_lt hd⟩
  · intro h ε hε
    obtain ⟨y, ⟨q, hy⟩, hd⟩ := h ε hε
    exact ⟨_, ⟨q, ((a q).mem y).mpr hy⟩, (dist_starCut r p y).trans_lt hd⟩

private lemma complete_turn (a : ∀ q, Aligns r (T.motion q).D (ξ q).D) :
    Aligns r T.D (turn T ξ).D := by
  refine ⟨mem_turn a, ?_⟩
  intro g X p hp
  have hp' := (mem_turn a p).mpr hp
  refine dist_eq_zero.mp (le_antisymm (le_of_forall_pos_lt_add fun ε hε => ?_) dist_nonneg)
  obtain ⟨y, ⟨q, hy⟩, hd⟩ := Metric.mem_closure_iff.mp
    ((T.complete.completedBy.mem_iff p).mp hp) (ε / 2) (half_pos hε)
  have hy' := ((a q).mem y).mpr hy
  have m := T.complete.quotient q
  have n := (turn T ξ).complete.quotient q
  have e : (turn T ξ).D.eval g (starCut r y) = starCut r (T.D.eval g y) := by
    rw [n.eval g hy', m.eval g hy]
    exact (a q).eval _ _ hy
  apply lt_of_le_of_lt (dist_triangle _ ((turn T ξ).D.eval g (starCut r y)) _)
  rw [eval_dist _ _ hp' (n.sub_le hy'), dist_starCut, e, dist_starCut,
    eval_dist _ _ (m.sub_le hy) hp, dist_comm y, zero_add]
  exact (add_lt_add hd hd).trans_eq (add_halves ε)

private theorem crown_turn (a : ∀ q, Aligned r (T.motion q).D (ξ q).D) :
    Aligned r T.D (turn T ξ).D := by
  refine ⟨complete_turn (fun q => (a q).1), ?_⟩
  have : (turn (turn T ξ) T.motion).Valid := (inferInstance : T.Valid)
  exact complete_turn (T := turn T ξ) (ξ := T.motion) (fun q => (a q).2)

end

/-! Assemble the new tower with the original Galois map. -/

variable [HaveGroupingKit] [TowerAPI] [CoverRealizationAPI] [ArtinLevelAPI]

section

variable {T : Tower B} [T.Valid] {ξ : Back T E} (hx : ∀ q, (ξ q).IsLevel)
    (a : ∀ q, Aligned r (T.motion q).D (ξ q).D)

include hx a

omit [HaveGroupingKit] [CoverRealizationAPI] [ArtinLevelAPI] in
private lemma proj_turn
    {G : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G]
    [BorelSpace G] [IsCompactLie G]
    {m : PrimeMotion B.P G} {n : PrimeMotion E.P G}
    (hm : m.IsLevel) (hn : n.IsLevel) (p : Aligned r m.D n.D)
    {f : T.Z →ₜ* TimeGroup G} (g : T.Proj m f) : (turn T ξ).Proj n f := by
  obtain ⟨q, u, hu, rfl⟩ := g
  exact ⟨q, u, (transition_turn (Tower.Valid.level q) (hx q) (a q) hm hn p).mp hu, rfl⟩

private lemma valid_turn (co : ∀ q, (ξ q).retained ∈ Filter.cofinite)
    (s : Sail) (h : B.Dual E r) : (turn T ξ).Valid where
  level := hx
  retained_cofinite := co
  transition {l q} g :=
    (transition_turn (Tower.Valid.level (T := T) q) (hx q) (a q)
      (Tower.Valid.level (T := T) l) (hx l) (a l)).mp (Tower.Valid.transition (T := T) g)
  exists_proj n hn := by
    obtain ⟨m, hm, -, p⟩ := s.level_turn h.symm hn
    obtain ⟨f, hf⟩ := Tower.Valid.exists_proj (T := T) m hm
    exact ⟨f, proj_turn hx a hm hn p.symm hf⟩
  gal := by
    intro L
    have hm := ArtinLevelAPI.level B L
    have hn := ArtinLevelAPI.level E L
    apply proj_turn hx a hm hn _ (Tower.Valid.gal (T := T) L)
    apply s.level h hm hn rfl
    intro p e f hef
    exact h.artin_matches hef L

end

public theorem Sail.tower_turn (s : Sail) (h : B.Dual E r)
    (T : Tower B) [T.Valid] : ∃ ξ, Bond r T ξ := by
  choose ξ hx co a using fun q : LieQuotient T.K => s.level_turn h (Tower.Valid.level q)
  have := valid_turn hx a co s h
  exact ⟨ξ, h, inferInstance, crown_turn a, a⟩

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Hedge
