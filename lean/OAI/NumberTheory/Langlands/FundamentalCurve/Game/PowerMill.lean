module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Shadow.Stripes
public import OAI.NumberTheory.Langlands.FundamentalCurve.Sites.Frame.StageFiber
public import OAI.NumberTheory.Langlands.FundamentalCurve.Game.CurveRules
public import OAI.NumberTheory.Langlands.FundamentalCurve.Game.BoardSub
public import OAI.NumberTheory.Langlands.FundamentalCurve.Game.OperatorRules
public import OAI.NumberTheory.Langlands.FundamentalCurve.Game.GraphRules
public import OAI.NumberTheory.Langlands.FundamentalCurve.Compact

/-!
# The power racks
-/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.FundamentalCurve.Game

open _root_.CategoryTheory Context Sites HeckeLFunctions.Lift.Setup Shadow

variable {k : Type} [Field k] {G : Ground} {g : Game G k} {A : Arena G} {c : Context G.Z}

variable (s : Scores A g.R) [s.Play g.model] [s.Compactifies] [A.Rich]
  (hs : g.OperatorRules s)
include hs

private theorem bg_regular {R : CommAlgCat.{0} k}
    (ρ : R →ₐ[k] (g.stage c).backdrop) (hi : Function.Injective ρ)
    (a : R) (U : Pattern G.Z) (l m : c.Label) (hne : l.leg ≠ m.leg)
    (hu : ∀ p, U (l.eval p / m.eval p) = 0 →
      IsUnit ((g.stage _).evaluate p (ρ a))) :
    IsRegular a := by
  have kill (x : R) (e : a*x = 0) : x = 0 := by
    apply hi
    obtain ⟨I,hI⟩ := (ρ x).prop
    rw [map_zero]
    refine Subtype.ext (funext ((hs.covariant hI).zero_of_compact
      U.isCompact l.z m.z hne ?_))
    intro p hp
    change (g.stage _).evaluate p (ρ x) = 0
    apply (hu p (U.of_notMem hp)).mul_left_cancel
    rw [← map_mul,← map_mul,e,map_zero,map_zero,mul_zero]
  constructor
  · intro x y h
    exact sub_eq_zero.mp (kill _ (by rw [mul_sub,sub_eq_zero]; exact h))
  · intro x y h
    exact sub_eq_zero.mp (kill _ (by rw [mul_comm,sub_mul,sub_eq_zero]; exact h))

variable [ContinuousConstSMul G.Z G.Pt] (hc : g.CurveRules s) [g.GraphRules]
include hc

theorem stripe_restricted (b : (g.stage c).Stripes) (S) :
    g.Restricted (b.box S) := by
  intro u h a
  obtain ⟨r⟩ := GraphRules.exists_chain (g := g) ⊥ a
  let p := g.plan u
  let f := Record.Chart.toChart (b.box S)

  have ha : g.map p (r.gen 0) ∈ ((g.double ⊥).ord a).on ((g.diagram.map u).obj (g.origin c)) := by
    rw [g.origin_eval _ p,hc.double_on]
    exact Ideal.mem_map_of_mem _ (r.mem _)
  refine ⟨coeff (baseMap f) (g.map p (r.gen 0)), ?_, ?_⟩
  · rw [← ((g.double ⊥).ord a).map ((g.diagram.map u).map f),
      (g.diagram.map u).base_map]
    exact Ideal.mem_map_of_mem _ ha

  have ne : (u.label 0).leg ≠ (u.label 1).leg := fun e =>
    h (by rw [e])
  refine bg_regular s hs (R := (b.box S).base.unop)
    (b.bg S) (b.bg_injective S) _ (r.outer 0) _ _ ne (fun z hz => ?_)
  rw [b.bg_origin, Stage.evaluate_toBackdrop, Stage.read_rowMap]
  refine IsUnit.map _ ?_
  change IsUnit (g.read z (g.map p (r.gen 0)))
  rw [g.read_map]
  refine IsUnit.map _ ?_
  have two (z : Fin 2 → G.Z) : z = ![z 0, z 1] := by funext i; fin_cases i <;> rfl
  rw [two (u.act z)]
  obtain ⟨x,e,e',_⟩ := hs.pole (r.gate 0).denom _ _ hz
  exact ⟨⟨_, x, e, e'⟩,rfl⟩

theorem powerMill (r sep : Bool) (hb : (g.stage c).CanCloseColumns) :
    Nonempty ((g.stage c).Mill (D := (g.curve r).stage sep c)
      (g.board r sep _).data) := by
  obtain ⟨b⟩ := Stage.stripes hb
  have good S : (g.curve r).good (b.box S) := by
    cases r
    · trivial
    · exact fun _ => stripe_restricted s hs hc b S

  let F := g.curve r
  let a := b.mill
  let L : Rack (F.stage sep c) := {
    box S := F.home sep _ (good S)
    go h := F.homeMap (a.rack.go h)
    id S := by rw [a.rack.id,F.homeMap_id]
    comp h h' := by rw [← F.homeMap_comp,a.rack.comp]
    closed S := a.rack.closed S }
  let load : L.whole ⟶ F.home sep _ (g.good_chart r c) := F.homeMap a.load
  refine ⟨⟨L,a.bg,load,?_,?_⟩⟩
  · intro x
    rw [show baseMap load = baseMap a.load from F.baseMap_homeMap _ _ _]
    exact a.eq x
  · intro S T d x y
    have e S : baseMap (L.proj S) = baseMap (a.rack.proj S) :=
      F.baseMap_homeMap _ _ _
    rw [e,e]
    exact a.sparse d x y

end OAI.NumberTheory.Langlands.FundamentalCurve.Game
