module

public import OAI.NumberTheory.Langlands.BlochKato.CapacityAPI
public import OAI.NumberTheory.Langlands.BlochKato.World.Booth.LampsAPI
public import OAI.NumberTheory.Langlands.BlochKato.HaveWorld.Factory
public import OAI.NumberTheory.Langlands.BlochKato.World.Stove
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Winding.SpindleWire
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed.DaylightAPI

/-!
# Projecting a theater

Work over any valid tower. One source of emitter daylight is fixed;
worlds with this stock are built at all widths, then booth, kit, stage,
and finally a theater, at the requested word rate.
-/

set_option autoImplicit false

@[expose] public section

namespace OAI.NumberTheory.Langlands.BlochKato.Theater

open GaloisReciprocity

open ArithmeticIntersections Arith Packet FundamentalCurve Section World

variable [HaveSun] [HaveMarker] [Fam.BasicAPI]

/-- Common expansion principle. As well as good theater and splits,
gives a pointwise property `Q` of all projections. To prove that property,
one may assume the construction data at a single width and show it holds on
the replicated engine there. -/
def Project : Prop :=
  ∀ [HaveStabilizers] {B : Base} [B.Valid] {T : Tower B} [T.Valid]
    {C : Reel T.K} {O : Origins T.K} {S : Roll T.K} {D : Hub} {x : ℝ},
    C.Realizes O → S.Ready → C.Quality D.ℓ → 0 < x →
    ∀ (Q : ∀ k, Engine (C.surface S k) → Prop),
    (∀ {E : Base} [E.Valid] [E.R.Ambient] {r : Reversal B.R E.R} {V : PlaceTower}
      {s : Mixed.Spindle E.R} {f : Mixed.Flow E s}
      {N : Sky finiteKit E.R} {G : GLift N}
      {M : Sky.Screen E N (Meters.Physical.script V)},
      B.Dual E r → s.Valid E.pal Set.univ 1 → f.Good V → G.Good →
        M.Valid Set.univ Meters.Physical.rate 1 →
        Marking.Joint (f.marking V ⊔ M.mark G Meters.Physical.stencil) →
        EN.HasRate N.gen 1 →
      ∀ {k} {W : World C k B E r ⟨s,G.regs 1⟩}, W.Valid S →
      ∀ {b : W.Booth (C.surface S k)} {H : Heat W.Ext},
        W.Stoked G H → b.Lit H → (b.kit H).Valid →
      ∀ {d : PosReal}, (0 < k → d.val ^ 2 * Real.log (Nat.card (D.W k)) = x) →
      Q k ((b.kit H).engine.repl d)) →
    ∃ R : Theater C S, R.Good D x ∧ (∀ k, (R k).SplitOK) ∧ ∀ k, Q k (R k)

theorem project_of [Base.HaveDual] [Winding.SpindleWireAPI] [HaveWorld]
    [BoothTheory] [Booth.LampsAPI] [StabilizeAPI] [CapacityAPI]
    (ambient : ∀ (E : Base) [E.Valid], E.R.Ambient)
    (V : PlaceTower)
    (light : ∀ (E : Base) [E.Valid],
      ∃ (s : Mixed.Spindle E.R) (f : Mixed.Flow E s)
        (N : Sky finiteKit E.R) (G : GLift N)
        (M : Sky.Screen E N (Meters.Physical.script V)),
        s.Valid E.pal Set.univ 1 ∧ f.Good V ∧ G.Good ∧
          M.Valid Set.univ Meters.Physical.rate 1 ∧
          Marking.Joint (f.marking V ⊔ M.mark G Meters.Physical.stencil)) :
    Project := by
  intro _ B _ T _ C O S D x real ready qual pos Q prove
  obtain ⟨E,_,r,dual⟩ := B.exists_dual
  have := ambient E
  obtain ⟨s,f,N,G,M,hs,hf,hg,hm,hj⟩ := light E
  have rate : EN.HasRate N.gen 1 := hm.rate_eq
  obtain ⟨d,scales⟩ := exists_scales D pos
  have stage (k) : ∃ J : Engine (C.surface S k), Engine.Staged (d k) J ∧ Q k J := by
    obtain ⟨W,hW⟩ := HaveWorld.valid (s := ⟨s,G.regs 1⟩) dual ready.records real k
      (fun n => Winding.spindleWire hs (by exact_mod_cast levelWidth_pos n) _)
    have score := C.score_valid S k
    obtain ⟨b,hb⟩ := hW.booth (T := C.surface S k) dual
      rfl rfl rfl rfl qual.cofinite score.toSound
    obtain ⟨H,stoked⟩ := W.exists_stoked G rate
    have lit : b.Lit H := ⟨rfl,rfl,score,hb,stoked.law⟩
    exact ⟨_, .of lit.valid stoked.speed,
      prove dual hs hf hg hm hj rate hW stoked lit lit.valid (scales k)⟩
  choose R staging hQ using stage
  obtain ⟨good,split⟩ := CapacityAPI.good qual (ready.budget C real qual)
    pos scales R staging
  exact ⟨R,good,split,hQ⟩

end OAI.NumberTheory.Langlands.BlochKato.Theater
