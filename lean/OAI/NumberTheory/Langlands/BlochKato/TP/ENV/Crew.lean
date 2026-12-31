module

public import OAI.NumberTheory.Langlands.BlochKato.TP.ENV.Coat
public import OAI.NumberTheory.Langlands.BlochKato.TP.Armor.Tint

/-!
# Coats: effectiveness and comparison axioms

A coat is Crew if its probes are sound and they compare operators with ordinary
ones. This first layer does not mention the decoder beyond its basic soundness.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP

namespace ENV

open Studio Local

variable {K R : Type} [Group K] [TopologicalSpace K] [GalCompact K]
  [MeasurableSpace K] [BorelSpace K] [Ring R]
  {X : Warp R (Paint K)}
  {p : ℕ} [Fact p.Prime] {I : Type} [Fintype I] [DecidableEq I]
  {S : Shader p I} {T : Staff X I}

namespace Coat

open Fabric

variable (O : Coat S T)

/-- Comparisons after peek. The last one tests against *any* ordinary movement
with the given tint, on the ordinary scalar layer. -/
structure Crew (ρ : AbsGal ℚ →* Matrix I I ℤ_[p]) (D : Finset (Place ℚ)) : Prop where
  pos : 0 < O.c
  ok (x A C) : (O.probe x A C).OK
  raise (x : ℕ) {A C A' C' : ℝ} (s : S.Step A C A' C') (m : ℕ) :
    ((O.peek x A' C' m).putR ((T.raise x A C A' C').op m)).Matches (O.peek x A C m)
  light (x m) :
    ((O.peek x 0 0 m).putR ((T.light x).op m)).Matches (Op.id _ _)
  bare (x m) : ((T.bare x).op m).Matches (O.peek x 0 0 m)
  move {x y E ax cx ay cy l h b fee} (h : O.Price D x y E ax cx ay cy l h b fee)
      {m : ℕ} {d : Paint K} {V : Matrix I I ((X.F m).Op (X.F m) {seam x y E} d)}
      (hd : 0 ≤ d) (hV : Armor.Tinted m ρ V) :
    ((O.peekAt x ax cx m _).comp ((T.move x y E ax cx ay cy fee).op m)).Matches
      ((((X.F m).powSpokes I).block ((X.F m).powSpokes I) V).comp (O.peekAt y ay cy m _))

end Coat

namespace Rib

variable {L : Shader p Unit} {U : Staff X Unit}
  (F : Rib U T)

/-- The rib maps correspond to the basis columns. -/
structure Injected (A : Coat L U) (O : Coat S T) : Prop where
  feed (x : ℕ) {r : ℝ} (a : ℝ) {c : ℝ} (h : c ≤ r) (i : I) (m : ℕ) :
    ((O.peek x a c m).putR ((F.feed x r a c i).op m)).Matches
      ((((X.F m).powSpokes I).inl ∅ i).putL
        ((((X.F m).powSpokes Unit).pr ∅ ()).putL (A.peek x 0 r m)))

end Rib

namespace Coat.Crew

open Fabric

variable {ρ : AbsGal ℚ →* Matrix I I ℤ_[p]} {D : Finset (Place ℚ)}
  {O : Coat S T} (c : O.Crew ρ D)

include c

theorem due_nn (x A C m) : 0 ≤ O.due x A C m := O.due_nonneg c.pos.le ..

private theorem uniq {x A C m} {F : Fabric R (Paint K)} {d} (hd : 0 ≤ d)
    {g : F.Op ((X.pow I).F m) ∅ d} {a b : F.Op ((T.patch x A C).F m) ∅ 0}
    (h : ((O.peek x A C m).putR a).Matches g)
    (k : ((O.peek x A C m).putR b).Matches g) : a = b := by
  have e := (h.trans k.symm ⟨_, monic_empty _ hd, sub_le_self _ (c.due_nn ..)⟩).eq
  apply Op.ext_diag
  intro s
  have j := congrArg (fun f => f.map (le_refl (s+_))) e
  rw [Op.putR_map, Op.putR_map] at j
  exact DC.Hom.ext_apply fun y =>
    ((c.ok x A C).good m).peek_inj s
      (congrArg (fun f => f.f y) j)

theorem raise_self (x A C) : T.raise x A C A C = Warp.CoOp.id _ _ := by
  apply Warp.CoOp.ext
  intro m
  refine c.uniq (c.due_nn ..) (c.raise x ⟨fun _ => le_rfl,fun _ => le_rfl⟩ m) ?_
  rw [Warp.CoOp.id_op, Op.putR_id]

theorem raise_comp (x) {A C A' C' A'' C''} (s : S.Step A C A' C') (t : S.Step A' C' A'' C'') :
    (T.raise x A' C' A'' C'').putR (T.raise x A C A' C') = T.raise x A C A'' C'' := by
  have u : S.Step A C A'' C'' :=
    ⟨fun h => (s.1 h).trans (t.1 h),fun h => (t.2 h).trans (s.2 h)⟩
  apply Warp.CoOp.ext
  intro m
  refine c.uniq (c.due_nn ..) ?_ (c.raise x u m)
  rw [Warp.CoOp.putR_op, ← Op.putR_assoc]
  exact ((c.raise x t m).putRight _).trans (c.raise x s m)
    ⟨_, monic_empty _ (c.due_nn ..), sub_le_self _ (c.due_nn ..)⟩

theorem bare_light (x) :
    (T.bare x).putR (T.light x) = Warp.CoOp.id _ _ := by
  apply Warp.CoOp.ext
  intro m
  exact (((c.bare x m).putRight _).trans (c.light x m)
    ⟨_, monic_empty _ (c.due_nn ..), sub_le_self _ le_rfl⟩).eq

theorem light_bare (x) :
    (T.light x).putR (T.bare x) = Warp.CoOp.id _ _ := by
  apply Warp.CoOp.ext
  intro m
  refine c.uniq (g := (T.bare x).op m) le_rfl ?_ ?_
  · rw [Warp.CoOp.putR_op, ← Op.putR_assoc]
    simpa only [Op.putR_zeroFee (Op.id ..), Op.id_putL] using
      (c.light x m).putRight ((T.bare x).op m)
  · rw [Warp.CoOp.id_op, Op.putR_id]
    exact (c.bare x m).symm

end Coat.Crew
end ENV
end OAI.NumberTheory.Langlands.BlochKato.TP
