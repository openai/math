module

public import OAI.ArithmeticGeometry.Langlands.Viaduct.Hang
public import OAI.ArithmeticGeometry.Langlands.Viaduct.Authentic
public import OAI.NumberTheory.Langlands.FundamentalCurve.TowerAPI
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Sigma

/-!
# Constructing authentic exhibits
-/

@[expose] public section

noncomputable section

namespace OAI.ArithmeticGeometry.Langlands.Viaduct

open NumberTheory.Langlands

open Filter _root_.MeasureTheory ArithmeticIntersections FundamentalCurve

private theorem measurable_heading {B : Base}
    {G : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G] [BorelSpace G]
    [IsCompactLie G] {m : PrimeMotion B.P G} (h : m.IsLevel) :
    Measurable (heading m) := by
  refine measurable_sigma.mpr fun p => ?_
  by_cases hp : p ∈ m.retained
  · simpa only [heading, ite_eq_left hp] using h.measurable_h p
  · simp only [heading, ite_eq_right hp]
    exact measurable_const

variable {B : Base} [B.Valid] [B.R.NeutralTensor] (T : Tower B) [T.Valid]
  [SecondCountableTopology T.K] (c : Camera)

theorem exhibit [BandKit] [RankQuotients.{0}] [LevelSourceAPI] [TowerAPI]
    [Arith.EvalRank] [Arith.EvalSimplex] [B.R.IsDense] [B.R.Excess]
    [(p : Nat.Primes) → (B.prime p).canSpec.Good]
    (N : Negative B c.U) (F : Film B c) :
    ∃ E : Exhibit T c, E.N = N ∧ Nonempty (E.Authentic F) := by
  obtain ⟨P⟩ := Plate.nonempty T N F
  obtain ⟨S, hS⟩ := P.exists_realizes
  borelize P.X
  obtain ⟨law, r, _, _, _⟩ := Hanging.law P.hang P.surj P.sep
  obtain ⟨low, early⟩ := c.exists_early T.D T.complete.scales T.complete.dense N
  let J : Joint B.R.wires N.L P.X :=
    { world := fun ω => (S ω).world
      complete := fun ω => (S ω).complete
      independent := fun ω => (S ω).independent
      left := fun ω => (S ω).left
      right := fun ω => (S ω).right
      overlap := by
        intro X x y
        obtain ⟨_, -, h⟩ := N.exists_cheap y
        exact (hS.pair x h).continuous }
  let E : Exhibit T c :=
    { N := N
      Ω := P.X
      law := law
      J := J
      g := P.g
      continuous := P.motion.continuous
      sub_le := T.quotient_scalar.sub_le
      low := low
      early := early
      align := fun ω _ x => hS.align low x (early x) ω
      limit := fun x _ _ h m => Exposure.overlap_tendsto c x _ (r (hS.pair x h).test) m }
  refine ⟨E, rfl, ⟨{
    value := P.val
    traces := Hanging.traces _ _ r
    mixed := ?_
    motion := fun hm _ hf => P.reads_straight hm hf _ (fun _ hp _ => ite_eq_left hp) (measurable_heading hm)
    extra := P.extra
    separates := ?_
  }⟩⟩
  · intro X t
    have a := P.mixed t
    rw [hS.stat_eq] at a
    exact a
  · intro x y m g v
    refine P.ext x y g v ?_
    intro X t
    rw [hS.stat_eq]
    exact m t

end OAI.ArithmeticGeometry.Langlands.Viaduct
