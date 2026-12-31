module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Persistence.Exhaust
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Persistence.RelayRuns
import OAI.NumberTheory.Langlands.BasePaths
import OAI.NumberTheory.Langlands.EN.Print.PrintMetric
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Cut
import OAI.NumberTheory.Langlands.Budget
import OAI.NumberTheory.Langlands.LMS.Centered
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Persistence.Theory
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Persistence.RelayProof

/-! # Passing all data along an exhaustion -/

public section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Persistence.Exhaust
open Selection Arith Meters _root_.Filter Carry PhysSG

variable [HaveSun] [Season] {I : Type} {U : UFrame I} {A : I → Base} [∀ i, Full (A i).R]
    {T : PlaceTower} {P : ∀ i, Portable (A i) T}
    (h : Exhaust U P)
    {B : Base} [Full B.R] [B.Regular] {r : Base.Relay U A B}

include h

variable {G : Regs PhysSG B.R}
    {j : Junction r.p (fun i => (P i).regs) G}
    {w : PosReal} {D : Run B (Physical.script T) (G.pull (slot w))}
    (l : Run.Link r (j.pull (slot w)) (fun i => (P i).run w) D Set.univ)

include l

private lemma lines :
    LineReq D.line (fun L => w.val * Physical.rate L) := by
  -- As in Carry.lines; use the component horizon for the specialized line test
  have k L t : B.R.rowCost (D.line L t) = 0 := by
    refine le_antisymm ?_ (B.R.rowCost_nonneg (G.neutral _) _)
    simpa using ((l.line L t).budget (fun i => h.toReserve.line_budget i w L t)).cost
      (G.dim _) (G.neutral _) le_rfl
  obtain ⟨i⟩ := NeBot.nonempty U.f
  let p : Nat.Primes := Classical.ofNonempty
  have y L t := (r.prime p).rays (l.line L t)
  have x i := (h.ok i).lines w
  let q := j.pull (slot w)
  refine ⟨⟨?_,?_,?_,?_,?_,?_⟩,?_,?_,k⟩
  · intro L
    have e := (l.line L 0).dist_sq i
    simpa [(x i).rail.zero] using e.symm
  · intro L a b
    have ht (s t) : Tendsto (fun i =>
        dist (((P i).states w p).rep.line L s) (((P i).states w p).rep.line L t)) U.f
        (nhds (dist (D.line L s) (D.line L t))) := by
      simp_rw [← (h.ok _).line]
      rw [← Enamel.clear B (B.prime p) (G.neutral _) (k L s) (k L t)]
      exact ((r.prime p).sun_drawing (l.line L s)).loc.tendsto_dist
        ((r.prime p).sun_drawing (l.line L t)).loc
    exact tendsto_nhds_unique_of_eventuallyEq (ht a b) ((ht 1 0).const_mul _)
      (.of_forall fun i => ((P i).states w p).rep.isLine L a b)
  · intro L t
    rw [LMS.centered_iff_rk, ← (l.line L t).rank i, ← LMS.centered_iff_rk]
    exact (x i).rail.centered _ _
  · intro L M e t
    exact ((y L t).act (q.iso e)).agree (y M t)
      (.of_forall fun i => (x i).rail.push e t)
  · intro L M t
    exact (((y L t).mul (y M t)).act (q.mul L M)).agree (y _ t)
      (.of_forall fun i => (x i).rail.mul L M t)
  · intro L M e he s t hs
    have z := ((y L s).mul (y M t)).act (q.mul L M)
    exact (z.act (q.iso e)).agree z
      (.of_forall fun i => (x i).rail.control e he s t hs)
  · intro L
    rw [← (l.line L 1).dist_sq i,(x i).speed]
  · intro L t
    rw [← (l.line L t).law i,(x i).gaussian,(l.line L t).dist_sq i]

omit [Season] [B.Regular] in
private lemma level : D.Level w := by
  intro m b hb t
  obtain ⟨g,rfl⟩ := hb
  rw [EReal.neg_le]
  refine ((l.shot m).levels t).le_d ?_
  filter_upwards [h.bill w m g] with i hi
  rw [← (l.shot m).dist_sq i]
  exact EReal.neg_le.mp (hi t)

private lemma fired
    (hs : ∀ {p} (a : Physical.samples.Name p), (B.prime p).sections.Good (D.sample a)) :
    D.Fired Set.univ Physical.rate w where
  lines := lines h l
  smooth _ := hs
  sampleGaussian := by
    intro p _ e a
    obtain ⟨s⟩ := SampleAPI.sample (r.prime p) e
    rw [dist_comm]
    apply (s.reaches_zero _).gaussian ((l.sample trivial a).reaches s)
    exact .of_forall fun i => by rw [dist_comm]; exact (h.ok i.1).sampleGaussian w i.2 a
  shotGaussian a := by
    obtain ⟨i⟩ := NeBot.nonempty U.f
    rw [← (l.shot a).law i, (h.ok i).shotGaussian, (l.shot a).dist_sq i]
  height a b hb := by
    refine (level h l a b hb).cost (G.dim _) (G.neutral _) ?_
    obtain ⟨g,rfl⟩ := hb
    exact mul_nonneg w.prop.le g.bill_nonneg

omit l [B.R.Full] in
private theorem selected {p} {e : (B.prime p).Eval} (s : (r.prime p).Sample e) (K) :
    ∀ᶠ i in s.V.f, i.2.Picks ((A i.1).place K (.finite (B.sector p e K))) :=
  s.picks (r := fun i => (A i).place K (.finite (B.sector p e K))) (r.place K (.finite (B.sector p e K)))
    (fun i => h.sector i p K ⟨B.sector p e K,B.p_sector p e K⟩) (B.picks_sector p e K)

private lemma correct : D.Correct Set.univ Physical.rate w := by
  intro p hp e L c x y b test hc
  obtain ⟨s⟩ := SampleAPI.sample (r.prime p) e
  have cv : ∀ᶠ i in s.V.f, Cutout i.2 c := by
    cases c with
    | always => exact .of_forall fun _ => trivial
    | sector K v =>
      obtain rfl : B.sector p e K = v := hc
      exact (selected h s K).mono fun _ hi => ⟨B.p_sector ..,hi⟩
  let q := j.pull (slot w)
  have move {L} (z : (Physical.script T).T p L) : s.Reaches (q.row L)
      (fun i => (((P i.1).run w).castEval i.2).eval z) ((D.castEval e).eval z) := by
    induction z with
    | anchor L t => exact ((r.prime p).sun_drawing (l.line L t)).reaches s
    | sample a => exact (l.sample hp a).reaches s
    | shot a t => exact ((r.prime p).sun_dilate (l.shot a) t.prop).reaches s
    | push g _ hz => exact hz.act (q.iso g)
    | tens _ _ hx hy => exact (hx.mul hy).act (q.mul _ _)
  apply tendsto_nhds_unique_of_eventuallyEq (((move x).tendsto_dist (move y)).pow 2)
    tendsto_const_nhds
  filter_upwards [s.proj.eventually (h.tests w test), cv] with i hi hc
  exact hi _ hc

omit l

private theorem trunk (r : Base.Relay U A B) : Nonempty (Trunk r P T) := by
  obtain ⟨G, ⟨j⟩⟩ := exists_junction r.p (fun i => (P i).regs)
  have samples (w : PosReal) (p) (a : Physical.samples.Name p) :
      ∃ y, (B.prime p).sections.Good y ∧
        (r.prime p).Placed (j.row (slot w _)) (fun i => ((P i).run w).sample a) y := by
    apply (r.prime p).place
    exact frost_of_gaussian (M := √(w.val * Physical.samples.sq a)) (.of_forall fun i =>
      ⟨(h.ok i).smooth w a, fun e =>
        ⟨Real.le_sqrt_of_sq_le ((h.ok i).sample_sq w e a).le, (h.ok i).sampleGaussian w e a⟩⟩)
  choose S gs ps using samples
  choose c lc using h.toReserve.line j
  choose R lr using h.toReserve.shot j
  let d (w : PosReal) : Run B (Physical.script T) (G.pull (slot w)) :=
    { line := c w, sample := S w _, shot := R w }
  have link w : Run.Link r (j.pull (slot w)) (fun i => (P i).run w) (d w) Set.univ :=
    ⟨lc w, lr w, fun _ => ps w _⟩
  exact ⟨h.ok,h.twin,G,j,d,link,fun w => fired h (link w) (gs w _),
    fun w => correct h (link w), fun w => level h (link w)⟩


theorem relay [Digit.ShellAPI] (r : Base.Relay U A B) :
    ∃ Q : Portable B T, Q.Correct ∧ Nonempty (Portable.Transfer r P Q) ∧
      Marking.Lifts r (fun i => (P i).marking) Q.marking := by
  obtain ⟨d⟩ := trunk h r
  apply d.release
  intro w p K
  obtain ⟨f,hf⟩ := h.patch w p K
  refine ⟨f,hf.mono (fun _ k => k.1),?_⟩
  intro e s
  filter_upwards [s.proj.eventually hf, selected h s K] with i hi hp
  exact congrArg Subtype.val (hi.2 i.2 ⟨_, B.p_sector p e K⟩ hp)

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Persistence.Exhaust
