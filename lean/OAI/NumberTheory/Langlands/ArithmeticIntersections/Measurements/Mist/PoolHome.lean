module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Mist.Pool
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Mist.Dew
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.WatchLimit
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Mist.Bead
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Mist.Condense
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Coordinates.CoordArray
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.ArithLimNeutral
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bridge.CutOps

/-! Arithmetic limit of the wire arrays gives exact tests in the home hub. -/

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Mist

open Filter Arith Elim
open scoped Ac NNReal NNRat

private theorem factor {I : Type} (c : Clock I) {m : ℕ} (hm : 0 < m) :
    ∃ d : ℝ≥0, 0 < d ∧ ∀ a, d^2 * slotsVar m a = variance c a := by
  have hl : 0 < Real.log 2 := Real.log_pos (by norm_num)
  let d := Real.sqrt (Real.log 2 / m)
  have dp : 0 < d := by unfold d; positivity
  refine ⟨⟨d,dp.le⟩,NNReal.coe_pos.mp dp,fun a => NNReal.eq ?_⟩
  rw [variance, c.duration_binary, Real.coe_toNNReal _ (by positivity)]
  push_cast [slotsVar]
  change d^2 * (m * (a:ℝ)) = _
  unfold d
  rw [Real.sq_sqrt (by positivity)]
  field_simp

variable {I : Type} {c : Clock I}
  {R : I → Arith}
  {J : ∀ i, Ribbon (R i).B} (hJ : ∀ i, (J i).Valid)
  {O L : Arith} [Full O] [Trimmed O] {s : Map O L} {l : ALim c.U R s}
  {F : Frame c O.B} (h : F.Ground) (r : F.Realization J l.pass)

local notation "K" => Hub.home O

private abbrev pier (a : ℚ≥0) :
    Bridge l.pass (fun i => glass c i (J i) a) (F.bun (c.binary a)) :=
  r.stockBridge _

private theorem edge (q : Nozzle c) :
    ((pier r q.a).tensor (pier r q.b)).GenMor (pier r (q.a+q.b))
      (fun i => tap i (J i) q) (spout h K q).hom := by
  simp only [tap, AF.map_seq, spout, IsoA.trans_hom, Frame.field_mul, Hub.home_mul,
    AF.iso_hom, Hub.home_map]
  erw [Mor.aid_seq]
  exact (r.stock_zip _ _).seq (r.stock_map _ _ _)

include hJ in
private theorem glassToken (a : ℚ≥0) (i : I) : Token (glass c i (J i) a) :=
  let u := Coordinates.standard J (c.binary a)
  ⟨u.neutral hJ i, (u.rank hJ i).trans (one ..)⟩

private theorem shift (P : O.Bundle) (X : O.B) {a}
    {x : BFlag (P.tensor X)} (e : Pure x a) :
    Pure (X := (K).obj P X) x a :=
  ⟨fun t => (Hub.home_clear ..).mpr (e.lit t),e.law⟩

omit [Full O] [Trimmed O] in
private theorem buoy (D : ∀ i, (R i).Spectator) :
    ∃ H : O.Spectator, Nonempty (Bridge l.pass (fun i => (D i).obj) H.obj) := by
  have n : ∀ᶠ i in c.U.f, (D i).obj.Neutral := .of_forall fun i => (D i).neutral
  let b := l.bridge (UI.of_neutral ⟨1,.of_forall fun i => (D i).rank.le⟩ n)
  have rank := tendsto_nhds_unique b.tendsto_rank
    (tendsto_const_nhds.congr (fun i => (D i).rank.symm))
  exact ⟨⟨_, rank, b.neutral n⟩, ⟨b⟩⟩

variable [∀ i, Full (R i)]

include hJ r

public theorem pool_home {S} (sat : Dampens c J S) :
    ∃ H, ∃ z : Pool F K H, ∀ q ∈ S, Passes h z q := by
  obtain ⟨m,hm,ds,ε,zero,app⟩ := sat
  obtain ⟨H,⟨b⟩⟩ := buoy (l := l) (fun i => (ds i).H)
  obtain ⟨d,dp,rate⟩ := factor c hm
  let x := fun a => condense (b.tensor (pier r a)) (fun i => (ds i).z a)
  refine ⟨H,fun a => (x a).scale d, ?_⟩
  intro q hq
  have got : Bead (x q.a) (x q.b) (x (q.a+q.b)) (slotsVar m q.a) (slotsVar m q.b)
      (slotsVar m (q.a+q.b)) (spout h K q) :=
    bead zero (pier r q.a) (pier r q.b) (pier r _) b
      (glassToken hJ q.a) (glassToken hJ q.b) (glassToken hJ _)
      (fun i => ⟨(ds i).H.neutral,(ds i).H.rank⟩)
      (edge h r q) (app q hq)
  have fine := got.scale dp
  simp only [rate] at fine
  exact ⟨shift _ _ fine.px, shift _ _ fine.py, shift _ _ fine.pz, fine.pair, fine.add⟩

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Mist
