module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Wires
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Metric
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.DescentDefs
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Common
public import OAI.NumberTheory.Langlands.WireSys.Attained
import OAI.NumberTheory.Langlands.WireSys.AttainedTest
import OAI.NumberTheory.Langlands.WireSys.Sample.CommonSpectator
import OAI.NumberTheory.Langlands.WireSys.EmbOver.OverTensor
import OAI.NumberTheory.Langlands.WireSys.OfCategoryComplete

/-!
# Attainment on neutral wires

Exact cut descent plus common spectators suffice.
-/

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith
open scoped Ac
open WireSys

variable {R : Arith}

private theorem replica_of_eq {P H : R.G} (u : R.wireSys.pred (P ⊗ₒ H))
    (h : R.wireSys.ten.cyl12 H u = R.wireSys.ten.cyl13 H u) : ReplicaCut u := by
  let W := R.wireSys
  let x := W.ten.cyl H u
  let a := tAssoc P H H
  let b := (IsoA.refl P).tensor (tBraid H H)
  change W.map a.hom x = W.map b.hom (W.map a.hom x) at h
  change W.map (a.hom ≫ₐ b.hom ≫ₐ a.inv) x = x
  rw [W.map_seq, W.map_seq, ← h, W.map_inv_hom]


variable [R.NeutralTensor]

public theorem neutral_mass (X : R.N) :
    R.wires.mass X = (R.ofN X).rank :=
  mass_ofCategory R.G _

public theorem DescendsCuts.wires (hd : R.DescendsCuts)
    {X Y : R.N} (hy : 0 < R.wires.mass Y) (p : R.wires.pred (X ⊗ₒ Y))
    (hp : R.wires.ten.cyl12 Y p = R.wires.ten.cyl13 Y p) :
    ∃ x, R.wires.ten.cyl Y x = p := by
  let F := R.nInclT.seq R.genT
  let f : R.wires.EmbOver F R.wireSys := R.wireSys.pullEmb F
  have h := congrArg (f.triple X Y Y) hp
  rw [f.triple_cyl12, f.triple_cyl13] at h
  rw [neutral_mass] at hy
  obtain ⟨x,hx⟩ := hd (F X) (R.ofN Y) (R.neutral_ofN _) hy (f.pair X Y p)
    (replica_of_eq _ h)
  refine ⟨x, (f.pair X Y).injective (by simp) ?_⟩
  rw [f.pair_cyl]; exact hx

public theorem CommonSpectators.neutral (hc : R.CommonSpectators) (y : ℕ → R.N)
    (hy : ∀ n, 0 < R.wires.mass (y n)) :
    ∃ Y, 0 < R.wires.mass Y ∧ ∀ n, ∃ Z, Nonempty (IsoA (y n ⊗ₒ Z) Y) := by
  obtain ⟨A,hA,hp,e⟩ := hc _ (fun n => R.neutral_ofN (y n)) (fun n =>
    (hy n).trans_eq (neutral_mass _))
  refine ⟨hA.inN, by rw [neutral_mass]; exact hp, fun n => ?_⟩
  obtain ⟨B,hB,⟨e⟩⟩ := e n
  exact ⟨hB.inN,⟨R.nSub.liftIso e⟩⟩

public theorem DescendsCuts.wires_attained [R.Coherent] (hd : R.DescendsCuts)
    (hc : R.CommonSpectators) : R.wires.Attained := by
  rw [attained_iff_sequential]
  intro X a ha
  obtain ⟨Y,h,e⟩ := hc.neutral (fun n => (a n).Y) (fun n => (a n).pos)
  exact ha.realize h e (hd.wires h)

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith
