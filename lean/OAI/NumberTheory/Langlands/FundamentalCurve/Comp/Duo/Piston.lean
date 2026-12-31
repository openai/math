module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Comp.Duo.Mechanism
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.ETape.Amp.Bull
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.ETape.Amp.Conrod
public import OAI.NumberTheory.Langlands.FundamentalCurve.Qualify.KeeperAPI
import Mathlib.Analysis.Real.Cardinality
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Toric.SiteBasic
import OAI.NumberTheory.Langlands.Shutter.RedEye
import OAI.NumberTheory.Langlands.AFExact

/-! Phase preserving the packet system. -/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.FundamentalCurve.Comp.Duo
open ArithmeticIntersections Arith Toric Shutter
open scoped Ac

variable {E B : Base} {L : ℝ} (y : Duo E B L)
open ETape TapeMap Qualify

section
variable [HaveCanSpec] [Full E.R]

@[implicit_reducible]
def plus (a : Amp E.R) : Duo E B L where
  jet := a.zoom y.jet
  laws := a.jets y.laws
  places := y.places
  r := y.r
  dual := y.dual
  primal := y.primal

lemma shutter (a : Amp E.R) (I w z) :
    ((y.plus a).shut I w z).iris = a.m.g.map (y.shut I w z).iris := by
  apply identify
  · rw [←AF.map_seq, twice]
  · rw [←a.m.exactG.sub_range, range_iris]
    exact (a.cut_tensor _ _).symm
  · rw [←a.m.exactG.sub_ker, ker_iris]
    exact (a.cut_tensor _ _).symm

end

open Cardinal

lemma size (L) : #(Box L × ℝ × Hit) ≤ 𝔠 := by
  let f : Box L × ℝ × Hit → ℝ × ℝ × ℝ × ℝ × ℕ × Site × Site × ℝ :=
    fun ⟨I,w,z⟩ => (I.band.lo,I.band.hi,I.age,w,z.i,z.P,z.Q,z.d)
  refine (mk_le_of_injective (f := f) ?_).trans ?_
  · rintro ⟨⟨⟨⟩⟩,_,⟨⟩⟩ ⟨⟨⟨⟩⟩,_,⟨⟩⟩
    simp [f]; aesop
  simp
  exact mk_real.le

variable {G : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G]
  [BorelSpace G] [IsCompactLie G] [Finite G]

open Filter

theorem run [B.Valid] [HaveCanSpec] [Full E.R] [Full B.R] [ETape.ReversalAPI] [KeeperAPI]
    (h : ∀ I w z, Keeper y.t I w (y.iris I w z))
    (align : ∀ {t u : Tape B.P L} (x : Alignment t u), u.Valid →
      ∀ {l : t.Label G} {m}, l.Phase m → (x.label l).Phase m)
    {D : B.R.wires.SubRightAct (TimeGroup G)} (d : IsCover B D) :
    ∃ (v : Duo E B L) (l : v.t.Label G) (m : PrimeMotion B.P G),
      v.r = y.r ∧ m.retained ∈ cofinite ∧ l.Phase m ∧ D ≤ m.D ∧ v.Steady l := by
  obtain ⟨A,n,o,l,m,q,r,b,k⟩ := KeeperAPI.single B d y.turns.valid y.turns.full rfl
    (size L) (I := Prod.fst) (w := fun u => u.2.1)
    (f := fun u => y.iris u.1 u.2.1 u.2.2) (fun u => h ..)
  let a : Amp B.R := ⟨A,n,o⟩
  let v := y.plus (a.slide y.r)
  let x := a.conrod y.r B.P y.e
  refine ⟨v, x.label l,m,rfl,q,align x v.turns.valid r,b,fun I w z s => ?_⟩
  rw [iris, y.shutter]
  exact a.keep y.r B.P y.e I w _ _ (k (I,w,z) s)

end OAI.NumberTheory.Langlands.FundamentalCurve.Comp.Duo
