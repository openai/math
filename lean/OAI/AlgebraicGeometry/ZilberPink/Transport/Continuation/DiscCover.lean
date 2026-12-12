module

public import OAI.AlgebraicGeometry.ZilberPink.Transport.Continuation.Gauges
public import OAI.AlgebraicGeometry.ZilberPink.Transport.Continuation.Alignment

/-!
Checkpoint evaluationMaps.
-/

@[expose] public noncomputable section
namespace OAI.AlgebraicGeometry.ZilberPink.Transport.Transit

open Tangent OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems Grid
open Real Matrix Adapter
open scoped Alphabet

open LocalStep PeriodCalibration HodgeBounds ShearCalibration Arena OAI.NumberTheory.Transcendence.Schanuel Circuit Filter
open scoped _root_.Topology UpperHalfPlane

variable {L : TensorBand} {O : VariationTuple} {E : IntermediateField ℚ ℂ}
  {m : PlaneChart O E} {V : TensorPresentation O L.n} {Φ : Set Move} {φ : Move}
variable {p : Pool} {N d : ℕ} {rs rw : ℝ}
variable [FiniteDimensional ℚ E] {x y : O.Mark}

lemma CostBounded.fore_station (l : CostBounded L p N m) (K : Kit m V) (h : Stable Φ m 1 x) :
    ∃ P : PuiseuxLift K m.fore p, Stationed P Φ 1 x := by
  refine stationed _ l.fore_paid ?_ (by rw [Port.c,l.fore]; rfl) h
  cases e : m.fore.cusp; rfl
  have := m.fore.cusp_eq e
  rw [l.fore] at this; contradiction

def leg (R : FourierArray m V p.tax) {q r : Port m.P}
    (X : PuiseuxLift R.toKit q p) (Y : PuiseuxLift R.toKit r p) : TransportMatrices p L :=
  fun t => R.step (X.eval t) (Y.eval t)

lemma leg_liquid (R : FourierArray m V p.tax) {q r : Port m.P}
    (X : PuiseuxLift R.toKit q p) (Y : PuiseuxLift R.toKit r p) :
    PuiseuxRealizable 1 (leg R X Y) :=
  R.liquid rfl X Y

lemma step_row (R : FourierArray m V p.tax) {q r : Port m.P}
    {X : PuiseuxLift R.toKit q p} {Y : PuiseuxLift R.toKit r p} {s w z : ℂ}
    (st : Stationed X Φ w x) (st' : Stationed Y Φ z y)
    (v : φ ∈ Φ) (co : ChartBranch m φ s N)
    {a b} (h : At φ s w a) (k : At φ s z b)
    {i : Match m a x} {j : Match m b y}
    (fast : Quick (R.step (R.frame i) (R.frame j)) 1)
    (edge : ∀ t : Trial V p N, SurfaceMetric.Edges (AnalyticChart m.P φ s) w z t.D t.k) :
    Row V p N φ s x y 1 3 (leg R X Y) (R.step (R.frame i) (R.frame j)) where
  fast := rapid_one fast
  win t := by
    simpa only [Trial.Won,color_one,Torsor.push_one] using R.cruise co t.good h k i j 1 1 (edge t)
  lock t e f u v' := by
    subst φ s
    rw [leg, st.eq t v u h i, st'.eq t v v' k j]
    exact R.coat _ _ (R.toKit.lit h i) (R.toKit.lit k j)

lemma Networks.step
    (b : Networks O E L p Φ d N rs rw) (sc : Steps p.tax)
    (hx : O.Cheap x d) (hy : O.Cheap y d) (h : O.Step x y) :
    Both V p N Φ x y 1 3 := by
  obtain ⟨m,l,k⟩ := b.shuttle hx hy h
  obtain ⟨R⟩ := l.lantern sc (k.walkable (.inl rfl)) V
  obtain ⟨X,e⟩ := stationed R.toKit l.rear_paid k.rear
    (by rw [Port.c,l.rear]; rfl : (m.rear.c : ℂ) = 0) (Φ:=Φ) (x:=x) (fun v a => k.left v a)
  obtain ⟨Y,f⟩ := l.fore_station (Φ:=Φ) (x:=y) R.toKit (fun v a => k.right v a)
  have xf : Fixed Φ x := fun v => b.fixed v _ hx
  have yf : Fixed Φ y := fun v => b.fixed v _ hy
  rw [Both,inv_one]
  refine ⟨⟨xf,yf,_,(leg_liquid R X Y).mono (by decide),?_⟩,yf,xf,_,(leg_liquid R Y X).mono (by decide),?_⟩
  all_goals
    intro φ hφ s
    have v : valid Φ φ := .inr hφ
    have co : ChartBranch m φ s N := l.coastal (k.walkable v)
    obtain ⟨_,i⟩ := At.exists (k.disk v s 0 (by norm_num))
    obtain ⟨_,j⟩ := At.exists (k.disk v s 1 (by norm_num))
    obtain ⟨g,r⟩ := k.fast R v h co i j
  · exact ⟨_,step_row R e f hφ co i j g fun t => (k.edges v s t.pos t.large).1⟩
  · exact ⟨_,step_row R f e hφ co j i r fun t => (k.edges v s t.pos t.large).2⟩

namespace Networks

lemma travel
    (b : Networks O E L p Φ d N rs rw) (sc : Steps p.tax)
    {n g} (h : V.Travel x y n g) (l : n ≤ d) :
    Both V p N Φ x y (leftLabels L g) (3*n) := by
  induction h with
  | step hx hy h =>
    rw [map_one]; exact (b.step sc (hx.mono l) (hy.mono l) h).mono (by omega)
  | shift e hx hy =>
    exact (Both.shift (fun v => b.fixed v _ (hx.mono l)) (fun v => b.fixed v _ (hy.mono l)) e).mono (by omega)
  | @trans _ _ _ k m _ _ _ _ h g =>
    rw [map_mul,add_comm k,mul_add]; exact (g (by omega)).mul (h (by omega))

lemma spark
    (b : Networks O E L p Φ d N rs rw) (sc : Steps p.tax)
    (rev : Bool) (j : L.n) {u} (h : V.CuspComparison d u) :
    GaugeComparison V p N Φ O.cp O.cp (flick L rev j u) (6*d+1) := by
  obtain ⟨v,g,e,⟨n,l,h⟩,rfl⟩ := h
  obtain ⟨f,k⟩ := b.travel sc h l
  rw [← mul_inv_eq_iff_eq_mul.mpr (bypass L rev j v g)]
  exact ((f.mul (GaugeComparison.flick f.left e rev j)).mul k).mono (by omega)

end Networks

def columns (d : ℕ) := d*(6*d+1)+1

lemma Networks.columns
    (b : Networks O E L p Φ d N rs rw) (sc : Steps p.tax)
    (rank : Fintype.card L.n ≤ d) (rev : Bool) (M : Matrix L.n L.n ℤ)
    (h : ∀ j, V.CuspComparison d (M.col j)) :
    GaugeComparison V p N Φ O.cp O.cp (pocket L M rev) (columns d) := by
  have r (S : Finset L.n) :
      GaugeComparison V p N Φ O.cp O.cp (leaf L (∑ j ∈ S, pluck rev j (M.col j))) (S.card*(6*d+1)+1) := by
    induction S using Finset.induction_on with
    | empty =>
      rw [Finset.sum_empty,leaf_zero,Finset.card_empty,zero_mul,zero_add]
      exact GaugeComparison.refl (fun v => b.fixed v _ (O.cheap_cp _))
    | @insert j S e ih =>
      rw [Finset.sum_insert e,leaf_add,Finset.card_insert_of_notMem e,add_mul,one_mul]
      exact ((b.spark sc rev j (h j)).mul ih).mono (by omega)
  rw [pocket_sum]
  exact (r _).mono (Nat.add_le_add_right (Nat.mul_le_mul_right _ rank) _)

end OAI.AlgebraicGeometry.ZilberPink.Transport.Transit
