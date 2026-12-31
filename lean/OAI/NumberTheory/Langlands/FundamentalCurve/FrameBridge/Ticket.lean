module

public import OAI.NumberTheory.Langlands.FundamentalCurve.FrameBridge.Benchmark
public import OAI.NumberTheory.Langlands.FundamentalCurve.FrameBridge.Offering
public import OAI.NumberTheory.Langlands.ED.Mix.HeightMixFrameAPI
public import OAI.NumberTheory.Langlands.FundamentalCurve.FrameBridge.Exact
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.RelAPI
import OAI.NumberTheory.Langlands.FundamentalCurve.FrameBridge.Casting
import OAI.NumberTheory.Langlands.ED.Diagram.Sesqui
import OAI.NumberTheory.Langlands.ED.Family
import OAI.NumberTheory.Langlands.FundamentalCurve.FrameBridge.Bound
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bridge.ArrivesCanonical

/-!
# Mixed joint price through a sighting

Paper 2, attainment argument.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.FrameBridge

open ArithmeticIntersections Arith ED Spec Filter _root_.MeasureTheory
open scoped Ac Analysis.Langlands.Frobenius Topology

/-! ## The joint price readout from a hit train -/

section

section
variable [Division] {S : Arith} [Full S] {s : Scalar S} {d : Type} [Fintype d]
variable [PencilExtension.{0}]

private theorem polarize {X : Diagram d S.B} (h : s.Family Set.univ X)
    {Y : Type} [MeasurableSpace Y] (m : Label (X 0) Y) (E : Set Y)
    (x y : d → ℂ) :
    4 * (X.price m x y E).re =
      (X.price m (x+y) (x+y) E).re -
      (X.price m (x + (-1 : ℂ) • y) (x + (-1 : ℂ) • y) E).re := by
  simp only [Diagram.price_add_left h, Diagram.price_add_right h, Diagram.price_smul_left h,
    Diagram.price_smul_right h]
  rw [← Diagram.conj_price h _ _ x y]
  simp
  ring
end

variable [Division] [Division.Laws] [PencilExtension.{0}] [FrameAPI]
variable {G : Type} [Group G] [TopologicalSpace G]
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]
variable {q : TimeMode G} {d : Type} [Fintype d] {M : Model q d V} {S : Arith} [Full S]
variable {s : Scalar S} {Q : S.B} {r : Label (Q ⊗ₒ Q) (Rotation V)} {F : Test Q d V}
variable {A : FramedList Q Unit (Columns q d V)} {j : d} {ν : Measure (Pair q d V)}
variable {κ : Type} [Fintype κ] {t : Tile κ (Columns q d V) (d → V) (Rotation V)}

private theorem cross (h : Ready M s r F) (ha : GoodFrame s r A) (x : d → ℤ)
    {E} (he : MeasurableSet E) :
    4 * (A.crossPrice s F r (leftRow 1) (rightRow (d := Unit) (fun i => (x i : ℂ))) E).re =
      squarePrice s r F A (blend x) E - squarePrice s r F A (blend (-x)) E := by
  have hb : GoodFrame s r F := ⟨h.reference.valid,h.valid,h.edge⟩
  obtain ⟨X,hx,⟨i⟩⟩ := ha.exists_split hb
  have p := ((ha.pair hb).split hx i).price

  unfold squarePrice
  rw [p _ _ _ he,p _ _ _ he,p _ _ _ he,polarize (hx.family h.valid)]
  have eq : (fun i => (blend x i : ℂ)) =
      leftRow (e := d) (1 : Unit → ℂ) + rightRow (d := Unit) (fun i => (x i : ℂ)) := by
    funext i
    cases i <;> simp [blend,leftRow,rightRow]
  have eq' : (fun i => (blend (-x) i : ℂ)) =
      leftRow (e := d) (1 : Unit → ℂ) + (-1 : ℂ) • rightRow (d := Unit) (fun i => (x i : ℂ)) := by
    funext i
    cases i <;> simp [blend,leftRow,rightRow]
  rw [eq,eq']

private def normal (F : Test Q d V) := brank Q * brank (F.full 0)

variable {o : Offer A F}

section
omit [Division.Laws] [PencilExtension]

private theorem positive (h : Ready M s r F) : 0 < normal F :=
  mul_pos h.pos (FrameAPI.frame h.valid h.edge h.reference.valid).horizontal.pos

omit [FrameAPI] [FiniteDimensional ℝ V] [BorelSpace V] [Full S]

private theorem un (F : Test Q d V) (hr : brank (A.A 0) = 1) :
    Offer.unit A F = normal F := by
  unfold Offer.unit normal
  rw [brank_tensor, show brank (A.full 0) = brank (A.A 0) * brank Q from S.rank_tensor ..,
    hr,one_mul]

private def side (x : d → ℤ) (neg : Bool) := blend (if neg then -x else x)


private theorem deg (h : Offer.Accounts s r t o) (hr : brank (A.A 0) = 1)
    (k) (x : d → ℤ) (neg : Bool) :
    (o.frame r t).degree k (Mix.theta 1 (fun i => x i) neg) =
      (o.frame r t).degree k 0 -
      2 * normal F * squarePrice s r F A (side x neg) (t.box k) := by
  rw [Mix.theta,h.degree,un F hr]
  have eq : (fun i => (side x neg i : ℂ)) =
      GaussRat.toComplex ∘ Sum.elim 1 (if neg then -(fun i => (x i : GaussRat)) else (fun i => x i)) := by
    funext i
    cases neg <;> cases i <;> simp [side,blend]
  rw [squarePrice,eq]

private def fee (F : Test Q d V) (ν : Measure (Pair q d V)) (j : d)
    (t : Tile κ (Columns q d V) (d → V) (Rotation V)) (x : d → ℤ)
    (k : κ) (neg : Bool) (z : TimeGroup G) :=
  -(2 * normal F) * quoteSquare ν j (t.box k) (side x neg) z

end
omit [Division.Laws] [PencilExtension] [FrameAPI] [BorelSpace V] in
private theorem predicted (h : Ready M s r F) (acc : Offer.Accounts s r t o)
    {z} (p : Predicts M s r F 0 1 ν j z A) (x : d → ℤ) :
    (∀ k, (o.frame r t).mass k = normal F * ν.real (t.box k)) ∧
    ∀ k neg, (o.frame r t).degree k (Mix.theta 1 (fun i => x i) neg) = fee F ν j t x k neg z := by
  constructor
  · intro k; rw [acc.mass,un F p.rank,p.law]
  · intro k neg
    rw [deg acc p.rank, Offer.base_zero p.neutral h.reference.neutral]
    simp [fee,quoteSquare,squarePrice,p.price _ _ (t.meas k)]


variable [MeasurableSpace G] [BorelSpace G] [IsCompactLie G]
variable {I : Type} {U : UFrame I} [U.CI] {R : Arith} [Full R]
variable {L : PrimePlaces R} {m : PrimeMotion L G} {ℓ : ℝ} {tape : Tape L ℓ} {l : tape.Label G}
variable [Mix.FrameAPI] {p : Passage U (fun _ => R) S}

theorem fees (T : Mix.Train p m false Unit F.full Q κ) (v : Place R) (c : I → ℝ)
    (w : ℝ) {f : Profile G}
    (h : Ready M s r F)
    {K} (hK : IsCompact K) (hp : Panel M K 0 ν)
    (setup : l.RunSetup m) (ok : l.SlotOK 0 f) (hm : f.mass = 1)
    (ha : GoodFrame s r A) (hr : brank (A.A 0) = 1)
    (slot : ∀ o : Offer A F, T.Hits (fun i => m.slotMover false l (w+c i) f) (o.frame r t))
    (moved : ∀ {z : I → TimeGroup G} {y}, Tendsto z U.f (𝓝 y) →
      IsCompact (closure (Set.range z)) →
      ∃ B, Predicts M s r F 0 1 ν j y B ∧
        ∀ o : Offer B F, T.Hits (fun i => m.movedMover false v (c i) (z i)) (o.frame r t))
    (k) :
    MixedAt s r F A ν j f (t.box k) := by
  have hf : GoodFrame s r F := ⟨h.reference.valid,h.valid,h.edge⟩
  obtain ⟨o,acc⟩ := Offer.exists_offer ha hf t
  have cmp (x : d → ℤ) := Mix.FrameAPI.compare setup h.valid 1 (fun i => (x i : GaussRat))
    hf.full T v c w ok acc.valid (slot o) (fun k => normal F * ν.real (t.box k))
    (fee F ν j t x)
    (fun i _ => continuous_const.mul (continuous_quoteSquare hp h.good hK (t.meas i) _))
    (by
      intro z y hz hc
      obtain ⟨B,hB,hits⟩ := moved hz hc
      have hb : GoodFrame s r B := ⟨hB.valid,h.valid,h.edge⟩
      obtain ⟨o',acc'⟩ := Offer.exists_offer hb hf t
      exact ⟨_,acc'.valid,hits o',predicted h acc' hB x⟩) k
  constructor
  · have e := (cmp 0).1
    rw [hm,one_mul,acc.mass,un F hr] at e
    exact mul_left_cancel₀ (positive h).ne' e
  · intro x
    have diff neg := (cmp x).2 neg
    have int (neg) :
        (∫ z, f z * fee F ν j t x k neg z ∂TimeGroup.kappa G) =
        -(2 * normal F) * averageQuote f ν j (t.box k) (side x neg) := by
      rw [averageQuote, ← integral_const_mul]
      exact integral_congr_ae (.of_forall fun z => mul_left_comm ..)
    simp only [deg acc hr, int] at diff
    rw [cross h ha x (t.meas k)]
    change squarePrice _ _ _ _ (side x false) _ - squarePrice _ _ _ _ (side x true) _ =
      averageQuote _ _ _ _ (side x false) - averageQuote _ _ _ _ (side x true)
    apply mul_left_cancel₀ (positive h).ne'
    linarith only [diff false,diff true]

end

/-! ## The joint price for a slot sighting -/

section

section
variable {Y Z H : Type} [MeasurableSpace Y] [MeasurableSpace Z] [MeasurableSpace H]

private theorem rect_tile {E : Set Y} {F : Set Z} {U : Set H}
    (he : MeasurableSet E) (hf : MeasurableSet F) (hu : MeasurableSet U) :
    ∃ (t : Tile (Bool × Bool × Bool) Y Z H), ∃ k, t.box k = (E ×ˢ F) ×ˢ U := by
  classical
  refine ⟨⟨fun i => {x | decide (x ∈ E) = i.1},
    fun i => {x | decide (x ∈ F) = i.2.1},
    fun i => {x | decide (x ∈ U) = i.2.2},
    ?_,?_,?_,?_,?_⟩,(true,true,true),?_⟩
  · intro i; cases i.1 <;> simp only [decide_eq_false_iff_not, decide_eq_true_eq]
    · exact he.compl
    · exact he
  · intro i; cases i.2.1 <;> simp only [decide_eq_false_iff_not, decide_eq_true_eq]
    · exact hf.compl
    · exact hf
  · intro i; cases i.2.2 <;> simp only [decide_eq_false_iff_not, decide_eq_true_eq]
    · exact hu.compl
    · exact hu
  · intro i j h
    refine Set.disjoint_left.mpr fun x a b => h (Prod.ext ?_ (Prod.ext ?_ ?_))
    · exact a.1.1.symm.trans b.1.1
    · exact a.1.2.symm.trans b.1.2
    · exact a.2.symm.trans b.2
  · exact Set.eq_univ_of_forall fun x => Set.mem_iUnion.mpr
      ⟨(_,_,_), ⟨rfl,rfl⟩, rfl⟩
  · simp [Tile.box]
end


variable {I : Type} {U : UFrame I}

section
variable {R S : Arith} {p : Passage U (fun _ => R) S} [LiftRules p]
variable {X Y Z : I → R.B} {A B C : S.B}

def Background (a : Bridge p X A) (b : Bridge p Y B) (f : Mor A B) : Prop :=
  ∃ r, a.Lifts b r f

namespace Background
variable {a : Bridge p X A} {b : Bridge p Y B} {c : Bridge p Z C}
variable {f : Mor A B} {g : Mor B C}

theorem seq (h : Background a b f) (k : Background b c g) : Background a c (f ≫ₐ g) :=
  ⟨_,h.choose_spec.seq k.choose_spec⟩

theorem left (h : Background a b f) (c : Bridge p Z C) :
    Background (c.tensor a) (c.tensor b) (C ◁ₐ f) :=
  ⟨_,h.choose_spec.left c⟩

private theorem by_arrives {e} (h : a.Arrives b e f) : Background a b f := by
  rw [←h.eq]
  exact ⟨_,a.lifts_mor b _⟩

theorem join {u : Mor (B ⊗ₒ A) (B ⊗ₒ A)} {v : Mor (A ⊗ₒ A) (A ⊗ₒ A)}
    (h : Background (b.tensor a) (b.tensor a) u) (k : Background (a.tensor a) (a.tensor a) v) :
    Background (a.tensor (b.tensor a)) (a.tensor (b.tensor a)) (Gate.join u v) := by
  have ar : (a.tensor (b.tensor a)).Arrives (b.tensor (a.tensor a))
      (fun _ => (Gate.shift ..).hom) (Gate.shift ..).hom :=
    (a.arrives_tAssoc_inv b a).seq <|
      ((a.arrives_tBraid b).tensor a.arrives_aid).seq (b.arrives_tAssoc a a)

  exact (h.left a).seq <| (by_arrives ar).seq <| (k.left b).seq (by_arrives ar.inv)
end Background
end

variable [Division]
variable {G : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G] [BorelSpace G]
  [IsCompactLie G]
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]
variable {q : TimeMode G} {d : Type} [Fintype d] {M : Model q d V} {R : Arith} [Full R]
variable {S : Arith} [Full S] {s : Scalar S} {L : PrimePlaces R} {m : PrimeMotion L G}
variable {ℓ : ℝ} {tape : Tape L ℓ} {l : tape.Label G}
variable {P : I → R.N} {p : Passage U (fun _ => R) S}
variable {Q : S.B} {r : Label (Q ⊗ₒ Q) (Rotation V)} {F : Test Q d V}
variable {b : Bridge p (fun i => R.ofN (P i)) Q} {v : Place R} {D : Rod m P d (Columns q d V)}
variable {j : d} {ν : Measure (Pair q d V)}
variable [LiftRules p]

def EdgeBackground (b : Bridge p (fun i => R.ofN (P i)) Q)
    (r : Label (Q ⊗ₒ Q) (Rotation V)) : Prop :=
  ∀ E, MeasurableSet E → Background (b.tensor b) (b.tensor b) (project r E)

private def Root.full (x : Root b F) :
    Landing p (fun i => (x.X i).tensor (R.ofN (P i))) F.full where
  bridge W := (x.landing.bridge W).tensor b
  lifts f := (x.landing.lifts f).right b

abbrev Rod.test (D : Rod m P d (Columns q d V)) (l : tape.Label G) (w : ℝ) (f : Profile G) :
    Observe I m where
  f i := m.atSlot false l (w+D.shift i) f
  mover i := m.slotMover false l (w+D.shift i) f


variable [FrameAPI]

omit [MeasurableSpace G] [BorelSpace G] [IsCompactLie G] [BorelSpace V] in
private theorem train (x : Root b F) (hr : EdgeBackground b r)
    {κ : Type} (t : Tile κ (Columns q d V) (d → V) (Rotation V)) :
    ∃ T : Mix.Train p m false Unit F.full Q κ,
      ∀ (O : Observe I m) (a : Sight D b O j), GoodFrame s r a.a →
        ∀ o : Offer a.a F, T.Hits O.mover (o.frame r t) := by
  have side k :
      Background (b.tensor (x.full.bridge 0)) (b.tensor (x.full.bridge 0))
        (rightEnd r F (t.R k) (t.G k)) :=
    Background.join (b := x.landing.bridge 0) (x.lift _ (t.mr k)) (hr _ (t.mg k))
  refine ⟨{
    X := D.X j
    Y := _
    ref := x.full
    wire := P
    bridge := b
    left := fun k => D.y j 0 (t.L k)
    right := fun k => (side k).choose
  }, ?_⟩
  intro O a ga o
  refine ⟨a.landing, ?_, fun k => (side k).choose_spec⟩
  intro k
  change Bridge.Lifts _ _ _ (project a.a.m (t.L k))
  rw [ga.project_eq (t.ml k)]
  exact a.lift _ _ (t.ml k)


variable [Division.Laws] [PencilExtension.{0}] [U.CI] [Mix.FrameAPI]

theorem ticket (h : Ready M s r F) (setup : l.RunSetup m)
    (fit : Fits M s r F b v 0 1 D ν) (root : Nonempty (Root b F)) (edge : EdgeBackground b r)
    {w : ℝ} {f : Profile G} (ok : l.SlotOK 0 f) (hm : f.mass = 1)
    (slot : Sight D b (D.test l w f) j) (ha : slot.a.Valid s r)
    (hr : brank (slot.a.A 0) = 1)
    (total : (gram slot.a.A 1 1).re = M.c j * f.moment) :
    GoodSlot s r F M.exactSet (mat q f) f.moment j slot.a := by
  have ga : GoodFrame s r slot.a := ⟨ha,h.valid,h.edge⟩
  obtain ⟨x⟩ := root
  obtain ⟨K,hK,hF⟩ := h.reference.compact
  have hp : Panel M K 0 ν := by
    obtain ⟨a,p,_⟩ := fit.pin
    exact (p j).panel h hF
  refine goodSlot ?_ h.good hK hp ha total (h.pair ha) (h.weave_prob ha) (h.marginals ha).1
  rintro _ ⟨E,he,B,hb,C,hc,rfl⟩
  obtain ⟨t,k,eq⟩ := rect_tile he.1 hb hc
  rw [← eq]
  obtain ⟨T,hits⟩ := train (D := D) (j := j) (s := s) x edge t
  refine fees T v D.shift w h hK hp setup ok hm ga hr (hits _ slot ga) ?_ k
  intro z y hz hy
  obtain ⟨a,p⟩ := fit.move j hz hy
  exact ⟨_,p,hits _ a ⟨p.valid,h.valid,h.edge⟩⟩

end

end OAI.NumberTheory.Langlands.FundamentalCurve.FrameBridge
