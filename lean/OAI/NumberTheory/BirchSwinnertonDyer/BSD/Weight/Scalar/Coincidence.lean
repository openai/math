module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.GeometryCut
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.CurveDefs
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.CurveAPI
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.SmoothIntegral
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Component

/-!
# Special-fiber calculation

Given a Frobenius-shaped endomorphism of a smooth proper (not necessarily
connected) curve over an algebraically closed field, the degree of a cut
for its fixed locus (e.g., pull diagonal along graph) reads off the fixed
point count.

Also used in the general trace formula (P7), to compute
geometric degrees at the diagonal.
-/

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open AlgebraicGeometry CategoryTheory
open BSD.Common Sch LineBundle BSD.Plate
open scoped PowerSeries

set_option backward.isDefEq.respectTransparency false

namespace BSD.Weight.Scalar

variable {k : Type} [Field k] {X Y : Sch k}

@[expose] public section

structure AtPoint (c : Cut X) (x : X.pt (.id k)) : Prop where
  iff {S : Type} [CommRing S] {a : k →+* S} (y : X.pt a) :
    c.Zero y ↔ y = X.map a rfl x

structure Coincidence (F : X ⟶ X) (q : ℕ) : Prop where
  gt : 1 < q
  eqn {S : Type} [CommRing S] {a : k →+* S} (y z : X.pt a) :
    ∃ i : S →+* S, (∀ t, i t = t^q) ∧
      (F.app _ y = F.app _ z ↔ X.map i rfl y = X.map i rfl z)

structure FixedCut (D : Cut X) (F : X ⟶ X) : Prop where
  iff {S : Type} [CommRing S] {a : k →+* S} (y : X.pt a) :
    D.Zero y ↔ F.app _ y = y

end

namespace AtPoint

variable {P : Cut X} {x : X.pt (.id k)}

public lemma zero (h : AtPoint P x) : P.Zero x :=
  (h.iff x).mpr (X.map_id x).symm

public lemma only (h : AtPoint P x) (y : X.pt (.id k)) (hy : P.Zero y) : y = x :=
  ((h.iff y).mp hy).trans (X.map_id x)

lemma pull {U : X.OpenSub} {x : U.obj.pt (.id k)} (h : AtPoint P x.val) :
    AtPoint (P.pull U.ι) x :=
  ⟨fun _ => (h.iff _).trans ⟨fun e => Subtype.ext e,fun e => congrArg Subtype.val e⟩⟩

end AtPoint

namespace Coincidence

abbrev jetIdeal (k : Type) [Field k] (n : ℕ) :=
  Ideal.span {(PowerSeries.X : k⟦X⟧)^n}

abbrev jet (k : Type) [Field k] (n : ℕ) :=
  Ideal.Quotient.mk (jetIdeal k n)

lemma jet_zero (n : ℕ) (v : k⟦X⟧) : jet k n v = 0 ↔ (n:ℕ∞) ≤ v.order := by
  rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton, PowerSeries.X_pow_dvd_iff]
  constructor
  · intro h; apply PowerSeries.le_order
    simpa using h
  · intro h i hi
    exact PowerSeries.coeff_of_lt_order i ((Nat.cast_lt.mpr hi).trans_le h)

lemma arc_zero (D : Cut Y) (z : Y.Arc) (e : (D.L.fiber z).Frame)
    {S : Type} [CommRing S] (a : k⟦X⟧ →+* S) :
    D.Zero (Y.map a rfl z) ↔ a (D.L.taylor z e D.s) = 0 := by
  change _ ↔ a (Total.coord (L := D.L) ⟨z,e⟩ D.s) = 0
  rw [← mapTotal_coord _ _ rfl,Total.coord,EmbeddingLike.map_eq_zero_iff]
  rfl

lemma order_iff [Y.IsCurve] (D : Cut Y) {y : Y.pts k} (z : Y.Param y) (n : ℕ) :
    (n:ℕ∞) ≤ D.s.order y ↔ D.Zero (Y.map (jet k n) rfl z.arc) := by
  rw [arc_zero D z.arc Classical.ofNonempty,jet_zero,D.s.order_param z Classical.ofNonempty]

variable {P Q D : Cut X} {x : X.pts k} {F : X ⟶ X} {q : ℕ}

lemma order_Q (h : Coincidence F q) (hp : AtPoint P x) (hq : AtPoint Q (F.app _ x))
    [Y.IsCurve] (j : Y ⟶ X) (y : Y.pts k) :
    (Q.pull (j ≫ F)).s.order y = q * (P.pull j).s.order y := by
  let z : Y.Param y := Classical.ofNonempty
  let L := P.pull j
  let e : (L.L.fiber z.arc).Frame := Classical.ofNonempty
  apply ENat.eq_of_forall_natCast_le_iff
  intro n
  let a := (jet k n).comp (algebraMap k k⟦X⟧)
  let yₙ : Y.pt a := Y.map (jet k n) rfl z.arc
  obtain ⟨i,hi,u⟩ := h.eqn (j.app _ yₙ) (X.map a rfl x)
  rw [order_iff _ z,L.s.order_param z e,← nsmul_eq_mul,
    ← PowerSeries.order_pow,← jet_zero,map_pow,← hi,← RingHom.comp_apply,
    ← arc_zero L, ← Y.map_map _ rfl _ rfl]
  change Q.Zero (F.app _ (j.app _ yₙ)) ↔ P.Zero (j.app _ (Y.map i rfl yₙ))
  rw [hq.iff,hp.iff, ← F.naturality,j.naturality i]
  rw [X.map_map] at u
  exact u

lemma simple [Y.IsCurve] (D : Cut Y) (y : Y.pts k) (h : D.Zero y)
    (h2 : ∀ z : Y.Param y, D.Zero (Y.map (jet k 2) rfl z.arc) →
      Y.map (jet k 2) rfl z.arc =
        Y.map ((jet k 2).comp (algebraMap k k⟦X⟧)) rfl y) :
    D.s.order y = 1 := by
  apply le_antisymm _ (Section.one_le_order_iff.mpr h)
  let z : Y.Param y := Classical.ofNonempty
  by_contra! k'
  have : (↑(2:ℕ) : ℕ∞) ≤ D.s.order y := Order.succ_le_of_lt k'
  exact z.nondeg ((h2 z ((order_iff _ z _).mp this)).trans (Y.map_map _ rfl _ rfl y).symm)

abbrev baseRing (k : Type) [Field k] := (jet k 2).comp (algebraMap k k⟦X⟧)

lemma constant (hq : 1 < q) {i : k⟦X⟧ ⧸ jetIdeal k 2 →+* k⟦X⟧ ⧸ jetIdeal k 2}
    (hi : ∀ t, i t = t^q) {y : Y.pts k} (z : Y.Param y) :
    Y.map i rfl (Y.map (jet k 2) rfl z.arc) =
    Y.map i rfl (Y.map (baseRing k) rfl y) := by
  suffices Y.map (i.comp (jet k 2)) rfl z.arc =
      Y.map (i.comp (baseRing k)) rfl (Y.center z.arc) by rw [Y.map_map,Y.map_map,this,z.center]
  rw [center,Y.map_map]
  apply Y.map_congr
  apply RingHom.ext
  intro v
  let v₀ := (algebraMap k k⟦X⟧) v.constantCoeff
  change i (jet k 2 v) = i (jet k 2 v₀)
  rw [← sub_eq_zero, ← map_sub, ← map_sub, hi, ← map_pow, jet_zero]
  exact (Nat.cast_le.mpr hq).trans (PowerSeries.le_order_pow_of_constantCoeff_eq_zero q (by simp [v₀]))

public lemma _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Weight.Scalar.AtPoint.order [X.IsCurve] (hp : AtPoint P x) :
    P.s.order x = 1 :=
  simple _ x hp.zero (fun _ => (hp.iff _).mp)

variable (U : X.OpenSub) [U.obj.IsCurve]

lemma order_D (h : Coincidence F q) (hd : FixedCut D F) (y : U.obj.pts k) (hy : D.Zero y.val) :
    (D.pull U.ι).s.order y = 1 := by
  refine simple _ y hy fun z hz => Subtype.ext ?_
  let u : U.obj.pt (baseRing k) := U.obj.map (jet k 2) rfl z.arc
  let v : U.obj.pt (baseRing k) := U.obj.map (baseRing k) rfl y
  have hv : F.app _ v.val = v.val :=
    (F.naturality (baseRing k) rfl _).trans (congrArg _ ((hd.iff _).mp hy))
  obtain ⟨i,hi,eq⟩ := h.eqn u.val v.val
  exact ((hd.iff _).mp hz).symm.trans ((eq.mpr (congrArg Subtype.val (constant h.gt hi z))).trans hv)

variable [IsAlgClosed k]

lemma measure [Y.IsCurve] (A : Cut Y) (Z : Y.pts k → Prop) (r : ℕ) (hr : 0 < r)
    (onZ : ∀ y, Z y → A.s.order y = r)
    (offZ : ∀ y, ¬ Z y → A.s.order y = 0) :
    Finite {y // Z y} ∧ A.L.degree = r * (Nat.card {y // Z y} : ℤ) := by
  classical
  have hs : A.s ≠ 0 := by
    let y : Y.pts k := Classical.ofNonempty
    rw [Ne, ← A.s.order_eq_top y]
    by_cases h : Z y
    · simp [onZ y h]
    · simp [offZ y h]
  let s := A.s.zeros.support
  have mem y : y ∈ s ↔ Z y := by
    rw [Finsupp.mem_support_iff, ← Nat.cast_ne_zero (R := ℕ∞),← Section.order_eq_zeros hs]
    by_cases h : Z y
    · simp [h,onZ y h,hr.ne']
    · simp [h,offZ y h]
  let e : s ≃ {y // Z y} := Equiv.subtypeEquivRight mem
  refine ⟨Finite.of_equiv _ e,?_⟩
  have : A.s.zeroCount = ∑ _y ∈ s, r :=
    Finset.sum_congr rfl fun y hy => Nat.cast_injective (R := ℕ∞)
      ((Section.order_eq_zeros hs y).symm.trans (onZ y ((mem y).mp hy)))
  rw [Section.degree_eq_zeroCount hs, this, ← Nat.card_congr e]
  simp [mul_comm]

end Coincidence

namespace Coincidence

lemma curvePiece [IsProper X.scheme.hom] [SmoothOfRelativeDimension 1 X.scheme.hom]
    (U : X.OpenSub) (x : X.pts k)
    (he : (U.opens : Set X.scheme.left) = connectedComponent (X.support x)) :
    U.obj.IsCurve := by
  have : IsClosedImmersion U.ι.scheme.left :=
    ⟨⟨U.ι.scheme.left.isEmbedding,by rw [U.range_ι,he]; exact isClosed_connectedComponent⟩⟩
  have : SmoothOfRelativeDimension 1 U.obj.scheme.hom := by
    rw [← Over.w U.ι.scheme]
    exact smoothOfRelativeDimension_comp 0 1 ..
  have := SmoothOfRelativeDimension.smooth 1 U.obj.scheme.hom
  have : PreconnectedSpace U.obj.scheme.left := U.preconnected_iff.mpr (by
    rw [he]; exact isPreconnected_connectedComponent)
  have : GeometricallyConnected U.obj.scheme.hom :=
    U.obj.geomConnected_of_rat ⟨x,(U.contains_local x).mpr (he.ge mem_connectedComponent)⟩
  refine ⟨⟨U.obj.model,‹SmoothOfRelativeDimension 1 U.obj.scheme.hom›,
    ?_,SmoothIntegral.geomIntegral U.obj.scheme.hom⟩⟩
  change IsProper U.obj.scheme.hom
  rw [← Over.w U.ι.scheme]
  infer_instance

structure Pieces (X : Sch k) where
  I : Type
  [fin : Fintype I]
  U : I → X.OpenSub
  curve (i) : (U i).obj.IsCurve
  partition (x : X.pts k) : ∃! i, (U i).contains x

attribute [local instance] Pieces.fin Pieces.curve

lemma pieces [IsProper X.scheme.hom] [SmoothOfRelativeDimension 1 X.scheme.hom] :
    Nonempty (Pieces X) := by
  let C (x : X.pts k) := connectedComponent (X.support x)
  let I := Set.range C
  choose p e using fun i : I => i.property
  have := LocallyOfFiniteType.isLocallyNoetherian X.scheme.hom
  have := QuasiCompact.compactSpace_of_compactSpace X.scheme.hom
  have hi : I.Finite := by
    obtain ⟨s,h⟩ := isCompact_univ.elim_finite_subcover connectedComponent
      (fun z : X.scheme.left => component_open z)
      (fun z _ => Set.mem_iUnion.mpr ⟨z,mem_connectedComponent⟩)
    apply (s.finite_toSet.image connectedComponent).subset
    rintro _ ⟨x,rfl⟩
    obtain ⟨z,hz,hx⟩ := Set.mem_iUnion₂.mp (h (Set.mem_univ (X.support x)))
    exact ⟨z,hz,connectedComponent_eq hx⟩
  let U (i : I) : X.OpenSub := .ofOpens ⟨C (p i),component_open _⟩
  have kU i : ((U i).opens : Set _) = C (p i) := congrArg _ (OpenSub.opens_ofOpens ..)
  have := hi.fintype
  refine ⟨⟨I,U,fun i => curvePiece _ _ (kU i),fun x => ⟨⟨C x,Set.mem_range_self _⟩,?_,?_⟩⟩⟩
  · exact ((U _).contains_local x).mpr (((kU _).trans (e _)).ge mem_connectedComponent)
  · intro i h
    exact Subtype.ext ((e i).symm.trans
      (connectedComponent_eq ((kU i).le (((U i).contains_local x).mp h))))

namespace Pieces

variable (d : Pieces X)

def deg (L : LineBundle X) : ℤ := ∑ i : d.I, (L.pull (d.U i).ι).degree

lemma mul (L M : LineBundle X) : d.deg (L*M) = d.deg L + d.deg M := by
  unfold deg
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => degree_mul (L.pull (d.U i).ι) (M.pull (d.U i).ι)

lemma pow (L : LineBundle X) (n : ℕ) : d.deg (L^n) = n * d.deg L := by
  unfold deg
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => degree_pow (L.pull (d.U i).ι) n

lemma iso {L M : LineBundle X} (e : L.Iso M) : d.deg L = d.deg M :=
  Finset.sum_congr rfl fun _ _ => (e.pull _).degree_eq

variable [IsAlgClosed k]

lemma total (A : Cut X) (Z : X.pts k → Prop) (r : ℕ) (hr : 0 < r)
    (onZ : ∀ i (y : (d.U i).obj.pts k), Z y.val → (A.pull (d.U i).ι).s.order y = r)
    (offZ : ∀ i (y : (d.U i).obj.pts k), ¬ Z y.val → (A.pull (d.U i).ι).s.order y = 0) :
    Finite {y // Z y} ∧ d.deg A.L = r * (Nat.card {y // Z y} : ℤ) := by
  let B (i : d.I) := {y : (d.U i).obj.pts k // Z y.val}
  have k i := measure _ _ _ hr (onZ i) (offZ i)
  have fin i : Finite (B i) := (k i).1
  let e : (Σ i, B i) ≃ {y // Z y} := Equiv.ofBijective
    (fun y => ⟨y.2.val.val,y.2.property⟩) (by
      constructor
      · rintro ⟨i,⟨⟨y,hy⟩,_⟩⟩ ⟨j,⟨⟨z,hz⟩,_⟩⟩ h
        have : y = z := congrArg Subtype.val h
        subst z
        have := (d.partition y).unique hy hz
        subst j
        rfl
      · rintro ⟨y,hy⟩
        obtain ⟨i,h⟩ := (d.partition y).exists
        exact ⟨⟨i,⟨y,h⟩,hy⟩,rfl⟩)
  refine ⟨Finite.of_equiv _ e,?_⟩
  rw [← Nat.card_congr e,Nat.card_sigma,Nat.cast_sum,Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => (k i).2

variable {F : X ⟶ X} {q : ℕ} {P Q D : Cut X} {x : X.pts k}

lemma fixed (h : Coincidence F q) (hd : FixedCut D F) :
    Finite {y : X.pts k // F.app _ y = y} ∧
    d.deg D.L = Nat.card {y : X.pts k // F.app _ y = y} := by
  simpa only [Nat.cast_one,one_mul] using d.total D (fun y => F.app _ y = y) 1 Nat.one_pos
    (fun i y hy => (order_D _ h hd y ((hd.iff _).mpr hy)).trans (Nat.cast_one.symm))
    (fun _ _ hy => Section.order_eq_zero.mpr (mt (hd.iff _).mp hy))

lemma measured (hp : AtPoint P x)
    (A : Cut X) (r : ℕ) (hr : 0 < r)
    (match_p : ∀ i (y : (d.U i).obj.pts k),
      (A.pull (d.U i).ι).s.order y = r * (P.pull (d.U i).ι).s.order y) :
    d.deg A.L = r := by
  let Z := fun y => y = x
  have card : Nat.card {y // Z y} = 1 := Nat.card_unique
  suffices d.deg A.L = r * (Nat.card {y // Z y} : ℤ) by simpa [card]
  refine (d.total A Z r hr ?_ ?_).2
  · intro i y hy
    have ht : AtPoint P y.val := (show y.val = x from hy).symm ▸ hp
    rw [match_p,ht.pull.order,mul_one]
  · intro i y hy
    have ht : ¬ P.Zero y.val := mt (hp.only _) hy
    rw [match_p,Section.order_eq_zero.mpr (show ¬ (P.pull (d.U i).ι).Zero y from ht),mul_zero]

lemma point (hp : AtPoint P x) : d.deg P.L = 1 :=
  (d.measured hp P 1 Nat.one_pos (by simp)).trans Nat.cast_one

lemma co_point (h : Coincidence F q) (hp : AtPoint P x) (hq : AtPoint Q (F.app _ x)) :
    d.deg (Q.L.pull F) = q :=
  d.measured hp (Q.pull F) _ (Nat.zero_lt_one.trans h.gt) (fun _ => order_Q h hp hq _)

end Pieces

variable {F : X ⟶ X} {q : ℕ} {P Q D : Cut X} {x : X.pt (.id k)}

/-- Degree and its computation on a point class and a fixed-point class
on a smooth proper (possibly disconnected) geometric curve. -/
public lemma degrees [IsAlgClosed k] [IsProper X.scheme.hom]
    [SmoothOfRelativeDimension 1 X.scheme.hom] (h : Coincidence F q) :
    ∃ deg : LineBundle X → ℤ,
      (∀ {L M}, L.Iso M → deg L = deg M) ∧
      (∀ L M, deg (L * M) = deg L + deg M) ∧
      (∀ {P x}, AtPoint P x → deg P.L = 1) ∧
      (∀ {D}, FixedCut D F → deg D.L = Nat.card {y // F.app (.id k) y = y}) := by
  obtain ⟨d⟩ := pieces (X := X)
  exact ⟨d.deg,d.iso,d.mul,d.point,fun hd => (d.fixed h hd).2⟩

/-- If the testing line has m-divisible pullback along the graph,
the fixed-point congruence follows. -/
public lemma mod [IsAlgClosed k] [IsProper X.scheme.hom]
    [SmoothOfRelativeDimension 1 X.scheme.hom]
    (h : Coincidence F q) (hd : FixedCut D F)
    (hp : AtPoint P x) (hq : AtPoint Q (F.app _ x))
    {m a b : ℕ} {N : LineBundle X}
    (e : (N^m).Iso (D.L * P.L^a * (Q.L.pull F)^b)) :
    Finite {y // F.app (.id k) y = y} ∧
      (Nat.card {y // F.app (.id k) y = y} : ZMod m) + a + b * q = 0 := by
  obtain ⟨d⟩ := pieces (X := X)
  obtain ⟨fin,f⟩ := d.fixed h hd
  refine ⟨fin,?_⟩
  have eq := d.iso e
  rw [d.mul,d.mul,d.pow,d.pow,d.pow,f,d.point hp,d.co_point h hp hq,mul_one] at eq
  simpa using! congrArg (Int.cast : ℤ → ZMod m) eq.symm

end Coincidence

end BSD.Weight.Scalar

end OAI.NumberTheory.BirchSwinnertonDyer
