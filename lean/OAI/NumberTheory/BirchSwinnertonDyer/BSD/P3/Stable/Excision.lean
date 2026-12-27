module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Stable.Debt.Debt
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Stable.Defect
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Raw.Excision
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.CRep.CohomExcision
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.DiscInjective
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.CRep.UnramCohom
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Negative


@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Stable

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open Raw P4 Common SharedCat _root_.CategoryTheory CategoryTheory Limits _root_.HomologicalComplex HomologicalComplex _root_.CochainComplex CochainComplex

section

variable (C : Context) {S T : Finset Nat.Primes} (M : FRep (GalS ℚ S))
  {q : Nat.Primes}

/-- Disc comparison in stable range at q. Can be tested on one block
(depending on sheet and degree). -/
def DiscAt (hq : q ∉ S) : Prop :=
  ∀ (D : Sheet C) {i J}, Wide C J (i+1) →
    QuasiIsoAt ((rational.I hq M).eval D J) i

structure Discs : Prop where
  adm : Admissible S M.obj
  disc {q : Nat.Primes} (hq : q ∉ S) : DiscAt C M hq

variable {C} {M}

/-- Change of stable block at a node. -/
lemma eval_move {n : Node} (X : Station n) (D : Sheet C) {i : ℤ} {J K : Finset ℝ}
    (j : Wide C J (i+1)) (l : Wide C K (i+1)) :
    ∃ e : (X.complex D J).homology i ≅ (X.complex D K).homology i,
      homologyMap (X.eval D J) i ≫ e.hom = homologyMap (X.eval D K) i := by
  have u := j.union l.live
  have a : J ⊆ J ∪ K := Finset.subset_union_left
  have b : K ⊆ J ∪ K := Finset.subset_union_right
  have := X.isIso_omit D a u.live _ j.lt
  have := X.isIso_omit D b u.live _ l.lt
  refine ⟨(asIso (homologyMap (X.omit D a) i)).symm ≪≫
    asIso (homologyMap (X.omit D b) i), ?_⟩
  rw [← X.eval_omit D a, homologyMap_comp, Category.assoc]
  simp only [Iso.trans_hom,Iso.symm_hom,asIso_hom,asIso_inv,IsIso.hom_inv_id_assoc]
  rw [← homologyMap_comp, X.eval_omit]

lemma same_disc (e : S ⊆ T) (hs : q ∉ S) (ht : q ∉ T) (N : FRep (GalS ℚ S)) :
    rational.I ht (inflateRep e N) = rational.I hs N := by
  have d : rational.discToGlob hs =
      (GalS.transition ℚ e).comp (rational.discToGlob ht) :=
    GalRam.transition_trans ℚ e (Node.primesOutside ht)
  unfold rational.I rational.discDial
  rw [d]
  unfold Seat.station
  congr 1
  funext g
  exact congrArg N.spin (map_inv (GalS.transition ℚ e) (rational.discToGlob ht g))


lemma discAt_test {hq : q ∉ S}
    (h : ∀ (D : Sheet C) i, ∃ J, Wide C J (i+1) ∧ QuasiIsoAt ((rational.I hq M).eval D J) i) :
    DiscAt C M hq := by
  intro D i K l
  obtain ⟨J,j,s⟩ := h D i
  obtain ⟨e,w⟩ := eval_move (rational.I hq M) D j l
  rw [quasiIsoAt_iff_isIso_homologyMap, ← w]
  infer_instance

lemma Discs.inflate (h : Discs C M) (e : S ⊆ T) :
    Discs C (inflateRep e M) where
  adm := h.adm.mono e
  disc {q} ht D i J l :=
    (congrArg (fun X : Station (.disc q) => QuasiIsoAt (X.eval D J) i)
      (same_disc e (mt (@e q) ht) ht M)).mpr (h.disc _ D l)

variable (M)

abbrev unramH (q : Nat.Primes) (i : ℤ) :=
  (M.obj.unram (rational S).ref (ratPlace q)).H i

/-- Log-cardinality of Frobenius invariants. -/
abbrev reserve (q : Nat.Primes) : ℝ :=
  Real.log (Nat.card (unramH M q 0))

variable {M}

/-- Disc lengths via evaluation. -/
lemma DiscAt.cost {hq : q ∉ S} (h : DiscAt C M hq) {i : ℤ} {J : Finset ℝ}
    (j : Wide C J (i+1)) :
    let Y := ((rational.I hq M).complex (.base C) J).homology i
    FinLen Y ∧ (i ∈ Set.Icc 0 1 → flen Y = reserve M q) ∧ (1 < i → IsZero Y) := by
  intro Y
  let R := M.obj.unram (rational S).ref (ratPlace q)
  have : Finite (R.H i) := R.finite_H_zhat i
  let D := Sheet.base C
  have e : Nonempty (D.PW.obj (R.H i) ≅ Y) := by
    let X := rational.I hq M
    have x : Function.Injective X.ι := discEmb_injective ..
    have := h D j
    have : IsIso (X.alpha x D J i) := (X.isIso_alpha_iff x D J i).mpr inferInstance
    let a := asIso (X.alpha x D J i)
    exact ⟨a⟩
  obtain ⟨e⟩ := e

  obtain ⟨p,f⟩ := wire_cost D (R.H i)
  refine ⟨p.iso e, ?_, ?_⟩
  · rintro ⟨_,_⟩
    rw [← flen_iso e, f, Sheet.base_volume, one_mul]
    rcases show i = 0 ∨ i = 1 by omega with rfl|rfl
    · rfl
    · rw [R.card_H_zhat]
  · intro hi
    exact (D.PW.map_isZero
      (ModuleCat.isZero_iff_subsingleton.mpr (R.subsingleton_H_zhat i hi))).of_iso e.symm

end

namespace Excision

variable {C : Context} (D : Sheet C) (J : Finset ℝ)

section
variable {n m l : Node} {X : Station n} {Y : Station m} {Z : Station l}

abbrev node (X : Station n) := Arrow.mk (X.eval D J)

abbrev nodeMap (r : Route X Y) : node D J X ⟶ node D J Y :=
  Arrow.homMk (D.CW.map r.ambient) (r.complexMap D J) (r.eval_natural D J).symm

lemma nodeMap_trans (r : Route X Y) (s : Route Y Z) :
    nodeMap D J r ≫ nodeMap D J s = nodeMap D J (r.trans s) := by
  apply Arrow.hom_ext
  · exact (D.CW.map_comp _ _).symm.trans (congrArg D.CW.map (r.trans_ambient s).symm)
  · exact (r.trans_complexMap s D J).symm

end

variable {S T : Finset Nat.Primes} (M : FRep (GalS ℚ S))

abbrev loc :
    node D J ((rational S).M M) ⟶ Arrow.mk ((rational S).placesEval D J M) :=
  Arrow.homMk _ _ ((rational S).meroEval_loc D J M).symm

abbrev debt : CochainComplex (Book C) ℤ :=
  mappingFiber ((mappingFiber.functor (Book C)).map (loc D J M))

def swapDebt : mappingFiber ((rational S).eval D J M) ≅ debt D J M :=
  Debt.over D.PW _ _ _ _ ((rational S).meroEval_loc D J M).symm

attribute [local instance] CRep.quasiIso_ambientCompactRes

variable {J M} in
lemma cost_debt (h : Admissible S M.obj) {k : ℤ} (j : Wide C J (k+1)) :
    FinLen ((debt D J M).homology (k+1)) ∧
    flen ((debt D J M).homology (k+1)) = score C M k * D.volume := by
  let e := (homologyFunctor _ _ (k+1)).mapIso (swapDebt D J M)
  obtain ⟨p,q⟩ := loss_adm D h j
  obtain ⟨r,s⟩ := extra_scale D M (j.lower (show k ≤ k+1 by omega))
  obtain ⟨a,b⟩ := Debt.flen_fiber ((rational S).eval D J M) k (k+1) rfl
    ((rational S).alpha D J M k) ((rational S).alpha D J M (k+1))
    (sourceIso _ (M.obj.ambientCompactRes (rational S).ref) _)
    (sourceIso _ (M.obj.ambientCompactRes (rational S).ref) _)
    rfl rfl r p
  exact ⟨a.iso e, (flen_iso e).symm.trans (b.trans (by rw [s,q,score,add_mul]))⟩

/-- Decomposing the local target according to given routes. Isolates
the definitional identification of local stations under enlargement. -/
def Decomposes
    (L : (v : Place ℚ) → Station (.laur v))
    (r : ∀ v, Route ((rational S).M M) (L v)) : Prop :=
  ∃ p : Parts (fun v : SPlace ℚ S => node D J (L v.val))
      (Arrow.mk ((rational S).placesEval D J M)),
    ∀ v, loc D J M ≫ p.π v = nodeMap D J (r v.val)

lemma decomposes : Decomposes D J M ((rational S).L M) ((rational S).locRoute M) := by
  refine ⟨Debt.arrowParts (((rational S).ambientParts M).map D.CW)
    ((rational S).placesParts D J M) ((rational S).placesEval_π D J M), ?_⟩
  intro v
  refine Arrow.hom_ext _ _ ?_ ((rational S).loc_π D J M v)
  have e : M.obj.ambientLocMap (rational S).ref ≫ ((rational S).ambientParts M).π v =
      M.obj.ambientLocAt (rational S).ref v.val :=
    piComplex.lift_π ..
  exact (D.CW.map_comp _ _).symm.trans (congrArg D.CW.map e)

lemma decomposes_enlarge (e : S ⊆ T) :
    Decomposes D J (inflateRep e M) ((rational S).L M) (rational.enlargeLocRoute e M) :=
  decomposes D J (inflateRep e M)

variable {q : Nat.Primes} (hq : q ∉ S)

local notation "u" => Finset.subset_insert q S
local notation "v" => Place.finite (ratPlace q)

include hq in
lemma adds_one :
    Debt.AddsOne (SPlace.inclusion u) (SPlace.rat q (Finset.mem_insert_self ..)) where
  inj := (SPlace.inclusion u).injective
  fresh w e := by
    have hw : w.val = v := congrArg Subtype.val e
    have hv := hw ▸ w.property
    exact hq hv
  covers w := by
    obtain ⟨_|⟨p,hp⟩,rfl⟩ := (SPlace.ratEquiv _).surjective w
    · exact Or.inr ⟨SPlace.arch S,rfl⟩
    rcases Finset.mem_insert.mp hp with rfl|h
    · exact Or.inl rfl
    · exact Or.inr ⟨SPlace.rat p h,rfl⟩

local notation "step" => rational.enlargeRoute u M
local notation "disc" => rational.unramRoute hq M
local notation "incl" => rational.unramInfl hq M
local notation "newLoc" => rational.enlargeLocRoute u M v

lemma left_sq : CommSq (step).ambient (disc).ambient (newLoc).ambient (incl).ambient :=
  ⟨by rw [← Route.trans_ambient, ← Route.trans_ambient, rational.excision_routes]⟩

lemma left_cart (h : Admissible S M.obj) : (left_sq M hq).HCart :=
  M.obj.ambientDiscSquare_hCart h (rational S).ref (ratPlace q) hq

lemma right_sq :
    CommSq ((step).complexMap D J) ((disc).complexMap D J)
      ((newLoc).complexMap D J) ((incl).complexMap D J) :=
  ⟨by rw [← Route.trans_complexMap, ← Route.trans_complexMap, rational.excision_routes]⟩

lemma right_cart : (right_sq D J M hq).HCart :=
  CommSq.hCart_of_ses _ (rational.excision_complex hq M D J).biprod

/-- Compact to disc. -/
abbrev unram : (rational S).compact D J M ⟶ (rational.I hq M).complex D J :=
  mappingFiber.π _ ≫ (disc).complexMap D J

abbrev debtUnram : debt D J M ⟶ mappingFiber ((rational.I hq M).eval D J) :=
  mappingFiber.π _ ≫ (mappingFiber.functor _).map (nodeMap D J disc)

/-- Excision on both comparison fibers and geometry. -/
lemma triangles (h : Admissible S M.obj) :
    Debt.Triangle (debt D J (inflateRep u M)) (debtUnram D J M hq) ∧
    Debt.Triangle ((rational _).compact D J (inflateRep u M)) (unram D J M hq) := by
  obtain ⟨p,hp⟩ := decomposes D J M
  obtain ⟨r,hr⟩ := decomposes_enlarge D J M u
  let Z := fun w : SPlace ℚ (insert q S) => node D J ((rational S).L M w.val)
  refine Debt.excise (Z := Z) (adds_one hq) (loc D J M) (loc D J (inflateRep u M)) p r
    (nodeMap D J step) (nodeMap D J disc)
    (nodeMap D J incl) (nodeMap D J newLoc)
    ((left_sq M hq).map D.CW) (right_sq D J M hq)
    (Debt.map_cart D.PW _ (left_cart M hq h)) (right_cart D J M hq)
    (hr _) ?_
  · intro w
    change _ = loc D J M ≫ p.π w
    rw [hr, hp]
    exact nodeMap_trans D J step (rational.enlargeLocRoute u M w.val)

variable {J M}

/-- Even before any disc comparison hypothesis, disc cohomology
in stable range is finite by geometric excision. -/
lemma finite_disc (a : Admissible S M.obj) {i : ℤ} (j : Wide C J (i+1)) :
    FinLen (((rational.I hq M).complex D J).homology i) :=
  (triangles D J M hq a).2.finite i
    (fin_compact _ _ (j.lower (by omega))) (fin_compact _ _ j)
    (fin_compact _ _ (j.lower (by omega))) (fin_compact _ _ j)

variable {hq}

lemma debt_insert (h : Admissible S M.obj) (g : DiscAt C M hq) (k : ℤ) (j : Wide C J (k+1)) :
    Nonempty ((debt D J (inflateRep u M)).homology k ≅ (debt D J M).homology k) :=
  (triangles D J M hq h).1.remove k
    (Debt.exact_debt (g D (j.lower (by omega))) (g D (j.lower (by omega))))
    (Debt.exact_debt (g D (j.lower (by omega))) (g D j))

lemma score_insert (h : Admissible S M.obj) (g : DiscAt C M hq) (k : ℤ) :
    score C (inflateRep u M) k = score C M k := by
  have w := wide_bulk C (k+1+1)
  have j := w.lower (show k+1 ≤ _ by omega)
  have f := flen_iso (debt_insert (.base C) h g (k+1) w).some
  rwa [(cost_debt (M := inflateRep u M) _ (h.mono u) j).2, (cost_debt _ h j).2,
      Sheet.base_volume, mul_one, mul_one] at f

lemma high_insert (h : Admissible S M.obj) (g : DiscAt C M hq) (i : ℤ) (hi : 2 < i) :
    load C (inflateRep u M) i = load C M i := by
  have w := wide_bulk C (i+1)
  have j := w.lower (show i ≤ _ by omega)
  have f := flen_iso ((triangles (.base C) _ M hq h).2.remove i
    ((exactAt_iff_isZero_homology _ _).mpr ((g.cost (w.lower (by omega))).2.2 (by omega)))
    ((exactAt_iff_isZero_homology _ _).mpr ((g.cost w).2.2 (by omega)))).some
  rwa [load_scale _ _ j, load_scale _ _ j, Sheet.base_volume, mul_one, mul_one] at f

lemma low_insert (h : Admissible S M.obj) (g : DiscAt C M hq) :
    ∃ c ∈ Set.Icc 0 (reserve M q),
      load C (inflateRep u M) 1 - load C M 1 = c ∧
      load C (inflateRep u M) 2 - load C M 2 = c := by
  have w := wide_bulk C (2+1)
  obtain ⟨b,r,s⟩ := (triangles (.base C) (bulk C (2+1)) M hq h).2.low
    (fun i hi => fin_compact _ _ (w.lower (by omega)))
    (fun i hi => (g.cost (w.lower (by omega))).1)
    ((rational_partitions S).exactAt_compact_nonpos _ _ M le_rfl).isZero_homology
    ((g.cost w).2.2 (by decide)) (reserve M q)
    ((g.cost (w.lower (by decide))).2.1 (by decide))
    ((g.cost (w.lower (by decide))).2.1 (by decide))
  have x := w.lower (show 1 ≤ _ by decide)
  have y := w.lower (show 2 ≤ _ by decide)
  rw [load_scale _ _ x,load_scale _ _ x,Sheet.base_volume,mul_one,mul_one] at r
  rw [load_scale _ _ y,load_scale _ _ y,Sheet.base_volume,mul_one,mul_one] at s
  exact ⟨_,b,r,s⟩

end Excision

open Excision

variable {C : Context} {S T U : Finset Nat.Primes}
  {M : FRep (GalS ℚ S)} {N : FRep (GalS ℚ T)} {L : FRep (GalS ℚ U)}

/-- Defect unchanged, power series rises by c*z*(1+z). -/
structure Rise (C : Context) (M : FRep (GalS ℚ S)) (N : FRep (GalS ℚ T)) (c : ℝ) : Prop where
  same : score C N = score C M
  nonneg : 0 ≤ c
  one : load C N 1 - load C M 1 = c
  two : load C N 2 - load C M 2 = c
  high (i) (hi : 2 < i) : load C N i = load C M i

theorem DiscAt.excise {q} {hq : q ∉ S} (g : DiscAt C M hq) (h : Admissible S M.obj) :
    ∃ c ≤ reserve M q, Rise C M (inflateRep (Finset.subset_insert q S) M) c :=
  let ⟨c,b,r,s⟩ := low_insert h g
  ⟨c,b.2,funext (score_insert h g), b.1,r,s,high_insert h g⟩

lemma Rise.trans {c d} (r : Rise C M N c) (s : Rise C N L d) : Rise C M L (d+c) where
  same := s.same.trans r.same
  nonneg := add_nonneg s.nonneg r.nonneg
  one := by rw [← r.one, ← s.one, sub_add_sub_cancel]
  two := by rw [← r.two, ← s.two, sub_add_sub_cancel]
  high i hi := (s.high i hi).trans (r.high i hi)


theorem Discs.enlarge (h : Discs C M) (e : S ⊆ T) : ∃ c, Rise C M (inflateRep e M) c := by
  induction T using Finset.strongInductionOn with
  | _ T ih =>
    by_cases g : T ⊆ S
    · obtain rfl := e.antisymm g
      rw [inflateRep_refl]
      exact ⟨0,rfl,le_rfl,sub_self _,sub_self _,fun _ _ => rfl⟩
    obtain ⟨q,qt,qs⟩ := Finset.not_subset.mp g
    have sub := Finset.erase_ssubset qt
    obtain ⟨U,qu,rfl⟩ : ∃ U : Finset Nat.Primes, q ∉ U ∧ insert q U = T :=
      ⟨_, Finset.notMem_erase _ _, Finset.insert_erase qt⟩
    have a : S ⊆ U := fun r hr => by
      simpa [ne_of_mem_of_not_mem hr qs] using e hr
    obtain ⟨_,r⟩ := ih U (by simpa [qu] using sub) a
    obtain ⟨_,_,s⟩ := ((h.inflate a).disc qu).excise (h.inflate a).adm
    rw [inflateRep_trans] at s
    exact ⟨_,r.trans s⟩

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Stable
