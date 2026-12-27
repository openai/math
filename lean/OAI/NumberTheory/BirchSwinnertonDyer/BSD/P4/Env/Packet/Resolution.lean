module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Env.Packet.Annex
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.StdD.Faithful
import Mathlib.Algebra.Homology.DerivedCategory.KInjective
import Mathlib.Algebra.Homology.DerivedCategory.ShortExact
import Mathlib.CategoryTheory.Functor.OfSequence
import Mathlib.CategoryTheory.Limits.Constructions.EventuallyConstant


@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits Category
open _root_.HomologicalComplex HomologicalComplex _root_.CochainComplex CochainComplex
open BSD.SharedCat StdD
open scoped ZeroObject

namespace BSD.P4.Env.Packet

variable {A : Type*} [Category* A] [Abelian A]
  {n : ℤ} {X J : CochainComplex A ℤ}

/-- Finite injective complex ending by n. -/
structure EndAt (J : CochainComplex A ℤ) (n : ℤ) : Prop where
  inj (i : ℤ) : Injective (J.X i)
  lo : ∃ b, J.IsStrictlyGE b
  hi (i : ℤ) (h : n < i) : IsZero (J.X i)

namespace EndAt

open DerivedCategory

attribute [local instance] HasDerivedCategory.standard

private lemma k (h : EndAt J n) : J.IsKInjective := by
  have := h.inj
  obtain ⟨b,_⟩ := h.lo
  exact isKInjective_of_injective J b

-- Via the same local Hom calculation as StdD for projectives.

set_option backward.isDefEq.respectTransparency false in
lemma rep (h : EndAt J n) (x : locD.obj X ⟶ locD.obj J) :
    ∃ f : X ⟶ J, locD.map f = x := by
  have := h.k
  change Q.obj X ⟶ Q.obj J at x
  obtain ⟨z, hz⟩ := (IsKInjective.Qh_map_bijective
    ((HomotopyCategory.quotient _ _).obj X) J).surjective
    ((quotientCompQhIso A).hom.app X ≫ x ≫ (quotientCompQhIso A).inv.app J)
  obtain ⟨f,rfl⟩ := (HomotopyCategory.quotient _ _).map_surjective z
  refine ⟨f, ?_⟩
  change Q.map f = x
  rw [← cancel_epi ((quotientCompQhIso A).hom.app X),
    ← quotientCompQhIso_hom_naturality, hz]
  simp

set_option backward.isDefEq.respectTransparency false in
lemma homotopy (h : EndAt J n) {f g : X ⟶ J} (e : locD.map f = locD.map g) :
    Nonempty (Homotopy f g) := by
  have := h.k
  refine ⟨HomotopyCategory.homotopyOfEq _ _
    ((IsKInjective.Qh_map_bijective _ J).injective ?_)⟩
  change Q.map f = Q.map g at e
  rw [← cancel_mono ((quotientCompQhIso A).hom.app J),
    quotientCompQhIso_hom_naturality, quotientCompQhIso_hom_naturality, e]

open Pretriangulated

private lemma precomp {C : Type*} [Category* C] [HasZeroObject C] [HasShift C ℤ] [Preadditive C]
    [∀ (n : ℤ), (CategoryTheory.shiftFunctor C n).Additive] [Pretriangulated C]
    {T : Triangle C} (h : T ∈ distTriang C) {P : C}
    (z : ∀ x : T.obj₃ ⟶ P, x = 0)
    (z' : ∀ x : T.obj₃⟦(-1 : ℤ)⟧ ⟶ P, x = 0) :
    Function.Bijective (fun f : T.obj₂ ⟶ P => T.mor₁ ≫ f) := by
  constructor
  · intro f g e
    obtain ⟨x, hx⟩ := Triangle.yoneda_exact₂ _ h (f-g)
      (by rw [Preadditive.comp_sub]; exact sub_eq_zero.mpr e)
    rw [z x, comp_zero] at hx
    exact sub_eq_zero.mp hx
  · intro f
    obtain ⟨w, hw⟩ := Triangle.yoneda_exact₂ _ (inv_rot_of_distTriang _ h) f (z' _)
    exact ⟨w,hw.symm⟩

private lemma high (h : EndAt J n) {U : StdD A} (e : U ≅ locD.obj X)
    {b : ℤ} (hb : n < b) (hx : X.IsStrictlyGE b) (x : U ⟶ locD.obj J) :
    x = 0 := by
  obtain ⟨f,hf⟩ := h.rep (e.inv ≫ x)
  have : f = 0 := by
    ext i
    obtain hi|hi := lt_or_ge n i
    · exact (h.hi i hi).eq_of_tgt _ _
    · exact (X.isZero_of_isStrictlyGE b i).eq_of_src _ _
  rw [← cancel_epi e.inv, ← hf, this, Functor.map_zero, comp_zero]

/-- Restriction to the truncation gives a bijection. Both the
complementary truncation and its shift by -1 start above n. -/
lemma restrict (h : EndAt J n) (X : CochainComplex A ℤ) :
    Function.Bijective (fun x : locD.obj X ⟶ locD.obj J =>
      locD.map (X.ιTruncLE n) ≫ x) := by
  let K := X.truncGE (n+1)
  let e : locD.obj (X.shortComplexTruncLE n).X₃ ≅ locD.obj K :=
    asIso (locD.map (X.shortComplexTruncLEX₃ToTruncGE n (n+1)))
  let e' : (locD.obj (X.shortComplexTruncLE n).X₃)⟦(-1 : ℤ)⟧ ≅ locD.obj (K⟦(-1 : ℤ)⟧) :=
    (CategoryTheory.shiftFunctor _ _).mapIso e ≪≫ ((Q.commShiftIso _).app K).symm
  exact precomp (triangleOfSES_distinguished (X.shortComplexTruncLE_shortExact n))
    (h.high e (show n < n+1 by omega) inferInstance)
    (h.high e' (show n < n+2 by omega)
      (K.isStrictlyGE_shift (n+1) _ _ (by omega)))

end EndAt

open Homotopy in
/-- Correct a representative to project to a prescribed map. -/
lemma correct (hj : EndAt J n)
    {K : CochainComplex A ℤ} {p : K ⟶ J} (hp : Trim n p)
    (a : X ⟶ K) (f : X ⟶ J) (he : locD.map f = locD.map (a ≫ p)) :
    ∃ b : X ⟶ K, locD.map b = locD.map a ∧ b ≫ p = f := by
  obtain ⟨h⟩ := hj.homotopy he
  -- Lift the homotopy degree by degree.
  have split (j : ℤ) : ∃ s, s ≫ p.f j = 𝟙 _ := by
    obtain hl|hl := lt_or_ge n j
    · exact ⟨0, (hj.hi j hl).eq_of_tgt _ _⟩
    have := hp j hl
    exact ⟨inv (p.f j), IsIso.inv_hom_id _⟩
  choose s hs using split
  let u i j := h.hom i j ≫ s j
  -- Add boundary.
  refine ⟨nullHomotopicMap u + a, ?_, ?_⟩
  · rw [Functor.map_add, StdD.map_eq (nullHomotopy u _), Functor.map_zero, zero_add]
    intro i j e
    dsimp only [u]
    rw [h.zero i j e, zero_comp]
  · rw [Preadditive.add_comp, nullHomotopicMap_comp]
    simp only [u, assoc, hs, comp_id]
    ext i
    exact (h.comm i).symm

section Sequence

variable (I : ℕ → CochainComplex A ℤ) (hi : ∀ k, EndAt (I k) k)
    (p : ∀ k, I (k+1) ⟶ I k) (hp : ∀ k : ℕ, Trim k (p k))

include hi hp in
lemma rectify (x : ∀ k, locD.obj X ⟶ locD.obj (I k))
    (hx : ∀ k, x (k+1) ≫ locD.map (p k) = x k) :
    ∃ a : ∀ k, X ⟶ I k, (∀ k, locD.map (a k) = x k) ∧
      ∀ k, a (k+1) ≫ p k = a k := by
  let Rep k := { f : X ⟶ I k // locD.map f = x k }
  choose z hz using fun k => (hi k).rep (x k)
  have step (k) (f : Rep k) : ∃ g : Rep (k+1), g.val ≫ p k = f.val := by
    obtain ⟨g,hg,hf⟩ := correct (hi k) (hp k) (z (k+1)) f.val (by
      rw [f.property, Functor.map_comp, hz, hx])
    exact ⟨⟨g,hg.trans (hz _)⟩,hf⟩
  choose b hb using step
  let c := Nat.rec (motive := Rep) ⟨z 0,hz 0⟩ b
  exact ⟨fun k => (c k).val, fun k => (c k).property, fun k => hb _ (c k)⟩

open Opposite

private lemma eventually_const {C : Type*} [Category* C] (F : ℕᵒᵖ ⥤ C) (k : ℕ)
    (h : ∀ l, k ≤ l → IsIso (F.map (homOfLE (Nat.le_succ l)).op)) :
    F.IsEventuallyConstantTo (op k) := by
  have hm {l} (e : k ≤ l) : IsIso (F.map (homOfLE e).op) := by
    induction l, e using Nat.le_induction with
    | base => simp; infer_instance
    | succ l e ih =>
      have := h l e
      rw [← homOfLE_comp e (Nat.le_succ l), op_comp, F.map_comp]
      infer_instance
  intro l f
  exact hm (leOfHom f.unop)

include hp in
private lemma stabilizes (k : ℕ) (i : ℤ) (hik : i ≤ k) :
    (Functor.ofOpSequence p ⋙ eval _ _ i).IsEventuallyConstantTo (op k) := by
  apply eventually_const
  intro l hl
  rw [Functor.comp_map, Functor.ofOpSequence_map_homOfLE_succ]
  exact hp l i (by omega)

include hi hp in
/-- Gluing compatible derived comparison maps to the actual limit complex. -/
lemma glue (x : ∀ k, locD.obj X ⟶ locD.obj (I k))
    (hx : ∀ k, x (k+1) ≫ locD.map (p k) = x k) :
    ∃ (K : CochainComplex A ℤ) (π : ∀ k, K ⟶ I k), (∀ k : ℕ, Trim k (π k)) ∧
      (∀ k, π (k+1) ≫ p k = π k) ∧
      ∃ f : X ⟶ K, ∀ k, locD.map (f ≫ π k) = x k := by
  let D := Functor.ofOpSequence p
  have : ∀ i, HasLimit (D ⋙ eval _ _ i) :=
    fun i => (stabilizes I p hp i.toNat i (by omega)).hasLimit
  obtain ⟨a,ha,wa⟩ := rectify I hi p hp x hx
  let c : Cone D :=
    { pt := X
      π := NatTrans.ofOpSequence a (by
        intro k
        erw [Functor.const_obj_map, id_comp]
        unfold D
        rw [Functor.ofOpSequence_map_homOfLE_succ]
        exact (wa k).symm) }
  refine ⟨limit D, fun k => limit.π _ (op k), ?_, ?_, limit.lift _ c, ?_⟩
  · intro k i hik
    exact (stabilizes I p hp k i hik).isIso_π_of_isLimit
      (isLimitOfPreserves (eval _ _ i) (limit.isLimit D))
  · intro k
    have w := limit.w (Functor.ofOpSequence p) (homOfLE (Nat.le_succ k)).op
    rw [Functor.ofOpSequence_map_homOfLE_succ] at w
    exact w
  · intro k
    erw [limit.lift_π]
    exact ha k

lemma quasi_of_glue {K : CochainComplex A ℤ}
    (π : ∀ k, K ⟶ I k) (hπ : ∀ k : ℕ, Trim k (π k)) (f : X ⟶ K)
    (h : ∀ k : ℕ, Accurate k (locD.map (f ≫ π k))) :
    QuasiIso f := by
  refine ⟨fun i => (quasiIsoAt_iff_isIso_homologyMap ..).mpr ?_⟩
  let k := i.toNat + 1
  have hi : i < (k : ℤ) := by dsimp [k]; omega
  have := (accurate_of_terms (hπ k)).iso_map _ hi
  have hm := (h k).iso_map i hi
  rw [homologyMap_comp] at hm
  exact IsIso.of_isIso_comp_right _ (homologyMap (π k) i)

end Sequence

end BSD.P4.Env.Packet

/-! ## Building the resolution in the tower -/

namespace BSD.P4.Env.Packet

variable {A B D : Type*} [Category* A] [Abelian A] [Category* B] [Abelian B]
  [Category* D] [Abelian D]
  {X : CochainComplex D ℤ} {b n : ℤ}

lemma ge_blank (hb : X.IsGE b) : Blank X (b-1) :=
  fun i hi => (X.exactAt_of_isGE b i (by omega)).isZero_homology

lemma through_lower (n : ℤ) (X : CochainComplex D ℤ) : Through n (lower n X) :=
  fun _ hi => coh_lower _ _ hi

variable (s : Supply A B) (U : A ⥤ D)
  [U.Additive] [PreservesFiniteLimits U] [PreservesFiniteColimits U]

/-- Through n, constant cohomology and exactness-test assumption
(expressed back on the base category). -/
structure Tests (X : CochainComplex D ℤ) (n : ℤ) : Prop where
  coh (i : ℤ) (hi : i ≤ n) : U.essImage (X.homology i)
  pass {Y : CochainComplex A ℤ} {x : locD.obj ((cm U).obj Y) ⟶ locD.obj X} :
    Through n x → s.Pass Y n

variable {s U}

lemma Tests.descend (h : Tests s U X n) (hr : BddFF U) (hb : X.IsGE b) :
    ∃ Y : CochainComplex A ℤ, Y.IsGE b ∧ Y.IsLE n ∧ s.Pass Y n ∧
      Nonempty (locD.obj ((cm U).obj Y) ≅ locD.obj (X.truncLE n)) := by
  have := keptGE X b n
  obtain ⟨Y, hy₁, hy₂, ⟨e⟩⟩ := hr.range b n (X.truncLE n) (by
    intro i
    obtain hi|hi := le_or_gt i n
    · have wi := through_lower n X i hi
      exact (h.coh i hi).ofIso (asIso (StdD.coh (lower n X) i)).symm
    have hz := ((X.truncLE n).exactAt_of_isLE n i hi).isZero_homology
    exact ⟨0, ⟨(U.map_isZero (isZero_zero _)).iso hz⟩⟩)
  exact ⟨Y, hy₁, hy₂, h.pass ((Through.of_iso e.hom).comp (through_lower _ _)), ⟨e⟩⟩

/-- Finite packet. -/
lemma packet (h : Tests s U X n) (hr : BddFF U) (hb : X.IsGE b) (hn : b-1 ≤ n) :
    ∃ J, Cut s.bal b n J ∧
      ∃ x : locD.obj (X.truncLE n) ⟶ locD.obj ((cm U).obj J), Accurate n x := by
  obtain ⟨Y, hb', _, hp, ⟨e⟩⟩ := h.descend hr hb
  obtain ⟨J, hj, f, hf⟩ := s.finite hn (ge_blank hb') hp
  exact ⟨J, hj, _, (Through.of_iso e.inv).accurate.comp (hf.pushed U)⟩

/-! ## Arbitrarily high

Suppose terms supplied are injective (even in D). We *extend* finite
packets; for convenience in keeping track of compatibility we
use the bijection in `EndAt.restrict` at each step.
-/

variable (s U) in
structure Stage (X : CochainComplex D ℤ) (n : ℤ) where
  J : CochainComplex A ℤ
  shape : Cut s.bal 0 n J
  x : locD.obj X ⟶ locD.obj ((cm U).obj J)
  acc : Accurate n x

def Projects (r : Stage s U X n) (r' : Stage s U X (n+1)) : Prop :=
  ∃ p : r'.J ⟶ r.J, Trim n p ∧ r'.x ≫ locD.map ((cm U).map p) = r.x

def start (s : Supply A B) (U : A ⥤ D) [U.Additive] (hx : X.IsGE 0) :
    Stage s U X (-1) :=
  ⟨_, s.cut_zero (by decide), 0, (through_of_blank _ (ge_blank hx)
    ((cm U).map_isZero (isZero_zero _))).accurate⟩

variable (inj : ∀ ⦃Z⦄, s.bal Z → Injective (U.obj Z))

include inj in
omit [PreservesFiniteLimits U] [PreservesFiniteColimits U] in
lemma Cut.ending {J : CochainComplex A ℤ} (h : Cut s.bal b n J)
    {m : ℤ} (hm : n ≤ m) : EndAt ((cm U).obj J) m :=
  { inj := h.all inj (fun _ z => (U.map_isZero z).injective)
    lo := ⟨b, (isStrictlyGE_iff ..).mpr fun i hi => U.map_isZero (h.lo i hi)⟩
    hi := fun i hi => U.map_isZero (h.hi i (hm.trans_lt hi)) }

include inj
variable [U.Full] [U.Faithful] (hr : BddFF U) (hb : X.IsGE 0)
include hr hb

/-- Extend both the complex and the derived comparison map. -/
lemma extend (r : Stage s U X n) (hn : 0 ≤ n+1) (h : Tests s U X (n+1)) :
    ∃ r', Projects r r' := by
  -- Descend the larger truncation.
  obtain ⟨Y, _, _, hy, ⟨e⟩⟩ := h.descend hr hb
  -- Read the old comparison there. By full faithfulness it comes
  -- from A; take an actual map since the terms are injective.
  have lo := (isStrictlyGE_iff ..).mpr r.shape.lo
  have : r.J.IsStrictlyLE (n+1) :=
    (isStrictlyLE_iff ..).mpr fun i hi => r.shape.hi i (by omega)
  have hj : EndAt r.J n := ⟨fun i => U.injective_of_map_injective
    ((r.shape.ending inj le_rfl).inj i), ⟨0,lo⟩, r.shape.hi⟩
  have hl := through_lower (n+1) X
  obtain ⟨f, eq⟩ := (hr 0 (n+1) Y r.J).surjective (e.hom ≫ lower (n+1) X ≫ r.x)
  obtain ⟨f,rfl⟩ := hj.rep f
  have hf : Accurate n (locD.map f) := Accurate.pull U <| by
    rw [eq]
    exact (Through.of_iso _).accurate.comp
      ((hl.weaken (by omega)).accurate.comp r.acc)
  -- Attach the next term.
  obtain ⟨J', hj', p, hp, f', hf', w⟩ := s.step f r.shape hn hf hy
  -- New comparison; encode again as a map out of the whole complex.
  obtain ⟨x', eq'⟩ := ((hj'.ending inj le_rfl).restrict X).surjective
    (e.inv ≫ push U (locD.map f'))
  change lower _ X ≫ x' = _ at eq'
  have hx' : Accurate (n+1) x' := Accurate.cancel hl (by
    rw [eq']
    exact (Through.of_iso _).accurate.comp (hf'.pushed _))
  -- Compatibility can be checked after restriction.
  refine ⟨⟨J',hj',x',hx'⟩,p,hp,?_⟩
  apply ((r.shape.ending inj (show n ≤ n+1 by omega)).restrict X).injective
  change lower (n+1) X ≫ x' ≫ locD.map ((cm U).map p) = lower (n+1) X ≫ r.x
  rw [← assoc, eq', assoc, ← push_map, ← push_comp, ← Functor.map_comp, w,
    eq, Iso.inv_hom_id_assoc]

lemma ladder (h : ∀ i, Tests s U X i) :
    ∃ r : ∀ k : ℕ, Stage s U X k, ∀ k, Projects (r k) (r (k+1)) := by
  obtain ⟨z, _⟩ := extend inj hr hb (start s U hb) (by norm_num) (h _)
  choose next hn using fun (k : ℕ) (r : Stage s U X k) => extend inj hr hb r (by omega) (h _)
  let r (k : ℕ) : Stage s U X k := Nat.rec z next k
  exact ⟨r, fun k => hn _ (r k)⟩

/-- Resolution, with an actual quasi-isomorphism out of X. -/
lemma resolution (h : ∀ i, Tests s U X i) :
    ∃ K : CochainComplex D ℤ, (∀ i, 0 ≤ i → ∃ Z, s.bal Z ∧ Nonempty (U.obj Z ≅ K.X i)) ∧
      (∀ i, i < 0 → IsZero (K.X i)) ∧ ∃ f : X ⟶ K, QuasiIso f := by
  obtain ⟨r, hp⟩ := ladder inj hr hb h
  have step (k : ℕ) :
      ∃ p : (cm U).obj (r (k+1)).J ⟶ (cm U).obj (r k).J, Trim k p ∧
        (r (k+1)).x ≫ locD.map p = (r k).x := by
    obtain ⟨p, ht, he⟩ := hp k
    refine ⟨(cm U).map p, fun i hi => ?_, he⟩
    have := ht i hi
    exact inferInstanceAs (IsIso (U.map (p.f i)))
  choose p ht he using step
  obtain ⟨K, π, hπ, _, f, hf⟩ := glue _ (fun k => (r k).shape.ending inj le_rfl)
    p ht (fun k => (r k).x) he
  refine ⟨K, ?_, ?_, f, quasi_of_glue _ π hπ f (fun k => by rw [hf]; exact (r k).acc)⟩
  · intro i hi
    have := hπ i.toNat i (by omega)
    exact ⟨_, (r i.toNat).shape.terms i hi (by omega), ⟨(asIso ((π i.toNat).f i)).symm⟩⟩
  · intro i hi
    have := hπ 0 i (by omega)
    let e := asIso ((π 0).f i)
    exact (U.map_isZero ((r 0).shape.lo i hi)).of_iso e

end BSD.P4.Env.Packet

end OAI.NumberTheory.BirchSwinnertonDyer
