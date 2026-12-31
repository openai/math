module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Gait.Assay
public import OAI.NumberTheory.Langlands.BlochKato.TP.MUL.Fleet.Mult
import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Fabric.Op.Put

/-!
# Through a paid slot

The movement test `Span` (edge tie) can be read as a family of
linear equations over an abelian group, compatible with varying
the coefficient system, with a squeeze in the price (twists).
-/

@[expose] public noncomputable section

set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.BlochKato.TP

variable {epochIndex : Unit} [epoch : Epoch epochIndex]

namespace Capstone.Motion

open Studio Studio.Fabric.Op Scale CX Gait REC MUL

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K]
  [MeasurableSpace K] [BorelSpace K]
  {I : Batch} {R : Type} [Ring R]
  {F : Fabric R (HD I K)}

/-- Evaluation pairing from a price to an output abelian group `W`.
The function argument is thought of only on the positive locus of the
seam. A scalar acting on the input can be moved onto that function. -/
structure Sheet (F : Fabric R (HD I K)) (coef : Aqp I →+* F.Op F ∅ 0)
    (ℓ : LieQuotient K) (e : Seam K)
    (t : HD I K) (W : Type) [AddCommGroup W] where
  val (f : TimeGroup K → ℝ) : (F.slot ∅ t).H 1 →+ W
  plus {f g} (lf : Pixel.Letter ℓ f) (lg : Pixel.Letter ℓ g) (u) :
    val (f + g) u = val f u + val g u
  same {f g} (lf : Pixel.Letter ℓ f) (lg : Pixel.Letter ℓ g)
      (h : ∀ z, 0 < e z → f z = g z) (u) : val f u = val g u
  scale {f} (lf : Pixel.Letter ℓ f) (c : ℝ) (u) :
    val f (((coef (Aqp.const I c)).diag t).H 1 u) = val (f * fun _ => c) u

variable {coef : Aqp I →+* F.Op F ∅ 0} {ℓ : LieQuotient K} {e : Seam K}
  {W : Type} [AddCommGroup W]
  {a b a' b' : HD I K}

/-- The pairings should express horizontal match up to a squeeze.
The same pairings must work across rotors. -/
def MatchLaw (m : Fleet F) (x y : ℕ) (E : HS I K) (r : HD I K)
    (ha : a ≤ a') (hb : b ≤ b')
    (X : Sheet F coef ℓ e a W) (Y : Sheet F coef ℓ e b W) : Prop :=
  ∀ {p : ℕ} [Fact p.Prime] {J : Type} [Fintype J] [DecidableEq J] {T : Rotor K p J},
    (∀ i j, Pixel.Letter ℓ (fun z => T.X z i j)) →
    let op := (m.roll T).move x y E r
    ∀ (u : Gait.Voice F J a) (v : Gait.Voice F J b),
      let eqn := ∀ (i : J) f, Pixel.Letter ℓ f →
        X.val f (u i) = ∑ j, Y.val (f * fun z => T.X z i j) (v j)
      (Span op u v → eqn) ∧
      (eqn → Span op (voiceUp ha u) (voiceUp hb v))

open DC

variable {L : Set (HD I K)}

-- Equivariance of passage to the seam and relay.
private theorem alongCut (L) (d) (s : F.Op F ∅ 0) (u) :
    (F.res (Set.empty_subset L) d).H 1 ((s.diag d).H 1 u) =
      ((s.cut (Set.empty_subset L)).diag d).H 1 ((F.res (Set.empty_subset L) d).H 1 u) := by
  simp only [diag, ← LinearMap.comp_apply, ← Hom.comp_H, cut_res]

private theorem alongRelay {d t a b : HD I K} {i : F.Op F L d}
    (hi : i.Relay t) (pure : t - d ∈ pureFees)
    (strong : Strong pureFees F L)
    (h : a + d ≤ b) (s : F.Op F L 0) (u) :
    (i.map h).H 1 ((s.diag a).H 1 u) = (s.diag b).H 1 ((i.map h).H 1 u) := by
  have ic : i.putR s = s.putL i := by
    apply (strong _ pure (sub_nonneg.mpr hi.cost)).pay_inj hi.cost (by simp)
    dsimp only
    rw [← pay_putR, ← putL_pay, hi.pay, pay_putR, putL_pay, putR_zeroFee, id_putL,
      ← putR_zeroFee, putR_id]
  simp only [← LinearMap.comp_apply, ← Hom.comp_H]
  rw [← putR_map, ic, putL_map]

private theorem launch
    {m : Fleet F} {x y : ℕ} {E : HS I K} {r d : HD I K}
    (mult : m.MultAt ℓ coef x y E r) (he : E = HS.const I e)
    (flat : r ∈ pureFees)
    (strong : Strong pureFees F {seam x y E})
    (π : (F.slot ∅ a).H 1 →ₗ[R] (F.slot {seam x y E} d).H 1)
    (equivariant : ∀ (s : F.Op F ∅ 0) u, π ((s.diag a).H 1 u) =
      ((s.cut (Set.empty_subset {seam x y E})).diag d).H 1 (π u))
    (h : d + r ≤ a') :
    ∃ X : Sheet F coef ℓ e a ((F.slot {seam x y E} a').H 1),
      ∀ f u, X.val f u = ((m.move f x y E r).map h).H 1 (π u) := by
  refine ⟨⟨fun f => (((m.move f x y E r).map h).H 1 ∘ₗ π).toAddMonoidHom,
    ?_, ?_, ?_⟩, fun _ _ => rfl⟩
  · intro f g lf lg u
    rw [mult.add lf lg, add_map, Hom.add_H]
    rfl
  · intro f g lf lg eq u
    rw [mult.support e he lf lg eq]
  · intro f lf c u
    have sc : (m.move f x y E r).putR ((coef (Aqp.const I c)).cut (Set.empty_subset _)) =
        m.move (f * fun _ => c) x y E r := by
      apply (strong _ flat mult.nn).pay_inj (le_add_of_nonneg_left mult.nn) le_rfl
      dsimp only
      rw [← mult.mul lf (Pixel.Letter.const ℓ c), mult.const, comp_pay]
      rfl
    change ((m.move f x y E r).map h).H 1 (π _) = ((m.move _ x y E r).map h).H 1 (π u)
    rw [equivariant, ← sc, putR_map, Hom.comp_H]
    rfl

private theorem see_up_aux {J : Type} (ha : a ≤ a') (u : Gait.Voice F J a) :
    see L (voiceUp ha u) = fun j => (F.up L ha).H 1 (see L u j) := by
  have h : ((F.res (Set.empty_subset L) a').comp (F.up ∅ ha)) =
      (F.up L ha).comp (F.res (Set.empty_subset L) a) := by
    ext x
    exact F.res_up (Set.empty_subset L) ha x
  funext j
  change (F.res _ _).H 1 ((F.up _ _).H 1 (u j)) = (F.up _ _).H 1 ((F.res _ _).H 1 (u j))
  simp only [← LinearMap.comp_apply, ← Hom.comp_H, h]

-- For Span after raising both inputs, one test at the deeper source suffices.
private theorem atLarger
    {J : Type} [Fintype J] {r s : HD I K}
    {op : Mat F J L r} {rep : Mat F J L s}
    {u : Gait.Voice F J a} {v : Gait.Voice F J b}
    (strong : Strong pureFees F L) (same : Same pureFees op rep)
    (ha : a ≤ a') (hb : b ≤ b') (h : b + s ≤ a')
    (eq : (fun j => (F.up L ha).H 1 (see L u j)) = mh rep 1 h (see L v)) :
    Span op (voiceUp ha u) (voiceUp hb v) := by
  intro _ g hg p
  rw [see_up_aux, see_up_aux, eq, mh_pre,
    (hg.symm.trans same).mh_eq strong _ h]

theorem sheets {m : Fleet F} {x y : ℕ} {E : HS I K} {r : HD I K}
    (mult : m.MultAt ℓ coef x y E r) (he : E = HS.const I e)
    (flat : r ∈ pureFees)
    (ha : a ≤ a') (hb : b ≤ b') (gap : a + r ≤ a')
    (strong : Strong pureFees F {seam x y E})
    (ready : Gait.Ready F {seam x y E} r a b) :
    ∃ (W : Type) (_ : AddCommGroup W)
      (X : Sheet F coef ℓ e a W) (Y : Sheet F coef ℓ e b W),
      MatchLaw m x y E r ha hb X Y := by
  -- W is seam cohomology at a'. To apply movement, get to the seam
  -- at prices a and b+d respectively (using the relay i on the right).
  obtain ⟨d,t,i,ri,tp,td,can⟩ := ready
  have deep : b + d + r ≤ a := (add_assoc ..).le.trans can
  let L := ({seam x y E} : Set (HD I K))
  let U := (F.res (Set.empty_subset L) a).H 1
  let V := (i.map (le_refl (b+d))).H 1 ∘ₗ (F.res (Set.empty_subset L) b).H 1
  obtain ⟨X, xv⟩ := launch mult he flat strong U (alongCut L a) gap
  obtain ⟨Y, yv⟩ := launch mult he flat strong V (by
    intro s u
    dsimp only [V, LinearMap.comp_apply]
    rw [alongCut, alongRelay ri td strong]) (deep.trans ha)
  refine ⟨_, _, X, Y, ?_⟩
  intro p _ J _ _ T letters op u v eqn

  -- A representative of movement affordable from b to a.
  let rep := mcomp op (diagMatrix J i)
  have same : Same pureFees op rep := Same.relay_comp op i ri tp td
  have repr {z} (p : b + (d + r) ≤ z) (k) :
      mh rep 1 p (see L v) k =
        ∑ j, ((op k j).map ((add_assoc ..).le.trans p)).H 1 (V (v j)) := by
    rw [mh_apply]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [show rep k j = (op k j).comp i from mcomp_diagMatrix_apply ..,
      Fabric.Op.comp_map _ _ le_rfl ((add_assoc ..).le.trans p), Hom.comp_H]
    rfl
  constructor
  · -- The tie holds at a; apply movement by f.
    intro h k f lf
    have tie : U (u k) = ∑ j, ((op k j).map deep).H 1 (V (v j)) :=
      (congrFun (h rep same can).symm k).trans (repr can k)
    rw [xv, tie, map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [yv, ← LinearMap.comp_apply, ← Hom.comp_H, ← Fabric.Op.comp_map]
    have product : (m.move f x y E r).comp (op k j) = _ :=
      mult.mul lf (letters k j)
    rw [product]
    rfl
  · -- For the converse, use f = 1 to recover a test.
    intro eq
    apply atLarger strong same ha hb (can.trans ha)
    funext k
    rw [repr]
    have test := eq k 1 (Pixel.Letter.const ℓ 1)
    have one : m.move 1 x y E r = (1 : F.Op F _ 0).pay mult.nn := by
      rw [show (1 : TimeGroup K → ℝ) = (fun _ => 1) from rfl,
        mult.const, map_one, map_one, cut, restrict_one]
    rw [xv, one] at test
    simp only [one_mul, yv] at test
    exact test

end Capstone.Motion
end OAI.NumberTheory.Langlands.BlochKato.TP
