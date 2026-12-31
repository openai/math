module

public import OAI.NumberTheory.Langlands.BlochKato.TP.MUL.Kin.Recital
public import OAI.NumberTheory.Langlands.BlochKato.TP.MUL.Kin.Glacier
public import OAI.NumberTheory.Langlands.BlochKato.TP.MUL.Kin.Tune.Listener

/-!
Core recursion for recitals: glue quotes, use Skein listeners on rectangles and
thickening propagation to get identities, restrict along contact.
-/

open OAI.NumberTheory.Langlands.BlochKato

variable {epochIndex : Unit} [epoch : TP.Epoch epochIndex]

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.MUL

namespace Kin

open Studio Pixel Studio.Fabric Filter Melt Scale CX

variable {I : ℕ → Type} {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Stabilizers K]
  [MeasurableSpace K] [BorelSpace K] [SecondCountableTopology K] [HasContact K]
  {Λ : Type} [Ring Λ] {F : Fabric Λ (HD I K)}

variable {q : Bells I} {J L U : Type} {l : LieQuotient K} {c : J → HT I}
    {x y : ℕ}

abbrev Score (F : Fabric Λ (HD I K)) (q : Bells I) (x y : ℕ) (J L : Type) :=
  Tune I J L (F.Melt (ink K q) x y)

structure Arranged (coef : Aqp I → F.Op F ∅ 0) (Q : J → L → Quote F → Prop)
    (t : Score F q x y J L) : Prop where
  cash z : t.cash z = freeze (ink K q) x y (coef z)
  thaw j k : Thaws (Q j k) (t.key j k)

structure RatesWall (M : Roll F U) (Q : Note U → Quote F → Prop) (x y) (E : HS I K)
    {r : HD I K} (nn : 0 ≤ r) : Prop where
  pulse : Q none ⟨{seam x y E}, r, nn, (1 : F.Op F _ 0).pay nn⟩
  play (i j) : Q (some (false,i,j)) ⟨_, r, nn, M.move x y E r i j⟩
  echo (i j) : Q (some (true,i,j))
    ⟨_, r, nn, M.moveAt y x (turn E) r (Roll.cover_flip (.refl _ _)) i j⟩

variable {S : Finset (Place ℚ)} {coef : Aqp I → F.Op F ∅ 0}
    {p : ℕ} [Fact p.Prime] {R : Rotor K p U} {M : Roll F U}
    {A : Set (HD I K)} {a b : Ink I}

theorem recite (H : Hall F)
    (qp : Portable q) (ne : x ≠ y)
    (Q : J → Note U → Quote F → Prop)
    (ice : ∀ j k, Glacier (ink K q) x y (Q j k))
    (wall : ∀ j {E r} (e : Envoy S x y E r), Cue E (c j) →
      RatesWall M (Q j) x y E e.fee_nonneg)
    (listen : ∀ t : Score F q x y J (Note U), Arranged coef Q t →
      ∀ a b d v, v ∈ t.listeners l q c (notes R) (probe a b d))
    (pin : F.Covers (pinPair K q x y a b) A) :
    ∃ t : Tune I J (Note U) (F.Op F A 0),
      t.RingsTrue l q c (notes R) ∧
      (∀ z, t.cash z = (coef z).cut (Set.empty_subset _)) ∧
      ∀ j ⦃E r⦄ (e : Envoy S x y E r), Cue E (c j) → ∀ h, Performs M t j e h := by
  choose key hk using fun j k => (ice j k).thaw
  let t : Score F q x y J (Note U) := ⟨freeze _ _ _ ∘ coef,key⟩
  have rt : t.RingsTrue l q c (notes R) := by
    intro f g i
    apply (H.erase qp).eq ne
    intro a b d
    ext v
    exact listen t ⟨fun _ => rfl, hk⟩ a b d v f g i
  refine ⟨t.map (slip a b pin), rt.map _, fun z => slip_freeze .., ?_⟩
  intro j E r e cue h
  have rates := wall j e cue
  constructor
  · have w : F.Waive A r := ((ice j none).waive rates.pulse a b).restrict pin
    apply w.monic.pay_inj w.nonneg (zero_add _).ge
    refine (hk j none rates.pulse a b h pin).trans ?_
    exact (Op.restrict_pay ..).trans
      (congrArg (fun f => Op.pay f e.fee_nonneg) (Op.restrict_one ..))
  · exact fun _ _ => hk j _ (rates.play ..) a b h pin
  · intro k l
    exact (hk j _ (rates.echo k l) a b h pin).trans (M.restrict_moveAt _ _ _ _)

end Kin
end OAI.NumberTheory.Langlands.BlochKato.TP.MUL
