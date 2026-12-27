module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Tilt.Roving
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Canister.Ballast

/-!
# Settlement in Lie coordinates
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Category Limits Subobject
open BSD.SharedCat

namespace BSD.P4.Tilt
open Rec Landing Adic
open Probe P3 Vol Paired Local Parity _root_.CochainComplex CochainComplex _root_.HomologicalComplex HomologicalComplex
open Canister Filling Strict Renewal

variable {P : Probe.{0}} {p : Nat.Primes}
  {H : Pair P.RAb ℤ} {A : PairedSlot p H}
  {r : Radius p} {j : ℕ} {S : ℤ → ℝ}

local notation "Q" => Frac.functor (some (p : ℕ)) (C := P.RAb)
local notation "♭" => CategoryTheory.Functor.map Q

variable {I : Type} [Finite I] {T : P.RAb}
  {n : ℕ} {δ : I → (T ⟶ (down.obj H.complex).homology 1)}
  {credit : ℝ}

/-- Early recovery output; and the price to use after comparison. -/
structure Floatage {R : CochainComplex P.RAb ℤ}
    (m : Well r j A R) (n : ℕ)
    (δ : I → (T ⟶ (down.obj H.complex).homology 1)) (invoice : ℝ)
    (f : (Q).obj (block I T) ⟶ (Q).obj ((flask m.cross).homology 1)) : Prop where
  braced : ∀ i, Braced p ((flask m.cross).homology i)
  sharp : Sharp p (inBlock T) (flask m.cross) f
  pitch (i) :
    p.val ^ n • (♭ (inBlock T i) ≫ f ≫ ♭ (homologyMap (Coffee.puncture m) 1)) = ♭ (δ i)
  charge : Grade p (coho (flask m.cross)) → nu (coho (flask m.cross)) f = invoice

def DepthPrice (t : Canister.Plan r j A) (credit : ℝ) : Prop :=
  ∀ u, Bound.Poly (↑) u →
    ∃ S : ℤ → ℝ, u ≤ S ∧ Bound.Poly (↑) S ∧
      (∀ i k, |k - i| ≤ 2 → S k ≤ 2 * S i) ∧
      ∀ b : Crown r j A S,
        (∀ i, t.e i = 1 → IsNilpotent (show End _ from b.V.blocks.p i - 𝟙 _)) → b.Due credit

variable {D : Type*} [Category D] [Preadditive D]
  {K : Keel P.RAb D p} {R : Stack D} {q : Reactor R}
  {a l : ℝ} {w : Wharf H.complex A.term (q.image K.rev) a l}
  {z : I → (T ⟶ (R.image K.rev).J)}

local notation "R₀" => R.image K.rev
local notation "q₀" => q.image K.rev
local notation "s" => r.cut
local notation "wire" => biproduct.desc (shoe R₀ s z)

variable [P.Saturated] {h : Afloat w r.cut (r.high j) r.q}
  (g : Treasury w z)
  (c : Coffee (r := r) h.mooring (slipper w.ref r.cut))

include g

lemma ready (rdy : Room z c) :
    ∃ u, Roots c u z ∧ Worth p (coho c.S) (♭ (u ≫ c.S.homologyπ 1)) (residuePrice z c) := by
  have ripe : Wired p ((R₀).slot s).sum (aug q₀ s) (w.ref s) c.bark wire c.S
      (fun i => (c.bark i).arrow) :=
    ⟨g.ref_rapid h.lc, (R₀).neg _ (by decide), (close_credit z c g).symm,
      ⟨_, by simpa using c.poly.neg, bark_scale c⟩,
      bark_blank c, aug_nil q₀ s, aug_sq q₀ s,
      fun i => (c.bark i).arrow_mono, fun i => by rw [imageSubobject_mono, mk_arrow],
      bark_square c, (g.spun.shoe s).mono, rdy⟩
  obtain ⟨u, x, y⟩ := ripe.worth p.prop g.braced_block
  exact ⟨u, x.trans (wire_aug ..), y⟩

lemma chalk :
    Clay p (fun i => cokernel (ofLE _ _ (c.bark_le i))) (residuePrice z c - amount w z l) := by
  have m : Near p (money w z s) (plate w.ref s) :=
    ⟨(g.neighbors h.lc).left, g.close_money h.lc⟩
  have m' : Near p (plate w.ref s) (creditPad z c) :=
    ⟨m.right, (close_credit z c g).symm⟩
  rw [← g.amount_eq h.lc, ← neg_sub, sub_eq_add_neg]
  have d := m.delta.trans m'.symm.delta.symm
  exact (d.clay fun i => (m.trans m').at_arrow (.cokernel (ofLE _ _ (money_add z c i)))
    (ofLE_arrow ..)).iso fun i => (credit_change z c i).some

lemma settle
    (eyes : ∀ i, Watched w r (p.val ^ n • z i) (δ i))
    (rdy : Room z c)
    {b : Crown r j A S} (foil : Foil c b) (due : b.Due credit) :
    ∃ f, Floatage h.mooring n δ (amount w z l + credit) f := by
  obtain ⟨u, root, inside⟩ := ready g c rdy
  have disk := foil.kill due
  have cost := foil.quotient (chalk g c)
  have target i := c.target u (inBlock T i) n (δ i) (root.test c i n _ (eyes i))
  have braced := c.braced disk cost.kill (fun i => (inside.grade.braced i).moored)
  have solo := c.solo disk u ⟨inside.base, inside.single⟩

  refine ⟨c.aim u, braced, ⟨solo.1, fun i => (target i).1, fun i hi =>
    (braced i).moored.killed (solo.2 i (by omega))⟩, fun i => (target i).2, fun grade => ?_⟩
  have e := foil.price due (c.reprice u disk inside cost grade)
  linarith only [e]

theorem settlement
    (eyes : ∀ i, Watched w r (p.val ^ n • z i) (δ i))
    {t : Canister.Plan r j A} (good : Recipe t h.mooring (slipper w.ref r.cut))
    (price : DepthPrice t credit) :
    ∃ f, Floatage h.mooring n δ (amount w z l + credit) f := by
  obtain ⟨k, awake⟩ := room z h g
  obtain ⟨c, tall, u, poly, prep⟩ := good k
  obtain ⟨S, h₁, h₂, h₃, pay⟩ := price u poly
  obtain ⟨b, ⟨foil⟩, m⟩ := prep S h₂ h₁ h₃
  exact settle g c eyes (awake _ (tall 1)) foil (pay b fun i hi => ⟨_, m i hi⟩)

end BSD.P4.Tilt

end OAI.NumberTheory.BirchSwinnertonDyer
