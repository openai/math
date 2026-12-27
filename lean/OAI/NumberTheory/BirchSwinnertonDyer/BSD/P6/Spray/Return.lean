module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Spray.Scint.Sends
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Spray.Kummer
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Spray.Echo

/-!
# Return at a point: ordered traced cup against its edge

Take a Galois edge of a traced, weighted, ordered unit cup.
At a complex point x and a group G acting through turns fixing x,
compare Kummer evaluation with a concrete evaluation
of the edge via a nibble. The formula is on cochains and
gives explicitly the correction 1-cochain.

See `Scint.Sends.returns`. Proof:

* Align the edge with the arithmetic representative given on
  a canopy with Buds for each of the units,
  so that α = cup/weight/trace of those representatives
  and β is a primitive. Thus (twisted) discrepancy gβ−β
  reads the edge and gives a nibble T.
* Evaluating α on a triple v,gv,ghv (v = a vet)
  gives minus this nibble on the second leg gv→ghv,
  up to the coboundary correction from g ↦ β(v,gv).
  Indeed apply dβ = α on that triple (`Edge.bow`).
  This works with turns g,h: discrepancy uses restriction
  to Galois, while v can have arbitrary complex coordinates,
  thanks to the action at Net level.
* Alternatively, evaluating traced cup on the triple,
  one gets exactly Kummer via the Bud roots.

No requirement that x be a rational point,
that the Vista incidence be surjective,
or even that G or v satisfy any continuity hypothesis.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory Function Filter
open BSD.Common BSD.Plate

namespace BSD.P6.Spray
open scoped Analytic

variable {k : Type} [Field k] {B : Vista k}
variable {X Y : QP k} {f : X ⟶ Y} {P : Canopy B Y}
variable {G : Type} [Group G] {r : G →* B.Turn} {x : B.pt Y}
variable {n : ℕ} [NeZero n]

namespace Vet

variable (hx : ∀ g, (r g).on Y x = x)

def fly (g : G) (v : Vet P x) : Vet P x where
  v := (r g).on _ v.v
  eqn := ((r g).on_map P.p _).symm.trans ((congrArg _ v.eqn).trans (hx _))

lemma fly_mul (v : Vet P x) (g h) :
    v.fly hx (g * h) = (v.fly hx h).fly hx g := by
  apply Vet.ext
  simp [fly]

lemma pair_fly (v w : Vet P x) (g) :
    (v.fly hx g).pair (w.fly hx g) = P.turn (r g) (v.pair w) := by
  exact Tuple.pair_eq rfl rfl

lemma fly_sprig (g : G) (v : Vet P x)
    {y z : B.pt X} (h : (r g).on X y = z)
    (ey : B.map f y = x) (ez : B.map f z = x) :
    (r g).on _ (v.sprig ey).v = ((v.fly hx g).sprig ez).v := by
  apply (P.pb f).ext
  · rw [← (P.up f).turn, up_sprig, up_sprig]
    rfl
  · rw [eqn]
    exact ((r g).on_map _ _).symm.trans ((congrArg _ (v.sprig ey).eqn).trans h)

end Vet

open ZMod (stdAddChar)

/-- Roots at a fiber and Kummer values under a group of turns,
with a permutation action on the labels. -/
structure Chime (n : ℕ) [NeZero n] (a : X ⟶ QP.gm k)
    (r : G →* B.Turn) {I : Type} (y : I → B.pt X) (σ : G → I → I) where
  root (i : I) : ℂ
  pow (i) : root i ^ n = gmVal B.emb (B.map a (y i))
  tag (g : G) (i : I) : ZMod n
  std (g i) : stdAddChar (tag g i) =
    (r g).ring (root (σ g⁻¹ i)) / root i

variable {a b : X ⟶ QP.gm k}
variable [CharZero k]

/-- Witness on one canopy. For every vet over a base point
and every group of turns fixing the point we have a formula
for evaluation of the edge from Kummer values on the fiber.

* T_g hears e(g); it can be used even on two lifts not
  in the same connected component;
* the 1-cochain correction is a function of just the vet
  reached by the turn.
-/
def Returns (P : Canopy B Y) (f : X ⟶ Y) (a b : X ⟶ QP.gm k)
    (χ : B.pt X → ZMod n) (τ : GalAbs k →* ZMod n)
    (e : GalAbs k → Y.B B.emb (ZMod n)) : Prop :=
  ∃ T : GalAbs k → Nibble B P.p (ZMod n), T 1 = 0 ∧ (∀ g, P.Hears (T g) (e g)) ∧
  ∀ {G : Type} [Group G] (r : G →* B.Turn)
    {x : B.pt Y} (hx : ∀ g, (r g).on Y x = x) (v : Vet P x)
    {I : Type} {y : I → B.pt X} {σ : G → I → I},
    Vet.Labels B f x y → (∀ g i, (r g).on X (y i) = y (σ g i)) →
    ∃ (u : Chime n a r y σ) (w : Chime n b r y σ) (β : Vet P x → ZMod n),
      β v = 0 ∧ ∀ g h,
        ∑ᶠ i, u.tag g i * cycTw k n (r g).res * w.tag h (σ g⁻¹ i) * χ (y i) =
          -((v.fly hx g).echo (v.fly hx (g*h)) (T (r g).res)) +
            (τ (r g).res * β (v.fly hx h) - β (v.fly hx (g*h)) + β (v.fly hx g))

namespace Bud

variable (hx : ∀ g, (r g).on Y x = x)
  {I : Type} {y : I → B.pt X} {σ : G → I → I}
  (hy : Vet.Labels B f x y)
  (hσ : ∀ g i, (r g).on X (y i) = y (σ g i))
  (A : Bud (P.base f) n a)

include hσ

omit [NeZero n] [CharZero k] in
private lemma sap_fly (v : Vet P x) (g : G) (i : I) :
    A.sap ((v.fly hx g).sprig (hy.eqn i)) =
      (r g).ring (A.sap (v.sprig (hy.eqn (σ g⁻¹ i)))) := by
  have h : (r g).on X (y (σ g⁻¹ i)) = y i := by
    rw [← hσ, map_inv, Vista.Turn.on_inv]
  unfold sap
  rw [← A.eqv, Vet.fly_sprig hx g v h _ (hy.eqn i)]

private def chime (v : Vet P x) : Chime n a r y σ where
  root i := A.sap (v.sprig (hy.eqn i))
  pow i := A.pow_sap _
  tag g i := (v.sprig (hy.eqn i)).V₁ A.stroke ((v.fly hx g).sprig (hy.eqn i))
  std g i := by rw [V₁, sap_fly hx hy hσ]

private lemma shifted (v : Vet P x) (g h : G) (i : I) :
    ((v.fly hx g).sprig (hy.eqn i)).V₁ A.stroke
      ((v.fly hx (g*h)).sprig (hy.eqn i)) =
      cycTw k n (r g).res * (chime hx hy hσ A v).tag h (σ g⁻¹ i) := by
  apply ZMod.injective_stdAddChar
  rw [← Vista.Turn.ring_stdAddChar, Vet.fly_mul]
  simp only [chime, V₁]
  rw [map_div₀, sap_fly hx hy hσ _ _ g, sap_fly hx hy hσ _ v g]

end Bud

namespace Scint

omit [CharZero k] in
private lemma Edge.bow {A : Type} [CommRing A]
    {c : Scint B Y A} {e} {α β : P.net A}
    (he : c.Edge P α β e) (hc : c.deg = 2) :
    ∃ T : GalAbs k → Nibble B P.p A,
      T 1 = 0 ∧ (∀ g, P.Hears (T g) (e g)) ∧
      ∀ {G : Type} [Group G] (r : G →* B.Turn)
        {x : B.pt Y} (hx : ∀ g, (r g).on Y x = x) (v : Vet P x) (g h),
        v.V₂ α (v.fly hx g) (v.fly hx (g*h)) =
          -((v.fly hx g).echo (v.fly hx (g*h)) (T (r g).res)) +
            (c.tw (r g).res * v.V₁ β (v.fly hx h)
              - v.V₁ β (v.fly hx (g*h)) + v.V₁ β (v.fly hx g)) := by
  refine ⟨fun g ↦ Nibble.ofCycle _ (he.reads g).cycle, ?_, ?_, ?_⟩
  · ext
    change Net.val (c.tw 1 • P.act A 1 β - β) _ _ = 0
    rw [map_one, P.act_one, one_smul, sub_self, Net.val_zero]
  · have d : (P.net A).Deg 1 β := he.deg.cast (by rw [hc]; rfl)
    exact fun g x v w p ↦ (he.reads g).at_loop
      ((((P.act A g).graded d).smul _).sub d) (.mk p) v.eqn w.eqn
  intro G _ r x hx v g h
  rw [Vet.echo_ofCycle, ← he.db, Vet.V₂_d]
  simp only [Vet.V₁, Vet.fly_mul, Net.val_sub, Net.val_smul, v.pair_fly, P.val_act_turn]
  ring

theorem Sends.returns {d : Scint B X (ZMod n)} {χ}
    {hf : f.IsEtCover} {e}
    (hs : ((kum B n a * kum B n b * d).tr hf).Sends e)
    (hχ : d.Ink χ) :
    ∀ᶠ P : Canopy B Y in atTop, Returns P f a b χ
      (cycTw k n * cycTw k n * d.tw) e := by
  let c := (kum B n a * kum B n b * d).tr hf
  have dt : c.deg = 2 := by simp [c, hχ.deg]
  have tw : c.tw = cycTw k n * cycTw k n * d.tw := by simp [c]
  rw [← tw]
  obtain ⟨Q, ⟨A⟩, ⟨D⟩⟩ := ((Canopy.tendsto_base (B := B) hf).eventually
    ((Bud.eventually_nonempty B n a).and (Bud.eventually_nonempty B n b))).exists
  let α := Q.trace hf _ (Net.cup _ _ (Net.cup _ _ A.stroke D.stroke)
      (Net.dye _ χ hχ.steady))
  have m : c.Mark Q α :=
    ((A.mark.mul D.mark).mul (hχ.mark _)).tr hf
  filter_upwards [Q.eventually_to, hs.align m] with P u h
  obtain ⟨l⟩ := u
  obtain ⟨β, edge⟩ := h l
  obtain ⟨T, ht, hears, bow⟩ := edge.bow dt
  refine ⟨T, ht, hears, ?_⟩
  intro G _ r x hx v I y σ hy hσ
  let w : Vet Q x := v.send l
  have pull (a b : Vet P x) :
      v.V₂ (l.pull _ α) a b = w.V₂ α (a.send l) (b.send l) := by
    rw [Vet.V₂, Canopy.Lift.pull, Net.val_pull]
    exact congrArg _ ((Tuple.triple_eq rfl rfl rfl).symm)
  refine ⟨Bud.chime hx hy hσ A w, Bud.chime hx hy hσ D w, v.V₁ β, ?_, ?_⟩
  · have d : v.V₁ β v = v.V₂ ((P.net _).d β) v v := by
      rw [Vet.V₂_d, sub_self, zero_add]
    rw [d, edge.db, pull]
    change w.V₂ α w w = _
    unfold α
    rw [Vet.V₂_trace hy]
    refine finsum_eq_zero_of_forall_eq_zero fun i ↦ ?_
    have t : (w.sprig (hy.eqn i)).V₁ A.stroke (w.sprig (hy.eqn i)) = 0 := by
      rw [Vet.V₁, Bud.stroke, Nibble.val_stroke]
      exact Nibble.self ..
    rw [Vet.V₂_cup_dye, Vet.V₂_cup _ _ _ _ _ A.deg, t, zero_mul, zero_mul]
  · intro g h
    have swap j : (v.fly hx j).send l = w.fly hx j :=
      Vet.ext (l.turn ..).symm
    rw [← bow, pull, swap, swap]
    unfold α
    rw [Vet.V₂_trace hy]
    refine finsum_congr fun i ↦ ?_
    rw [Vet.V₂_cup_dye, Vet.V₂_cup _ _ _ _ _ A.deg,
      Bud.shifted hx hy hσ D, ← mul_assoc]
    rfl

theorem Sends.returns_one {hf : f.IsEtCover} {e}
    (hs : ((kum B n a * kum B n b).tr hf).Sends e) :
    ∀ᶠ P : Canopy B Y in atTop, Returns P f a b (fun _ ↦ 1)
      (cycTw k n * cycTw k n) e := by
  simpa using Sends.returns (hf := hf) (e := e) (a := a) (b := b)
    (by simpa) ink_one

end Scint
end BSD.P6.Spray

end OAI.NumberTheory.BirchSwinnertonDyer
