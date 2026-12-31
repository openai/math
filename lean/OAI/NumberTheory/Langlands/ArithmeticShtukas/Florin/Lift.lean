module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Mitten.Ward
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Cart.Twins
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Cart.Enamel.Pearl
import OAI.NumberTheory.Langlands.LatticeModifications.Supply.FareChit

/-!
# Issuer compatibility on layout enlargement

We need literal equality of carriers and the enamel comparison of
the resulting moves. The lemma `twinned` works both for bare inks,
where the issuer coin comes from a currency, and paid inks,
where it comes from a cabinet.
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Florin
open LatticeModifications Supply Mitten Cart
open scoped Ac

section
variable {b : Bench} {R R' : Graded b.N PIT.Grade}

private lemma tw_post
    {W : Type} (X : W → b.N) (coin : ∀ w, Spigot (X w)) {B A : Tokens} {w w'}
    (u : Mor (X w) (R.v (deg A))) (v : Mor (X w') (R'.v (deg A)))
    (e : w = w') (sub : A ⊆ B)
    (same : R.v (deg A) = R'.v (deg A) → ArrowEq u v) :
    (twins R R' B).MoverMate (A := A) ((coin w).post u) (fun _ => (coin w').post v) := by
  subst e
  refine ⟨rfl, ?_⟩
  intro k
  have z := Housed.deg sub
  have ee := k.obj z
  refine Or.inr ⟨z, ee, ?_⟩
  have h {Y Z : b.N} {u : Mor (X w) Y} {v : Mor (X w) Z} (h : ArrowEq u v) :
      ArrowEq
        (b.F.map (((coin w).post u).val ≫ₐ (tBraid ..).hom))
        (b.F.map (((coin w).post v).val ≫ₐ (tBraid ..).hom)) := by
    cases h; exact .rfl
  exact h (same ee)

end

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F} {B : Backdrop}
  {g : Foundry B S} {s : Script} {x : Costume g.costumer s} {a a' : s.Record}

private lemma bill_rule
    {N : Ac.{0}} {X X' Y Y' Z Z' : N}
    {u : Mor X Y} {v : Mor X' Y'} (h : ArrowEq u v) (e : Z = Z') :
    open scoped Classical in
      ArrowEq (if d : Y = Z then castArrow rfl d u else 0)
              (if d : Y' = Z' then castArrow rfl d v else 0) := by
  cases h; cases e; exact .rfl

/-- If address-compatible spigots are posted in the two records, we have
the move compatibility on the chip words of the smaller kit. -/
lemma twinned (ready : x.Ready) (ha : a.Sound) (ha' : a'.Sound) (inc : a'.Enlarges a)
    {A} (sub : A ⊆ a.tray.kit.tokens) (p : A.Plain)
    (coin : ∀ w, Spigot (purchaseWire g x.wire w)) :
    (twins (x.gear a) (x.gear a') a.tray.kit.tokens).MoverMate (A := A)
      ((coin (Mitten.Addr a.tray A)).post (x.bill a A))
      (fun _ => (coin (Mitten.Addr a'.tray A)).post (x.bill a' A)) := by
  have eq : a.tray.base A = a'.tray.base A := (p.base _).trans (p.base _).symm
  have n := ha.names
  have n' := ha'.names
  have bsub := n.base_sub sub
  refine tw_post _ coin _ _ ?_ sub (fun e => ?_)
  · unfold Mitten.Addr
    rw [← eq]
    apply Finset.image_congr
    rintro b hb
    rcases (Tray.of_badge (bsub hb)).1 with ⟨_, h, w⟩
    unfold Tray.badgeZoom Tray.zoom
    dsimp only
    rw [← w, n.lookup h, n'.lookup (inc.sub h)]
  · unfold Costume.bill Dust.Chart.bill
    apply bill_rule _ e
    change ArrowEq ((x.chart a).π (a.tray.base A)) ((x.chart a').π (a'.tray.base A))
    rw [← eq]
    exact ((ready.agrees ha ha' inc).base bsub).down

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Florin
