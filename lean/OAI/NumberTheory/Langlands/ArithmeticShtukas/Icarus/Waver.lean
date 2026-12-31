module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Icarus.Stripe
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Icarus.Ribbon
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Icarus.Hinge

/-!
# Transport ribbon and stripe along a hinge
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Icarus

open Filter LatticeModifications
open scoped Ac

open Supply PIT
variable {K : Ac.{0}} [Tensor K] {E : Costumer K}

/-! Commutation rules. -/

section
variable {J : Type} {U : UFrame J} {S : WireSys K} {R : J → WireSys K}
variable {θ : S.Junction R} (v : θ.Valid U)
include v
variable {X Y : K} {p : S.pred X} {q : ∀ j, (R j).pred X}

lemma zooms (z : Zoom X Y) (h : θ.rel p q) :
    θ.rel (z.eval S p) (fun j => z.eval (R j) (q j)) := by
  induction z with
  | same => simpa only [Zoom.eval]
  | map f => simpa only [Zoom.eval] using v.map f h
  | cyl w => simpa only [Zoom.eval] using v.cyl w h
  | thru _ _ ih₁ ih₂ => simpa only [Zoom.chain] using ih₂ (ih₁ h)

lemma ribbands {T : Tray} {u t : Bead K} (l : Lapel K)
    {p : S.pred (load E T u t)} {q}
    (h : θ.rel p q) :
    θ.rel (l.ribbon E T u t S p) (fun j => l.ribbon E T u t (R j) (q j)) := by
  classical
  unfold Lapel.ribbon
  generalize (Finset.univ : Finset l.ids) = a
  induction a using Finset.induction with
  | empty => simp only [Finset.sup_empty]; exact v.bot
  | @insert y _ _ ih =>
    simp only [Finset.sup_insert]
    exact v.sup (v.map _ (zooms v _ h)) ih

lemma lcyls (Y) (h : θ.rel p q) :
    θ.rel (S.ten.lcyl Y p) (fun j => (R j).ten.lcyl Y (q j)) := by
  unfold TensorPP.lcyl
  exact v.map _ (v.cyl _ h)

lemma stripes {T : Tray} (P : Pattern K)
    {p : ∀ g, S.pred ((sky E T).v g)}
    {q : ∀ j g, (R j).pred ((sky E T).v g)}
    (h : ∀ g, θ.rel (p g) (fun j => q j g)) :
    θ.rel (stripe E T P S p) (fun j => stripe E T P (R j) (q j)) := by
  classical
  unfold stripe bundle
  generalize (Finset.univ : Finset P.idx) = a
  induction a using Finset.induction with
  | empty => simp only [Finset.inf_empty]; exact v.top
  | @insert y _ _ ih =>
    simp only [Finset.inf_insert]
    exact v.inf (v.pre _ (lcyls v _ (h _))) ih
end

variable {I J : Type} {U : UFrame I} {V : UFrame J} {b : U.Branch V}
variable {S : I → WireSys K} {R : J → WireSys K} {T : I → Tray}

namespace Hinge

variable {k : Hinge b S R}

lemma ribbon {u t : I → Bead K} (l : I → Lapel K)
    {p q} (h : k.Lifts (fun i => load E (T i) (u i) (t i)) p q) :
    k.Lifts _
      (fun i => (l i).ribbon E (T i) (u i) (t i) (S i) (p i))
      (fun j => (l (b.base j)).ribbon E (T _) (u _) (t _) (R j) (q j)) := by
  refine Plays.lifts (q := fun i j e =>
    (l i).ribbon E (T i) (u i) (t i) (R j)
      (localize b (fun i j => (R j).pred (load E (T i) (u i) (t i))) q i j e))
    ?_ (Eventually.of_forall fun _ => rfl)
  filter_upwards [k.valid,h] with i v a
  exact ribbands (Focus.valid _ v) _ a

/-- To have all the opportunities for a local play, it's enough
that a play always works on arbitrarily chosen inputs. -/
private lemma availability {α : Type} [Nonempty α] {P : I → α → Prop}
    (h : ∀ g : I → α, ∀ᶠ i in U.f, P i (g i)) :
    ∀ᶠ i in U.f, ∀ g, P i g := by
  filter_upwards [h (fun i => Classical.epsilon (fun g => ¬P i g))] with i hi g
  by_contra n
  exact Classical.epsilon_spec (p := fun g => ¬P i g) ⟨g,n⟩ hi

lemma striped (P : I → Pattern K)
    {p : ∀ i g, (S i).pred ((sky E (T i)).v g)}
    {q : ∀ j g, (R j).pred ((sky E (T (b.base j))).v g)}
    (h : ∀ g : I → Grade, k.Lifts (fun i => (sky E (T i)).v (g i))
      (fun i => p i (g i)) (fun j => q j (g (b.base j)))) :
    k.Lifts _ (fun i => stripe E (T i) (P i) (S i) (p i))
      (fun j => stripe E (T _) (P (b.base j)) (R j) (q j)) := by
  let f := localize b (fun i j => ∀ g, (R j).pred ((sky E (T i)).v g)) q
  have ha : ∀ᶠ i in U.f, ∀ g, (k.focused i).rel (p i g) (fun j => over f i j g) :=
    availability (fun g => (h g).plays (q := fun i j e => f i j e (g i))
      (Eventually.of_forall fun _ => rfl))
  refine Plays.lifts (q := fun i j e => stripe E (T i) (P i) _ (f i j e))
    ?_ (Eventually.of_forall fun _ => rfl)
  filter_upwards [k.valid,ha] with i v a
  exact stripes (Focus.valid _ v) _ (q := over f i) a

end Hinge

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Icarus
