module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Deck
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Labels.Duplicate
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.ExtensionSize
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.SizeMore

/-!
# Adding all deck labels to an arithmetic
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith

open scoped Ac


open Cardinal

variable {R S : Arith}

namespace Labels

variable (L : Labels R.G)

theorem card_injective (P : L.dup.G) :
    Function.Injective (L.down.card (P := P)) :=
  L.down.card_injective fun _ _ h => h

set_option backward.isDefEq.respectTransparency.types false in
theorem card_surjective (P : L.dup.G) :
    Function.Surjective (L.down.card (P := P)) := by
  intro c
  rw [← c.span_proj]
  let Y : L.dup.G := ⟨c.sq.hi.obj, L.pick _⟩
  let X : L.dup.C := c.X
  have : IsBundle X := ⟨c.bundle.detectInto⟩
  refine ⟨CardFrame.span X (Y := Y) c.sq.hi.incl c.sq.proj
    c.sq.hi.incl_monic c.sq.proj_epic, ?_⟩
  rw [Map.card_span]
  change CardFrame.span _ (_ ≫ₐ aid _) _ _ _ = _
  simp only [Mor.seq_aid]
  rfl

end Labels

namespace Deck

variable (b : Deck S)

/-- This label type does not really depend on b; b supplies nonemptiness. -/
@[instance_reducible]
def labels : Labels S.G :=
  ⟨CardFrame,b⟩

def deal : Deck b.labels.dup := fun P =>
  (b.labels.card_surjective P P.2).choose

theorem card_deal (P) :
    b.labels.down.card (b.deal P) = P.2 :=
  (b.labels.card_surjective P P.2).choose_spec

@[instance_reducible]
def dealt (a : Deck R) (m : Map R S) : Map R b.labels.dup :=
  b.labels.raise m fun P => m.card (a P)



theorem dealt_down (a : Deck R) (m : Map R S) :
    (b.dealt a m).seq b.labels.down = m :=
  b.labels.raise_down ..

theorem dealt_decked (a : Deck R) (m : Map R S) : (b.dealt a m).Decked a b.deal := by
  intro P
  apply b.labels.card_injective
  rw [← Map.seq_card, card_deal]
  let K (l : Map R S) : Σ Q : S.G, CardFrame Q := ⟨_, l.card (a P)⟩
  have h : K ((b.dealt a m).seq b.labels.down) = K m := congrArg K (b.dealt_down a m)
  exact eq_of_heq (Sigma.mk.inj h).2

end Deck


theorem SizeLE.labels {κ} (h : S.SizeLE κ) (hi : ℵ₀ ≤ κ) (b : Deck S) :
    b.labels.dup.SizeLE κ where
  c := h.c
  g := {
    mor X Y := h.g.mor X.1 Y.1
    obj := smallSigma hi h.g.obj fun P => by
      let f (c : CardFrame P) : Σ X : S.C, Sb (bip (S.η X) P) := ⟨c.X,c.sq.rel⟩
      refine le_trans (mk_le_of_injective (f := f) ?_)
        (smallSigma hi h.c.obj (fun _ => smallSb hi h.g _))
      rintro ⟨X,h,q⟩ ⟨Y,k,r⟩ e
      rcases Sigma.mk.inj e with ⟨e₁,e₂⟩
      cases e₁
      have : q = r := Sq.rel_inj.mp (eq_of_heq e₂)
      subst r
      rfl
  }

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith
