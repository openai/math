module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Lynx.WhiskersAPI
public import OAI.NumberTheory.Langlands.BlochKato.TP.Lynx.Whiskers.Square.Shift
public import OAI.NumberTheory.Langlands.Tensor.TensorChange
import OAI.NumberTheory.Langlands.Tensor.CalculusChange

/-!
# Pricing a two-site shift

Consider an array transformation g→f with fixed spectator coordinates and
input/output square coordinates, effected by gates at each site indexed by
its input and output labels. Use Play: add all-ones arrays on fresh labels
at x, y in the input, for specifying desired square output labels. After
a padding (copy these local labels to spectators) this is the exact input
for a play with the original output.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Lynx.Whiskers

open Price
open Tensor
open scoped Classical

variable {X : Type} {s : Set X} {p : Tensor.Price X ℚ}
variable {H : Room k s} {x y : s}

def scalar (p : Tensor.Price X ℚ) := p.over toQ.toRingHom

lemma scalar_law (hp : p.Law .trivial) : (scalar p).Law .trivial :=
  hp.over (Tariff.compatible_trivial _)

lemma scalar_eval {I : Type} [Finite I] (F : Format X I) (t : I → k) :
    (scalar p).eval F t = p.eval F (fun i => toQ (t i)) :=
  p.over_eval toQ.toRingHom F t

private abbrev pairAt {I : Type} (x y : s) : Format X (I × I) :=
  (Format.single x.val).prod (.single y.val)

namespace Square

variable (B : Square x y)

def face : Format X B.Pair := (Format.single x.val).prod (.single y.val)

private lemma one (hp : p.Law .trivial) (ne : B.S.Nonempty) :
    (scalar p).eval B.face (fun _ => 1) = 0 := by
  let t : B.S → k := fun _ => 1
  obtain ⟨i, h⟩ := ne
  have ht : t ≠ 0 := fun e => one_ne_zero (congrFun e ⟨i, h⟩)
  have e := (scalar_law hp).prod (.single x.val) (.single y.val) t t
  rw [(scalar_law hp).single, (scalar_law hp).single, Tariff.vec_trivial ht] at e
  simpa [t, face] using e

variable {J : Type}

private def swim (q : B.Pair × J → k)
    (i : (B.Pair × J) × B.Pair × B.Pair) : k :=
  if i.2.1.1 = i.1.1.1 then
    if i.2.2.1 = i.1.1.2 then q ((i.2.1.2, i.2.2.2), i.1.2) else 0
  else 0

private lemma swim_sum (q : B.Pair × J → k) {M : Type} [AddCommGroup M] [Module k M]
    (w : B.Pair → B.Pair → M) (i : B.Pair) (j : J) :
    ∑ u, ∑ v, B.swim q ((i, j), u, v) • w u v =
    ∑ m : B.Pair, q (m, j) • w (i.1, m.1) (i.2, m.2) := by
  simp [Fintype.sum_prod_type, swim, ite_smul]

variable [Finite J]

private lemma swim_price (hp : p.Law .trivial) (ne : B.S.Nonempty)
    (F : Format X J) (q : B.Pair × J → k) :
    (scalar p).eval (B.face.prod F) q =
    (scalar p).eval ((B.face.prod F).prod (pairAt x y)) (B.swim q) := by
  have e := (scalar_law hp).prod (B.face.prod F) B.face q (fun _ => 1)
  rw [B.one hp ne, add_zero] at e
  rw [← e]
  apply (scalar p).eval_pad
    (fun z => ((z.2, z.1.2), (z.2.1, z.1.1.1), (z.2.2, z.1.1.2)))
  · intro z a b
    simp [face, pairAt, imp_and]
    tauto
  · simp [swim]
  · rintro ⟨⟨i, j⟩, u, v⟩ h
    rcases u with ⟨a, b⟩
    rcases v with ⟨c, d⟩
    simp only [swim]
    split
    · subst a
      split
      · subst c
        exact False.elim (h ⟨(((b, d), j), i), rfl⟩)
      · rfl
    · rfl

lemma grid (hp : p.Law .trivial) (play : Play p H x y) (ne : B.S.Nonempty)
    (F : Format X J) (t q : B.Pair × J → k) (g f : H.V)
    (b : B.Pair → (H.S x).R) (a : B.Pair → (H.S y).R)
    (e : ∀ i j, t (i, j) • f =
      ∑ m : B.Pair, q (m, j) • H.act x (b (i.1, m.1)) (H.act y (a (i.2, m.2)) g)) :
    wexp ((scalar p).eval (B.face.prod F) t) * H.h f ≤
    wexp ((scalar p).eval (B.face.prod F) q) * H.h g := by
  rw [B.swim_price hp ne F q, scalar_eval, scalar_eval]
  apply play _ _ _ b a g f
  rintro ⟨i, j⟩
  simp only [ofQ_toQ, e]
  exact (B.swim_sum q (fun u v => H.act x (b u) (H.act y (a v) g)) i j).symm

end Square

end OAI.NumberTheory.Langlands.BlochKato.TP.Lynx.Whiskers
