module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Spec.Photo
public import OAI.NumberTheory.Langlands.BlochKato.TP.Spec.Expr

/-!
# Operations in a limit
-/

public section
noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Spec.Photo

open Filter

variable {I : Type} {l : Filter I} {R : I → Type} [∀ i, CommRing (R i)]
    {S : Type} [CommRing S] {P : Photo l R S}

/-- A family of additive operations maps S into itself. -/
@[expose] def Closed (P : Photo l R S) (f : (i : I) → R i →+ R i) : Prop :=
  ∀ x, ∃ y, P.Rep y (fun i => f i (P.rep x i))

theorem Closed.id (f) : (id l R).Closed f := fun _ => ⟨_, rep_id _⟩

namespace Closed

variable {f : (i : I) → R i →+ R i}

private theorem good (h : P.Closed f) {x : S} {a} (hx : P.Rep x a) :
    P.Rep (h x).choose (fun i => f i (a i)) := by
  apply (h x).choose_spec.congr
  filter_upwards [((P.represents_rep x).eq hx).mp rfl] with i hi
  rw [hi]

def op (h : P.Closed f) : S →+ S where
  toFun x := (h x).choose
  map_zero' := ((good h P.zero).eq P.zero).mpr (Eventually.of_forall fun _ => map_zero _)
  map_add' x y :=
    ((good h ((P.represents_rep x).add (P.represents_rep y))).eq
      ((h x).choose_spec.add (h y).choose_spec)).mpr (Eventually.of_forall fun _ => map_add ..)

end Closed

theorem Rep.op {f : (i : I) → R i →+ R i} {x : S} {a} (hx : P.Rep x a)
    (h : P.Closed f) : P.Rep (h.op x) (fun i => f i (a i)) := Closed.good h hx

variable {T σ : Type} {atom : T → S} {atoms : (i : I) → T → R i}

theorem eval_word (ha : ∀ t, P.Rep (atom t) (fun i => atoms i t)) (w : Word T) :
    P.Rep (w.eval atom) (fun i => w.eval (atoms i)) := by
  induction w with
  | atom => exact ha _
  | int => exact P.int _
  | add _ _ ih jh => exact ih.add jh
  | mul _ _ ih jh => exact ih.mul jh

variable {cut : ℝ → S → S} {cuts : (i : I) → ℝ → R i → R i}
    {x : σ → S} {xs : (i : I) → σ → R i}
    (ha : ∀ t, P.Rep (atom t) (fun i => atoms i t))
    (hc : ∀ b {x a}, P.Rep x a → P.Rep (cut b x) (fun i => cuts i b (a i)))
    (hx : ∀ v, P.Rep (x v) (fun i => xs i v))

include ha hc hx

theorem eval_term (t : Term T σ) :
    P.Rep (t.eval cut atom x) (fun i => t.eval (cuts i) (atoms i) (xs i)) := by
  induction t with
  | atom => exact ha _
  | int => exact P.int _
  | var => exact hx _
  | add _ _ ih jh => exact ih.add jh
  | mul _ _ ih jh => exact ih.mul jh
  | cut _ _ ih => exact hc _ ih

theorem numer_term {d} {ds : (i : I) → R i} (hd : P.Rep d ds) (t : Term T σ) :
    P.Rep (t.numer d cut atom x) (fun i => t.numer (ds i) (cuts i) (atoms i) (xs i)) := by
  induction t with
  | atom => exact ha _
  | int => exact hd.mul (P.int _)
  | var => exact hx _
  | add t u ih jh => exact ((hd.pow u.weight).mul ih).add ((hd.pow t.weight).mul jh)
  | mul _ _ ih jh => exact ih.mul jh
  | cut _ _ ih => exact hc _ ih

end OAI.NumberTheory.Langlands.BlochKato.TP.Spec.Photo
