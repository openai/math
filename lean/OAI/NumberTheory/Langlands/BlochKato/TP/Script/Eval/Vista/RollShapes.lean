module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Script.Eval.Platen.RollBill
public import OAI.NumberTheory.Langlands.BlochKato.TP.Script.Eval.Platen.RollEmpty
public import OAI.NumberTheory.Langlands.BlochKato.TP.Script.Eval.Platen.RollResolve
public import OAI.NumberTheory.Langlands.BlochKato.TP.Script.Eval.Parameters
public import OAI.NumberTheory.Langlands.BlochKato.TP.Script.GD
import OAI.NumberTheory.Langlands.Shape.ShapeBoxBasic

/-!
# Rectangular sampler
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Script.Eval

open ED ED.Code ED.Torsion ArithmeticGeometry.Langlands.Script Generic Sea Platen
open scoped Ac Scalar
variable {C : Ac.{0}} [Abel C] [Tensor C] [Scalar C] [Sea C] [OpenSea C]
  [Measured C] [TensorMeasured C]
variable {d : Type} [Fintype d]
variable [Division] [TorsionData] [TorsionLaws] [Framed.FlatProductLaw]
  [Division.Laws] [Phases] [PhaseLaws] [UnaryLaws]

variable {V P : Type}


variable {J K : Type}

structure Vista (a : Raw C P) (safe : P → Prop) (ok : Lens V → Prop)
    (hue : Param d → Pigment V a.Y) where
  E : Sb a.Y
  inside (w : P) : safe w → a.w w ≤ E
  size : 0 < len C a.Y

variable {a : Raw C P} {safe : P → Prop} {ok : Lens V → Prop}
  {hue : Param d → Pigment V a.Y}

variable [Add P]

namespace Vista

def Ready (v : Vista a safe ok hue) : Prop :=
  ∀ (I : Type) [Finite I] (x y : I → P), (∀ i, safe (x i) ∧ safe (y i) ∧ safe (y i + x i)) →
    ∀ m : ℕ, 0 < m → ∀ ε : ℝ, 0 < ε →
      Stock (fun p =>
        (∀ r, ok r → p.Resolves v.E (fun c => hue c r)) ∧
        ∀ i, p.Focused m (a.w (x i)) (a.w (y i)) (a.w (y i + x i)) ε)

def Wishes (v : Vista a safe ok hue) (s : Shape) {I : Type} (x y : I → s.pos → P)
    (m : ℕ) (ε : ℝ) (p : Platen (Cols d s) (s.eval (fun _ => a.Y))) : Prop :=
  (∀ (j : s.pos) r, ok r →
    p.Resolves (s.box fun _ => v.E)
      (fun c => s.column _ j (hue (axis c j) r))) ∧
  ∀ i, p.Focused m (s.box (a.w ∘ x i)) (s.box (a.w ∘ y i))
    (s.box (a.w ∘ (y i + x i))) ε

lemma Ready.stock {v : Vista a safe ok hue} (h : v.Ready)
    (s : Shape) {I : Type} [Finite I] (x y : I → s.pos → P)
    (hs : ∀ i j, safe (x i j) ∧ safe (y i j) ∧ safe (y i j + x i j))
    (m : ℕ) (hm : 0 < m) (ε : ℝ) (hε : 0 < ε) :
    Stock (v.Wishes s x y m ε) := by
  induction s generalizing ε with
  | one =>
    apply Stock.unit.imp
    refine fun p _ => ⟨fun j => Empty.elim j, fun i => ⟨?_,fun j => Empty.elim j⟩⟩
    rw [Shape.box_one, Shape.box_one, Shape.box_one]
    rw [AF.sub_top,gap_eq,sup_top_eq,sub_self]
    exact mul_nonneg hε.le ((len C).nonneg _)
  | leaf =>
    apply (h I (fun i => x i ()) (fun i => y i ()) (fun i => hs i ()) m hm ε hε).imp
    exact fun _ p => ⟨fun _ => p.1,p.2⟩
  | pair s t ihs iht =>
    obtain ⟨δ,hδ,h'⟩ := rollSmall (s.eval fun _ => a.Y) (t.eval fun _ => a.Y) hε
    apply Stock.duo (ihs (fun i j => x i (.inl j)) (fun i j => y i (.inl j))
        (fun i j => hs i (.inl j)) δ hδ)
      (iht (fun i j => x i (.inr j)) (fun i j => y i (.inr j))
        (fun i j => hs i (.inr j)) δ hδ)
    intro p q hp hq
    refine ⟨fun j r hr => ?_,fun i => Focused.duo p q h' (hp.2 i) (hq.2 i)⟩
    cases j with
    | inl j => exact (hp.1 j r hr).left q
    | inr j => exact (hq.1 j r hr).right p

abbrev stage (a : Raw C P) (M : Menu) := Raw.tensor M.s M.e (fun _ => a)

def gridPal (M : Menu) (hue : Param d → Pigment V a.Y) (c : Param (Cols d M.s)) :
    Pal (Board.Ar V M.α) (stage a M).Y :=
  Board.pal (pigment M.s M.e (fun j => hue (axis c (M.e.symm j))))

omit [Scalar C] [Sea C] [OpenSea C] [Division] [TorsionData] [TorsionLaws]
  [Framed.FlatProductLaw] [Division.Laws] [Phases] [PhaseLaws] [UnaryLaws] in
lemma size_eval {Y : C} (h : 0 < len C Y) (s : Shape) :
    0 < len C (s.eval fun _ => Y) := by
  induction s with
  | one => change 0 < len C (tUnit C); simp
  | leaf => exact h
  | pair s t a b =>
    change 0 < len C ((s.eval fun _ => Y) ⊗ₒ (t.eval fun _ => Y))
    rw [len_tObj]; exact mul_pos a b

open Filter in
lemma Ready.test [TensorScalar C] [AllLengths C] (results : Generic.Results) {v : Vista a safe ok hue}
    (h : v.Ready) (M : Menu) [Fintype J] [Finite K]
    (r : Req (Board.Ar V M.α) J) (fit : r.Fits (fun l => ok l.2))
    (p : J → M.α → P) (u : K → M.α → P)
    (hp : ∀ j b, safe (p j b)) (hu : ∀ k b, safe (u k b))
    (hp' : ∀ k j b, safe (u k b + p j b))
    {l : Ultrafilter (Param (Cols d M.s))} (hl : Uni l)
    (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ c in (l : Filter _), r.Ok (gridPal (a := a) M hue c)
      ((stage a M).w ∘ p) ((stage a M).w ∘ u)
      (fun k j => (stage a M).w (u k + p j)) ε := by
  refine Supplies.ok (E := M.s.box (fun _ => v.E)) results ?_ (size_eval v.size M.s)
    (fun j => Shape.box_mono fun _ => v.inside _ (hp j _))
    (fun k j => Shape.box_mono fun _ => v.inside _ (hp' k j _)) hl ε hε
  intro m hm δ hδ
  apply (h.stock M.s (I := K × J) (fun i => p i.2 ∘ M.e) (fun i => u i.1 ∘ M.e)
    (fun i _ => ⟨hp i.2 _,hu i.1 _,hp' i.1 i.2 _⟩) m hm δ hδ).imp
  intro q hq
  refine ⟨q.resolves_sol _ _ _ ?_,fun k j => hq.2 (k,j)⟩
  rintro ⟨⟨b,r'⟩,_⟩ ht
  have hr' : ok r' := fit _ ht
  have target := hq.1 (M.e.symm b) r' hr'
  simpa only [gridPal,Board.pal,pigment,Equiv.symm_apply_apply] using target

end Vista

end OAI.NumberTheory.Langlands.BlochKato.TP.Script.Eval
