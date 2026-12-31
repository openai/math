module

public import OAI.NumberTheory.Langlands.ED.Physical.Flares

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.ED.Physical

open ArithmeticIntersections
open scoped ComplexConjugate

variable {d e f : Type} [Fintype d] [Fintype e] [Fintype f]
variable [Division] {R : Arith} {s : Scalar R}

open Amplify

def Loaded (s : Scalar R) (X : Cargo R d) : Prop := s.Family X.D X.A

variable [Division.Laws] [PencilExtension.{0}]
variable {X : Cargo R d} {Y : Cargo R e} {Z : Cargo R f}

namespace Loaded

lemma both (x : Loaded s X) (y : Loaded s Y) : Loaded s (pair s X Y) :=
  x.prod y

lemma split (x : Loaded s X) (y : Loaded s Y) :
    PolySplit X.rk Y.rk (pair s X Y).rk :=
  x.split_rank y (x.isBox y)

omit [Division.Laws] in
lemma rect (x : Loaded s X) : Rect X.rk := x.isRank.toRect

omit [Division.Laws] in
lemma real (x : Loaded s X) : RealPoly X.rk := x.isRank.real x.upper

lemma assoc (x : Loaded s X) (y : Loaded s Y) (z : Loaded s Z) :
    Relabel (Equiv.sumAssoc d e f)
      (pair s (pair s X Y) Z).rk (pair s X (pair s Y Z)).rk :=
  ((x.both y).both z).compare_rank (x.both (y.both z))
    (((x.prod y).isBox z).assoc (x.isBox (y.prod z))
      (x.isBox y) (y.isBox z) x.effective x.upper y.upper z.upper)

def turn : (d ⊕ e) ⊕ f → e ⊕ d ⊕ f :=
  Equiv.sumAssoc e d f ∘ Sum.map Sum.swap id

lemma rotate (x : Loaded s X) (y : Loaded s Y) (z : Loaded s Z) :
    Relabel turn (pair s (pair s X Y) Z).rk (pair s Y (pair s X Z)).rk := by
  apply ((x.both y).both z).compare_rank (y.both (x.both z))
  have q := ((y.prod x).isBox z).assoc (y.isBox (x.prod z))
    (y.isBox x) (x.isBox z) y.effective y.upper x.upper z.upper
  refine Compares.comp ?_ q
  rw [markMatrix_sum]
  exact Compares.box ((x.isBox y).swap (y.isBox x) x.effective x.upper y.upper)
    Compares.id ((x.prod y).isBox z) ((y.prod x).isBox z) x.effective
    (x.prod y).upper.domain z.upper.domain (y.prod x).upper z.upper

omit [Division] [Division.Laws] [PencilExtension]

lemma ll (a : d → ℂ) :
    rowAct (markMatrix (@turn d e f)) (leftRow (leftRow a)) =
    rightRow (leftRow a) := by
  rw [rowAct_mark_left,rowAct_mark_left]
  exact rowAct_rl a

lemma lr (a : e → ℂ) :
    rowAct (markMatrix (@turn d e f)) (leftRow (rightRow a)) =
    leftRow a := by
  rw [rowAct_mark_left,rowAct_mark_right]
  exact rowAct_inl a

lemma rear (a : f → ℂ) :
    rowAct (markMatrix (@turn d e f)) (rightRow a) =
    rightRow (rightRow a) := by
  rw [rowAct_mark_right]
  exact rowAct_rr a

end Loaded

def cap (T : Torch R d) (r : Trail d) : ℂ :=
  dxy T.b T.a (follow r T.cargo.rk) 0

def field (s : Scalar R) (T : Torch R d) (r : Trail d) (U : Torch R e) : MP (d ⊕ e) :=
  follow (slide leftRow r) (pair s T.cargo U.cargo).rk

def gate (s : Scalar R) (T : Torch R d) (r : Trail d) (U : Torch R e) : ℂ :=
  dxy (leftRow T.b) (rightRow U.b) (dxy (leftRow T.a) (rightRow U.a) (field s T r U)) 0

namespace Loaded
variable {T : Torch R d} {U : Torch R e} {V : Torch R f}
variable (t : Loaded s T.cargo) (u : Loaded s U.cargo) (v : Loaded s V.cargo) (r : Trail d)

include t u

lemma split_field :
    PolySplit (follow r T.cargo.rk) U.cargo.rk (field s T r U) :=
  follow_left (t.split u) r

lemma cap_next :
    cap (snoc s T U) (stitch r T.b U.a) = cap T r * cap U [] + conj (gate s T r U) := by
  change dxy (rightRow U.b) (leftRow T.a)
      (edge (leftRow T.b) (rightRow U.a) (field s T r U)) 0 = _
  have p : Rect (field s T r U) := follow_rect (t.both u).rect _
  have q : RealPoly (field s T r U) := follow_real (t.both u).real _
  rw [splice _ _ _ _ p q,(((t.split_field u r).left _ _).right _ _).zero]
  rfl

private def stock (s : Scalar R) (T : Torch R d) (r : Trail d) (U : Torch R e) (V : Torch R f)
    : MP ((d ⊕ e) ⊕ f) :=
  follow (slide leftRow (slide leftRow r)) (pair s (snoc s T U).cargo V.cargo).rk

include v

private lemma inlet :
    dxy (leftRow (rightRow U.b)) (leftRow (rightRow U.a))
     (dxy (leftRow (leftRow T.b)) (rightRow V.b)
      (dxy (leftRow (leftRow T.a)) (rightRow V.a) (stock s T r U V))) 0 =
    cap U [] * gate s T r V := by
  let M := follow (slide rightRow (slide leftRow r))
    (pair s U.cargo (pair s T.cargo V.cargo)).rk
  have m : Relabel turn (stock s T r U V) M := by
    unfold M stock
    rw [slide_comp,slide_comp]
    exact follow_relabel (t.rotate u v) (fun x => ll x) r
  have s' : PolySplit U.cargo.rk (field s T r V) M :=
    follow_right (u.split (t.both v)) _
  rw [(((m.deriv _ _).deriv _ _).deriv _ _).zero,lr,lr,ll,ll,rear,rear]
  exact (((s'.right _ _).right _ _).left _ _).zero

private lemma outlet :
    dxy (leftRow (rightRow U.b)) (rightRow V.b)
     (dxy (leftRow (leftRow T.a)) (leftRow (leftRow T.b))
      (dxy (leftRow (rightRow U.a)) (rightRow V.a) (stock s T r U V))) 0 =
    conj (cap T r) * gate s U [] V := by
  let M := follow (slide leftRow r) (pair s T.cargo (pair s U.cargo V.cargo)).rk
  have m : Relabel (Equiv.sumAssoc d e f) (stock s T r U V) M := by
    unfold stock
    rw [slide_comp]
    exact follow_relabel (t.assoc u v) (fun x => assoc_ll x) r
  have s' : PolySplit (follow r T.cargo.rk) (field s U [] V) M :=
    follow_left (t.split (u.both v)) r
  rw [(((m.deriv _ _).deriv _ _).deriv _ _).zero,assoc_ll,assoc_ll,
    assoc_lr,assoc_lr,assoc_r,assoc_r,cap,(follow_real t.real r).conj_dxy (star_zero _)]
  exact (((s'.right _ _).left _ _).right _ _).zero

lemma gate_next :
    gate s (snoc s T U) (stitch r T.b U.a) V =
      cap U [] * gate s T r V + conj (cap T r) * gate s U [] V := by
  change dxy (leftRow (rightRow U.b)) (rightRow V.b)
      (dxy (leftRow (leftRow T.a)) (rightRow V.a)
        (edge (leftRow (leftRow T.b)) (leftRow (rightRow U.a)) (stock s T r U V))) 0 = _
  have p : Rect (stock s T r U V) := follow_rect ((t.both u).both v).rect _
  rw [spill _ _ _ _ _ _ p,t.inlet u v,t.outlet u v]

end Loaded

structure Burning (s : Scalar R) (S : Set (Torch R Bool))
    (T : Torch R d) (r : Trail d) : Prop where
  load : Loaded s T.cargo
  openCap : cap T r = T.q.z
  openGate (U) : U ∈ S → gate s T r U = -T.q.w * conj U.q.w

variable {S : Set (Torch R Bool)} (lit : ∀ T ∈ S, Burning s S T [])
include lit

lemma burning {T : Torch R d} {r : Trail d} (g : Relay s S T r) :
    Burning s S T r := by
  induction g with
  | one x => exact lit _ x
  | @more d _ T U r _ u h =>
    have k := lit U u
    refine ⟨h.load.both k.load, ?_, ?_⟩
    · rw [h.load.cap_next k.load,h.openCap,k.openCap,h.openGate U u,
        map_mul,map_neg,starRingEnd_self_apply]
      change _ = U.q.z * T.q.z - U.q.w * conj T.q.w
      ring
    · intro V v
      rw [h.load.gate_next k.load (lit V v).load,
        h.openCap,k.openCap,h.openGate V v,k.openGate V v]
      change _ = -(U.q.z * T.q.w + U.q.w * conj T.q.z) * _
      ring

lemma cycles : Cycles s S := by
  intro d _ T r g
  have h := burning lit g
  have p := follow_real h.load.real r
  rw [edge,Pi.neg_apply,Pi.add_apply,← p.conj_dxy (star_zero _) T.b T.a]
  change -(cap T r + conj (cap T r)) = _
  rw [h.openCap,Complex.add_conj,Label.halo]
  push_cast
  ring

end OAI.NumberTheory.Langlands.ED.Physical
