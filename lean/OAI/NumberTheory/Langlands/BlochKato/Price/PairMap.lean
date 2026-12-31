module

public import OAI.NumberTheory.Langlands.BlochKato.Price.VenueSite
public import OAI.NumberTheory.Langlands.BlochKato.Price.Room
public import OAI.NumberTheory.Langlands.BlochKato.Price.Opposite
public import OAI.NumberTheory.Langlands.TensorFunctorComposition
public import OAI.NumberTheory.Langlands.AcBasic

/-! # Two-slot action -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.BlochKato.Price

open scoped Ac NNReal
variable {O : Type} [CommRing O]

variable {K I : Type} [CommRing K] [Algebra O K] {s : Set I}

theorem VLinear.seq {C D E : Venue O} {F : TFun C D} {G : TFun D E}
    (l : VLinear F) (m : VLinear G) : VLinear (F.seq G) :=
  fun _ _ a f => (congrArg G.map (l a f)).trans (m a _)

open scoped Classical

namespace Pre
variable (P : Pre O K s)

abbrev venue (i : s) := (P.S i).venue (P.frame i)

/-- Action at i and j (j first). -/
def gate (i j : s) (a : (P.S i).R) (b : (P.S j).R) : Module.End K P.V :=
  P.act i a * P.act j b

lemma gate_apply (i j a b x) : P.gate i j a b x = P.act i a (P.act j b x) := rfl

lemma gate_t (i j a b c d x y) :
    P.gate i j ((P.S i).t a c) ((P.S j).t b d) (P.t x y) =
    P.t (P.gate i j a b x) (P.gate i j c d y) := by
  rw [gate_apply, gate_apply, gate_apply, P.valid.nat, P.valid.nat]

abbrev Local (i j : s) := P.Lives {i.val, j.val}

lemma local_on {i j x} (hx : P.Local i j x) :
    P.toBase.On ↑({i, j} : Finset s) x := by
  intro n hn
  apply hx n
  simpa [Set.mem_preimage, ← Subtype.ext_iff] using hn

variable {i j : s} (d : i ≠ j)
include d

lemma gate_swap (a b) : P.gate i j a b = P.gate j i b a := P.commute d a b

lemma gate_mul (a b c e x) :
    P.gate i j a b (P.gate i j c e x) = P.gate i j (a*c) (b*e) x := by
  unfold gate
  rw [← Module.End.mul_apply, mul_assoc, ← mul_assoc (P.act j b),
    (P.commute d.symm _ _).eq, P.law, P.law, mul_assoc, mul_assoc]

lemma op_gate (a) :
    P.toBase.op {i, j} a = P.gate i j (a i) (a j) := by
  unfold Base.op
  rw [Finset.noncommProd_insert_of_notMem _ _ _ _ (by simpa using d),
    Finset.noncommProd_singleton]
  rfl

lemma two (p : (P.S i).R) (q : (P.S j).R) :
    ∃ a : P.toBase.Maps, a i = p ∧ a j = q :=
  ⟨Function.update (Function.update (fun _ => 0) j q) i p, by simp, by simp [d.symm]⟩

lemma gate_left (p q) {x} (hx : P.Local i j x) :
    P.gate i j ((P.S i).L p) ((P.S j).L q) (P.t P.u x) = P.gate i j p q x := by
  obtain ⟨a, rfl, rfl⟩ := P.two d p q
  simpa only [P.op_gate d] using P.valid.left _ a (P.local_on hx)

end Pre

lemma Charge.h_gate_le {P : Pre O K s} (q : Charge P) (i j a b x) :
    q.h (P.gate i j a b x) ≤ q.h x :=
  (q.act ..).trans (q.act ..)

variable {C : Ac} [Tensor C]

/-- Coupons indexed by arrows. B is at input i, A at output j. -/
structure PairMap (P : Pre O K s) (i j : s)
    (B : TFun C.op (P.venue i)) (A : TFun C (P.venue j)) where
  ne : i ≠ j
  val {X Y : C} : Mor X Y →+ P.V
  lives {X Y} (f : Mor X Y) : P.Local i j (val f)
  pre {X Y Z} (f : Mor X Y) (g : Mor Y Z) :
    val (f ≫ₐ g) = P.act i (stamp (B.map f.op)) (val g)
  post {X Y Z} (f : Mor X Y) (g : Mor Y Z) :
    val (f ≫ₐ g) = P.act j (stamp (A.map g)) (val f)
  tensor {X Y X' Y'} (f : Mor X Y) (g : Mor X' Y') :
    val (f ⊗ₐ g) =
      P.gate i j (stamp (B.mul X.op X'.op).hom) (stamp (A.mul Y Y').hom)
        (P.t (val f) (val g))
  unit :
    val (aid (tUnit C)) = P.gate i j (stamp B.unit.hom) (stamp A.unit.hom) P.u

namespace PairMap
variable {P : Pre O K s} {i j : s}
  {B : TFun C.op (P.venue i)} {A : TFun C (P.venue j)}
  (m : PairMap P i j B A)
variable {X Y Z W : C}

theorem around (a : Mor X Y) (f : Mor Y Z) (b : Mor Z W) :
    m.val (a ≫ₐ f ≫ₐ b) =
      P.gate i j (stamp (B.map a.op)) (stamp (A.map b)) (m.val f) := by
  rw [m.pre, m.post f b]; rfl

theorem input (f : Mor X Y) :
    P.act i (spot (B X.op)) (m.val f) = m.val f := by
  have h := m.pre (aid X) f
  rw [Mor.aid_seq, Mor.op_aid, AF.map_aid] at h
  exact h.symm

theorem output (f : Mor X Y) :
    P.act j (spot (A Y)) (m.val f) = m.val f := by
  have h := m.post f (aid Y)
  rw [Mor.seq_aid, AF.map_aid] at h
  exact h.symm

theorem fit (f : Mor X Y) :
    P.gate i j (spot (B X.op)) (spot (A Y)) (m.val f) = m.val f := by
  rw [P.gate_apply, m.output, m.input]

def before {D : Ac} [Tensor D] (F : TFun D C) :
    PairMap P i j (F.op.seq B) (F.seq A) where
  ne := m.ne
  val := m.val.comp (F.mapHom ..)
  lives f := m.lives (F.map f)
  pre f g := (congrArg m.val (F.map_seq f g)).trans (m.pre _ _)
  post f g := (congrArg m.val (F.map_seq f g)).trans (m.post _ _)
  tensor f g := by
    change m.val (F.map _) = _
    rw [show F.map (f ⊗ₐ g) = (F.mul _ _).inv ≫ₐ
        F.map f ⊗ₐ F.map g ≫ₐ (F.mul _ _).hom by
      rw [F.mul_nat, IsoA.inv_hom_seq]]
    rw [around, m.tensor, P.gate_mul m.ne]
    rfl
  unit := by
    change m.val (F.map _) = _
    rw [show F.map (aid _) = F.unit.inv ≫ₐ aid _ ≫ₐ F.unit.hom by
      rw [Mor.aid_seq, IsoA.inv_hom, AF.map_aid]]
    rw [around, m.unit, P.gate_mul m.ne]
    rfl

@[simp] theorem val_before {D : Ac} [Tensor D] (F : TFun D C)
    {X Y : D} (f : Mor X Y) :
    (m.before F).val f = m.val (F.map f) := rfl

end PairMap

theorem PairMap.scale {V : Venue O} {P : Pre O K s} {i j : s}
    {B : TFun V.ac.op (P.venue i)} {A : TFun V (P.venue j)}
    (m : PairMap P i j B A) (l : VLinear A) {X Y} (a) (f : Mor X Y) :
    m.val (V.scale a f) = algebraMap O K a • m.val f := by
  rw [show V.scale a f = f ≫ₐ V.scale a (aid Y) by rw [V.seq_scale, Mor.seq_aid]]
  rw [m.post, l _ _, AF.map_aid, stamp_scale, stamp_aid, LinearMap.map_smulₛₗ,
    LinearMap.smul_apply, m.output]

end OAI.NumberTheory.Langlands.BlochKato.Price
