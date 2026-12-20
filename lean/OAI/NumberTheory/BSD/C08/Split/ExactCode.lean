module

public import OAI.NumberTheory.BSD.C08.Split.GadgetGap
public import OAI.NumberTheory.BSD.C08.Split.EdgeTest
import OAI.NumberTheory.BSD.C08.Slot.CoreProof
import OAI.NumberTheory.BSD.C08.Split.Feed
import OAI.NumberTheory.BSD.Cat.Grid.CutFlat
import OAI.NumberTheory.BSD.Cat.Wire
public import OAI.NumberTheory.BSD.Cat.Diag
import OAI.NumberTheory.BSD.C08.Split.Fit
import OAI.NumberTheory.BSD.C08.Slot.Pair
import OAI.NumberTheory.BSD.C08.Slot.PairAction
import OAI.NumberTheory.BSD.Cat.Mat.Scalars
import OAI.NumberTheory.HeckeWeil.AR.GapSum

noncomputable section
namespace OAI.NumberTheory.BSD.C08.Split
open ShaFiniteness ShaFiniteness.Stage ShaFiniteness.Stage.Obj HeckeWeil.AR

variable {C : Stage} [C.Tensor] {A X T : C.Obj}

@[expose] public section

def second (A X : C.Obj) : Slot (A ⊗ₒ X) ((A ⊗ₒ X) ⊗ₒ X) :=
  (Slot.left A X).tens (Slot.id X)

/-- Two operators sharing just A commute. -/
def TwoBlock (f : (A ⊗ₒ X).End) : Prop :=
  Commute ((Slot.left _ X).end f) ((second A X).end f)

variable [C.Full] {K : Type} [Group K] [MetricSpace K] {L N : ℕ}

/-- The slot of T at each vertex. -/
def atVertex (A : C.Obj) (u : Slot T X) : Slot T (A ⊗ₒ X) :=
  (Slot.right A X).comp u

/-- Finite measurement on the edge, with pairwise inter-edge commutation
and value matching (up to Prokhorov error) with the target. -/
structure Detector (t : Target T L K) (A : C.Obj) (u : Slot T X) (d : Fin N → K) (ε : ℝ) where
  p : Option (Quad N) → (Quad.space A X).End
  diag : Diag p
  commute : ∀ {Z : C.Obj} {ι κ : Type} (s : TestSlots (A ⊗ₒ X) X Z ι κ)
      (i j : ι) (k : κ) (i' j' : ι) (k' : κ) (h : i ≠ j) (h' : i' ≠ j'), k ≠ k' →
      ∀ a b, Commute ((s.edge i j k h).end (p a)) ((s.edge i' j' k' h').end (p b))
  close : ∀ J : Set (Fin L),
    gap (((Slot.left _ X).comp ((atVertex A u).tens (atVertex A u))).cut (t.event J))
      (⨆ i : Quad N, ⨆ (_ : ∃ l ∈ J, dist (t.val l) (i.value d) < ε),
        (p (some i)).range) ≤ ε

end

variable [C.Full] [C.TensorVol] [C.TensorFlat]
variable {f : (A ⊗ₒ X).End}

namespace Detector

set_option linter.unusedSectionVars false

section Places
variable {Z : C.Obj} {ι κ : Type} {s : TestSlots (A ⊗ₒ X) X Z ι κ}

/-- An occurrence at vertex i, either the internal one or using the
edge spectator k. -/
private inductive Here (s : TestSlots (A ⊗ₒ X) X Z ι κ) (i : ι) (k : κ) :
    Slot (A ⊗ₒ X) Z → Prop where
  | diag : Here s i k (s.v i)
  | ext (p : Slot (A ⊗ₒ X) Z)
      (left : p.comp (Slot.left A X) = (s.v i).comp (Slot.left A X))
      (right : p.comp (Slot.right A X) = s.w k) :
      Here s i k p

variable {i j : ι} {k l : κ} {p q : Slot (A ⊗ₒ X) Z}

private theorem Here.left (h : Here s i k p) :
    p.comp (Slot.left A X) = (s.v i).comp (Slot.left A X) := by
  cases h with
  | diag => rfl
  | ext => assumption

private theorem Here.supported (h : Here s i k p) :
    Slot.Supported (Slot.sum s.v s.w) {.inl i, .inr k} p := by
  cases h with
  | diag => exact (s.supported_v i).mono (by simp)
  | ext _ hl hr =>
    have hs₁ := (s.supported_v i).pre (Slot.left A X)
    have hs₂ := s.supported_w k
    have a := s.joint hs₁ hs₂ (by simp)
    have hp : p = ((s.v i).comp (Slot.left A X)).pair (s.w k) a := by
      apply Slot.ext_lr <;> simp [hl, hr]
    rw [hp]
    simpa only [Set.singleton_union] using hs₁.pair hs₂ (by simp) a

private theorem commute_ext (hf : TwoBlock f) (hp : Here s i k p) (hne : k ≠ l)
    (hl : q.comp (Slot.left A X) = (s.v i).comp (Slot.left A X))
    (hr : q.comp (Slot.right A X) = s.w l) :
    Commute (p.end f) (q.end f) := by
  obtain ⟨r, hr₁, hr₂⟩ := s.joint hp.supported (s.supported_w l) (by simp [Ne.symm hne])
  have e : r.comp (second A X) = q := by
    apply Slot.ext_lr
    · simpa [second, hl, ← hr₁] using hp.left
    · simp [second, hr₂, hr]
  rw [← hr₁, ← e, Slot.comp_end, Slot.comp_end]
  exact Commute.map hf _

private theorem commute_here (hf : TwoBlock f) (hp : Here s i k p) (hq : Here s j l q)
    (hne : k ≠ l) : Commute (p.end f) (q.end f) := by
  by_cases h : i = j
  · subst j
    cases hq with
    | ext _ hl hr => exact commute_ext hf hp hne hl hr
    | diag =>
      cases hp with
      | diag => exact Commute.refl _
      | ext _ hl hr => exact (commute_ext hf .diag hne.symm hl hr).symm
  · exact (s.joint hp.supported hq.supported (by simp; grind)).commute f f

end Places

variable {K : Type} [Group K] [MetricSpace K] {N L : ℕ}

open Spectral

private def op (N : ℕ) (f : (A ⊗ₒ X).End) : (Quad.space A X).End :=
  pair N (pair N (pair N ((Quad.one A X).end f) ((Quad.two A X).end f))
    ((Quad.three A X).end f)) ((Quad.four A X).end f)

section
variable {Z : C.Obj} {ι κ : Type} (s : TestSlots (A ⊗ₒ X) X Z ι κ)

private theorem commute_op_aux (N : ℕ) (i j : ι) (k : κ) (h : i ≠ j)
    (g : Z.End)
    (hg : ∀ i p, Here s i k p → Commute g (p.end f)) :
    Commute g ((s.edge i j k h).end (op N f)) := by
  simp only [op, map_pair, ← Slot.comp_end]
  refine commute_pair _ (commute_pair _ (commute_pair _ (hg i _ ?_) (hg i _ ?_))
    (hg j _ ?_)) (hg j _ ?_)
  · simpa [Quad.one, TestSlots.edge] using Here.diag (s := s) (i := i) (k := k)
  · apply Here.ext <;> simp [Quad.two, TestSlots.edge]
  · apply Here.ext <;> simp [Quad.three, TestSlots.edge]
  · simpa [Quad.four, TestSlots.edge] using Here.diag (s := s) (i := j) (k := k)

private theorem commute_op (hf : TwoBlock f) (N : ℕ) (i j : ι) (k : κ) (i' j' : ι) (k' : κ)
    (h : i ≠ j) (h' : i' ≠ j') (hne : k ≠ k') :
    Commute ((s.edge i j k h).end (op N f)) ((s.edge i' j' k' h').end (op N f)) :=
  commute_op_aux _ _ _ _ _ _ _ fun _ _ hq =>
    (commute_op_aux _ _ _ _ _ _ _ fun _ _ hp => (commute_here hf hp hq hne).symm).symm
end

private def key (i : Quad N) : Fin (N * N * N * N) :=
  finProdFinEquiv (finProdFinEquiv (finProdFinEquiv (i.1,i.2.1),i.2.2.1),i.2.2.2)

private theorem key_injective : Function.Injective (fun i : Quad N => (key i).val) := by
  apply Fin.val_injective.comp
  rintro ⟨a,b,c,d⟩ ⟨a',b',c',d'⟩ h
  simp only [key, EmbeddingLike.apply_eq_iff_eq, Prod.mk.injEq] at h
  rcases h with ⟨⟨⟨rfl,rfl⟩,rfl⟩,rfl⟩
  rfl

private def embed (A : C.Obj) (u : Slot T X) : Slot (Quad.space A T) (Quad.space A X) :=
  (((Slot.id A).tens u).tens ((Slot.id A).tens u)).tens u

variable {u : Slot T X} {F : Fin N → (A ⊗ₒ T).Cut} {ξ : ℝ}
section
variable (hA : A.vol = 1) (hX : X.vol = 1)
variable (herr : ∀ k : Fin N,
  gap (((Slot.id A).tens u).cut (F k)) (f - k.val).ker ≤ ξ)

include hA hX

private theorem vol_space : (Quad.space A X).vol = 1 := by
  simp [Quad.space, TensorVol.vol_tens, hA, hX]

include herr

private theorem gap_wire (k : Fin N) (p : Slot (A ⊗ₒ T) (Quad.space A T))
    (q : Slot (A ⊗ₒ X) (Quad.space A X))
    (h : (embed A u).comp p = q.comp ((Slot.id A).tens u)) :
    gap ((embed A u).cut (p.cut (F k))) (q.end f - k.val).ker ≤ ξ := by
  have hv := q.vol
  rw [vol_space hA hX, TensorVol.vol_tens, hA, hX, one_mul, one_mul] at hv
  rw [← Slot.comp_cut, h, Slot.comp_cut, ← map_natCast q.end, ← map_sub, ← q.cut_ker,
    q.gap_cut, ← hv, mul_one]
  exact herr k

private theorem gap_read (i : Quad N) :
    gap ((embed A u).cut (Quad.read F i)) (op N f - (key i).val).ker ≤ 4 * ξ := by
  simp only [Quad.read, op, key, Slot.cut_inf]
  rw [show 4 * ξ = ξ + ξ + ξ + ξ by ring]
  refine (gap_pair ..).trans (add_le_add ((gap_pair ..).trans
    (add_le_add ((gap_pair ..).trans (add_le_add ?_ ?_)) ?_)) ?_)
  all_goals apply gap_wire hA hX herr; apply Slot.ext_lr
  all_goals simp [embed, Quad.one, Quad.two, Quad.three, Quad.four]

end

private theorem gap_many {L : Type*} [RankLat L] {ι : Type} [Fintype ι]
    {P : ι → Prop} {x : ι → L} {y : L} {r : ℝ} (hr : 0 ≤ r)
    (h : ∀ i, P i → gap (x i) y ≤ r) :
    gap (⨆ i, ⨆ (_ : P i), x i) y ≤ Fintype.card ι * r := by
  rw [← Finset.sup_univ_eq_iSup]
  refine (gap_sup_sum ..).trans ((Finset.sum_le_sum (g := fun _ => r) ?_).trans (by simp))
  intro i _
  by_cases hp : P i
  · simpa [hp] using h i hp
  · simpa [hp, gap_eq] using hr

private theorem end_detect {Y Z : C.Obj} (p : Slot Y Z) (f : Y.End)
    {ι : Type} [Fintype ι] (k : ι → ℕ) (i) :
    p.end (detect f k i) = detect (p.end f) k i :=
  map_detect p.end p.cut p.continuous_cut p.cut_ker p.cut_range f k i

/-- Convert a single link-reading operator with two-block commutation
into an edge detector. Each link reading has gap `ξ` towards its eigenspace,
so we pay `4 * ξ` per four-link pattern beyond the recovery gap. -/
public theorem exists_detector [C.Rational]
    {t : Target T L K} {d : Fin N → K} {ε₀ ε : ℝ}
    (hA : A.vol = 1) (hT : T.vol = 1) (hX : X.vol = 1)
    (hξ : 0 ≤ ξ) (he : ε₀ + Fintype.card (Quad N) * (4 * ξ) ≤ ε)
    (hf : TwoBlock f)
    (herr : ∀ k : Fin N, gap (((Slot.id A).tens u).cut (F k)) (f - k.val).ker ≤ ξ)
    (hr : Recovers t d F ε₀) :
    Nonempty (Detector t A u d ε) := by
  refine ⟨⟨detect (op N f) (fun i => (key i).val), ?_, ?_, ?_⟩⟩
  · have h := ortho_detect (fun z hz => (Rational.intCast_bijective _ z hz).1)
      (op N f) _ (@key_injective N)
    refine Diag.of_orth (fun i j hij => h.mul hij) ?_
    rw [finsum_eq_sum_of_fintype, sum_detect]
  · intro Z ι κ s i j k i' j' k' h h' hne a b
    rw [end_detect, end_detect]
    have hop := commute_op s hf N i j k i' j' k' h h' hne
    exact commute_detect (commute_detect hop.symm _ a).symm _ b
  · intro J
    have hs : (Slot.left _ X).comp ((atVertex A u).tens (atVertex A u)) =
        (embed A u).comp (Quad.pair A T) := by
      apply Slot.ext_lr <;> simp [atVertex, embed, Quad.pair]
    have hv := (embed A u).vol
    rw [vol_space hA hX, vol_space hA hT, one_mul] at hv
    rw [hs, Slot.comp_cut]
    have h₁ (x y) := (embed A u).gap_cut x y
    specialize hr J
    simp only [← hv, mul_one] at h₁
    refine (gap_triangle ..).trans ((add_le_add ((h₁ _ _).trans_le hr) ?_).trans he)
    simp only [Slot.cut_iSup]
    apply gap_many (by positivity)
    rintro i ⟨l, hl, hd⟩
    have ee : ε₀ ≤ ε := (le_add_of_nonneg_right (by positivity)).trans he
    refine le_trans (gap_anti_right _ ?_) (gap_read hA hX herr i)
    exact le_iSup₂_of_le i ⟨l, hl, hd.trans_le ee⟩ (ker_le_detect ..)

end Detector
end OAI.NumberTheory.BSD.C08.Split

namespace OAI.NumberTheory.BSD.C08.Split
open ShaFiniteness ShaFiniteness.Stage ShaFiniteness.Stage.Obj HeckeWeil.AR
variable {C : Stage} [C.Tensor]

section
variable [C.Full]
variable {L N : ℕ} {K : Type} [Group K] [MetricSpace K] {d : Fin N → K}
variable {T : C.Obj} {t : Target T L K} {ε ξ ζ : ℝ}

public structure Coded (t : Target T L K) (d : Fin N → K) (ε ξ ζ : ℝ) extends Kit t d ε ξ ζ where
  U : C.Obj
  V : C.Obj
  w : U ⟶ₒ S ⊗ₒ V
  vol_U : U.vol ≤ B.vol
  vol_B_le : B.vol ≤ U.vol + ζ
  vol_V : V.vol = 1
  ker_q : len (feed q w).ker ≤ 2*ζ
  ker_r : len (feed r w).ker ≤ 2*ζ

end

namespace Coded
set_option linter.unusedSectionVars false
open Function

variable {A S B R U V X Y T W : C.Obj}

section TwoBlock

private def perm (A X Y : C.Obj) : (A ⊗ₒ X) ⊗ₒ Y ≅ₒ (A ⊗ₒ Y) ⊗ₒ X :=
  (assoc _ _ _).trans (((Iso.refl A).tens (braid X Y)).trans (assoc _ _ _).symm)

variable (q : A ⊗ₒ S ⟶ₒ B) (r : B ⊗ₒ S ⟶ₒ R)

/-- Feed twice. -/
private def double (a b : X ⟶ₒ S ⊗ₒ V) :
    (A ⊗ₒ X) ⊗ₒ X ⟶ₒ R ⊗ₒ V ⊗ₒ V :=
  (assoc R V V).hom ∘ₒ (perm R V V).hom ∘ₒ feed r b ⊗ₕ V.id ∘ₒ
    (perm B V X).hom ∘ₒ feed q a ⊗ₕ X.id

private def insertBoth (A : C.Obj) (a b : X ⟶ₒ S ⊗ₒ V) :
    (A ⊗ₒ X) ⊗ₒ X ⟶ₒ (A ⊗ₒ S ⊗ₒ S) ⊗ₒ V ⊗ₒ V :=
  (assoc _ _ _).symm.hom ∘ₒ
    A.id ⊗ₕ ((interchange S V S V).hom ∘ₒ a ⊗ₕ b) ∘ₒ (assoc A X X).hom

private theorem double_eq (a b : X ⟶ₒ S ⊗ₒ V) :
    double q r a b =
    (r ∘ₒ withTail q S) ⊗ₕ (V ⊗ₒ V).id ∘ₒ insertBoth A a b := by
  unfold double perm feed withTail insertBoth interchange
  string_diagram

variable {q r} {σ : R.End}

private theorem double_exchange (hex : exchangeError q r σ = 0) (a b : X ⟶ₒ S ⊗ₒ V) :
    double q r a b =
    σ ⊗ₕ (braid V V).hom ∘ₒ double q r b a ∘ₒ (perm A X X).hom := by
  rw [double_eq]
  rw [sub_eq_zero.mp hex]
  rw [double_eq]
  generalize r ∘ₒ withTail q S = t
  unfold perm insertBoth interchange
  string_diagram

variable [C.Full] [C.TensorFlat] [C.TensorVol]

private theorem perm_second (f : (A ⊗ₒ X).End) (z) :
    perm A X X ((second A X).end f z) = (Slot.left _ X).end f (perm A X X z) := by
  have h : (Slot.iso (perm A X X)).comp (second A X) = Slot.left _ X := by
    apply Slot.ext_lr <;> simp [second, perm]
  rw [← h, Slot.comp_end, Slot.iso_end]
  simp

private theorem two_block (hex : exchangeError q r σ = 0)
    {w w' : X ⟶ₒ S ⊗ₒ V} (hq : Injective (feed q w)) (hr : Injective (feed r w))
    {f : (A ⊗ₒ X).End} (hf : feed q w ∘ₒ f = feed q w') :
    TwoBlock f := by
  have first b z : double q r w b ((Slot.left _ X).end f z) = double q r w' b z := by
    simp only [Slot.left_end, double, Hom.comp_apply, Hom.tens_tens_apply, hf, Hom.id_comp]
  have last a z : double q r a w ((second A X).end f z) = double q r a w' z := by
    conv_lhs => rw [double_exchange hex]
    conv_rhs => rw [double_exchange hex]
    rw [Hom.comp_apply, Hom.comp_apply, Iso.hom_apply, perm_second, first]
    rfl
  have hi : Injective (double q r w w) :=
    (assoc R V V).injective.comp ((perm R V V).injective.comp <|
      (Hom.tens_id_injective hr V.flat).comp <|
      (perm B V X).injective.comp (Hom.tens_id_injective hq X.flat))
  refine Hom.ext fun z => hi ?_
  rw [Hom.mul_apply, Hom.mul_apply, first, last, last, first]

end TwoBlock

private def twist (Y S V : C.Obj) : Y ⊗ₒ S ⊗ₒ V ≅ₒ (S ⊗ₒ Y) ⊗ₒ V :=
  (braid _ _).trans <| (assoc S V Y).trans <|
  ((Iso.refl _).tens (braid V Y)).trans (assoc S Y V).symm

variable (q : A ⊗ₒ S ⟶ₒ B) (w : U ⟶ₒ S ⊗ₒ V)

private def lay (Y : C.Obj) : Y ⊗ₒ U ⟶ₒ (S ⊗ₒ Y) ⊗ₒ V :=
  (twist Y S V).hom ∘ₒ Y.id ⊗ₕ w

private def pack (p : (S ⊗ₒ Y).End) : Y ⊗ₒ U ⟶ₒ S ⊗ₒ Y ⊗ₒ V :=
  extend p V ∘ₒ lay w Y

private theorem pack_sq (Y : C.Obj) :
    Sq (feed q (extend w Y)) (feed q (pack w (S ⊗ₒ Y).id))
      ((Iso.refl A).tens (braid Y U).symm).hom
      ((Iso.refl B).tens (braid V Y)).hom := by
  apply Sq.flip
  apply feed_sq
  constructor
  unfold pack lay twist extend
  string_diagram

private def prep (A Y : C.Obj) :
    A ⊗ₒ Y ⊗ₒ U ⟶ₒ (A ⊗ₒ S ⊗ₒ Y) ⊗ₒ V :=
  (assoc A _ _).symm.hom ∘ₒ A.id ⊗ₕ lay w Y

private theorem packed_eq (p : (S ⊗ₒ Y).End) :
    feed q (pack w p) = (assoc B Y V).hom ∘ₒ feed q p ⊗ₕ V.id ∘ₒ prep w A Y := by
  rw [pack, feed_comp, prep]
  exact Eq.symm <| by
    rw [(feed_extend_sq q p V).w_assoc]
    ext x
    simp

private def packed (Y : C.Obj) : (S ⊗ₒ Y).End →+ (A ⊗ₒ Y ⊗ₒ U ⟶ₒ B ⊗ₒ Y ⊗ₒ V) where
  toFun p := feed q (pack w p)
  map_zero' := by simp [pack, feed, extend]
  map_add' := by
    simp [pack, feed, extend, Hom.tens_add, Hom.add_tens, Hom.comp_add, Hom.add_comp]

private def unpack (A Y S V : C.Obj) :
    (A ⊗ₒ Y) ⊗ₒ S ⊗ₒ V ≅ₒ (A ⊗ₒ S ⊗ₒ Y) ⊗ₒ V :=
  (assoc A Y _).trans <| ((Iso.refl A).tens (twist Y S V)).trans (assoc A _ _).symm

private theorem prep_sq (A Y : C.Obj) :
    Sq (assoc A Y U).hom (unpack A Y S V).hom ((A ⊗ₒ Y).id ⊗ₕ w) (prep w A Y) := by
  constructor
  unfold prep lay unpack twist
  string_diagram

private def atT (T W U : C.Obj) : Slot T ((T ⊗ₒ W) ⊗ₒ U) :=
  (Slot.left _ U).comp (Slot.left T W)

variable [C.Full] [C.TensorFlat] [C.TensorVol]

private theorem prep_le (F : (A ⊗ₒ T).Cut) :
    (prep w A (T ⊗ₒ W)).map (((Slot.id A).tens (atT T W U)).cut F) ≤
      ((predSlot A S T W).cut F) ⊗ₛ ⊤ := by
  let p := (Slot.id A).tens (Slot.left T W)
  have e₁ : (Slot.id A).tens (atT T W U) =
      (Slot.iso (assoc A (T ⊗ₒ W) U)).comp ((Slot.left _ U).comp p) := by
    apply Slot.ext_lr <;> simp [atT, p]
  have e₂ : (Slot.left _ V).comp (predSlot A S T W) =
      (Slot.iso (unpack A (T ⊗ₒ W) S V)).comp ((Slot.left _ _).comp p) := by
    apply Slot.ext_lr <;> simp [predSlot, p, unpack, twist]
  rw [← Slot.left_cut, ← Slot.comp_cut, e₂, e₁]
  simp only [Slot.comp_cut, Slot.iso_cut, Slot.left_cut]
  rw [← (prep_sq w ..).w_map, Hom.map_tens, Hom.id_map]
  exact Hom.map_mono _ (Cut.tens_mono le_rfl le_top)

private theorem pack_sub (p : (S ⊗ₒ Y).End) (f : (A ⊗ₒ Y ⊗ₒ U).End)
    (hf : packed q w Y 1 ∘ₒ f = packed q w Y p) (k : ℕ) :
    packed q w Y 1 ∘ₒ (f - (k : (A ⊗ₒ Y ⊗ₒ U).End)) = feed q (pack w (p - (k : (S ⊗ₒ Y).End))) := by
  have h : packed q w Y 1 ∘ₒ (k : (A ⊗ₒ Y ⊗ₒ U).End) = packed q w Y k := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Nat.cast_succ, Nat.cast_succ, map_add, Hom.comp_add, ih]
      rfl
  rw [Hom.comp_sub, hf, h, ← map_sub]
  rfl

private theorem packed_inj (Y : C.Obj) (h : Injective (feed q w)) :
    Injective (packed q w Y 1) :=
  (pack_sq q w Y).inj ((feed_extend_sq q w Y).flip.inj
    (Hom.tens_id_injective h Y.flat))

private theorem bij {X Y : C.Obj} {f : X ⟶ₒ Y} (hf : Injective f)
    (h : X.vol = Y.vol) : Bijective f :=
  ⟨hf, Hom.range_eq_top.mp (len_eq_total.mp <|
    (Hom.len_map_of_injective hf ⊤).trans h)⟩

private theorem link_gap {ξ : ℝ} {N : ℕ} {F : Fin N → (A ⊗ₒ T).Cut}
    (p : (S ⊗ₒ T ⊗ₒ W).End) (f : (A ⊗ₒ (T ⊗ₒ W) ⊗ₒ U).End)
    (hV : B.vol * V.vol = 1) (hi : Injective (packed q w (T ⊗ₒ W) 1))
    (hf : packed q w (T ⊗ₒ W) 1 ∘ₒ f = packed q w (T ⊗ₒ W) p)
    (hp : Predicts q p F ξ) (k : Fin N) :
    gap (((Slot.id A).tens (atT T W U)).cut (F k)) (f - k.val).ker ≤ ξ := by
  rw [← Hom.len_map, ← Hom.len_map_of_injective hi, ← Hom.comp_map, pack_sub q w p f hf]
  rw [packed_eq, Hom.comp_map, Hom.comp_map, Hom.len_map_of_injective (Iso.injective _)]
  refine (len_mono (Hom.map_mono _ (prep_le w (F k)))).trans ?_
  rw [Hom.map_tens, Hom.id_map, Cut.len_tens_top]
  refine (mul_le_mul_of_nonneg_right (hp k) V.vol_nonneg).trans ?_
  rw [mul_assoc, hV, mul_one]

variable [C.Rational]
variable {L N : ℕ} {K : Type} [Group K] [MetricSpace K] {d : Fin N → K}
variable {t : Target T L K} {ξ ε₀ ε : ℝ}

private theorem detector_aux (c : Kit t d ε₀ ξ 0) (w : U ⟶ₒ c.S ⊗ₒ V)
    (hq : Injective (feed c.q w)) (hr : Injective (feed c.r w))
    (hU : U.vol = 1) (hV : c.B.vol * V.vol = 1)
    (hT : T.vol = 1) (hξ : 0 ≤ ξ) (he : ε₀ + Fintype.card (Quad N) * (4 * ξ) ≤ ε) :
    ∃ (X : C.Obj) (u : Slot T X), X.vol = 1 ∧ Nonempty (Detector t c.A u d ε) := by
  have hi := packed_inj _ _ (T ⊗ₒ c.W) hq
  have hj := packed_inj _ _ (T ⊗ₒ c.W) hr
  have hX : ((T ⊗ₒ c.W) ⊗ₒ U).vol = 1 := by simp [TensorVol.vol_tens, hT, c.vol_W, hU]
  let e : _ ≅ₒ _ := ⟨_, bij hi (by simp [TensorVol.vol_tens, hT, c.vol_W, hU, c.vol_A, hV])⟩
  let f := e.symm.hom ∘ₒ packed c.q w _ c.p
  have hf : packed c.q w _ 1 ∘ₒ f = packed c.q w _ c.p :=
    Hom.ext fun _ => e.apply_symm_apply _
  have hex := Hom.rk_eq_zero.mp (le_antisymm c.exchange (Hom.rk_nonneg _))
  have hb : TwoBlock f := two_block hex hi hj hf
  exact ⟨_, atT T c.W U, hX, Detector.exists_detector c.vol_A hT hX hξ he hb
    (link_gap _ _ _ _ hV hi hf c.predicts) c.recovers⟩

private theorem extend_inj (hk : len (feed q w).ker ≤ 2 * 0) (Z : C.Obj) :
    Injective (feed q (extend w Z)) := by
  apply (feed_extend_sq q w Z).flip.inj
  apply Hom.tens_id_injective _ Z.flat
  rw [mul_zero] at hk
  exact Hom.ker_eq_bot.mp (len_eq_zero.mp (le_antisymm hk (len_nonneg _)))

public theorem detector (c : Coded t d ε₀ ξ 0)
    (hT : T.vol = 1) (hξ : 0 ≤ ξ) (he : ε₀ + Fintype.card (Quad N) * (4 * ξ) ≤ ε)
    (hL : 0 < L)
    (hv : ∀ x : ℝ, 0 < x → ∃ X : C.Obj, X.vol = x) :
    ∃ (X : C.Obj) (u : Slot T X), X.vol = 1 ∧ Nonempty (Detector t c.A u d ε) := by
  have hB : 0 < c.B.vol := lt_of_lt_of_le (by positivity) c.vol_B.1
  obtain ⟨Z, hZ⟩ := hv _ (inv_pos.mpr hB)
  refine detector_aux c.toKit (extend c.w Z) (extend_inj _ _ c.ker_q _)
    (extend_inj _ _ c.ker_r _) ?_ ?_ hT hξ he
  · have hU : c.U.vol = c.B.vol := le_antisymm c.vol_U (by simpa using c.vol_B_le)
    rw [TensorVol.vol_tens, hZ, hU, mul_inv_cancel₀ hB.ne']
  · rw [TensorVol.vol_tens, hZ, c.vol_V, one_mul, mul_inv_cancel₀ hB.ne']

end Coded
end OAI.NumberTheory.BSD.C08.Split
