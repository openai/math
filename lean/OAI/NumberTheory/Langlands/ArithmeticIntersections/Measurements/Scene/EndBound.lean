module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Scene.Bills
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Scene.HasTag.RecordJoin
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Patchwork.Strand
import Mathlib.Data.Fintype.BigOperators

/-!
# The end inequality

Exchange a window (state with scored tag) against another by an instantaneous
arrow. For several choices of exchange strands indexed by a finite type, charge
a logarithmic toll in guard width. The comparison holds as a probe inequality.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Scene

open Analysis.Langlands

open scoped Ac
open _root_.OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed Patchwork

variable {D : Ac.{0}} [Tensor D] {good : D → Prop} {N : Type}
variable (p : Scene D (RayStar N) good) (w : Finset (Book N))

variable {w}
variable {I L R T : Type} [Finite I] [Finite L] [Finite R] [Finite T]

private lemma price_instant_le {U V : D} (hu : good U) (hv : good V)
    (a : I → Mor U V) (s : I → ℝ)
    (ha : ∀ i, p.size 0 0 (a i) ≤ ↑(-s i)) :
    (p.arrow (.leaf U 0 0) (.leaf V 0 0) a * p.score (0,0) id s).price ≤ 0 := by
  rw [score, p.price_arrow_tag_id (runs_leaf hu hv le_rfl _) (.single ..)]
  rw [p.law.instant (A := .leaf U 0 0) (B := .leaf V 0 0) (t := 0)
      (c := 0) (d := 0) s a (fun _ => hu) (fun _ => hv)
      (fun _ => ⟨rfl,rfl⟩) (fun _ => ⟨rfl,rfl⟩),
    wExtend_iSup]
  refine iSup_le fun i => ?_
  rw [← wExtend_zero, wExtend_le]
  exact (add_le_add (ha i) le_rfl).trans (by rw [← WithBot.coe_add, neg_add_cancel, WithBot.coe_zero])

lemma end_inequality (hw : (0,0) ∈ w) (l : I → L) (r : I → R) (t : I → T)
    {U V : D} (hu : good U) (hv : good V)
    (A : State p.data L) (B : State p.data R)
    (a : I → Mor U V) (α : L → ℝ) (β : R → ℝ)
    (ha : ∀ i, p.size 0 0 (a i) ≤ ↑(β (r i) - α (l i)))
    (hs : A.pull l ≤ B.pull r ⊔ p.records w t) :
    (p.arrow (.leaf U 0 0) (.leaf V 0 0) a * (A.val * p.score (0,0) id α).pull l).push r ≤
    (B.val * p.score (0,0) id β).shift (p.width w * Real.log (Nat.card T) : ℝ) := by
  let e := p.arrow (.leaf U 0 0) (.leaf V 0 0) a
  let s i := α (l i) - β (r i)
  let X := e * p.score (0,0) id s
  let Y := (p.records w t).val * X
  have px : X.price ≤ 0 :=
    price_instant_le p hu hv a s (by simpa [s] using ha)
  have hx : p.HasTag (0,0) X id := (HasTag.score ..).mul_left _
  have py : Y.price ≤ ↑(p.width w * Real.log (Nat.card T) : ℝ) := by
    refine (Probe.price_mono ((hx.factor (fun _ _ => congrArg t)).records_le hw)).trans ?_
    rw [Probe.price_shift]
    exact (add_le_add px le_rfl).trans (zero_add _).le
  have hy : p.HasTag (0,0) Y r := (hx.factor (fun _ _ => congrArg r)).mul_left _
  refine le_trans ?_ (Probe.shift_mono le_rfl py)
  refine le_trans (Probe.push_mono r ?_) (((HasTag.score ..).mul_left _).join_id_le hy)
  have hc : p.score (0,0) l α ≤ p.score (0,0) r β * p.score (0,0) id s := by
    rw [score_mul]
    exact p.score_le (fun i j h => congrArg l (Prod.mk.inj h).2) (fun i => by simp [s])
  rw [Probe.pull_mul, Probe.pull_mul, pull_score, pull_score, ← State.val_pull, ← State.val_pull]
  refine (mul_le_mul' le_rfl (mul_le_mul' (State.val_mono hs) hc)).trans ?_
  rw [State.val_sup]
  exact le_of_eq (by dsimp [Y,X,e]; ac_rfl)

private lemma glue_holding {A B : State p.data I}
    (hA : Mosaic (p.canvas w).guard A) (hB : Mosaic (p.canvas w).guard B)
    (t : I → T)
    (h : ∀ j, A.pull (Subtype.val : {i // t i = j} → I) ≤ B.pull Subtype.val) :
    A ≤ B ⊔ p.records w t := by
  classical
  refine hA.glue_partition (hB.sup (p.mosaic_records (by rfl) t)) t ?_ ?_
  · intro j
    apply le_sup_of_le_right
    change (p.records w id).pull _ ≤ _
    rw [pull_records]
    exact Finset.sup_mono_fun fun x _ => p.record_le x fun _ _ eq => by rw [eq]
  · exact fun j => (h j).trans (State.pull_mono _ le_sup_left)

variable {p}

/-- Strand weave with good panels. -/
structure Lace (X Y : Panel (p.canvas w)) (n : ℕ) where
  f : Fin n → Mat X.space Y.space
  strand : ∀ t, Strand X Y (f t)
  lower : X.Good
  upper : Y.Good

namespace Lace

variable {X Y : Panel (p.canvas w)} {n : ℕ} (b : Lace X Y n)

def matrix : Mat X.space Y.space := ∑ t, b.f t

/-- Labels in the weave support. -/
abbrev S :=
  {i : Fin n × X.space.abc × Y.space.abc // b.f i.1 i.2.1 i.2.2 ≠ 0}

def t (i : b.S) := i.val.1

def left (i : b.S) := i.val.2.1

def right (i : b.S) := i.val.2.2

def a (i : b.S) := b.f (b.t i) (b.left i) (b.right i)

lemma ne (i : b.S) : b.a i ≠ 0 := i.property

lemma cost (i : b.S) :
    p.size 0 0 (b.a i) ≤ ↑(Y.score (b.right i) - X.score (b.left i)) :=
  (b.strand _).cost _ _

lemma state (j : Fin n) :
    (X.state.pull b.left).pull (Subtype.val : {i // b.t i = j} → _) =
      (Y.state.pull b.right).pull Subtype.val := by
  rw [← State.pull_comp, ← State.pull_comp]
  apply (b.strand j).state
  rintro ⟨i,rfl⟩
  exact b.ne i

lemma left_inj (hn : n = 1) : Function.Injective b.left := by
  subst n
  intro i j e
  have et : b.t i = b.t j := Subsingleton.elim ..
  have hi : b.f (b.t j) (b.left j) (b.right i) ≠ 0 := by rw [← et, ← e]; exact b.ne i
  exact Subtype.ext (Prod.ext et (Prod.ext e ((b.strand _).row hi (b.ne j))))

lemma right_inj (hn : n = 1) : Function.Injective b.right := by
  subst n
  intro i j e
  have et : b.t i = b.t j := Subsingleton.elim ..
  have hi : b.f (b.t j) (b.left i) (b.right j) ≠ 0 := by rw [← et, ← e]; exact b.ne i
  exact Subtype.ext (Prod.ext et (Prod.ext ((b.strand _).col hi (b.ne j)) e))

abbrev instant (H : ℝ) : Probe p.data b.S :=
  p.arrow (.leaf X.space.port H 0) (.leaf Y.space.port H 0) b.a

lemma lower_exchange (hw : (0,0) ∈ w) :
    (b.instant 0 * (p.window X).pull b.left).push b.right ≤
    (p.window Y).shift ((p.tariff w).toll n) := by
  have h := p.end_inequality hw b.left b.right b.t b.lower.port b.upper.port
    X.state Y.state b.a X.score Y.score b.cost
    (glue_holding _ (b.lower.state.pull _) (b.upper.state.pull _) _ fun j => (b.state j).le)
  rw [Nat.card_fin] at h
  exact h

lemma upper_exchange (hw : (0,0) ∈ w) :
    (b.instant 0 * (p.window' Y).pull b.right).push b.left ≤
    (p.window' X).shift ((p.tariff w).toll n) := by
  have h := p.end_inequality hw b.right b.left b.t b.lower.port b.upper.port
    Y.state X.state b.a (-Y.score) (-X.score)
    (fun i => by rw [Pi.neg_apply, Pi.neg_apply, neg_sub_neg]; exact b.cost i)
    (glue_holding _ (b.upper.state.pull _) (b.lower.state.pull _) _ fun j => (b.state j).ge)
  rw [Nat.card_fin] at h
  exact h

lemma ext {i j : b.S} (ht : b.t i = b.t j)
    (hl : b.left i = b.left j) (hr : b.right i = b.right j) : i = j :=
  Subtype.ext (Prod.ext ht (Prod.ext hl hr))

lemma gather_pre {Z : Space D} (m : Mat Y.space Z) (x z) :
    gather (fun i => (b.left i.1, i.2)) (fun i : b.S × Z.abc => b.a i.1 ≫ₐ m (b.right i.1) i.2)
      (x,z) = (b.matrix ≫ₛ m) x z := by
  classical
  rw [matrix, Mat.sum_seq, Mat.sum_apply, gather, finsum_eq_sum_of_fintype]
  let g (j : Fin n × Y.space.abc) := b.f j.1 x j.2 ≫ₐ m j.2 z
  refine Eq.trans ?_ (Fintype.sum_prod_type g)
  refine Fintype.sum_of_injective (fun i => (b.t i.val.1, b.right i.val.1)) ?_ _ _ ?_ ?_
  · intro i j h
    obtain ⟨e₁,e₂⟩ := Prod.mk.inj (i.property.trans j.property.symm)
    exact Subtype.ext (Prod.ext (b.ext (Prod.mk.inj h).1 e₁ (Prod.mk.inj h).2) e₂)
  · rintro ⟨t,y⟩ h
    have : b.f t x y = 0 := by
      by_contra ne
      exact h ⟨⟨(⟨(t,x,y),ne⟩,z),rfl⟩,rfl⟩
    simp [g, this]
  · rintro ⟨⟨i,z'⟩,h⟩
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj h
    rfl

lemma gather_post {Z : Space D} (m : Mat Z X.space) (z y) :
    gather (fun i => (i.2, b.right i.1)) (fun i : b.S × Z.abc => m i.2 (b.left i.1) ≫ₐ b.a i.1)
      (z,y) = (m ≫ₛ b.matrix) z y := by
  classical
  rw [matrix, Mat.seq_sum, Mat.sum_apply, gather, finsum_eq_sum_of_fintype]
  let g (j : Fin n × X.space.abc) := m z j.2 ≫ₐ b.f j.1 j.2 y
  refine Eq.trans ?_ (Fintype.sum_prod_type g)
  refine Fintype.sum_of_injective (fun i => (b.t i.val.1, b.left i.val.1)) ?_ _ _ ?_ ?_
  · intro i j h
    obtain ⟨e₁,e₂⟩ := Prod.mk.inj (i.property.trans j.property.symm)
    exact Subtype.ext (Prod.ext (b.ext (Prod.mk.inj h).1 (Prod.mk.inj h).2 e₂) e₁)
  · rintro ⟨t,x⟩ h
    have : b.f t x y = 0 := by
      by_contra ne
      exact h ⟨⟨(⟨(t,x,y),ne⟩,z),rfl⟩,rfl⟩
    simp [g, this]
  · rintro ⟨⟨i,z'⟩,h⟩
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj h
    rfl

end Lace
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Scene
