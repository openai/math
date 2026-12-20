module

public import OAI.NumberTheory.EllipticRank.LEX.Limit
public import OAI.NumberTheory.EllipticRank.LEX.Tap

/-! Bid calculus on limiting bill upper bounds. -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.EllipticRank.LEX
open OAI.NumberTheory.RankCircuits
open DeskTheory DeskTheory.Proof
open Flow (Test Read Ctx)
open Filter
open scoped Topology NumberField

namespace Env
variable {E : Env}

namespace Trace

/-- A trace price upper estimate. No validity, no support assumptions.
Can be constructed by stitching and discounting. -/
def Bid (τ : E.Trace) (v : E.Mode) (T : Test (E.port v) E.Ω) (x : ℝ) : Prop :=
  ∀ b, x < b → ∀ᶠ c in E.charts, ∀ᶠ κ in τ.far, τ.bill c v T κ ≤ b

variable {τ : E.Trace} {v : E.Mode} {X Y Z T U : Test (E.port v) E.Ω} {x y : ℝ}
  {A B C : Exact E.Ω}

lemma split_add {z : ℝ} (h : x+y < z) : ∃ a b, x < a ∧ y < b ∧ a+b ≤ z := by
  obtain ⟨a,x,lt⟩ := exists_between (lt_sub_iff_add_lt.mpr h)
  exact ⟨a,z-a,x,by linarith only [lt], by linarith only⟩

lemma Valid.bid (V : τ.Valid v T) : τ.Bid v T (τ.q v T) :=
  fun _ l => Eventually.mono V.limit fun _ h => h.eventually (ge_mem_nhds l)

lemma Good.bid (g : τ.Good A) : τ.Bid none A (τ.p A) := g.cold.bid

lemma Good.bidW (g : τ.Good A) (v) : τ.Bid v (widen A) (τ.q v (widen A)) :=
  (g.valid v).bid

namespace Bid

lemma mono (h : τ.Bid v T x) (l : x ≤ y) : τ.Bid v T y :=
  fun _ b => h _ (l.trans_lt b)

lemma bound (h : τ.Bid v T x) (V : τ.Valid v T) : τ.q v T ≤ x := by
  refine le_of_forall_gt_imp_ge_of_dense fun b l => ?_
  obtain ⟨_,i,j⟩ := ((h b l).and V.limit).exists
  exact le_of_tendsto j i

lemma cold (h : τ.Bid none A x) (g : τ.Good A) : τ.p A ≤ x := h.bound g.cold

lemma down (h : τ.Bid v T x) (l : U ≤ T) : τ.Bid v U x :=
  fun _ b => (h _ b).mono fun _ j => j.mono fun _ k => (τ.bill_mono _ _ l _).trans k

lemma stitch (h : τ.Bid v X x) (k : τ.Bid none A y) (s : X.Stitch A T) :
    τ.Bid v T (x+y) := by
  intro _ l
  obtain ⟨a,b,i,j,t⟩ := split_add l
  filter_upwards [h a i,k b j] with c g p
  let half (κ : Clock) := (2:ℝ)⁻¹ • κ
  have z : Tendsto half τ.far τ.far := τ.far_smul (by positivity)
  filter_upwards [z.eventually g,z.eventually p] with κ r m
  rw [show κ = half κ + half κ by simp [half, ← add_smul]; norm_num]
  exact (τ.bill_stitch _ _ s _ _).trans ((add_le_add r m).trans t)

lemma discount (h : τ.Bid v X x) (k : τ.Discount v Y X y) :
    τ.Bid v Y (x+y) := by
  intro _ l
  obtain ⟨a,b,i,j,t⟩ := split_add l
  filter_upwards [h a i,k b j] with c g p

  filter_upwards [g,p] with κ r m
  specialize m 0
  rw [add_zero, add_zero] at m
  exact m.trans ((add_le_add r le_rfl).trans t)

end Bid

namespace Discount

lemma mono (h : τ.Discount v X Y x) (l : x ≤ y) : τ.Discount v X Y y :=
  fun _ b => h _ (l.trans_lt b)

lemma le (l : X ≤ Y) : τ.Discount v X Y 0 :=
  fun _ b => .of_forall fun _ => .of_forall fun _ _ =>
    (τ.bill_mono _ _ (add_le_add l le_rfl) _).trans (le_add_of_nonneg_right b.le)

lemma trans (h : τ.Discount v X Y x) (k : τ.Discount v Y Z y) :
    τ.Discount v X Z (x+y) := by
  intro _ l
  obtain ⟨a,b,i,j,t⟩ := split_add l
  filter_upwards [h a i,k b j] with c g p
  filter_upwards [g,p] with κ r m
  intro T
  linarith only [t,r T,m T]

lemma down (h : τ.Discount v X Y x) (l : Z ≤ X) : τ.Discount v Z Y x := by
  simpa using (le l).trans h

lemma up (h : τ.Discount v X Y x) (l : Y ≤ Z) : τ.Discount v X Z x := by
  simpa using h.trans (le l)

lemma right (h : τ.Discount v X Y x) (Z) : τ.Discount v (X+Z) (Y+Z) x :=
  fun _ b => (h _ b).mono fun _ j => j.mono fun _ k T => by rw [add_assoc,add_assoc]; exact k _

lemma left (h : τ.Discount v X Y x) (Z) : τ.Discount v (Z+X) (Z+Y) x := by
  rw [add_comm Z X, add_comm Z Y]
  exact h.right _

lemma append (h : τ.Discount v X Y x) (l : Y ≤ T) : τ.Discount v (T+X) T x :=
  (h.left _).up (Test.add_le.mpr ⟨le_rfl,l⟩)

lemma add (h : τ.Discount v X Z x) (k : τ.Discount v Y Z y) :
    τ.Discount v (X+Y) Z (x+y) :=
  (h.right _).trans (k.append le_rfl)

lemma sum {ι : Type*} {s : Finset ι} {X : ι → Test (E.port v) E.Ω} {x : ι → ℝ}
    (h : ∀ i ∈ s, τ.Discount v (X i) Z (x i)) :
    τ.Discount v (∑ i ∈ s, X i) Z (∑ i ∈ s, x i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty,Finset.sum_empty]; exact .le Test.nonneg
  | @insert i s n ih =>
    rw [Finset.sum_insert n,Finset.sum_insert n]
    exact (h i (by simp)).add (ih fun _ m => h _ (Finset.mem_insert_of_mem m))

lemma bound (h : τ.Discount v X Y x) (g : τ.Valid v X) (k : τ.Valid v Y) :
    τ.q v X ≤ τ.q v Y + x :=
  (k.bid.discount h).bound g

end Discount

namespace May

lemma discount (h : τ.May A B x) (v) : τ.Discount v (widen A) (widen B) x :=
  (h v).down (Test.widen_mono Test.snd_le)

lemma cold (h : τ.May A B x) : τ.Discount none A B x := by simpa using h.discount none

lemma of_discount (h : ∀ v, τ.Discount v (widen A) (widen B) x) :
    τ.May A B x := by
  intro v
  rw [map_add]
  exact (h v).append le_rfl

lemma mono (h : τ.May A B x) (l : x ≤ y) : τ.May A B y :=
  fun v => (h v).mono l

lemma le (l : A ≤ B) : τ.May A B :=
  of_discount fun _ => .le (Test.widen_mono l)

lemma down (h : τ.May A B x) (l : C ≤ A) : τ.May C B x :=
  of_discount fun _ => (h.discount _).down (Test.widen_mono l)

lemma up (h : τ.May A B x) (l : B ≤ C) : τ.May A C x :=
  of_discount fun _ => (h.discount _).up (Test.widen_mono l)

lemma keep (h : τ.May A B x) : τ.May (B+A) B x := of_discount h

lemma trans (h : τ.May A B x) (k : τ.May B C y) : τ.May A C (x+y) :=
  of_discount fun _ => (h.discount _).trans (k.discount _)

/-- Append a new read, then continue. -/
lemma bind (h : τ.May A B x) (k : τ.May C (B+A) y) : τ.May C B (x+y) := by
  rw [add_comm]
  exact k.trans h.keep

lemma add (h : τ.May A C x) (k : τ.May B C y) : τ.May (A+B) C (x+y) :=
  of_discount fun _ => by rw [map_add]; exact (h.discount _).add (k.discount _)

lemma sum {ι : Type*} {s : Finset ι} {A : ι → Exact E.Ω} {x : ι → ℝ}
    (h : ∀ i ∈ s, τ.May (A i) C (x i)) :
    τ.May (∑ i ∈ s, A i) C (∑ i ∈ s, x i) :=
  of_discount fun _ => by rw [map_sum]; exact .sum fun i m => (h i m).discount _

end May

namespace Bid

lemma useW (h : τ.Bid v T x) (k : τ.May A B y) (l : widen B ≤ T) :
    τ.Bid v (T + widen A) (x+y) :=
  h.discount ((k.discount _).append l)

lemma use (h : τ.Bid none C x) (k : τ.May A B y) (l : B ≤ C) :
    τ.Bid none (C+A) (x+y) :=
  h.discount (k.cold.append l)

lemma freeW (h : τ.Bid v T x) (k : τ.May A B) (l : widen B ≤ T) :
    τ.Bid v (T + widen A) x := by simpa using h.useW k l

lemma free (h : τ.Bid none C x) (k : τ.May A B) (l : B ≤ C) :
    τ.Bid none (C+A) x := by simpa using h.use k l

end Bid
end Trace
end Env
end OAI.NumberTheory.EllipticRank.LEX
