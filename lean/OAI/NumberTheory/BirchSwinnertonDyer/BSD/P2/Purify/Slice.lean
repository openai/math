module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Purify.Subquotient


@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Purify

open _root_.CategoryTheory CategoryTheory Subobject SharedCat PCut

variable {C : Type 1} [Category.{1} C] [Abelian C]
variable {X Y Z : C} {P : Blueprint.{0}}

namespace Piece

variable (G : Piece X Y) (M : Model P ℕ X)
variable {I J : Type} [Finite I] [Finite J]

/-- On grading, graded solutions are solutions of the graded system. -/
lemma solutions (a : Fml (P.Label ℕ) I) (ha : a.Kernel) :
    (G.pow I).down (a.eval M) ≤ a.eval (G.act M) := by
  induction a with
  | top => exact le_top
  | label => exact (G.down_label ..).le
  | add => exact (G.down_add ..).le
  | inf a b h k =>
    exact le_inf ((down_mono _ inf_le_left).trans (h ha.1))
      ((down_mono _ inf_le_right).trans (k ha.2))
  | sup | push => cases ha
  | pull f a h => exact (G.down_pull ..).trans (pull_mono _ (h ha))

lemma up_pull (f : I → J) (a) :
    (G.pow J).up (pullVar f a) ≤ pullVar f ((G.pow I).up a) := by
  apply le_rows
  intro x
  simp only [mem_up, rows_pullVar, Rows.mem_pull]
  rintro ⟨y,p,rfl⟩
  exact ⟨fun i => y (f i),p,rfl⟩

variable (H : Piece X Z)

lemma within (l : G.lo ≤ H.lo) (u : H.hi ≤ G.hi) (a) :
    H.down (G.up (G.down a)) = H.down a := by
  apply (Function.LeftInverse.injective H.down_up)
  rw [up_down, up_down, up_down, inf_comm,
    ← inf_sup_assoc_of_le _ (l.trans H.le), sup_assoc, sup_eq_right.mpr l,
    inf_left_comm, inf_eq_left.mpr u]

/-- Same under further grading within G. Represent the further grade
by using first up (to the original model), then down. -/
lemma further (l : G.lo ≤ H.lo) (u : H.hi ≤ G.hi)
    (a : Fml (P.Label ℕ) I) (ha : a.Kernel) :
    (H.pow I).down ((G.pow I).up (a.eval (G.act M))) ≤ a.eval (H.act M) := by
  have w (I : Type) [Finite I] := within (G.pow I) (H.pow I)
    (by rw [pow_lo,pow_lo]; exact copies_mono _ l)
    (by rw [pow_hi,pow_hi]; exact copies_mono _ u)
  induction a with
  | top => exact le_top
  | label i k =>
    change _ ≤ label i (H.down (M k))
    rw [Fml.eval]
    change (H.pow _).down ((G.pow _).up (label _ (G.down _))) ≤ _
    rw [← G.down_label,w,H.down_label]
  | add =>
    rw [Fml.eval,Fml.eval,← G.down_add,w,H.down_add]
  | inf _ _ h k =>
    exact le_inf ((down_mono _ (up_mono _ inf_le_left)).trans (h ha.1))
      ((down_mono _ (up_mono _ inf_le_right)).trans (k ha.2))
  | sup | push => cases ha
  | pull f a h =>
    exact (down_mono _ (up_pull ..)).trans ((down_pull ..).trans (pull_mono _ (h ha)))

open FM

lemma quotient_push (hi : G.hi = ⊤) (f : I → J) (a) :
    (G.pow I).down (pushVar f a) = pushVar f ((G.pow J).down a) := by
  have : Epi G.i := image_eq_top_iff.mp (G.hi_eq.symm.trans hi)
  refine le_antisymm ?_ (down_push ..)
  apply le_rows
  intro x
  simp only [mem_down, rows_pushVar, Rows.mem_push]
  rintro ⟨y,⟨z,h,e⟩,rfl⟩
  choose w hw using fun j => surjective_ap G.i (z j)
  exact ⟨_,⟨w,by rwa [funext hw],rfl⟩,funext fun i => congrArg _
    (injective_ap G.i ((hw _).trans (congrFun e i)))⟩

def graded (i : Test P) : PCut Y i.I :=
  (G.pow i.I).down (i.a.eval M)

lemma quotient_PP (hi : G.hi = ⊤)
    (exact_ : ∀ i : Test P, i.Kernel → G.graded M i = i.a.eval (G.act M))
    (i : Test P) :
    G.graded M i = i.a.eval (G.act M) := by
  obtain ⟨J,_,f,k,hk,e⟩ := i.a.flatten
  rw [graded, e, e, G.quotient_push hi]
  exact congrArg _ (exact_ ⟨_,k⟩ hk)
end Piece


variable [Length C] {x : Test P → ℝ}

lemma Piece.size_graded (G : Piece X Y) (M : Model P ℕ X) (i) :
    size (G.graded M i) =
      size (copies i.I G.hi ⊓ i.a.eval M) - size (copies i.I G.lo ⊓ i.a.eval M) := by
  rw [graded,size_down,pow_hi,pow_lo]

/-- We have reached a balanced model on one side, with the right ambient
length and at least the initial (recomputed!) kernel lengths. -/
structure Reached (M : Model P ℕ X) (G : Piece X Y) (m : Pack.{1} P ℕ) : Prop where
  balanced : m.M.Balanced
  mass : len m.X = len Y
  le (i : Test P) : i.Kernel → size (i.a.eval (G.act M)) ≤ size (i.a.eval m.M)

/-- Equality forced at the optimum. -/
structure Tight (x : Test P → ℝ) (M : Model P ℕ X)
    (G : Piece X Y) (m : Pack.{1} P ℕ) : Prop where
  finalTable : Represents m.M x
  initialTable : Represents (G.act M) x
  exact_kernel (i : Test P) : i.Kernel → G.graded M i = i.a.eval (G.act M)

/-- Splitting hypothesis in both applications of maximality. -/
def Slice (M : Model P ℕ X) (p q : Subobject X) :=
  ∃ m, Reached M (Piece.grade p q) m

namespace Reached

variable {G : Piece X Y} {M : Model P ℕ X} {m : Pack.{1} P ℕ}
variable (h : Reached M G m)
include h

lemma bound (r : Represents m.M x)
    (i : Test P) (hi : i.Kernel) : size (G.graded M i) ≤ len m.X * x i :=
  (size_strictMono.monotone (G.solutions M _ hi)).trans ((h.le i hi).trans_eq (r i))

lemma tight (hx : x ∈ tables P) {y} (r : Represents m.M y)
    (e : ∀ i : Test P, i.Kernel → y i = x i ∧ size (G.graded M i) = len m.X * y i) :
    Tight x M G m := by
  have eq (i : Test P) (hi : i.Kernel) : G.graded M i = i.a.eval (G.act M) := by
    refine (show G.graded M i ≤ _ from G.solutions M _ hi).eq_or_lt.resolve_right ?_
    intro lt
    refine (size_strictMono lt).not_ge ?_
    rw [(e i hi).2, ← r]; exact h.le i hi
  exact ⟨represents_via_kernel hx (fun i hi => by rw [r,(e i hi).1]),
    represents_via_kernel hx (fun i hi => by rw [← eq i hi,(e i hi).2,(e i hi).1,h.mass]),
    eq⟩

end Reached

namespace Optimal
private theorem eqs {a b t x y z p q : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (len : a + b = t)
    (hy : y ≤ x) (hz : z ≤ x) (y0 : a = 0 → y = x) (z0 : b = 0 → z = x)
    (hp : p ≤ a*y) (hq : q ≤ b*z) (total : p+q = t*x) :
    p = a*y ∧ q = b*z ∧ y = x ∧ z = x := by
  rw [← len, add_mul] at total
  have yx := mul_le_mul_of_nonneg_left hy ha
  have zx := mul_le_mul_of_nonneg_left hz hb
  refine ⟨by linarith, by linarith, ?_, ?_⟩
  · by_cases h : a = 0
    · exact y0 h
    · exact mul_left_cancel₀ h (by linarith)
  · by_cases h : b = 0
    · exact z0 h
    · exact mul_left_cancel₀ h (by linarith)


variable (opt : Optimal x) {M : Model P ℕ X} (h : Represents M x)
include opt h

lemma tight {G : Piece X Y} {H : Piece X Z} {m n : Pack.{1} P ℕ}
    (bot : G.lo = ⊥) (mid : G.hi = H.lo) (top : H.hi = ⊤)
    (s : Reached M G m) (t : Reached M H n) :
    Tight x M G m ∧ Tight x M H n := by
  obtain ⟨y,hy,r,y0⟩ := opt.side m s.balanced
  obtain ⟨z,hz,r',z0⟩ := opt.side n t.balanced
  have total (i) : size (G.graded M i) + size (H.graded M i) = len X * x i := by
    rw [G.size_graded,H.size_graded,bot,mid,top,copies_bot,copies_top,bot_inf_eq,
      top_inf_eq,size_bot,h i]; ring
  have mass : len m.X + len n.X = len X := by
    rw [s.mass,t.mass,G.len_eq,H.len_eq,bot,mid,top,size_bot,size_top]; ring
  have both (i : Test P) (hi : i.Kernel) :
      (y i = x i ∧ size (G.graded M i) = len m.X * y i) ∧
      (z i = x i ∧ size (H.graded M i) = len n.X * z i) := by
    induction i using (WellOrderingRel.isWellOrder.wf).induction with
    | h i ih =>
      have le := opt.best i hi y hy (fun k hk ki => (ih k ki hk).1.1)
      have le' := opt.best i hi z hz (fun k hk ki => (ih k ki hk).2.1)
      obtain ⟨p,q,u,v⟩ := eqs (len_nonneg _) (len_nonneg _) mass le le'
        (fun l => congrFun (y0 l) _) (fun l => congrFun (z0 l) _)
        (s.bound r i hi) (t.bound r' i hi) (total i)
      exact ⟨⟨u,p⟩,v,q⟩
  exact ⟨s.tight opt.mem r (fun i hi => (both i hi).1),
    t.tight opt.mem r' (fun i hi => (both i hi).2)⟩

theorem independent
    (K : Subobject X) (h₁ : Slice M ⊥ K) (h₂ : Slice M K ⊤)
    (i : Test P) :
    size (copies i.I K ⊓ i.a.eval M) = size K * x i := by
  obtain ⟨m,s⟩ := h₁
  obtain ⟨n,t⟩ := h₂
  let H := Piece.grade K ⊤
  have lo : H.lo = K := Piece.lo_grade le_top
  have hi : H.hi = ⊤ := Piece.hi_grade ..
  have z := (opt.tight h (Piece.lo_grade bot_le) ((Piece.hi_grade ..).trans lo.symm)
    hi s t).2
  have v := z.initialTable i
  rw [← H.quotient_PP M hi z.exact_kernel i, H.size_graded,H.len_eq,
    lo, hi, copies_top, top_inf_eq,h i,size_top] at v
  linarith only [v]

end Optimal
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Purify
