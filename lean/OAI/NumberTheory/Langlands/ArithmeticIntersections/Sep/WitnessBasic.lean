module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Sep.Sheet.SheetCost

/-!
# Witness calculus
-/

@[expose] public section

set_option autoImplicit false

noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Sep

open Filter Blk
open scoped Ac Classical

variable {F : Type} [Field F] (S : Sheet F)
  {B : Type} {s : Assay F B} {p : B → ℕ+} {A D E A' D' : Row s.C}
  {R R' T T' C C' : Type}

namespace Sheet

namespace Budget

variable {S} {K : ℕ+} {u : C → ℝ} {v : C' → ℝ} {M N : Matrix C' C F} {d e : ℝ}

lemma zero : S.Budget K u v 0 d := fun _ _ h => (h rfl).elim

lemma mono (h : S.Budget K u v M d) (de : d ≤ e) :
    S.Budget K u v M e := fun _ _ a => (h _ _ a).trans (by gcongr)

lemma add (h : S.Budget K u v M d) (k : S.Budget K u v N d) :
    S.Budget K u v (M+N) d := by
  intro i j a
  apply add_le_of_le_sub_right
  exact S.log_add_le K (fun b => le_sub_iff_add_le.mpr (h i j b))
    (fun b => le_sub_iff_add_le.mpr (k i j b)) a

lemma mul [Fintype C'] {w : T → ℝ} {N : Matrix T C' F}
    (h : S.Budget K v w N e) (k : S.Budget K u v M d) :
    S.Budget K u w (N * M) (d+e) := by
  intro i j a
  apply add_le_of_le_sub_right
  apply S.log_sum_le K _ _ a
  intro c b
  obtain ⟨b,p⟩ := mul_ne_zero_iff.mp b
  rw [S.log_mul K b p]
  linarith only [h _ _ b, k _ _ p]

lemma eye {w : C → ℝ} (h : ∀ j, u j ≤ w j + d) :
    S.Budget K u w eye d := by
  intro i j
  by_cases a : i = j
  · simpa [eye_eq,a] using h j
  · simp [eye_eq,a]

lemma charge (h : S.Budget K u v M d) (i j) :
    (S.tariff K).charge (M i j) + u j ≤ (v i : WithBot ℝ) + d := by
  rcases eq_or_ne (M i j) 0 with a|a
  · rw [a,charge_zero,WithBot.bot_add]; exact bot_le
  rw [S.charge K a]; exact_mod_cast h i j a

end Budget

namespace Cols

variable {S} {K : ℕ+} [Fintype R] [Fintype T]
  {X : Tri F R T C} {Y : Tri F R' T' C'}
  {M N : Matrix (R' × T') (R × T) F} {d e : ℝ}

lemma via_eye [Fintype C] {Y : Tri F R' T' C}
    (h : M * X.mat = Y.mat) (k : ∀ j, X.score j ≤ Y.score j + d) :
    S.Cols K X Y M d :=
  ⟨eye,by rw [mul_eye,h], .eye k⟩

variable [Fintype C']

lemma zero : S.Cols K X Y 0 d :=
  ⟨0,by simp, .zero⟩

lemma mono (h : S.Cols K X Y M d) (de : d ≤ e) :
    S.Cols K X Y M e := by
  obtain ⟨_,a,b⟩ := h
  exact ⟨_,a,b.mono de⟩

lemma add (h : S.Cols K X Y M d) (k : S.Cols K X Y N d) :
    S.Cols K X Y (M+N) d := by
  obtain ⟨_,a,b⟩ := h
  obtain ⟨_,c,d⟩ := k
  exact ⟨_,by rw [Matrix.add_mul,a,c,Matrix.mul_add],b.add d⟩

lemma shift (h : S.Cols K X Y M d) (t : ℝ) :
    S.Cols K (X.shift t) (Y.shift t) M d := by
  obtain ⟨_,a,b⟩ := h
  refine ⟨_,a, fun i j c => ?_⟩
  simp only [Tri.shift, Tri.bump]
  linarith only [b _ _ c]

lemma mul [Fintype R'] [Fintype T'] {R'' T'' C'' : Type} [Fintype C'']
    {Z : Tri F R'' T'' C''} {N : Matrix (R'' × T'') (R' × T') F}
    (h : S.Cols K Y Z N e) (k : S.Cols K X Y M d) :
    S.Cols K X Z (N * M) (d+e) := by
  obtain ⟨_,a,b⟩ := h
  obtain ⟨_,c,d⟩ := k
  refine ⟨_,?_,b.mul d⟩
  rw [Matrix.mul_assoc,c,← Matrix.mul_assoc,a,Matrix.mul_assoc]

lemma le [Fintype C] {Y : Tri F R T C'} (h : S.Cols K X Y eye d)
    (hx : X.Sound) (hy : Y.Sound) :
    (S.raw K).val X ≤ (S.raw K).val Y + d := by
  obtain ⟨N,a,b⟩ := h
  rw [eye_mul] at a
  exact (S.law K).col_le hy hx N a d b.charge

end Cols

end Sheet

namespace Assay

/-- Row-tape evaluation of a homogeneous arrow. -/
def band (s : Assay F B) (p : B → ℕ+) {A D : Row s.C} (a : A.Same D)
    (f : Mor A.obj D.obj) (K : ℕ+) :=
  lane (Assay.tapeCast p a) (s.ev f K)

variable (s p)

lemma band_aid (K) : s.band p (.refl A) (aid _) K = eye := by
  rw [band, tapeCast_refl, ev_aid, ← eye_eq, lane_eye]

lemma band_zero (a : A.Same D) (K) : s.band p a 0 K = 0 := by
  ext; simp [band, ev_zero, lane_apply]

lemma band_add (a : A.Same D) (f g) (K) :
    s.band p a (f + g) K = s.band p a f K + s.band p a g K := by
  ext; simp [band, ev_add, lane_apply]; split <;> simp

lemma band_seq (a : A.Same D) (b : D.Same E) (f g) (K) :
    s.band p (a.trans b) (f ≫ₐ g) K = s.band p b g K * s.band p a f K := by
  simp [band, ev_seq, lane_mul, tapeCast_trans]

lemma proj_mat (x : s.Page p A) (π : A.Proj D) (K) :
    ((x.proj π).tri K).mat = s.band p π.same π.hom K * (x.tri K).mat :=
  send_mat ..

end Assay

namespace Sheet

namespace Witness
variable {S} {x : s.Page p A} {y : s.Page p D} {f g : Mor A.obj D.obj}

lemma same (h : S.Witness x f y) : A.Same D := h.choose

lemma ev (h : S.Witness x f y) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ K in S.U, S.Cols K (x.tri K) (y.tri K) (s.band p h.same f K) ε :=
  h.choose_spec ε he

lemma mk (a : A.Same D)
    (h : ∀ ε : ℝ, 0 < ε → ∀ᶠ K in S.U, S.Cols K (x.tri K) (y.tri K) (s.band p a f K) ε) :
    S.Witness x f y := ⟨a,h⟩

lemma of_cols (a : A.Same D)
    (h : ∀ K, S.Cols K (x.tri K) (y.tri K) (s.band p a f K) 0) :
    S.Witness x f y :=
  mk a fun _ he => .of_forall fun K => (h K).mono he.le

lemma zero (a : A.Same D) : S.Witness x 0 y := of_cols a fun _ => by
  rw [s.band_zero]; exact .zero

lemma aid : S.Witness x (aid _) x := of_cols .rfl fun _ => by
  rw [s.band_aid]; exact .via_eye (eye_mul _) (by simp)

lemma add (h : S.Witness x f y) (k : S.Witness x g y) : S.Witness x (f+g) y :=
  mk h.same fun _ he => by
    filter_upwards [h.ev he,k.ev he] with K i j
    rw [s.band_add]; exact i.add j

lemma seq (h : S.Witness x f y) {z : s.Page p E} {g}
    (k : S.Witness y g z) : S.Witness x (f ≫ₐ g) z :=
  mk (h.same.trans k.same) fun ε he => by
    filter_upwards [h.ev (half_pos he),k.ev (half_pos he)] with K i j
    rw [s.band_seq]
    simpa only [add_halves] using j.mul i

lemma shift (h : S.Witness x f y) (t : ℝ) :
    S.Witness (x.shift t) f (y.shift t) :=
  mk h.same fun _ he => (h.ev he).mono (fun _ i => i.shift t)

lemma shift_mono {t u : ℝ} (h : t ≤ u) :
    S.Witness (x.shift t) (Langlands.aid _) (x.shift u) :=
  of_cols .rfl fun _ => by
    rw [s.band_aid]
    exact .via_eye (eye_mul _) (fun _ => by rw [add_zero]; exact add_le_add le_rfl h)

lemma proj (π : A.Proj D) : S.Witness x π.hom (x.proj π) :=
  of_cols π.same fun K => .via_eye (s.proj_mat p x π K).symm (fun _ => le_add_of_nonneg_right le_rfl)

lemma proj_iff (π : A.Proj E) (g) :
    S.Witness (x.proj π) g y ↔ S.Witness x (π.hom ≫ₐ g) y := by
  refine ⟨fun h => (proj π).seq h, fun h => ?_⟩
  let a := π.same.symm.trans h.same
  refine mk a fun _ he => ?_
  filter_upwards [h.ev he] with K i
  obtain ⟨M,m,t⟩ := i
  exact ⟨M, by rw [s.proj_mat,← Matrix.mul_assoc,← s.band_seq,m],t⟩

lemma proj_iso (e : A.Iso D) :
    (S.rel s p).Iso x e (x.proj e.proj) :=
  ⟨proj e.proj, (proj_iff e.proj _).mpr (by simpa [Row.Iso.proj] using aid (x := x) (S := S))⟩

end Witness
end Sheet
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Sep
