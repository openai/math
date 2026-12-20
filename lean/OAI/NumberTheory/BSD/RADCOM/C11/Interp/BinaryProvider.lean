module
public import OAI.NumberTheory.BSD.RADCOM.C11.Interp.Binary
public import OAI.NumberTheory.BSD.RADCOM.C11.Interp.SecService
public import OAI.NumberTheory.BSD.RADCOM.EC.C11.CodeFacts
public import OAI.NumberTheory.BSD.RADCOM.EC.C11.PathFacts
import OAI.NumberTheory.BSD.RADCOM.C11.Interp.Cofinal
import OAI.NumberTheory.BSD.RADCOM.C11.Interp.Combine
import OAI.NumberTheory.BSD.RADCOM.C11.Interp.GrSecBasic
import OAI.NumberTheory.BSD.RADCOM.Cat.Stack.Matrix.Tensor
import OAI.NumberTheory.BSD.RADCOM.Cat.Stack.ColsTensor

/-! Compatibility of matching with binary products. -/

namespace OAI.NumberTheory.BSD.RADCOM.C11.GrAssign

open Sheet C11EC AG

variable {D : Sheet} [D.Linear KB] {I : Type} [Fintype I]
variable {W : D.Ob} {Ω : Type} {C : Ω → Sheet}
variable [∀ ω, (C ω).Linear KB] [∀ ω, (C ω).Length] [D.Length]
variable {Λ : Type} [Fintype Λ] {X : (ω : Ω) → (C ω).Ob}
variable {gr : GrAssign X W} {ops : (ω : Ω) → GaugeOp (X ω) I}
variable {sel : Selector W.End Λ} {T : Λ → Matrix I I ℤ}
variable {P : GaugeOp W I}
variable [GaugeOp.SecService]
variable {I₁ Λ₁ : Type} [Fintype I₁] [Fintype Λ₁]
variable {X₁ : (ω : Ω) → (C ω).Ob} {W₁ : D.Ob}
variable {gr₁ : GrAssign X₁ W₁} {ops₁ : (ω : Ω) → GaugeOp (X₁ ω) I₁}
variable {sel₁ : Selector W₁.End Λ₁} {T₁ : Λ₁ → Matrix I₁ I₁ ℤ}
variable {P₁ : GaugeOp W₁ I₁}
variable {f : ∀ ω, (C ω).Arr} {F : D.Arr}


section
omit [D.Linear KB] [D.Length] [GaugeOp.SecService]

theorem arr_cols_eq {ι : Type} [Finite ι] (p : W.End) : (p.cols ι).arr = p.arr.cols ι :=
  W.colsMap_eq _ p.on

theorem extend {p : W.End} (hf : F :ₒ W₁ ⟶ W) (q : W₁.End)
    (h : F ⊚ q.arr = p.arr ⊚ F) {ι : Type} [Finite ι] (U : D.Cut) :
    (p.cols ι).arr.map ((F.cols ι).map U) = (F.cols ι).map ((q.cols ι).arr.map U) := by
  rw [arr_cols_eq, arr_cols_eq, ← Arr.map_comp, ← Arr.map_comp, ← Arr.cols_comp,
    ← h, Arr.cols_comp]
  · exact q.on.tgt.trans hf.src.symm
  · exact hf.tgt.trans p.on.src.symm

end

omit [Fintype Λ₁] in
theorem reindexMatch [PathFacts] [D.Ranked]
    (h : gr.Setup sel T)
    (e : I₁ ≃ I) (l : Λ₁ ≃ Λ)
    (gb : gr₁.Reindex gr f F)
    (ob : ∀ ω, (ops₁ ω).Reindex (ops ω) e (f ω))
    (pb : P₁.Reindex P e F)
    (sb : ∀ t, F ⊚ (sel₁ {t}).arr = (sel {l t}).arr ⊚ F)
    (tb : ∀ t, (T (l t)).submatrix e e = T₁ t)
    (comm : ∀ s, P.Comm (sel s))
    (w) (m₁ : gr₁.MatchAt ops₁ sel₁ T₁ P₁ (w ∘ e)) :
    gr.MatchAt ops sel T P w := by
  intro a L d S hL hs
  refine match_of_ge h comm hL hs ?_
  intro t
  obtain ⟨t,rfl⟩ := l.surjective t
  have hs₁ : Large T₁ (w ∘ e) d S := {
    pos := hs.pos
    lt := hs.lt
    pos_add := fun i => by rw [← qval_reindex e (tb i)]; exact hs.pos_add _
    lt_add := fun i => by rw [← qval_reindex e (tb i)]; exact hs.lt_add _
  }
  rw [← pb.reindex_sec (hL.add (isTwist_adj (h.symm (l t)) a w)) (hs.pos_add _),
    adj_reindex (h.symm _) e (tb t), qval_reindex e (tb t),
    extend pb.on _ (sb t), ← m₁ _ hL hs₁ t, ← extend pb.on _ (sb t)]
  apply Arr.map_mono
  have le := gb (fun i => (ops₁ i).sec_le_full (a ∘ e) (w ∘ e) L d S)
  refine le.trans_eq ?_
  exact congrArg (gr.cut S) (funext fun i => (ob i).reindex_sec hL hs.pos _ _ _)

section Product

variable [D.Tensor] [D.Rectangle]
variable [∀ ω, (C ω).Tensor] [∀ ω, (C ω).Rectangle]
variable {I₂ Λ₂ : Type} [Fintype I₂] [Fintype Λ₂]
variable {X₂ : (ω : Ω) → (C ω).Ob} {W₂ : D.Ob}
variable {gr₂ : GrAssign X₂ W₂} {ops₂ : (ω : Ω) → GaugeOp (X₂ ω) I₂}
variable {sel₂ : Selector W₂.End Λ₂} {T₂ : Λ₂ → Matrix I₂ I₂ ℤ}
variable {P₂ : GaugeOp W₂ I₂}

omit [D.Linear KB] [D.Length] [GaugeOp.SecService] in
theorem extendTensor {p : W.End} (hf : F :ₒ W₁ * W₂ ⟶ W)
    (q₁ : W₁.End) (q₂ : W₂.End)
    (h : F ⊚ (q₁.arr * q₂.arr) = p.arr ⊚ F) {ι : Type} [Finite ι] {U V : D.Cut}
    (hu : U ≤ (W₁.cols ι).full) (hv : V ≤ (W₂.cols ι).full) :
    (p.cols ι).arr.map ((W.sel (fun x : ι => (x,x))).map
      ((F.cols (ι × ι)).map (W₁.rowsTensor W₂ ι ι U V))) =
    (W.sel (fun x : ι => (x,x))).map ((F.cols (ι × ι)).map (W₁.rowsTensor W₂ ι ι
      ((q₁.cols ι).arr.map U) ((q₂.cols ι).arr.map V))) := by
  rw [arr_cols_eq, ← Arr.map_comp, ← W.sel_cols W p.on, Arr.map_comp, ← arr_cols_eq,
    extend hf (q₁.tensor q₂) h]
  simp only [arr_cols_eq, Ob.Hom.arr_tensor, W₁.map_cols_rowsTensor W₂ _ _ q₁.on q₂.on hu hv]

variable [PathFacts]
variable (h : gr.Setup sel T) (h₁ : gr₁.Setup sel₁ T₁) (h₂ : gr₂.Setup sel₂ T₂)
variable (e : I₁ ⊕ I₂ ≃ I) (l : Λ₁ × Λ₂ ≃ Λ)
variable (gb : gr₁.Product gr₂ gr f F)
    (ob : ∀ ω, (ops₁ ω).Product (ops₂ ω) (ops ω) e (f ω))
    (pb : P₁.Product P₂ P e F)
    (sb : ∀ t u, F ⊚ ((sel₁ {t}).arr * (sel₂ {u}).arr) = (sel {l (t,u)}).arr ⊚ F)
    (tb : ∀ t u, (T (l (t,u))).submatrix e e = Matrix.fromBlocks (T₁ t) 0 0 (T₂ u))
    (comm : ∀ s, P.Comm (sel s))

local notation "l₁" => e ∘ Sum.inl
local notation "l₂" => e ∘ Sum.inr

variable (w : I → ℤ)
    (m₁ : gr₁.MatchAt ops₁ sel₁ T₁ P₁ (w ∘ e ∘ Sum.inl))
    (m₂ : gr₂.MatchAt ops₂ sel₂ T₂ P₂ (w ∘ e ∘ Sum.inr))

include gb ob

omit [GaugeOp.SecService] in
theorem combine_grSec (valid : gr.Valid KB)
    (a : I → Γ) {L₁ L₂ d₁ d₂} (hL₁ : IsTwist L₁ d₁) (hL₂ : IsTwist L₂ d₂)
    (hd : 2 ≤ d₁) (lt : d₁ < d₂) (S : Finset Γ) :
    (W.sel (fun x : S => (x,x))).map ((F.cols (S × S)).map (W₁.rowsTensor W₂ S S
      (gr₁.grSec ops₁ (a ∘ l₁) (w ∘ l₁) L₁ d₁ S)
      (gr₂.grSec ops₂ (a ∘ l₂) (w ∘ l₂) L₂ d₂ S))) ≤
    gr.grSec ops a w (L₁ + L₂) (d₁ + d₂) S := by
  apply (Arr.map_mono _ (gb (fun i => (ops₁ i).sec_le_full ..)
    (fun i => (ops₂ i).sec_le_full ..))).trans
  refine valid.picks ?_ (fun i => (ops i).sec_le_full ..) _
    (fun i => ((ob i).combine_sec hL₁ hL₂ hd lt a w S).le)
  intro i
  exact (Arr.map_le_full ..).trans_eq (congrArg Ob.full ((ob i).on.cols _).tgt)

variable [D.Ranked]
include pb sb tb comm h h₁ h₂ m₁ m₂

theorem product_eq
    (a : I → Γ) {L₁ L₂ d₁ d₂} (hL₁ : IsTwist L₁ d₁) (hL₂ : IsTwist L₂ d₂)
    (hd : 2 ≤ d₁) (lt : d₁ < d₂) {S : Finset Γ} (hs : Large T w (d₁ + d₂) S)
    (hs₁ : Large T₁ (w ∘ l₁) d₁ S) (hs₂ : Large T₂ (w ∘ l₂) d₂ S)
    (hd' : ∀ t, 2 ≤ d₁ + qval (T₁ t) (w ∘ l₁))
    (lt' : ∀ t u, d₁ + qval (T₁ t) (w ∘ l₁) < d₂ + qval (T₂ u) (w ∘ l₂)) :
    ∀ t, ((sel {t}).cols S).arr.map (gr.grSec ops a w (L₁ + L₂) (d₁ + d₂) S) =
      ((sel {t}).cols S).arr.map (P.sec a w
        (L₁ + L₂ + adj a w (T t)) (d₁ + d₂ + qval (T t) w) S) := by
  refine match_of_ge h comm (hL₁.add hL₂) hs ?_
  intro t
  obtain ⟨⟨t,u⟩,rfl⟩ := l.surjective t
  rw [adj_blocks (h.symm _) e (tb t u), qval_blocks e (tb t u),
    add_add_add_comm L₁, add_add_add_comm d₁,
    ← pb.combine_sec (hL₁.add (isTwist_adj (h₁.symm t) _ _))
      (hL₂.add (isTwist_adj (h₂.symm u) _ _)) (hd' t) (lt' t u),
    extendTensor pb.on _ _ (sb t u) (P₁.sec_le_full ..) (P₂.sec_le_full ..),
    ← m₁ _ hL₁ hs₁ t, ← m₂ _ hL₂ hs₂ u,
    ← extendTensor pb.on _ _ (sb t u) (h₁.valid.grSec_le_full ..) (h₂.valid.grSec_le_full ..)]
  exact Arr.map_mono _ (combine_grSec e gb ob w h.valid a hL₁ hL₂ hd lt S)

open Filter

theorem productMatch [CodeFacts] : gr.MatchAt ops sel T P w := by
  refine cofinal_match h comm ?_
  intro a t b
  let v₁ := fun i => qval (T₁ i) (w ∘ l₁)
  let v₂ := fun j => qval (T₂ j) (w ∘ l₂)
  have bd : ∀ᶠ d in atTop, max b 2 ≤ d ∧
      (∀ i, |2 * v₁ i| < d) ∧ ∀ j, |2 * v₂ j| < d :=
    (eventually_ge_atTop _).and ((eventually_all.mpr fun _ => eventually_gt_atTop _).and
      (eventually_all.mpr fun _ => eventually_gt_atTop _))
  obtain ⟨d,hd,b₁,b₂⟩ := bd.exists
  simp only [abs_lt, v₁, v₂] at b₁ b₂
  have twist (n : ℤ) : IsTwist (n • theta) n := by simpa using isTwist_theta.zsmul n
  refine ⟨_, _, ?_, (twist d).add (twist (2*d)), fun S hs => ?_⟩
  · omega
  have := hs.lt
  refine product_eq h h₁ h₂ e l gb ob pb sb tb comm w m₁ m₂ a (twist d) (twist (2*d))
    (by omega) (by omega) hs ?_ ?_ ?_ ?_ t
  · refine ⟨by omega, by omega, fun i => ?_, fun i => ?_⟩ <;> have := b₁ i <;> omega
  · refine ⟨by omega, by omega, fun i => ?_, fun i => ?_⟩ <;> have := b₂ i <;> omega
  · intro i; have := b₁ i; omega
  · intro i j; have := b₁ i; have := b₂ j; omega

end Product

public theorem binaryService [CodeFacts] [PathFacts] : BinaryService where
  cofinal := cofinal_match
  zero := zero_match
  reindex h := fun _ => reindexMatch h
  product h := fun h₁ => fun h₂ => fun e l gb ob pb sb tb comm w m₁ m₂ =>
    productMatch h h₁ h₂ e l gb ob pb sb tb comm w m₁ m₂

end OAI.NumberTheory.BSD.RADCOM.C11.GrAssign
