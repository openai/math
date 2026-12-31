module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Forms.Oculus.ViewPrice
public import OAI.NumberTheory.Langlands.FundamentalCurve.Forms.Expr
import Mathlib.Analysis.Real.Cardinality

/-!
# Descending budgets and symbols
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Forms
open CategoryTheory Sites Cardinal Filter

variable {k : Type} [Field k] {R S : CommAlgCat.{0} k}


namespace Oculus
open Budget

variable [HaveComponent k] {d : Deco R} (r : Rooted d)

lemma sees_approved {t} (h : Cost.Approved d t) :
    ∀ᶠ v in views R, ∀ w : r.Lift v,
      ∃ s, Cost.Approved w.dec s ∧ Cost.push v.f '' s = t := by
  induction h with
  | @pack _ _ x c p hp h =>
    filter_upwards [sees_count x,sees_mask p,r.sees_trust hp,sees_packs h]
    rintro v ⟨y,e⟩ ⟨q,rfl⟩ H J w
    refine ⟨_,.pack (H w q rfl) (J q y rfl e), ?_⟩
    rw [← Set.range_comp]
    congr 1
    funext i
    exact Prod.ext (e i) rfl
  | empty => exact Eventually.of_forall fun _ _ => ⟨_,.empty,Set.image_empty _⟩
  | union _ _ ih jh =>
    filter_upwards [ih,jh] with v H I w
    obtain ⟨_,h,rfl⟩ := H w
    obtain ⟨_,i,rfl⟩ := I w
    exact ⟨_,.union h i,Set.image_union ..⟩

lemma sees_pb {x} (h : x ∈ d.pb) :
    ∀ᶠ v in views R, ∀ w : r.Lift v, ∃ y ∈ w.dec.pb, v.f y = x := by
  change x ∈ Algebra.adjoin k d.generators at h
  induction h using Algebra.adjoin_induction with
  | mem x hx =>
    rcases hx with h | ⟨p,hp,h⟩
    · filter_upwards [sees x]
      rintro v ⟨y,rfl⟩ w
      exact ⟨y,w.dec.pb_idem (v.inj <| by rw [map_mul]; exact h),rfl⟩
    · filter_upwards [sees x,sees_mask p,r.sees_trust hp,sees_packable h]
      rintro v ⟨y,rfl⟩ ⟨q,rfl⟩ H J w
      exact ⟨y,w.dec.pb_pack (H w q rfl) (J q _ rfl (fun _ => map_pow ..)),rfl⟩
  | algebraMap a => exact Eventually.of_forall fun v _ =>
      ⟨_,Subalgebra.algebraMap_mem _ a,v.f.hom.commutes a⟩
  | add _ _ _ _ ih jh =>
    filter_upwards [ih,jh] with v H I w
    obtain ⟨_,h,rfl⟩ := H w
    obtain ⟨_,i,rfl⟩ := I w
    exact ⟨_,add_mem h i,map_add ..⟩
  | mul _ _ _ _ ih jh =>
    filter_upwards [ih,jh] with v H I w
    obtain ⟨_,h,rfl⟩ := H w
    obtain ⟨_,i,rfl⟩ := I w
    exact ⟨_,mul_mem h i,map_mul ..⟩

variable [Points k]

lemma sees_budget {b : Budget R} (h : b.Valid d) :
    ∀ᶠ v in views R, ∀ w : r.Lift v, ∃ b' : Budget v.A, b'.Valid w.dec ∧ b'.map v.f = b := by
  cases b
  rename_i c a ha t ht n
  cases c
  rename_i u s hs
  change Cost.Approved d u at h
  filter_upwards [sees_approved r h] with v H w
  obtain ⟨u',h',rfl⟩ := H w
  exact ⟨⟨⟨u',s,hs⟩,a,ha,t,ht,n⟩,h',rfl⟩

variable [Points.AccessAPI k]

lemma sees_pb_phi {p} (h : p ∈ LinearMap.range (Phi.map d.inc)) :
    ∀ᶠ v in views R, ∀ (w : r.Lift v) (q), Phi.map v.f q = p →
      q ∈ LinearMap.range (Phi.map w.dec.inc) := by
  obtain ⟨x,rfl⟩ := h
  obtain ⟨t,ht,H⟩ := x.finite_supp
  let := ht.fintype
  filter_upwards [countably (fun i : t => sees_pb r i.val.prop)] with v hv w q e
  obtain ⟨y,rfl⟩ := H w.hom.pbMap (fun _ _ e =>
    Subtype.ext (v.inj (congrArg Subtype.val e))) (by
      intro a ha
      obtain ⟨b,hb,h⟩ := hv ⟨a,ha⟩ w
      exact ⟨⟨b,hb⟩,Subtype.ext h⟩)
  refine ⟨y,Phi.map_injective v.inj ?_⟩
  rw [e,← Phi.map_comp,← Phi.map_comp,w.hom.pbMap_inc]

omit [HaveComponent k] in
lemma sees_phi_count (x : ℕ → Phi R) :
    ∀ᶠ v in views R, ∃ y : ℕ → Phi v.A, ∀ n, Phi.map v.f (y n) = x n := by
  filter_upwards [countably (fun n => sees_phi (x n))] with _ h
  exact Classical.skolem.mp h

omit [HaveComponent k] in
lemma sees_pays_id {b : Budget R} {p t} (h : b.Pays (𝟙 R) d p t) :
    ∀ᶠ v in views R, ∀ (w : r.Lift v) (b' : Budget v.A) (q),
      b'.map v.f = b → Phi.map v.f q = p → b'.Pays (𝟙 _) w.dec q t := by
  filter_upwards [sees_pays r h] with v hv w b' q e
  exact hv w ⟨_,b',𝟙 _,v.f,by simp,e⟩ q

lemma sees_symbol (X : Symbol d) :
    ∀ᶠ v in views R, ∀ w : r.Lift v, ∃ Y, Symbol.map w.hom Y = X := by
  obtain ⟨b,hb,E⟩ := X.isSymbol.entry
  obtain ⟨c,hc,D⟩ := X.isSymbol.difference
  filter_upwards [sees_phi_count X, countably (fun n => sees_pb_phi r (X.isSymbol.pb n)),
    sees_budget r hb, sees_budget r hc, countably (fun n => sees_pays_id r (E n)),
    many mk_real.le fun ε => countably fun nm : ℕ × ℕ => when
      (fun h : c.Pays (𝟙 R) d (X nm.1 - X nm.2) ε => sees_pays_id r h)]
  rintro v ⟨y,e⟩ P B C E' D' w
  obtain ⟨_,hb,eb⟩ := B w
  obtain ⟨_,hc,ec⟩ := C w
  refine ⟨Symbol.mk y ⟨fun n => P n w _ (e n), ⟨_,hb,fun n => E' n w _ _ eb (e n)⟩,
    ⟨_,hc,?_⟩⟩,Symbol.ext _ _ e⟩
  intro ε h
  filter_upwards [D ε h] with nm H
  exact D' _ _ H w _ _ ec (by rw [map_sub,e,e])

open scoped TensorProduct

lemma sees_expr (x : Expr d) :
    ∀ᶠ v in views R, ∀ w : r.Lift v, ∃ y, Expr.map w.hom y = x := by
  induction x using TensorProduct.inductionOn with
  | tmul a X =>
    filter_upwards [sees_real a,sees_symbol r X]
    rintro v ⟨b,rfl⟩ H w
    obtain ⟨_,rfl⟩ := H w
    exact ⟨_,Expr.map_tmul ..⟩
  | add _ _ ih jh =>
    filter_upwards [ih,jh] with v H J w
    obtain ⟨_,rfl⟩ := H w
    obtain ⟨_,rfl⟩ := J w
    exact ⟨_,map_add ..⟩

omit [HaveComponent k] [Points.AccessAPI k] in
lemma expr_inj {r : Rooted d} {v} (w : r.Lift v) :
    Function.Injective (Expr.map w.hom) := by
  refine TensorProduct.map_injective_of_flat_flat
    ((Reals.map v.rf).toLinearMap.restrictScalars ℚ) (Symbol.map w.hom) v.real_inj ?_
  intro x y e
  exact Symbol.ext _ _ fun n => Phi.map_injective v.inj (congrArg (Symbol.eval n) e)

variable {b : Budget S} {g : S ⟶ R} {t : ℝ}

omit [HaveComponent k] in
lemma sees_tail {X : Symbol d} (h : b.Tail g X t) :
    ∀ᶠ v in views R, ∀ (w : r.Lift v) (s : v.Plan b g) (Y), Symbol.map w.hom Y = X →
      s.b'.Tail s.g' Y t := by
  filter_upwards [countably fun n => when
    (fun h : b.Pays g d (X n) t => sees_pays r h)]
  rintro v H w s Y rfl
  filter_upwards [h] with n hn
  exact H n hn w s (Y n) rfl

private def ShortTail (b : Budget S) (g : S ⟶ R) (m : ℝ) (t : ℝ) :=
  Short (fun u : Expr d => ∃ a x, ‖a‖ ≤ m ∧ b.Tail g x t ∧ u = a ⊗ₜ[ℚ] x)

private lemma sees_st {k' m} {x : Expr d} (h : ShortTail b g m t k' x) :
    ∀ᶠ v in views R, ∀ (w : r.Lift v) (s : v.Plan b g),
      ∃ y, Expr.map w.hom y = x ∧ ShortTail s.b' s.g' m t k' y := by
  induction h with
  | zero => exact Eventually.of_forall fun _ _ _ => ⟨_,map_zero _,Short.zero⟩
  | of h =>
    obtain ⟨a,X,ha,hX,rfl⟩ := h
    filter_upwards [sees_real a,sees_symbol r X,sees_tail r hX]
    rintro v ⟨_,rfl⟩ P H w s
    obtain ⟨_,rfl⟩ := P w
    rw [v.norm_real] at ha
    exact ⟨_,Expr.map_tmul ..,Short.of ⟨_,_,ha,H w s _ rfl,rfl⟩⟩
  | add _ _ ih jh =>
    filter_upwards [ih,jh] with v H J w s
    obtain ⟨_,rfl,i⟩ := H w s
    obtain ⟨_,rfl,j⟩ := J w s
    exact ⟨_,map_add ..,Short.add i j⟩

lemma sees_tiny {x : Expr d} {N} (h : b.Tiny g N x t) :
    ∀ᶠ v in views R, ∀ (w : r.Lift v) (s : v.Plan b g),
      ∃ y, Expr.map w.hom y = x ∧ s.b'.Tiny s.g' N y t :=
  sees_st r h

end Oculus
end OAI.NumberTheory.Langlands.FundamentalCurve.Forms
