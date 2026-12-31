module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Point.Sprout.Node
import Mathlib.Order.Zorn

/-!
# Marginal lemma

For tests supported on a downward base, adding the other nodes doesn't
lower the fee. In particular projection guards can be checked globally.
-/

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Point.Sprout

open Set

variable {W : Field} {s : Set (Node W)} {n : Node W}
    {A C : Obs W (Var W)}

private theorem shadow {V : Type} {s : Set V} {A B C : Obs W V}
    (hc : On C.test s)
    (hr : ∀ i x, x ∈ A.test i → ∃ y ∈ B.test i, EqOn x y s) :
    fee A C ≤ fee B C := by
  let f : s → V := Subtype.val
  have hf : Function.Injective f := Subtype.val_injective
  have e : (C.project f hf).sub f = C := le_antisymm (by
    rintro i x ⟨y,h,e⟩
    exact hc (fun v hv => congrFun e ⟨v,hv⟩) h) (fun _ _ h => ⟨_,h,rfl⟩)
  rw [← e,fee_proj _ _ _ hf,fee_proj _ _ _ hf]
  refine fee_mono _ ?_
  rintro i _ ⟨x,h,rfl⟩
  obtain ⟨y,t,e⟩ := hr _ _ h
  exact ⟨y,t,funext fun v => (e v.prop).symm⟩

private theorem local_obs (hs : Base s) (h : Conj (ctx s) A) :
    On A.test (vars s) := by
  induction h with
  | top => exact fun _ _ _ _ _ => trivial
  | meet _ _ a b => exact fun _ _ _ e h => ⟨a e h.1,b e h.2⟩
  | gen h =>
    obtain ⟨n,hn,_,B,_,rfl⟩ := h
    intro i x y e
    have r : x ∘ n.vars = y ∘ n.vars := funext (by
      rintro (j|k)
      · exact e (hs hn j)
      · exact e hn)
    change x ∘ n.vars ∈ B.test i → y ∘ n.vars ∈ B.test i
    rw [r]; exact id

private theorem split (h : Conj (ctx (insert n s)) A) :
    ∃ B, Conj (ctx s) B ∧ ∃ Q ∈ n.L.rules.basis, B ⊓ Q.sub n.vars ≤ A := by
  induction h with
  | top => exact ⟨_,.top,_,n.L.rules.top,le_top⟩
  | gen h =>
    obtain ⟨m,e|h,a,Q,hQ,rfl⟩ := h
    · subst m
      exact ⟨_,.top,Q,hQ,inf_le_right⟩
    · exact ⟨_,.gen ⟨m,h,a,Q,hQ,rfl⟩,_,n.L.rules.top,inf_le_left⟩
  | meet _ _ x y =>
    obtain ⟨_,b,Q,hQ,l⟩ := x
    obtain ⟨_,c,R,hR,k⟩ := y
    obtain ⟨P,hP,t⟩ := n.L.rules.directed _ hQ _ hR
    exact ⟨_,b.meet c,_,hP,fun i _ h =>
      ⟨l i ⟨h.1.1,(t i h.2).1⟩,k i ⟨h.1.2,(t i h.2).2⟩⟩⟩

private theorem add_step (hs : Base s) (hc : On C.test (vars s)) (r : Ready s n) :
    ask (ctx s) C ≤ ask (ctx (insert n s)) C := by
  classical
  by_cases ns : n ∈ s
  · rw [insert_eq_of_mem ns]
  by_cases a : n ∈ active
  swap
  · apply ask_mono
    rintro _ ⟨m,e|h,t,k⟩
    · subst m; contradiction
    · exact ⟨m,h,t,k⟩
  refine le_iInf₂ (fun A h => ?_)
  obtain ⟨B,b,Q,q,t⟩ := split h
  have gate := active_eq.le a
  have pay := b.need.meet (gate.2 s hs r Q q)
  refine (pay.bound C).trans (shadow hc ?_)
  intro i x hx
  obtain ⟨v,hv⟩ := Obs.mem_left.mp hx.2
  let y (j : Var W) := if j.1 = n then v j.2 else x j
  have eq : EqOn x y (vars s) := by
    intro j h
    exact (ite_eq_right (fun e => ns (show n ∈ s by rw [← e]; exact h))).symm
  refine ⟨y,t i ⟨local_obs hs b eq hx.1,?_⟩,eq⟩
  have f : y ∘ n.vars = Sum.elim (x ∘ n.up) v := funext (by
    rintro (j|k)
    · exact (eq (r j)).symm
    · exact ite_eq_left rfl)
  change y ∘ n.vars ∈ Q.test i
  rwa [f]

private theorem union_ctx {S : Set (Set (Node W))} (d : DirectedOn (· ⊆ ·) S)
    (ne : S.Nonempty) (h : Conj (ctx (⋃₀ S)) A) : ∃ t ∈ S, Conj (ctx t) A := by
  induction h with
  | top => exact ⟨_,ne.some_mem,.top⟩
  | gen h =>
    obtain ⟨n,⟨t,ht,tn⟩,k⟩ := h
    exact ⟨_,ht,.gen ⟨n,tn,k⟩⟩
  | meet _ _ x y =>
    obtain ⟨_,hs,a⟩ := x
    obtain ⟨_,ht,b⟩ := y
    obtain ⟨_,hu,l,r⟩ := d _ hs _ ht
    exact ⟨_,hu,(a.mono (ctx_mono l)).meet (b.mono (ctx_mono r))⟩

public theorem marginal (hs : Base s) (hc : On C.test (vars s)) :
    ask (full W) C = ask (ctx s) C := by
  refine le_antisymm (ask_mono (ctx_mono (subset_univ _)) C) ?_
  obtain ⟨t,st,⟨bt,lt⟩,mx⟩ := zorn_subset_nonempty
    {t | Base t ∧ ask (ctx s) C ≤ ask (ctx t) C} (by
      intro S h d ne
      refine ⟨_,⟨Base.sUnion S (fun _ ht => (h ht).1),le_iInf₂ (fun A a => ?_)⟩,
        fun _ ht => subset_sUnion_of_mem ht⟩
      obtain ⟨_,ht,b⟩ := union_ctx d.directedOn ne a
      exact (h ht).2.trans (b.bound _)) s ⟨hs,le_rfl⟩
  have : t = univ := all_ready _ (fun n r =>
    mx ⟨bt.insert r,lt.trans (add_step bt (hc.mono (preimage_mono st)) r)⟩
      (subset_insert _ _) (mem_insert ..))
  subst t
  exact lt

public theorem activate (allow : n.allow)
    (safe : ∀ B ∈ n.L.rules.basis, Need (full W) (B.left.sub n.up)) :
    n ∈ active := by
  refine active_eq.ge ⟨allow,fun s hs r B h => ?_⟩
  have on : On (B.left.sub n.up).test (vars s) := by
    intro i x y e
    change x ∘ n.up ∈ B.left.test i → y ∘ n.up ∈ B.left.test i
    rw [show x ∘ n.up = y ∘ n.up from funext fun j => e (r j)]
    exact id
  exact (marginal hs on).symm.trans (safe B h)

public theorem solvent : ¬Need (full W) ⊥ := by
  rw [Need,marginal base_empty (fun _ _ _ _ => id)]
  have e : ask (ctx ∅) (⊥ : Obs W (Var W)) = ⊤ := by
    refine top_unique (le_iInf₂ (fun A a => ?_))
    have le : ⊤ ≤ A := by
      induction a with
      | top => exact le_rfl
      | meet _ _ x y => exact le_inf x y
      | gen h => obtain ⟨_,h,_⟩ := h; exact h.elim
    apply le_trans _ (fee_mono ⊥ le)
    exact (fee_impossible (A := (⊤ : Obs W (Var W))) (B := ⊥) (.of_forall fun _ => univ_nonempty)
      (fun h => h.exists.choose_spec.elim fun _ h => h)).ge
  rw [e]
  exact ENNReal.top_ne_zero

end OAI.NumberTheory.Langlands.BlochKato.TP.Point.Sprout
