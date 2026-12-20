module

public import OAI.NumberTheory.HeckeWeil.Prism.Sale.Mount
import OAI.NumberTheory.HeckeWeil.T.Basic.Score
import OAI.NumberTheory.HeckeWeil.T.Basic.Norm
import OAI.NumberTheory.ExtendedRiemannHypothesis.Price.View.Push
import OAI.NumberTheory.Transcendence.Tensor.Layout.Restrictions

namespace OAI.NumberTheory.HeckeWeil.Prism.SaleProof

open T
open OAI.NumberTheory.ExtendedRiemannHypothesis (View)

variable {K : Type} [Field K] {T : Tariff K} [Quiet T] [Price.ScoreRules] (P : Price Site T)

attribute [local instance] Quiet.full

open OAI.NumberTheory.Transcendence.Tensor

private lemma send_full {F G : Feat K} [Finite F.X] [Finite G.X]
    (g : F.X → G.X) (loc : G.v.comap g ≤ F.v)
    {a} {c : F.X → K} (has : F.v.Has a c)
    (eqn : G.val = View.push g (fun x => c x * F.val x))
    {fee : ℝ} (le : ∀ x, F.val x ≠ 0 → G.s (g x) ≤ F.s x + shade T (c x) + fee) :
    G.score P ≤ F.score P + ↑fee := by
  classical
  let L := F.v.layout
  let M := G.v.layout
  let r (b) := Quotient.map g (sa := F.v.setoid b) (sb := G.v.setoid b)
    (fun _ _ e => loc (s := b) e)
  let R (x : F.v.Space) : G.v.Space := fun b => r b (x b)
  let coeff := Quotient.lift c (s := F.v.setoid a) (fun _ _ e => has e)
  let C (x : F.v.Space) := coeff (x a)
  have hR : L.Local M R := fun b _ _ => congrArg (r b)
  have hC : L.At a C := fun _ _ => congrArg coeff
  have eR (x) : R (F.v.encode x) = G.v.encode (g x) := rfl
  have eC (x) : C (F.v.encode x) = c x := rfl
  let A : Matrix _ _ K := .of fun y x => (if R x = y then (1 : K) else 0) * C x
  have hA : IsLocal L M A :=
    (Layout.pure_eq (hR.comp (M.local_snd L)) (M.local_fst L)).mul
      (hC.pure.pull (M.local_snd L))
  have eA : mv A (F.v.expand F.val) = G.v.expand G.val := by
    let := Fintype.ofFinite F.X
    let := Fintype.ofFinite F.v.Space
    unfold View.expand
    rw [eqn, View.push_push]
    funext y
    rw [mv, finsum_eq_sum_of_fintype]
    simp_rw [mul_comm (A y _)]
    rw [View.sum_push_mul, View.push_apply]
    apply Finset.sum_congr rfl
    intro x _
    simp only [A, Matrix.of_apply, eR, eC, Function.comp_apply]
    split <;> simp [mul_comm]
  obtain ⟨t, ht, et⟩ := G.hs.extend_layout
  let s := t ∘ R - fun x => shade T (C x)
  have hs : L.view.Score s :=
    (ht.comap _ (fun b => hR b)).sub (.site a fun _ _ e => congrArg _ (hC _ _ e))
  have toll : T.toll s t A ≤ ↑(0 : ℝ) := by
    apply T.toll_le_of_nonarch Quiet.ultra
    intro y x
    dsimp only [A, s, Matrix.of_apply, Pi.sub_apply, Function.comp_apply]
    split
    · subst y
      rw [one_mul]
      by_cases h : C x = 0
      · simp [h]
      rw [T.scalar_of_ne h, zero_add, ← WithBot.coe_add, shade, neg_mul, sub_neg_eq_add, add_comm]
    · simp
  have h := (P.score_mv hs ht hA (F.v.expand F.val)).trans (add_le_add_right toll _)
  rw [eA, P.score_expand F.sep hs, P.score_expand G.sep ht, et, WithBot.coe_zero, add_zero] at h
  refine h.trans (P.score_le F.sep (hs.comap _ (fun b _ _ => (F.v.rel_layout_encode ..).mpr))
    F.hs _ fun x hx => ?_)
  change t (G.v.encode (g x)) - shade T (c x) ≤ _
  have et' := congrFun et (g x)
  simp only [Function.comp_apply] at et'
  linarith [le x hx]

omit [Price.ScoreRules] in
public lemma _root_.OAI.NumberTheory.HeckeWeil.Prism.finsum_inj {A I J : Type*} [AddCommMonoid A]
    {f : I → A} {g : J → A} (e : I → J) (inj : Function.Injective e)
    (cover : ∀ j, g j ≠ 0 → j ∈ Set.range e)
    (eqn : ∀ i, f i = g (e i)) : ∑ᶠ i, f i = ∑ᶠ j, g j := by
  rw [funext eqn, ← finsum_mem_range inj, finsum_mem_def]
  exact finsum_congr fun i => by
    by_cases h : g i = 0
    · simp [h]
    exact Set.indicator_of_mem (cover i h) _

public lemma sale_push {F G : Feat K} {I : Type} {f : I → F.X} {g : I → G.X} {a : Site}
    {c : I → K} {fee : ℝ} (h : Routes T F G fee f g a c) :
    sale P G ≤ sale P F + fee := by
  refine iSup_le fun t => ?_
  let D := {i | g i ∈ t.val ∧ c i ≠ 0 ∧ F.val (f i) ≠ 0}
  have hd : D.Finite :=
    (t.val.finite_toSet.biUnion (fun y _ => h.fin y)).subset
      fun i hi => Set.mem_biUnion hi.1 ⟨rfl, hi.2⟩
  let p (i : D) := f i
  let q (i : D) : (G.fin t).X := ⟨_, i.2.1⟩
  let U := F.comap p (h.inj.comp Subtype.val_injective)
  have := hd.to_subtype
  have mount : Mounted U F p := by
    refine ⟨fun _ _ _ => Iff.rfl, ?_, fun _ => rfl, fun _ _ => rfl⟩
    intro x hx e
    obtain ⟨i, rfl⟩ := h.box _ hx (fun b => let ⟨_, hb⟩ := e b; ⟨_, hb⟩)
    have he := t.2 (g i) (fun b => let ⟨j, hb⟩ := e b; ⟨_, j.2.1, h.send hb⟩)
    obtain ⟨j, hj⟩ := e a
    exact ⟨⟨_, he, (h.has hj).trans_ne j.2.2.1, hx⟩, rfl⟩
  refine le_trans ?_ (add_le_add_left (lift_mounted P mount) _)
  rw [← costEmb_coe, ← costEmb_add]
  refine costEmb_mono (send_full P (F := U) (G := G.fin t) q (fun _ _ _ e => h.send e)
    (a := a) (c := fun i => c i.1) (fun _ _ e => h.has e) ?_
    (fun i => h.le _ i.2.2.1))
  funext y
  refine (h.eqn y.1).trans ?_
  unfold View.push
  symm
  refine finsum_inj (fun i => ⟨i.1.1, congrArg Subtype.val i.2⟩)
    (fun x y e => Subtype.ext (Subtype.ext (Subtype.mk.inj e)))
    ?_ (fun _ => rfl)
  rintro ⟨i, hi⟩ hn
  obtain ⟨hc, hv⟩ := mul_ne_zero_iff.mp hn
  exact ⟨⟨⟨i, hi.symm ▸ y.2, hc, hv⟩, Subtype.ext hi⟩, rfl⟩

end OAI.NumberTheory.HeckeWeil.Prism.SaleProof
