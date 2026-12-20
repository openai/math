module
public import OAI.NumberTheory.BSD.RADCOM.C06.Euler.Defs
public import OAI.NumberTheory.BSD.RADCOM.Pencil.Stack.Defs
import OAI.NumberTheory.BSD.RADCOM.C06.Euler.Basic
import OAI.NumberTheory.BSD.RADCOM.C06.Euler.Valid
import OAI.NumberTheory.BSD.RADCOM.C06.QGram.Basic
import OAI.NumberTheory.BSD.RADCOM.Pencil.ProdMap
import OAI.NumberTheory.BSD.RADCOM.Pencil.Stack.Basic
import OAI.NumberTheory.BSD.RADCOM.Cat.Stack.Tensor

/-!
# Stacks and Euler polynomials

Sum rule for Gram readouts. Direct sums on a common domain.
-/

public noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.Pen

open Sheet Eul

variable {T : Tower} {C : Sheet} {ι : Type*} {P : C.Ob → Prop} {ν : C.Ob → ℝ}

set_option maxHeartbeats 60000

lemma AdditiveOn.eval_total [Fintype ι] (h : AdditiveOn P ν) (s : C.Stack ι)
    (hs : ∀ i, P (s.part i)) :
    ν s.total = ∑ i, ν (s.part i) := by
  have hf {n} (A : Fin n → C.Ob) (ha : ∀ i, P (A i)) :
      ν (Stack.fin A).total = ∑ i, ν (A i) := by
    induction n with
    | zero => rw [Stack.fin, Fintype.sum_empty]; exact h.eval_zero
    | succ n ih =>
      let B := fun i : Fin n => A i.succ
      rw [Stack.fin, Fin.sum_univ_succ, ← ih B (fun i => ha _)]
      exact h.eval_plus (ha _) (h.total (Stack.fin B) (fun i => by rw [Stack.fin_part]; exact ha _))
  let e := (Finite.equivFin ι).symm
  exact (h.iso_eq (s.compare_on _) (s.iso_compare (stack s.part) rfl)
    (h.total s hs) (h.total _ hs)).trans
      ((hf (s.part ∘ e) (fun _ => hs _)).trans (e.sum_comp (ν ∘ s.part)))

namespace Stacked

variable {F : ι → Pen T C} {G : Pen T C}

section
variable [Finite ι] [C.Linear KB] {d : HMat ℕ → C.Stack ι} (h : G.Stacked F d)
include h

lemma fine (hf : ∀ i, (F i).Fine) (hD : Domain G.supp G.dom) (hne : G.dom.Nonempty)
    (hs : ∀ i, G.supp = (F i).supp) (hd : ∀ i, G.dom ⊆ (F i).dom) :
    G.Fine :=
  ⟨h.ex (fun i => (hf i).ex) hD hs hd, h.linear (fun i => (hf i).linear) hd, hne⟩

lemma sound (hp : KClosed P) (hf : ∀ i, (F i).Sound P) (hD : Domain G.supp G.dom)
    (hne : G.dom.Nonempty) (hs : ∀ i, G.supp = (F i).supp)
    (hd : ∀ i, G.dom ⊆ (F i).dom) :
    G.Sound P :=
  (h.fine (fun i => (hf i).fine) hD hne hs hd).sound fun u hu => by
    rw [← h.total]
    refine hp.total _ (fun i => ?_)
    rw [h.part]
    exact (hf i).all (hd i hu)

end

lemma ep [Fintype ι] [C.Linear KB] [T.Laws] {d : HMat ℕ → C.Stack ι} (h : G.Stacked F d)
    (hν : AdditiveOn P ν) (hG : G.Sound P) (hf : ∀ i, (F i).Sound P)
    (hs : ∀ i, G.supp = (F i).supp) (hd : ∀ i, G.dom ⊆ (F i).dom) :
    G.ep ν = ∑ i, (F i).ep ν := by
  apply hG.ep_eq_of hν
  · exact Poly.Pins.sum (fun i _ => (hs i).symm ▸ (hf i).pins_ep hν)
  · intro u hu
    rw [← h.total, hν.eval_total, Poly.sum_apply]
    · exact Finset.sum_congr rfl (fun i _ => by rw [h.part, (hf i).ep_eq hν (hd i hu)])
    · intro i
      rw [h.part]
      exact (hf i).all (hd i hu)

variable [C.Linear KB] [C.Tensor] [T.Laws] [Laws] [C.Reg] [C.Compatible KB]

/-- Product of a stack is isomorphic to the stack of products (all
products ready, component domains can be bigger). -/
lemma compare_prod [Finite ι] {d : HMat ℕ → C.Stack ι} (h : G.Stacked F d)
    {Z : Pen T C} (hg : G.Ready Z) (hf : ∀ i, (F i).Ready Z)
    (hs : ∀ i, G.supp = (F i).supp) (hd : ∀ i, G.dom ⊆ (F i).dom)
    (hn : G.dom.Nonempty) (hz : Z.dom.Nonempty) :
    ∃ a, (G.prod Z).Iso
      (stackPen (G.prod Z).supp (G.prod Z).dom (fun i => (F i).prod Z)) a := by
  let R := stackPen (G.prod Z).supp (G.prod Z).dom (fun i => (F i).prod Z)
  have hd' (i) : (G.prod Z).dom ⊆ ((F i).prod Z).dom := by
    rw [prod_dom, prod_dom, hs i]
    exact hull_mono _ (boxDom_mono (hd i) subset_rfl)
  have hr : R.Lex := (stacked_stackPen ..).lex (fun i => (hf i).lex) hg.lex.toDomain
    (fun i => by rw [stackPen_supp, prod_supp, prod_supp, hs i]) hd'
  have ex (i) : ∃ a, (G.prod Z).HomOn ((F i).prod Z) a (boxDom G.dom Z.dom) ∧
      ∀ u ∈ G.dom, ∀ v ∈ Z.dom, a (u+v) = (d u).pr i * (Z.obj v).id := by
    obtain ⟨ha, he⟩ := Hom.prodMap (h.homOn_pr _ i) (Hom.refl Z) hg (hf i) (hs i) rfl
    exact ⟨_, ha.mono (fun _ hw =>
      ⟨hg.product.subset hw, hd' i (hg.product.subset hw)⟩),
      fun _ hu _ hv => he ⟨hu, hd i hu⟩ ⟨hv, hv⟩⟩
  choose a ha he using ex
  have iso : ∃ f, (G.prod Z).IsoOn R f (boxDom G.dom Z.dom) := by
    refine ⟨_, (stacked_stackPen ..).homOn_lift ha, ?_⟩
    rintro _ ⟨u, hu, v, hv, rfl⟩
    let D := (d u).tensorRight (Z.obj v)
    have p : (fun i => a i (u+v)) = D.pr := funext (fun i => he i u hu v hv)
    have tot : (G.prod Z).obj (u+v) = D.total := by
      rw [hg.product.obj hu hv, ← h.total]; rfl
    rw [p, tot, ← D.compare_eq_lift]
    apply D.iso_compare
    funext i
    change (d u).part i * Z.obj v = ((F i).prod Z).obj (u+v)
    rw [h.part, (hf i).product.obj (hd i hu) hv]
  obtain ⟨_, hi⟩ := iso
  have hc := (hg.left.toDomain.board hn).boxDom (hg.right.toDomain.board hz) hg.disjoint
  exact ⟨_, (hi.extend hg.lex hr (Set.subset_inter hg.product.subset hg.product.subset)
    hc.cofinal).1⟩

variable [Fintype ι] {d : HMat ℕ → C.Stack ι} (h : G.Stacked F d) {Y : Tests T C}
include h

lemma prod_ep {Z : Pen T C} (hν : AdditiveOn P ν)
    (hg : G.Ready Z) (hf : ∀ i, (F i).Ready Z)
    (hg' : (G.prod Z).Sound P) (hf' : ∀ i, ((F i).prod Z).Sound P)
    (hs : ∀ i, G.supp = (F i).supp) (hd : ∀ i, G.dom ⊆ (F i).dom)
    (hn : G.dom.Nonempty) (hz : Z.dom.Nonempty) :
    (G.prod Z).ep ν = ∑ i, ((F i).prod Z).ep ν := by
  obtain ⟨_, ha⟩ := h.compare_prod hg hf hs hd hn hz
  have hd' (i) : (G.prod Z).dom ⊆ ((F i).prod Z).dom := by
    rw [prod_dom, prod_dom, hs i]
    exact hull_mono _ (boxDom_mono (hd i) subset_rfl)
  have hs' (i) : (G.prod Z).supp = ((F i).prod Z).supp := by
    rw [prod_supp, prod_supp, hs i]
  have st := stacked_stackPen (G.prod Z).supp (G.prod Z).dom (fun i => (F i).prod Z)
  have hsound := st.sound hν.toKClosed hf' hg'.fine.domain hg'.nonempty hs' hd'
  exact (hg'.iso_ep hν hsound rfl ha).trans (st.ep hν hsound hf' hs' hd')

private lemma gram_aux (hy : Y.Valid) (hν : AdditiveOn P ν)
    (hr : ∀ {K : Pen T C} {S}, K.Fine → Fresh K.supp S → K.Ready (Y S))
    (hc : ∀ {X S u}, P X → Batch S → u ∈ (Y S).dom → P (X * (Y S).obj u))
    (hg : G.Sound P) (hf : ∀ i, (F i).Sound P)
    (hs : ∀ i, G.supp = (F i).supp) (hd : ∀ i, G.dom ⊆ (F i).dom) (W) :
    G.gram Y ν W = ∑ i, (F i).gram Y ν W := by
  have hsum (S) (fresh : Fresh G.supp S) :
      G.extSys Y ν S = ∑ i, (F i).extSys Y ν S := by
    have hz := hy.fine fresh.batch
    have he {K : Pen T C} (hk : K.Sound P) (r : K.Ready (Y S)) :
        (K.prod (Y S)).Sound P :=
      ⟨⟨r.ex hk.fine.ex hz.ex, r.linear, r.product.nonempty hk.nonempty hz.nonempty⟩,
       r.all hν.toKClosed (fun _ hu _ hv => hc (hk.all hu) fresh.batch hv)⟩
    have rg := hr hg.fine fresh
    have rf (i) := hr (hf i).fine (show Fresh _ S from hs i ▸ fresh)
    exact h.prod_ep hν rg rf (he hg rg) (fun i => he (hf i) (rf i))
      hs hd hg.nonempty hz.nonempty
  exact (Eul.gram_sum hsum W).trans (Finset.sum_congr rfl (fun i _ => by rw [hs i]; rfl))

lemma gram {J : PSys} (hy : Y.Tuned J P ν)
    (hg : G.Sound P) (hf : ∀ i, (F i).Sound P)
    (hs : ∀ i, G.supp = (F i).supp) (hd : ∀ i, G.dom ⊆ (F i).dom) (W) :
    G.gram Y ν W = ∑ i, (F i).gram Y ν W :=
  h.gram_aux hy.valid hy.additiveOn (fun hk => hy.ready hk) (fun hx => hy.closed hx)
    hg hf hs hd W

lemma gram_rank [C.Length] [C.Biexact] (hy : Y.Valid)
    (hg : G.Fine) (hf : ∀ i, (F i).Fine)
    (hs : ∀ i, G.supp = (F i).supp) (hd : ∀ i, G.dom ⊆ (F i).dom) (W) :
    G.gram Y Ob.rk W = ∑ i, (F i).gram Y Ob.rk W :=
  h.gram_aux hy additiveOn_rank
    (fun hk hfresh => .of_biexact (hy.disjoint hfresh) hk.lex
      (hy.fine hfresh.batch).lex hk.linear (hy.fine hfresh.batch).linear)
    (fun _ _ _ => trivial) hg.sound_true (fun i => (hf i).sound_true) hs hd W

end Stacked

end OAI.NumberTheory.BSD.RADCOM.Pen
