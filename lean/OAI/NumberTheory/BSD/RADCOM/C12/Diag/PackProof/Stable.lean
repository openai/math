module
public import OAI.NumberTheory.BSD.RADCOM.C12.Diag.Theory
import OAI.NumberTheory.BSD.RADCOM.C12.Diag.PackProof.Graph
import OAI.NumberTheory.BSD.RADCOM.C03.Stack.Total

/-!
# Stable stacks

* Existence by binary sums and isometry transport.
* Componentwise detection of arrows.
* Pricing of boxes by disjoint sum. Witnesses restrict
  to single components by pricing across the injection.
-/

set_option linter.unusedSectionVars false

namespace OAI.NumberTheory.BSD.RADCOM.Diag.Pack
open Sheet Coh Filter Topology OAI.NumberTheory.HeckeWeil.AR

variable [UPTheory] {ι : Type*} [Small.{1} ι] {U : Ultrafilter ι}
variable {W V D : Coh} [W.Here] [V.Here] [D.Here]
variable {F : W.Strong V} {L : Joint U V D}

open Sheet.Arr

variable [Pack.Laws F L] [Price.Laws F L] [Graph.Laws F L] [Tight.Laws F L]
variable [Same.Laws F L]
variable {I : Type} {P P' : I → Pack F L} {Q R : Pack F L}

private theorem graph_sum {f : I → D.G.Arr}
    (h : ∀ i, Q.Graph R (f i)) (s : Finset I) :
    Q.Graph R (Q.base.sum R.base s f) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Ob.sum_empty]; exact .zero _ _
  | @insert i _ hi ih => rw [Ob.sum_insert hi (h i).on]; exact (h i).add ih

section Ops
variable [Finite I] {t t' : D.G.Stack I}

private theorem sumAll {X Y} {f : I → D.G.Arr}
    (x : Q.base = X) (y : R.base = Y) (h : ∀ i, Q.Graph R (f i)) :
    Q.Graph R (X.sumAll Y f) := by
  rw [← x, ← y]; exact graph_sum h _

private theorem diag (h : Stable t P Q) (k : Stable t' P' R)
    {f : I → D.G.Arr} (g : ∀ i, (P i).Graph (P' i) (f i)) :
    Q.Graph R (t.diag t' f) :=
  sumAll h.total k.total fun i => (k.inc i).comp ((g i).comp (h.pr i))

private theorem lift (h : Stable t P Q) {f : I → D.G.Arr}
    (g : ∀ i, R.Graph (P i) (f i)) : R.Graph Q (t.lift R.base f) :=
  sumAll rfl h.total fun i => (h.inc i).comp (g i)

private theorem desc (h : Stable t P Q) {f : I → D.G.Arr}
    (g : ∀ i, (P i).Graph R (f i)) : Q.Graph R (t.desc R.base f) :=
  sumAll h.total rfl fun i => (g i).comp (h.pr i)

private theorem tgt_eq (h : Stable t P Q) :
    Q.tgt = D.total t (fun i => (P i).tgt) :=
  h.stable.total_eq.symm

private theorem unique (h : Stable t P Q) (k : Stable t P R) : Q.Same R := by
  refine ⟨(tgt_eq h).trans (tgt_eq k).symm,?_⟩
  rw [h.total,← t.diag_id]
  exact diag h k fun i => by rw [← h.part i]; exact .id _

end Ops

private theorem price_box [Fintype I] {t : D.G.Stack I} (h : Stable t P Q)
    {x : I → D.G.Cut} {u : I → ℝ} (p : ∀ i, (P i).Price (x i) (u i)) :
    Q.Price (t.box x) (∑ i, u i) := by
  classical
  let b (s : Finset I) i := if i ∈ s then x i else ⊥
  suffices ∀ s, Q.Price (t.box (b s)) (∑ i ∈ s, u i) by
    simpa [b] using this Finset.univ
  intro s
  induction s using Finset.induction_on with
  | empty => simpa [b] using Q.price_bot
  | @insert i s hi ih =>
    have a := (h.inc i).price_map_of_mono (p i) (t.mono_inc i)
    rw [← t.box_single] at a
    let y j := if j = i then x i else ⊥
    have : b (insert i s) = fun j => y j ⊔ b s j := by
      funext j; by_cases e : j = i <;> simp [b,y,e,hi]
    rw [this,t.box_sup,Finset.sum_insert hi]
    apply a.sup_of_disjoint ih
    rw [← t.box_inf]
    have : (fun j => y j ⊓ b s j) = fun _ => ⊥ := by
      funext j; by_cases e : j = i <;> simp [b,y,e,hi]
    rw [this,t.box_bot]

private theorem box [Finite I] {t : D.G.Stack I} (h : Stable t P Q)
    {x : I → D.G.Cut} (w : ∀ i, (P i).Wit (x i)) :
    Q.Wit (t.box x) := by
  let := Fintype.ofFinite I
  exact (price_box h (fun i => (w i).price)).wit (h.stable.deg_box fun i => (w i).reg).le

private theorem box_iff [Finite I] {t : D.G.Stack I} (h : Stable t P Q)
    {x : I → D.G.Cut} (hx : ∀ i, x i ≤ (t.part i).full) :
    Q.Wit (t.box x) ↔ ∀ i, (P i).Wit (x i) := by
  classical
  let := Fintype.ofFinite I
  refine ⟨fun w i => ?_, box h⟩
  have p := (h.inc i).price_comap w.price
  rw [t.comap_inc_box hx, ← map_full (h.inc i).on.src, ← t.box_single, ← t.box_sup] at p
  let y j := (if j = i then (P i).base.full else ⊥) ⊔ x j
  have yi : y i = (P i).base.full := by
    simp only [y,ite_true,h.part,sup_eq_left.mpr (hx i)]
  have yj j (hne : j ≠ i) : y j = x j := by simp [y,hne]
  have r := (h.stable.reg_box_iff hx).mp w.reg
  have r' j : D.Reg (P j).tgt (y j) := by
    by_cases e : j = i
    · rw [e,yi]; exact (P i).bundle.reg_full
    rw [yj j e]; exact r j
  apply p.wit
  rw [h.stable.deg_box r, h.stable.deg_box r',
    ← Finset.add_sum_erase _ _ (Finset.mem_univ i),
    ← Finset.add_sum_erase _ (fun j => D.deg (P j).tgt (y j)) (Finset.mem_univ i), yi]
  apply le_sub_iff_add_le.mpr
  rw [add_left_comm]
  exact add_le_add (D.deg_full _).le (add_le_add le_rfl (Finset.sum_congr rfl
    (fun j hj => by rw [yj j (Finset.mem_erase.mp hj).1])).le)

public theorem lawsStable : Stable.Laws F L where
  tgt := tgt_eq
  unique := unique
  congr h e e' :=
    ⟨e'.base.symm.trans h.total, fun i => (e i).base.symm.trans (h.part i),
      fun i => (e i).graph_congr e' (h.inc i),
      fun i => e'.graph_congr (e i) (h.pr i)⟩
  shift h u :=
    ⟨(base_shift ..).trans h.total, fun i => (base_shift ..).trans (h.part i),
      fun i => (h.inc i).shift u, fun i => (h.pr i).shift u⟩
  tight_inc h i := .of_split_mono (h.inc i) (h.pr i) (by rw [Stack.pr_inc,h.part])
  tight_pr h i := .of_split_epi (h.pr i) (h.inc i) (by rw [Stack.pr_inc,h.part])
  graph_of_inc h on g := by rw [← Stack.desc_comp_inc _ on]; exact desc h g
  graph_of_pr h on g := by rw [← Stack.lift_pr_comp _ on]; exact lift h g
  lift h := lift h
  desc h := desc h
  diag h k := diag h k
  price_box h := price_box h
  box h := box h
  box_iff h := box_iff h

variable [Sat.Laws F L] [NL.Laws F L] [Isom.Laws F L]

private theorem exists_stable_fin (n : ℕ) (p : Fin n → Pack F L) :
    ∃ (t : D.G.Stack (Fin n)) (Q : Pack F L), Stable t p Q ∧ ((∀ i, (p i).NL) → Q.NL) := by
  induction n with
  | zero =>
    exact ⟨Stack.nil _,0,⟨base_zero,fun i => Fin.elim0 i,fun i => Fin.elim0 i,fun i => Fin.elim0 i⟩, fun _ => .zero⟩
  | succ n ih =>
    obtain ⟨t,Q,h,k⟩ := ih (fun i => p i.succ)
    refine ⟨Stack.cons (p 0).base t,p 0 + Q,?_,fun a => (a 0).plus (k (fun i => a i.succ))⟩
    constructor
    · rw [base_plus,h.total]; rfl
    · exact Fin.cases rfl h.part
    · have a := Graph.inl (p 0) Q
      have b := Graph.inr (p 0) Q
      rw [h.total] at a b
      exact Fin.cases a (fun i => b.comp (h.inc i))
    · have a := Graph.fst (p 0) Q
      have b := Graph.snd (p 0) Q
      rw [h.total] at a b
      exact Fin.cases a (fun i => (h.pr i).comp b)

private theorem exists_stable [Finite I] (P : I → Pack F L) :
    ∃ (t : D.G.Stack I) (Q : Pack F L), Stable t P Q ∧ ((∀ i, (P i).NL) → Q.NL) := by
  let e := Finite.equivFin I
  obtain ⟨t,Q,h,k⟩ := exists_stable_fin _ (P ∘ e.symm)
  have h' : Stable (t.reindex e) ((P ∘ e.symm) ∘ e) Q :=
    ⟨h.total,fun _ => h.part _,fun _ => h.inc _,fun _ => h.pr _⟩
  exact ⟨t.reindex e,Q,by simpa [Function.comp_def] using h',fun a => k fun _ => a _⟩

private theorem total_spec [Finite I] (s : D.G.Stack I) (he : ∀ i, (P i).base = s.part i) :
    Stable s P (total s P) ∧ ((∀ i, (P i).NL) → (total s P).NL) := by
  obtain ⟨t,Q,h,k⟩ := exists_stable P
  have e : t.part = s.part := funext fun i => (h.part i).symm.trans (he i)
  have iso := t.iso_compare s e
  have src : (t.compare s).src = Q.base := by rw [h.total]; wt
  have a := Q.isom_transport src iso
  apply Classical.epsilon_spec (p := fun R => Stable s P R ∧ ((∀ i, (P i).NL) → R.NL))
  refine ⟨Q.transport (t.compare s),
    ⟨a.on.tgt.symm.trans (t.tgt_compare s), he, fun i => ?_,fun i => ?_⟩,
    fun n => (k n).transport src iso⟩
  · rw [← t.compare_inc s e]
    exact a.graph.comp (h.inc i)
  · apply a.toTight.cancel_epi iso.epi
    · rw [← a.on.tgt,he]; wt
    · rw [t.pr_compare s e]; exact h.pr i

public theorem lawsTotal : Total.Laws F L where
  stable_total t _ h := (total_spec t h).1
  tgt_total t _ h := tgt_eq (total_spec t h).1
  nl_total t _ h := (total_spec t h).2
  stable_amp P _ p h := (total_spec (P := fun _ => P) p.stack fun i => h.trans (p.part i).symm).1
  tgt_amp P _ p h := tgt_eq (total_spec (P := fun _ => P) p.stack fun i => h.trans (p.part i).symm).1
  base_amp P _ p h := (total_spec (P := fun _ => P) p.stack fun i => h.trans (p.part i).symm).1.total
  amp {P _} n p h := (total_spec (P := fun _ => P) p.stack fun i => h.trans (p.part i).symm).2 (fun _ => n)

end OAI.NumberTheory.BSD.RADCOM.Diag.Pack
