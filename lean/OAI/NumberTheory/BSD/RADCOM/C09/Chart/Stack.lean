module
public import OAI.NumberTheory.BSD.RADCOM.C09.Chart.StackMaps
public import OAI.NumberTheory.BSD.RADCOM.C09.Chart.Tight
public import OAI.NumberTheory.BSD.RADCOM.Cat.Stack.Echelon
public import OAI.NumberTheory.BSD.RADCOM.Cat.Stack.Grid
import OAI.NumberTheory.BSD.RADCOM.Cat.StrictZero

/-!
# Degrees for projections and stacks

Degree adds for cuts separated by integral projectors.
Pinches by integral projectors, and therefore echelonization in stable
stacks, increase degree.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Chart

open Sheet Sheet.Arr Sheet.Ob

variable {G : Sheet} {S : Shell G} {c : Chart S ℝ} {A B : S.F}
  {ι : Type*} {X Y : G.Cut}

namespace Law
variable (hc : c.Law)
include hc

theorem finset_sup (oa : S.Ok A) {s : Finset ι} {U : ι → G.Cut}
    (h : ∀ i ∈ s, c.Reg A (U i)) :
    c.Reg A (s.sup U) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.sup_empty]
    exact hc.bot oa
  | @insert _ _ _ ih =>
    rw [Finset.sup_insert]
    exact hc.sup (h _ (Finset.mem_insert_self ..))
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

theorem add_le_sup (hx : c.Reg A X) (hy : c.Reg A Y) (d : Disjoint X Y) :
    c.deg A X + c.deg A Y ≤ c.deg A (X ⊔ Y) := by
  have h := hc.supermod hx hy
  rwa [d.eq_bot, hc.deg_bot (hc.ok hx), zero_add] at h

end Law

namespace Integral
variable {p : G.Arr} (hp : c.Integral A A p) (hc : c.Law)
include hp hc

theorem pinch (hx : c.Reg A X) : c.Reg A (p.pinch X) :=
  hc.sup (hc.inf hx (hp.ker hc)) (hp.map hc hx)

variable (e : p.Proj (S.η A))
include e

theorem deg_sup (hx : c.Reg A X) (hy : c.Reg A Y)
    (lx : X ≤ p.im) (ly : Y ≤ p.ker) :
    c.deg A (X ⊔ Y) = c.deg A X + c.deg A Y := by
  apply le_antisymm _ (hc.add_le_sup hx hy (e.disjoint.mono lx ly))
  rw [sup_comm, add_comm]
  have h := hp.deg_map hc (hc.sup hy hx)
  have z : p.map Y = ⊥ := le_bot_iff.mp ((p.map_mono ly).trans_eq p.map_ker)
  rwa [sup_inf_assoc_of_le X ly, (e.disjoint.mono_left lx).eq_bot, sup_bot_eq,
    Arr.map_sup, e.map_of_le lx, z, bot_sup_eq] at h

theorem deg_pinch (hx : c.Reg A X) :
    c.deg A (p.pinch X) = c.deg A (X ⊓ p.ker) + c.deg A (p.map X) := by
  rw [add_comm, ← hp.deg_sup hc e (hp.map hc hx) (hc.inf hx (hp.ker hc))
    (map_le_im ..) inf_le_right, Arr.pinch, sup_comm]

theorem le_pinch (hx : c.Reg A X) :
    c.deg A X ≤ c.deg A (p.pinch X) := by
  rw [hp.deg_pinch hc e hx]
  exact hp.deg_map hc hx

theorem tight_proj : c.Tight A A p := by
  refine ⟨hp, ?_⟩
  rw [add_comm, ← hp.deg_sup hc e (hp.im hc) (hp.ker hc) le_rfl le_rfl, e.sup]
  rfl

end Integral

theorem Law.deg_finset_sup (hc : c.Law) (oa : S.Ok A) {s : Finset ι} {U : ι → G.Cut}
    (h : ∀ i ∈ s, c.Reg A (U i))
    (proj : ∀ i ∈ s, ∃ p : G.Arr, c.Integral A A p ∧ p.Proj (S.η A) ∧ U i ≤ p.im ∧
      ∀ j ∈ s, i ≠ j → U j ≤ p.ker) :
    c.deg A (s.sup U) = ∑ i ∈ s, c.deg A (U i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sup_empty, hc.deg_bot oa, Finset.sum_empty]
  | @insert i s hi ih =>
    have hm := Finset.mem_insert_self i s
    have sub : s ⊆ insert i s := Finset.subset_insert _ _
    have r j (hj : j ∈ s) := h j (sub hj)
    obtain ⟨p,hp,e,li,l⟩ := proj i hm
    have le : s.sup U ≤ p.ker := Finset.sup_le fun j hj =>
      l j (sub hj) (fun he => hi (he.symm ▸ hj))
    rw [Finset.sup_insert, hp.deg_sup hc e (h i hm) (hc.finset_sup oa r) li le, ih r,
      Finset.sum_insert hi]
    intro j hj
    obtain ⟨p,hp,e,lj,l⟩ := proj j (sub hj)
    exact ⟨p,hp,e,lj,fun k hk => l k (sub hk)⟩

namespace Stable

section
variable [Finite ι] {s : G.Stack ι} {a : ι → S.F}
  (hs : c.Stable s a A) (hc : c.Law)
include hs hc

theorem box {U : ι → G.Cut} (h : ∀ i, c.Reg (a i) (U i)) :
    c.Reg A (s.box U) := by
  let := Fintype.ofFinite ι
  rw [s.box_eq]
  exact hc.finset_sup hs.ok fun i _ => (hs.inc i).map hc (h i)

theorem reg_box_iff {U : ι → G.Cut} (le : ∀ i, U i ≤ (s.part i).full) :
    c.Reg A (s.box U) ↔ ∀ i, c.Reg (a i) (U i) :=
  ⟨fun h i => s.map_pr_box le i ▸ (hs.pr i).map hc h, hs.box hc⟩

theorem proj (i : ι) : c.Integral A A (s.proj i) :=
  (hs.inc i).comp hc (hs.pr i)

theorem echelon (hx : c.Reg A X) : c.Reg A (s.echelon X) :=
  s.echelon_induction _ hx fun i _ h => (hs.proj hc i).pinch hc h

theorem le_echelon (hx : c.Reg A X) :
    c.deg A X ≤ c.deg A (s.echelon X) :=
  (s.echelon_induction (fun W => c.Reg A W ∧ c.deg A X ≤ c.deg A W) ⟨hx, le_rfl⟩
    (fun i _ h => ⟨(hs.proj hc i).pinch hc h.1, h.2.trans
      ((hs.proj hc i).le_pinch hc (hs.total ▸ s.proj_proj i) h.1)⟩)).2

end

section
variable [Fintype ι] {s : G.Stack ι} {a : ι → S.F}
  (hs : c.Stable s a A) (hc : c.Law)
include hs hc

theorem deg_box {U : ι → G.Cut} (h : ∀ i, c.Reg (a i) (U i)) :
    c.deg A (s.box U) = ∑ i, c.deg (a i) (U i) := by
  rw [s.box_eq, hc.deg_finset_sup hs.ok (fun i _ => (hs.inc i).map hc (h i))]
  · exact Finset.sum_congr rfl fun i _ =>
      (hs.tight_inc hc i).deg_map_mono hc (s.mono_inc i) (h i)
  · have le i : (s.inc i).map (U i) ≤ (s.proj i).im := by
      rw [Stack.proj, im_comp, (s.epi_pr i).im, map_full (by simp)]
      exact map_le_im ..
    intro i _
    refine ⟨_, hs.proj hc i, hs.total ▸ s.proj_proj i, le i, fun j _ ne => (le j).trans ?_⟩
    rw [← comp_eq_zero_iff (by simp), s.proj_proj_ne ne, s.src_proj, s.tgt_proj]

theorem d_eq : c.d A = ∑ i, c.d (a i) := by
  rw [d, ← hs.total, ← s.box_full, show s.part = _ from funext hs.part]
  exact hs.deg_box hc fun i => hc.full (hs.ok_part i)

end

section
variable [Finite ι] {s t : G.Stack ι} {a b : ι → S.F} {f : ι → G.Arr}
  (hs : c.Stable s a A) (hc : c.Law) (ht : c.Stable t b B)
include hs hc ht

theorem pointPlus :
    c.Stable (s.pointPlus t) (fun i => S.plus (a i) (b i)) (S.plus A B) where
  ok := S.ok_plus hs.ok ht.ok
  total := by rw [Stack.pointPlus_total, hs.total, ht.total, S.eta_plus]
  inc i := (hs.inc i).plus hc (ht.inc i)
  pr i := (hs.pr i).plus hc (ht.pr i)

omit hs hc ht in
theorem _root_.OAI.NumberTheory.BSD.RADCOM.Sheet.Stack.graph_diag (s t : G.Stack ι)
    (on : ∀ i, f i :ₒ s.part i ⟶ t.part i) :
    (s.diag t f).graph = (s.pointPlus t).box (fun i => (f i).graph) := by
  let g i := (f i).src.id.pair (f i)
  have hg i : g i :ₒ s.part i ⟶ (s.pointPlus t).part i := by
    have := on i
    dsimp [g]
    wt
  have e : s.total.id.pair (s.diag t f) = s.diag (s.pointPlus t) g := by
    refine s.inc_ext (by wt) (s.diag_on ..) fun i => ?_
    have := on i
    rwₒ [s.diag_inc _ hg, pair_comp, id_comp, s.diag_inc _ on, s.pointPlus_inc]
    dsimp [g]
    rwₒ [plus_pair, comp_id]
  rw [graph, s.src_diag, e, s.im_diag _ hg]
  rfl

theorem integral_diag_iff (on : ∀ i, f i :ₒ s.part i ⟶ t.part i) :
    c.Integral A B (s.diag t f) ↔ ∀ i, c.Integral (a i) (b i) (f i) := by
  refine ⟨fun h i => ?_, hs.integral_diag hc ht⟩
  have := on i
  have r := (ht.pr i).comp hc (h.comp hc (hs.inc i))
  rwₒ [s.diag_inc _ on, ← comp_assoc, t.pr_inc, id_comp] at r
  exact r

theorem rational_diag_iff (on : ∀ i, f i :ₒ s.part i ⟶ t.part i) :
    c.Rational A B (s.diag t f) ↔ ∀ i, c.Rational (a i) (b i) (f i) := by
  refine ⟨fun h i => ?_, hs.rational_diag hc ht⟩
  have := on i
  have r := (ht.pr i).toRational.comp hc (h.comp hc (hs.inc i).toRational)
  rwₒ [s.diag_inc _ on, ← comp_assoc, t.pr_inc, id_comp] at r
  exact r

theorem tight_diag (h : ∀ i, c.Tight (a i) (b i) (f i)) :
    c.Tight A B (s.diag t f) := by
  let := Fintype.ofFinite ι
  refine ⟨hs.integral_diag hc ht (fun i => (h i).toIntegral), ?_⟩
  have on i : f i :ₒ s.part i ⟶ t.part i := by
    rw [hs.part, ht.part]
    exact (h i).on
  rw [s.ker_diag t on, s.im_diag t on, hs.deg_box hc (fun i => (h i).ker hc),
    ht.deg_box hc (fun i => (h i).im hc), ← Finset.sum_add_distrib, hs.d_eq hc]
  exact Finset.sum_congr rfl fun i _ => (h i).deg_ker_im

theorem tight_diag_iff (on : ∀ i, f i :ₒ s.part i ⟶ t.part i) :
    c.Tight A B (s.diag t f) ↔ ∀ i, c.Tight (a i) (b i) (f i) := by
  let := Fintype.ofFinite ι
  refine ⟨fun hf i => ?_, hs.tight_diag hc ht⟩
  have h := (hs.integral_diag_iff hc ht on).mp hf.toIntegral
  have e := hf.deg_ker_im.symm
  rw [s.ker_diag t on, s.im_diag t on, hs.deg_box hc (fun i => (h i).ker hc),
    ht.deg_box hc (fun i => (h i).im hc), ← Finset.sum_add_distrib, hs.d_eq hc,
    Finset.sum_eq_sum_iff_of_le (fun i _ => (h i).deg_ker_im_ge hc)] at e
  exact ⟨h i, (e i (Finset.mem_univ i)).symm⟩

end

theorem pole_diag [Fintype ι] {s t : G.Stack ι} {a b : ι → S.F} {f : ι → G.Arr}
    (hs : c.Stable s a A) (hc : c.Law) (ht : c.Stable t b B)
    (h : ∀ i, c.Rational (a i) (b i) (f i)) :
    c.pole A B (s.diag t f) = ∑ i, c.pole (a i) (b i) (f i) := by
  have on i : f i :ₒ s.part i ⟶ t.part i := by
    rw [hs.part, ht.part]
    exact (h i).on
  rw [pole, s.graph_diag t on, hs.d_eq hc,
    (hs.pointPlus hc ht).deg_box hc (fun i => (h i).reg), ← Finset.sum_sub_distrib]
  rfl

end Stable

theorem Law.stable_unique (hc : c.Law) (oa : S.Ok A) [Unique ι] :
    c.Stable (Stack.unique ι (S.η A)) (fun _ => A) A where
  ok := oa
  total := rfl
  inc _ := hc.integral_id oa
  pr _ := hc.integral_id oa

theorem Law.stable_pair (hc : c.Law) (oa : S.Ok A) (ob : S.Ok B) :
    c.Stable (Stack.pair (S.η A) (S.η B)) (fun i => cond i B A) (S.plus A B) where
  ok := S.ok_plus oa ob
  total := (S.eta_plus A B).symm
  inc
    | false => hc.integral_inl oa ob
    | true => hc.integral_inr oa ob
  pr
    | false => hc.integral_fst oa ob
    | true => hc.integral_snd oa ob

theorem Rational.pole_plus {A' B' : S.F} {f g} (hf : c.Rational A B f)
    (hc : c.Law) (hg : c.Rational A' B' g) :
    c.pole (S.plus A A') (S.plus B B') (f ⊞ g) = c.pole A B f + c.pole A' B' g := by
  have e := (hc.stable_pair hf.ok_src hg.ok_src).pole_diag hc
    (hc.stable_pair hf.ok_tgt hg.ok_tgt) (f := fun i => cond i g f)
    (by rintro (_|_); exact hf; exact hg)
  rw [Stack.pair_diag, Fintype.sum_bool, add_comm] at e
  · exact e
  · rintro (_|_)
    · exact hf.on
    · exact hg.on

namespace Stable
variable [Finite ι] {s : G.Stack ι} {a : ι → S.F}
  (hs : c.Stable s a A) (hc : c.Law)
include hs hc

theorem plus {κ : Type*} [Finite κ] {t : G.Stack κ} {b : κ → S.F}
    (ht : c.Stable t b B) :
    c.Stable (s.plus t) (Sum.elim a b) (S.plus A B) where
  ok := S.ok_plus hs.ok ht.ok
  total := by rw [Stack.plus_total, hs.total, ht.total, S.eta_plus]
  inc := by
    rw [Stack.plus_inc, hs.total, ht.total]
    rintro (i|j)
    · exact (hc.integral_inl hs.ok ht.ok).comp hc (hs.inc i)
    · exact (hc.integral_inr hs.ok ht.ok).comp hc (ht.inc j)
  pr := by
    rw [Stack.plus_pr, hs.total, ht.total]
    rintro (i|j)
    · exact (hs.pr i).comp hc (hc.integral_fst hs.ok ht.ok)
    · exact (ht.pr j).comp hc (hc.integral_snd hs.ok ht.ok)

theorem sigma {κ : ι → Type*} [∀ i, Finite (κ i)] {t : ∀ i, G.Stack (κ i)}
    {b : ∀ i, κ i → S.F} (ht : ∀ i, c.Stable (t i) (b i) (a i)) {h} :
    c.Stable (s.sigma t h) (fun p => b p.1 p.2) A where
  ok := hs.ok
  total := hs.total
  inc p := (hs.inc p.1).comp hc ((ht p.1).inc p.2)
  pr p := ((ht p.1).pr p.2).comp hc (hs.pr p.1)

theorem prod {κ : Type*} [Finite κ] {t : ι → G.Stack κ}
    {b : ι → κ → S.F} (ht : ∀ i, c.Stable (t i) (b i) (a i)) {h} :
    c.Stable (s.prod t h) (fun p => b p.1 p.2) A where
  ok := hs.ok
  total := hs.total
  inc p := (hs.inc p.1).comp hc ((ht p.1).inc p.2)
  pr p := ((ht p.1).pr p.2).comp hc (hs.pr p.1)

theorem change_total {Z : G.Ob} (e : c.Isom A B Z.id) :
    c.Stable s a B where
  ok := e.ok_tgt
  total := hs.total.trans (e.on.src.symm.trans e.on.tgt)
  inc i := (hs.inc i).change_tgt hc e
  pr i := (hs.pr i).change_src hc e

theorem change_parts {b : ι → S.F} {Z : ι → G.Ob}
    (e : ∀ i, c.Isom (a i) (b i) (Z i).id) :
    c.Stable s b A where
  ok := hs.ok
  total := hs.total
  inc i := (hs.inc i).change_src hc (e i)
  pr i := (hs.pr i).change_tgt hc (e i)

theorem isom_total (ht : c.Stable s a B) :
    c.Isom A B s.total.id :=
  s.compare_self ▸ hs.isom_compare hc ht

theorem of_compare {t : G.Stack ι} (h : s.part = t.part)
    (e : c.Isom A B (s.compare t)) :
    c.Stable t a B where
  ok := e.ok_tgt
  total := by simpa using e.on.tgt
  inc i := s.compare_inc t h i ▸ e.toIntegral.comp hc (hs.inc i)
  pr i := by
    rw [← e.integral_pre hc e.iso.epi
      (by simpa using e.on.tgt), s.pr_compare t h]
    exact hs.pr i

end Stable

namespace Full
variable [G.Ab]

universe u
private theorem build {ι : Type u} [Fintype ι] (q : S.Shapes) (O : S.F) :
    ∀ (a : ι → S.F),
      ∃ (s : G.Stack ι) (A : S.F),
        ∀ c : Chart S ℝ, c.Law → c.Full q → S.Ok O → (∀ i, S.Ok (a i)) →
          c.Stable s a A := by
  refine Fintype.induction_empty_option (P := fun ι _ =>
    ∀ (a : ι → S.F),
      ∃ (s : G.Stack ι) (A : S.F),
        ∀ c : Chart S ℝ, c.Law → c.Full q → S.Ok O → (∀ i, S.Ok (a i)) →
          c.Stable s a A) ?_ ?_ ?_ ι
  · intro α β _ e ih a
    have : Finite α := Finite.of_equiv _ e.symm
    obtain ⟨s,A,hs⟩ := ih (fun i => a (e i))
    refine ⟨s.reindex e.symm, A, fun c hc hf oo oa => ?_⟩
    simpa only [Equiv.apply_symm_apply] using
      (hs c hc hf oo (fun i => oa _)).reindex e.symm
  · intro a
    let s : G.Stack PEmpty.{u+1} := (Stack.zero G).reindex (Equiv.equivOfIsEmpty _ _)
    let f := ((S.η O).sub ⊥).zero 0
    refine ⟨s, q.move (q.sub O ⊥) f, fun c hc hf oo _ => ?_⟩
    have iso : f.Iso :=
      ⟨(ker_zero ..).trans ((full_sub_eq_bot bot_le).mpr rfl),
        (im_zero ..).trans full_zero.symm⟩
    have h := hf.incl (hc.bot oo)
    have e := hf.move (f := f) h.ok_src ((src_incl ..).symm.trans h.on.src : f.src = _) iso
    exact ⟨e.ok_tgt, e.on.tgt, fun i => i.elim, fun i => i.elim⟩
  · intro α _ ih a
    obtain ⟨s,A,hs⟩ := ih (fun i => a (some i))
    let B := a none
    let e : Option α ≃ α ⊕ Unit := Equiv.optionEquivSumPUnit α
    refine ⟨(s.plus (Stack.unique Unit (S.η B))).reindex e, S.plus A B,
      fun c hc hf oo oa => ?_⟩
    have h := ((hs c hc hf oo (fun i => oa _)).plus hc
      (hc.stable_unique (ι := Unit) (oa none))).reindex e
    exact (show (fun i => Sum.elim (fun j => a (some j)) (fun _ => a none) (e i)) = a
      from funext fun i => by cases i <;> rfl) ▸ h

variable [Finite ι] {q : S.Shapes} {O : S.F}

private theorem exists_spec (q : S.Shapes) (O : S.F) (s : G.Stack ι) (a : ι → S.F) :
    ∃ A, q.TotalSpec O s a A := by
  let := Fintype.ofFinite ι
  obtain ⟨t,B,h⟩ := build q O a
  refine ⟨q.move B (t.compare s), fun c hc hf oo oa eq => ?_⟩
  have ht := h c hc hf oo oa
  have same : t.part = s.part := funext fun i => (ht.part i).trans (eq i).symm
  exact ht.of_compare hc same
    (hf.move ht.ok (by simpa using ht.total) (t.iso_compare s same))

theorem total (hf : c.Full q) (hc : c.Law) (oo : S.Ok O) {s : G.Stack ι} {a : ι → S.F}
    (oa : ∀ i, S.Ok (a i)) (eq : ∀ i, s.part i = S.η (a i)) :
    c.Stable s a (q.total O s a) := by
  have h := (q.totalChoice O s a).2 (exists_spec q O s a) c hc hf oo oa eq
  exact h.change_total hc (hf.move h.ok (f := s.total.id) h.total (iso_id _))

theorem amp (hf : c.Full q) (hc : c.Law) (oa : S.Ok A) {s : G.Stack ι}
    (eq : ∀ i, s.part i = S.η A) :
    c.Stable s (fun _ => A) (q.amp A s) :=
  hf.total hc oa (fun _ => oa) eq

end Full
end OAI.NumberTheory.BSD.RADCOM.Chart
