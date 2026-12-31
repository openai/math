module

import OAI.NumberTheory.Langlands.RankMonoHom
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Toric.Jets.Geometry
public import OAI.NumberTheory.Langlands.RankMono.RankMono

/-!
# MDS after specialization

General rank calculation for packets above a subbox, both generically and
under a rank specialization. The key is to enlarge a depth to give total
fraction 1: then there can be no loss of independence on quotient.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Toric.Jets.Colophon
open scoped Ac


lemma frac_nn (a : Shape) (i d) : 0 ≤ a.frac i d := le_max_left ..

lemma frac_dual (a : Shape) (i d) :
    a.frac i (a i - d) = 1 - a.frac i d := by
  unfold Shape.frac
  rw [sub_div, div_self (a.cast_pos _).ne']
  grind

lemma fill {a : Shape} {i d} {u} (h : a.frac i d ≤ u) (hu : u ≤ 1) :
    ∃ e ≥ d, a.frac i e = u := by
  rcases h.eq_or_lt with eq|lt
  · exact ⟨_,le_rfl,eq⟩
  unfold Shape.frac at *
  rw [max_lt_iff,min_lt_iff] at lt
  refine ⟨u * a i, ((div_lt_iff₀ (a.cast_pos _)).mp
    (lt.2.resolve_left (not_lt.mpr hu))).le, ?_⟩
  rw [mul_div_cancel_right₀ _ (a.cast_pos _).ne',min_eq_right hu,max_eq_right lt.1.le]

variable {C D : Ac} [Abel C] [Abel D] {X : C} {Y : D}
  [Ranked (Sb X)] [Ranked (Sb Y)]

structure Mesh (a : Shape) (M : ℕ → Site → ℝ → Sb X) (A : Sb X)
    (good : Site → Prop) (sep : Site → Site → Prop)
    (r : RankMono (Sb X) (Sb Y)) : Prop where
  zero : rk (⊥ : Sb X) = 0
  mono (i p) : Monotone (M i p)
  product (s : Finset ℕ) (P : ℕ → Site) (d : ℕ → ℝ) :
    rk (s.inf fun i => M i (P i) (d i)) =
      rk (⊤ : Sb X) * ∏ i ∈ s, a.frac i (d i)
  under (s : Finset ℕ) (P : ℕ → Site) (d : ℕ → ℝ) :
    rk (A ⊓ s.inf fun i => M i (P i) (d i)) =
      rk A * ∏ i ∈ s, a.frac i (d i)
  sym {p q} : sep p q → p ≠ q ∧ sep q p
  peer {p} : good p → ∃ q, good q ∧ sep p q
  full (i) (s : Finset Site) (d : Site → ℝ) :
    (∀ p ∈ s, good p) → (s : Set Site).Pairwise sep →
    (∑ p ∈ s, a.frac i (d p)) = 1 →
    s.sup (fun p => r (M i p (d p))) = ⊤

namespace Mesh

variable {a : Shape} {M : ℕ → Site → ℝ → Sb X} {A : Sb X}
  {good : Site → Prop} {sep : Site → Site → Prop}
  {r : RankMono (Sb X) (Sb Y)}
  (h : Mesh a M A good sep r) {p q : Site}
include h

lemma zero' : rk (⊥ : Sb Y) = 0 := by rw [← r.map_bot,r.rk_apply,h.zero,mul_zero]

lemma over (s : Finset ℕ) (P : ℕ → Site) (d : ℕ → ℝ) :
    rk (A ⊔ s.inf fun i => M i (P i) (d i)) - rk A =
      (rk (⊤ : Sb X) - rk A) * ∏ i ∈ s, a.frac i (d i) := by
  linarith [h.product s P d, h.under s P d,
    rk_sup_add_rk_inf A (s.inf fun i => M i (P i) (d i))]

lemma one (i p d) :
    rk (M i p d) = rk (⊤ : Sb X) * a.frac i d := by
  simpa using h.product {i} (fun _ => p) (fun _ => d)

lemma over_one (i p d) :
    rk (A ⊔ M i p d) - rk A = (rk (⊤ : Sb X) - rk A) * a.frac i d := by
  simpa using h.over {i} (fun _ => p) (fun _ => d)

lemma over' (s : Finset ℕ) (P : ℕ → Site) (d : ℕ → ℝ) :
    rk (r (A ⊔ s.inf fun i => M i (P i) (d i))) - rk (r A) =
      (rk (⊤ : Sb Y) - rk (r A)) * ∏ i ∈ s, a.frac i (d i) := by
  rw [← r.map_top,r.rk_apply,r.rk_apply,r.rk_apply,
    ← mul_sub,h.over,← mul_sub,mul_assoc]

lemma compl (i d) (hp : good p) (hq : good q) (n : sep p q) :
    IsCompl (r (M i p d)) (r (M i q (a i - d))) := by
  classical
  let g : Site → ℝ := fun z => if z = p then d else a i - d
  have ne := (h.sym n).1
  have join : r (M i p d) ⊔ r (M i q (a i - d)) = ⊤ := by
    simpa [g,ne,Ne.symm ne] using h.full i {p,q} g (by simpa using And.intro hp hq)
      (by simpa [Set.pairwise_pair,ne] using And.intro n (h.sym n).2)
      (by simp [g,ne,Ne.symm ne,frac_dual])
  refine ⟨disjoint_iff.mpr ?_,codisjoint_iff.mpr join⟩
  refine (eq_of_le_of_rk_ge bot_le ?_).symm
  have eq := rk_sup_add_rk_inf (r (M i p d)) (r (M i q (a i - d)))
  rw [join,← r.map_top,r.rk_apply] at eq
  rw [h.zero']
  conv_rhs at eq => rw [r.rk_apply,r.rk_apply,h.one,h.one,frac_dual]
  linarith

omit h in
private lemma squeeze {L : Type*} [Lattice L] [Ranked L] {A W U V S T : L}
    (u : S ≤ U) (v : T ≤ V) (x : U ≤ W) (y : V ≤ W) (e : U ⊓ V ≤ A)
    (ranks : rk A + rk W ≤ rk S + rk T) : S = U ∧ W ≤ U ⊔ V := by
  have j := sup_le x y
  have m := rk_sup_add_rk_inf U V
  refine ⟨eq_of_le_of_rk_ge u ?_,(eq_of_le_of_rk_ge j ?_).ge⟩ <;>
    linarith only [m,ranks,rk_mono e,rk_mono u,rk_mono v,rk_mono j]

abbrev iris (i : ℕ) (d : ℝ) (hp : good p) (hq : good q) (n : sep p q) : Shutter Y :=
  ⟨_,_,h.compl i d hp hq n⟩

private lemma split (i d) (hp : good p) (hq : good q) (n : sep p q) (W)
    (ranks : rk (M i p d ⊓ W) + rk (M i q (a i - d) ⊓ W) = rk W) :
    r (M i p d ⊓ W) = r (M i p d) ⊓ r W ∧
    (h.iris i d hp hq n).Keeps (r W) := by
  obtain ⟨g,k⟩ := squeeze (r.monotone.map_inf_le (M i p d) W)
    (r.monotone.map_inf_le (M i q (a i - d)) W)
    inf_le_right inf_le_right
    ((inf_le_inf inf_le_left inf_le_left).trans (h.compl i d hp hq n).inf_eq_bot.le)
    (by simp [h.zero',←mul_add,ranks])
  exact ⟨g,Shutter.keeps_of_split k⟩

lemma base (i d) (hp : good p) (hq : good q) (n : sep p q) :
    r (M i p d ⊓ A) = r (M i p d) ⊓ r A ∧
    (h.iris i d hp hq n).Keeps (r A) := by
  have k z e : rk (M i z e ⊓ A) = rk A * a.frac i e := by
    simpa [inf_comm] using h.under {i} (fun _ => z) (fun _ => e)
  apply h.split
  rw [k,k,frac_dual]; ring

lemma inf_base (i d) (hp : good p) : r (A ⊓ M i p d) = r A ⊓ r (M i p d) := by
  obtain ⟨q,hq,n⟩ := h.peer hp
  rw [inf_comm,(h.base i d hp hq n).1,inf_comm]

lemma sup_base (i d) (hp : good p) : r (A ⊔ M i p d) = r A ⊔ r (M i p d) :=
  (r.map_sup_iff_map_inf ..).mpr (h.inf_base i d hp)

lemma keeps (i d) (hp : good p) (hq : good q) (n : sep p q)
    {j} (ji : j ≠ i) (P e) :
    (h.iris i d hp hq n).Keeps (r (M j P e)) := by
  have k z t : rk (M i z t ⊓ M j P e) = rk (⊤ : Sb X) * (a.frac i t * a.frac j e) := by
    simpa [ji,Ne.symm ji] using h.product {i,j} (fun x => if x=i then z else P)
      (fun x => if x=i then t else e)
  exact (h.split i d hp hq n _ (by rw [k,k,h.one,frac_dual];ring)).2

private lemma upper (i) (s : Finset Site) (d : Site → ℝ) :
    rk (A ⊔ s.sup fun p => M i p (d p)) - rk A ≤
      (rk (⊤ : Sb X) - rk A) * ∑ p ∈ s, a.frac i (d p) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert p s hp ih =>
    let u := M i p (d p)
    let v := s.sup fun q => M i q (d q)
    have m := rk_sup_add_rk_inf (A ⊔ u) (A ⊔ v)
    rw [sup_sup_sup_comm, sup_idem] at m
    rw [Finset.sup_insert, Finset.sum_insert hp,mul_add]
    linarith [h.over_one i p (d p),
      rk_mono (show A ≤ (A ⊔ u) ⊓ (A ⊔ v) from le_inf le_sup_left le_sup_left)]

private lemma lower (i) (s : Finset Site) (d : Site → ℝ)
    (ok : ∀ p ∈ s, good p) (sep' : (s : Set Site).Pairwise sep)
    (le : (∑ p ∈ s, a.frac i (d p)) ≤ 1) :
    (rk (⊤ : Sb Y) - rk (r A)) * (∑ p ∈ s, a.frac i (d p)) ≤
      rk (r A ⊔ s.sup fun p => r (M i p (d p))) - rk (r A) := by
  classical
  rcases s.eq_empty_or_nonempty with rfl | ⟨p,hp⟩
  · simp
  let v := ∑ q ∈ s.erase p, a.frac i (d q)
  rw [←Finset.add_sum_erase _ _ hp] at le ⊢
  have off : 0 ≤ v := Finset.sum_nonneg fun _ _ => frac_nn ..
  obtain ⟨e,de,frac⟩ := fill (le_sub_iff_add_le.mpr le) (sub_le_self _ off)
  have full := h.full i s (Function.update d p e) ok sep' (by
    rw [←Finset.add_sum_erase _ _ hp,Function.update_self,frac,
      Finset.sum_congr (f:=fun q => a.frac i (Function.update d p e q)) rfl (g:=fun q => a.frac i (d q)) (fun q hq => by
        rw [Function.update_of_ne (Finset.ne_of_mem_erase hq)]), sub_add_cancel])
  let W := r A ⊔ s.sup fun p => r (M i p (d p))
  let X t := r A ⊔ r (M i p t)
  have j : W ⊔ X e = ⊤ := by
    rw [eq_top_iff, ← full]
    refine Finset.sup_le fun q hq => ?_
    by_cases n : q = p
    · rw [n, Function.update_self]
      exact le_sup_right.trans le_sup_right
    rw [Function.update_of_ne n]
    exact (Finset.le_sup (f:=fun p => r (M i p (d p))) hq).trans
      (le_sup_right.trans le_sup_left)
  have sub : X (d p) ≤ W ⊓ X e :=
    le_inf (sup_le_sup le_rfl (Finset.le_sup (f:=fun p => r (M i p (d p))) hp))
      (sup_le_sup le_rfl (r.monotone (h.mono _ _ de)))
  have rkX t : rk (X t) - rk (r A) = (rk (⊤ : Sb Y) - rk (r A)) * a.frac i t := by
    simpa [h.sup_base i t (ok p hp)] using h.over' {i} (fun _ => p) (fun _ => t)
  have ee := rkX e
  rw [frac] at ee
  have m := rk_sup_add_rk_inf W (X e)
  rw [j] at m
  linarith [rkX (d p),rk_mono sub]

lemma joints (i) (s : Finset Site) (d : Site → ℝ)
    (ok : ∀ p ∈ s, good p) (sep' : (s : Set Site).Pairwise sep)
    (le : (∑ p ∈ s, a.frac i (d p)) ≤ 1) :
    let u := r A ⊔ s.sup fun p => r (M i p (d p))
    u = r (A ⊔ s.sup fun p => M i p (d p)) ∧
    rk u - rk (r A) = (rk (⊤ : Sb Y) - rk (r A)) * (∑ p ∈ s, a.frac i (d p)) := by
  intro u
  have e : u ≤ r (A ⊔ s.sup fun p => M i p (d p)) := by
    refine sup_le (r.monotone le_sup_left) (Finset.sup_le fun p hp => r.monotone ?_)
    exact (Finset.le_sup (f:=fun p => M i p (d p)) hp).trans le_sup_right
  have lo := h.lower i s d ok sep' le
  have hi := mul_le_mul_of_nonneg_left (h.upper i s d) r.scale_nonneg
  rw [mul_sub,← mul_assoc,mul_sub,← r.rk_apply,← r.rk_apply,←r.rk_apply,r.map_top] at hi
  exact ⟨eq_of_le_of_rk_ge e (by linarith), by linarith [rk_mono e]⟩

private lemma relative (i d) (hp : good p) (hq : good q) (n : sep p q) :
    r (A ⊔ M i p d) ⊓ r (A ⊔ M i q (a i - d)) ≤ r A := by
  refine (eq_of_le_of_rk_ge
    (le_inf (r.monotone le_sup_left) (r.monotone le_sup_left)) ?_).ge
  have m := rk_sup_add_rk_inf (r (A ⊔ M i p d)) (r (A ⊔ M i q (a i - d)))
  rw [show _ ⊔ _ = (⊤ : Sb Y) from eq_top_iff.mpr
    ((h.compl i d hp hq n).sup_eq_top.ge.trans
      (sup_le_sup (r.monotone le_sup_right) (r.monotone le_sup_right)))] at m
  have x := h.over' {i} (fun _ => p) (fun _ => d)
  have y := h.over' {i} (fun _ => q) (fun _ => a i - d)
  simp only [Finset.inf_singleton,Finset.prod_singleton,frac_dual] at x y
  linarith

lemma intersections (s : Finset ℕ) (P : ℕ → Site) (d : ℕ → ℝ)
    (ok : ∀ i ∈ s, good (P i)) :
    s.inf (fun i => r A ⊔ r (M i (P i) (d i))) =
      r (A ⊔ s.inf fun i => M i (P i) (d i)) := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    have hp := ok i (Finset.mem_insert_self ..)
    obtain ⟨q,hq,n⟩ := h.peer hp
    rw [Finset.inf_insert,ih (fun j hj => ok j (Finset.mem_insert_of_mem hj)),
      Finset.inf_insert,← h.sup_base i (d i) hp]
    let W := s.inf fun j => M j (P j) (d j)
    have sub z e : r (A ⊔ M i z e ⊓ W) ≤ r (A ⊔ M i z e) ⊓ r (A ⊔ W) :=
      le_inf (r.monotone (sup_le_sup le_rfl inf_le_left))
        (r.monotone (sup_le_sup le_rfl inf_le_right))
    refine (squeeze (sub _ _) (sub q (a i - d i)) inf_le_right inf_le_right
      ((inf_le_inf inf_le_left inf_le_left).trans (h.relative i (d i) hp hq n)) ?_).1.symm
    have f z e : rk (r (A ⊔ M i z e ⊓ W)) - rk (r A) =
        (rk (⊤ : Sb Y) - rk (r A)) * (a.frac i e * ∏ j ∈ s, a.frac j (d j)) := by
      have v := h.over' (insert i s) (Function.update P i z) (Function.update d i e)
      rw [Finset.inf_insert, Finset.prod_insert hi, Function.update_self,
        Function.update_self] at v
      have ne j (hj : j ∈ s) : j ≠ i := by rintro rfl; contradiction
      rw [show s.inf (fun j => M j (Function.update P i z j)
        (Function.update d i e j)) = W from Finset.inf_congr rfl
          (fun j hj => by simp [ne j hj])] at v
      simpa +contextual [ne] using v
    have v := f q (a i - d i)
    rw [frac_dual] at v
    linarith [f (P i) (d i),h.over' s P d]

theorem harmony (m : Sb Y → ℝ) (c : ℝ) (hm : ∀ u, m u = c * rk u) :
    Harmony m good sep a (fun i p d => r (M i p d)) (r A) where
  mds i s d g n le := by
    rw [hm,hm,hm,← mul_sub,← mul_sub,mul_assoc,(h.joints i s d g n le).2]
  product s P d g := by
    rw [hm,hm,hm,← mul_sub,← mul_sub,mul_assoc,h.intersections s P d g,h.over']
  isCompl i _ _ d := h.compl i d
  keeps i _ _ d hp hq n := ⟨(h.base i d hp hq n).2,fun _ => h.keeps i d hp hq n⟩


lemma restrict (s : Finset ℕ) (P : ℕ → Site) (d : ℕ → ℝ)
    (ok : ∀ i ∈ s, good (P i)) :
    r (A ⊓ s.inf fun i => M i (P i) (d i)) =
      r A ⊓ (s.inf fun i => r (M i (P i) (d i))) := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    have hp := ok i (Finset.mem_insert_self ..)
    obtain ⟨q,hq,n⟩ := h.peer hp
    let W := s.inf fun j => M j (P j) (d j)
    rw [Finset.inf_insert,Finset.inf_insert,inf_left_comm,
      inf_left_comm (r A),← ih (fun j hj => ok j (Finset.mem_insert_of_mem hj))]
    refine (h.split i (d i) hp hq n _ ?_).1
    have f z e : rk (M i z e ⊓ (A ⊓ W)) =
        rk A * (a.frac i e * ∏ j ∈ s, a.frac j (d j)) := by
      rw [inf_left_comm]
      have v := h.under (insert i s) (Function.update P i z) (Function.update d i e)
      rw [Finset.inf_insert, Finset.prod_insert hi, Function.update_self,
        Function.update_self] at v
      have ne j (hj : j ∈ s) : j ≠ i := by rintro rfl; contradiction
      rw [show s.inf (fun j => M j (Function.update P i z j)
        (Function.update d i e j)) = W from Finset.inf_congr rfl
          (fun j hj => by simp [ne j hj])] at v
      simpa +contextual [ne] using v
    have v := f q (a i - d i)
    rw [frac_dual] at v
    linarith [f (P i) (d i),h.under s P d]

end Mesh

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Toric.Jets.Colophon
