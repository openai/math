module

public import OAI.NumberTheory.BSD.RADCOM.C02.TPM.Posting
public import OAI.NumberTheory.BSD.RADCOM.C02.TPM.Fees
import OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Labels

/-!
# The rate satisfies all structural axioms
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.TPM

open OAI.NumberTheory.Transcendence.Tensor
open OAI.NumberTheory.Transcendence.Schanuel.TensorPrice (Raw Obj)
open OAI.NumberTheory.RankCircuits
open scoped Classical

variable {K S : Type} [Field K] [MetricSpace S] [Zero S] [SMul ℝ S]
variable {P : Parent S K}

variable {I : Type}

lemma Bench.sub_prod (t : Bench P) (s : Finset I) (x : I → t.D → Obj K (Pages S)) :
    t.ω (fun d => ∏ i ∈ s, x i d) ≤ ∑ i ∈ s, t.ω (x i) := by
  induction s using Finset.induction_on with
  | empty => simp [t.one]
  | insert i s hi ih =>
    simp only [Finset.prod_insert hi, Finset.sum_insert hi]
    exact (t.sub ..).trans (add_le_add le_rfl ih)

namespace Cert

variable {x y : Obj K (Pages S)} {a b : ℝ}

lemma mono (h : Cert x a) (e : a ≤ b) : Cert x b := by
  obtain ⟨c,hc,g⟩ := h
  exact ⟨c,hc,fun _ t l => (g t l).trans
    (add_le_add (mul_le_mul_of_nonneg_left e (t.copies_nn l)) le_rfl)⟩

lemma res (h : Cert x a) (e : Obj.Res x y) : Cert y a := by
  obtain ⟨c,hc,g⟩ := h
  exact ⟨c,hc,fun _ t l => (t.mono (fun _ => e.pow _)).trans (g t l)⟩

lemma one : Cert (1 : Obj K (Pages S)) 0 := by
  refine ⟨0,le_rfl,?_⟩
  simp [Bench.one]

lemma zero : Cert (0 : Obj K (Pages S)) 0 := one.res (.zero _)

lemma mul (h : Cert x a) (g : Cert y b) : Cert (x*y) (a+b) := by
  obtain ⟨c,hc,h⟩ := h
  obtain ⟨d,hd,g⟩ := g
  refine ⟨c+d,add_nonneg hc hd,fun _ t l => ?_⟩
  simp only [mul_pow]
  exact (t.sub ..).trans ((add_le_add (h t l) (g t l)).trans_eq (by ring))

lemma prod {s : Finset I} {x : I → Obj K (Pages S)} {p : I → ℝ}
    (h : ∀ i ∈ s, Cert (x i) (p i)) :
    Cert (∏ i ∈ s, x i) (∑ i ∈ s, p i) := by
  induction s using Finset.induction_on with
  | empty => simpa using one
  | insert i s hi ih =>
    rw [Finset.forall_mem_insert] at h
    rw [Finset.prod_insert hi, Finset.sum_insert hi]
    exact h.1.mul (ih h.2)

open Filter Topology in
lemma nonneg (h : Cert x a) (r : Rich S K) : 0 ≤ a := by
  obtain ⟨P⟩ := r.parent
  let t : Bench P := {
    D := Unit
    B := fun _ => Unit
    A := Unit
    j := fun _ => Classical.arbitrary _
    perm := fun _ _ _ => Equiv.refl _ }
  obtain ⟨c,_,g⟩ := h
  have ht := (overhead_small.const_mul (Nat.card P.J : ℝ)).const_mul c |>.const_add a
  rw [mul_zero,mul_zero,add_zero] at ht
  refine ge_of_tendsto ht ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  have w := (t.ω_nn _).trans (g t (fun _ => n))
  rw [t.copies_const,t.fee_const] at w
  simp [t,Bench.sum,logsize] at w
  rw [← mul_div_assoc, ← mul_div_assoc, add_div', mul_comm a,
    Nat.card_eq_fintype_card]
  · exact div_nonneg w (Nat.cast_nonneg _)
  · positivity

lemma edge (i : Ray) (u v : Duet S ℝ) (X : Type) [Finite X] [Nonempty X] :
    Cert (Raw.edge K (i,u) (i,v) X).obj (dist u v * logsize X) := by
  refine ⟨0,le_rfl,fun _ t l => ?_⟩
  exact le_of_eq (by simpa [t.one] using t.flat (fun _ => one_ne_zero) i u v X l)

lemma seam (x : Obj K (Ray × I)) (a : S) :
    Cert (Obj.map (keep (fun _ => WithLp.toLp 2 (a,(0:ℝ)))) x) 0 := by
  refine ⟨dist 0 a, dist_nonneg,fun _ t l => ?_⟩
  simp only [mul_zero,zero_add, ← map_pow]
  exact (t.seam (fun d => x ^ l d) a).trans
    (mul_le_mul_of_nonneg_left (t.fee_letters l) dist_nonneg)

lemma stitch (i j : Ray) (a : S) :
    Cert (line K (TPM.seam i a) (TPM.seam j a)) 0 := by
  have h := seam (line K (i,()) (j,())) a
  rw [line,← Raw.map_obj,Raw.map_edge] at h
  exact h

open OAI.NumberTheory.Transcendence.Schanuel.TensorPrice (relay)

lemma label [Fintype I] (f : I → Pages S) (X : Type) [Finite X] [Nonempty X] :
    Cert (Raw.label K f X).obj ((∑ i, rad (f i)) * logsize X) := by
  let g (i) : Pages S := ((f i).1,0)
  have old : Cert (Raw.label K g X).obj 0 := by
    have w := seam (Raw.label K f X).obj (0:S)
    rw [← Raw.map_obj,Raw.map_label] at w
    exact w
  have move (i) : Cert (Raw.edge K (f i) (g i) X).obj (rad (f i) * logsize X) := by
    rw [rad, dist_comm]
    exact edge (f i).1 (f i).2 0 X
  rw [Finset.sum_mul, ← zero_add (∑ _, _)]
  exact (old.mul (prod (fun i _ => move i))).res (relay (shared I X K)
    (.shared g _) (.shared f _) (fun i x => x i) f g
    (fun i _ _ h => h i rfl) (fun i _ _ h => h i rfl) (fun _ _ h => funext h))

lemma possible (x : Obj K (Pages S)) : ∃ a, Cert x a := by
  by_cases e : x = 0
  · exact ⟨0,e.symm ▸ zero⟩
  obtain ⟨r,rfl⟩ := x.exists_rep
  have : Nonempty r.X := (r.exists_ne e).nonempty
  let s := r.lay.finite_supp.toFinset
  exact ⟨_,(label (fun i : s => i.val) r.X).res (r.format _
    (fun i hi => ⟨⟨i, by simpa [s] using hi⟩,rfl⟩))⟩

lemma unsq (h : Cert (x^2) a) (r : Rich S K) : Cert x (a/2) := by
  have ha := h.nonneg r
  by_cases e : x = 0
  · exact e.symm ▸ zero.mono (by positivity)
  obtain ⟨c,hc,h⟩ := h
  refine ⟨a/2+c,by positivity,fun _ t l => ?_⟩
  let k (d) := (l d + 1) / 2
  have g (d) : Obj.Res ((x^2)^(k d)) (x^(l d)) := by
    obtain ⟨n,hn⟩ := Nat.exists_eq_add_of_le (show l d ≤ 2*k d by unfold k; omega)
    rw [← pow_mul,hn,pow_add]
    simpa using (Obj.Res.refl (x^(l d))).mul (.one (pow_ne_zero n e))
  have w : t.copies k * 2 ≤ t.copies l + t.fee l := by
    refine le_trans ?_ (add_le_add le_rfl (t.fee_units l))
    rw [Bench.copies,Bench.copies,t.sum_mul, ← t.sum_add]
    refine t.sum_le fun d => ?_
    exact_mod_cast show k d * 2 ≤ l d + 1 by unfold k; omega
  have fee : t.fee k ≤ t.fee l := t.fee_mono (fun d => by
    change (l d + 1) / 2 ≤ l d
    cases l d <;> omega)
  refine (t.mono g).trans ((h t k).trans ?_)
  linarith only [mul_le_mul_of_nonneg_right w ha, mul_le_mul_of_nonneg_left fee hc]

lemma subtract (i : Ray) (u v : Duet S ℝ) (hx : x ≠ 0)
    (h : Cert (x * line K (i,u) (i,v)) a) :
    Cert x (a - dist u v * logsize Bool) := by
  obtain ⟨c,hc,h⟩ := h
  refine ⟨c,hc,fun _ t l => ?_⟩
  have w := h t l
  simp only [line,mul_pow,t.flat (fun d => pow_ne_zero (l d) hx)] at w
  linarith only [w]

lemma trade (G : Charts S)
    (h : Cert (Obj.map (dilate 2) x * y) a) : Cert (x^2 * y) a := by
  obtain ⟨c,hc,h⟩ := h
  refine ⟨c,hc,fun _ t l => le_trans ?_ (h t l)⟩
  simpa only [mul_pow, ← map_pow, pow_right_comm x 2] using
    t.trade G (fun d => x ^ (l d)) (fun d => y ^ (l d))

lemma stretch (G : Charts S) (h : Cert x a) :
    Cert (Obj.map (dilate 2) x) (2*a) := by
  obtain ⟨c,hc,h⟩ := h
  refine ⟨2*c,by positivity,fun _ t l => ?_⟩
  simp only [← map_pow,t.stretch_ω G _ zero_lt_two]
  linarith only [h t l]

lemma untrade (G : Charts S) (r : Rich S K)
    (h : Cert (x^2 * y) a) : Cert (Obj.map (dilate 2) x * y) a := by
  have h₁ := h.stretch G
  rw [map_mul,map_pow,mul_comm _ (Obj.map _ y)] at h₁
  have h₂ := h₁.trade G
  rw [← mul_pow,mul_comm y] at h₂
  simpa using h₂.unsq r

lemma bound (h : Cert x a) (r : Rich S K) : rate x ≤ a :=
  csInf_le (show BddBelow {b | Cert x b} from ⟨0,fun _ (g : Cert _ _) => g.nonneg r⟩) h

end Cert

namespace Rate

lemma cert {x : Obj K (Pages S)} {a : ℝ} (h : rate x < a) : Cert x a := by
  obtain ⟨b,hb,lt⟩ := exists_lt_of_csInf_lt
    (show Set.Nonempty {b | Cert x b} from Cert.possible x) h
  exact Cert.mono hb lt.le

lemma lower {x : Obj K (Pages S)} {a : ℝ} (h : ∀ b, Cert x b → a ≤ b) : a ≤ rate x :=
  le_csInf (show Set.Nonempty {b | Cert x b} from Cert.possible x) h

variable (r : Rich S K)

include r

lemma nn (x : Obj K (Pages S)) : 0 ≤ rate x := lower fun _ h => h.nonneg r

lemma mono {x y : Obj K (Pages S)} (h : x.Res y) : rate y ≤ rate x :=
  lower fun _ g => (g.res h).bound r

lemma mul (x y : Obj K (Pages S)) : rate (x*y) ≤ rate x + rate y := by
  refine sub_le_iff_le_add.mp (lower fun a ha => ?_)
  rw [sub_le_iff_le_add, ← sub_le_iff_le_add']
  exact lower (fun b hb => sub_le_iff_le_add'.mpr ((ha.mul hb).bound r))

lemma square (x : Obj K (Pages S)) : rate (x^2) = 2 * rate x := by
  apply le_antisymm
  · rw [sq,two_mul]
    exact mul r x x
  exact lower fun _ h => (le_div_iff₀' zero_lt_two).mp ((h.unsq r).bound r)

lemma dbl (G : Charts S) (x y : Obj K (Pages S)) :
    rate (Obj.map (dilate 2) x * y) = rate (x^2 * y) :=
  le_antisymm (lower fun _ h => (h.untrade G r).bound r)
    (lower fun _ h => (h.trade G).bound r)

lemma flat (i : Ray) (u v : Duet S ℝ) {x : Obj K (Pages S)} (hx : x ≠ 0) :
    rate (x * line K (i,u) (i,v)) = rate x + dist u v * Real.log 2 := by
  rw [show Real.log 2 = logsize Bool by simp [logsize]]
  exact le_antisymm
    ((mul r ..).trans (add_le_add le_rfl ((Cert.edge i u v Bool).bound r)))
    (lower fun _ h => le_sub_iff_add_le.mp ((h.subtract i u v hx).bound r))

lemma stitch (i j : Ray) (x : S) : rate (line K (seam i x) (seam j x)) = 0 :=
  le_antisymm ((Cert.stitch ..).bound r) (nn r _)

end Rate
end OAI.NumberTheory.BSD.RADCOM.TPM
