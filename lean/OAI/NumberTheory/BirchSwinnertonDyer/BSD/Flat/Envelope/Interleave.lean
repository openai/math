module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.Envelope.Plan.Retile

/-!
# Interleaving in the twist bound

Establish shifted sum inequality by binary histogram expansion
on each bundle, then retile. Conclude rate construction.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.Envelope
open BSD.H
open Equiv

open Real

variable {P R K : Type} {page : P → R} {s : Scene P}

namespace Interleave

variable [Field K] {b : Box P} {S : Finset P}

lemma sum_gate (l : LogVal K) {I : Type} [Fintype I] {t : I → Ten P K}
    {v : Ten P K} (hs : Ten.IsStack S t v)
    (hb : b.On S) (u : I → b.I → K)
    (h : ∀ i, l.Restr (b.tensor (u i)) (t i)) :
    l.Restr (b.tensor (∑ i, u i)) v := by
  obtain ⟨B,hB⟩ := hs
  choose k hk he using h
  obtain ⟨f,hf,h⟩ := B.exists_ker_stack hb l.gate k hk
  refine ⟨f,hf,?_⟩
  rw [hB,h,finsum_eq_sum_of_fintype]
  exact Finset.sum_congr rfl fun i _ => he i

variable (x : Bool → b.I → K) {n : ℕ}

def word (k : Fin (n+1)) (w : Fin n → Bool) : (b^n).I → K :=
  if hist w true = k then (Ten.pi fun i => b.tensor (x (w i))).val else 0

def row (k : Fin (n+1)) : (b^n).I → K := ∑ w, word x k w

lemma row_sum :
    (b.tensor (x true + x false) ^ n).val =
      ∑ k : Fin (n+1), row x k := by
  unfold row
  rw [Finset.sum_comm]
  simp only [word, Finset.sum_ite_eq, Finset.mem_univ, _root_.ite_true]
  funext i
  erw [Ten.pow_val, Finset.sum_apply]
  simpa [Ten.pi_val, finprod_eq_prod_of_fintype, Box.tensor, Fintype.sum_bool] using!
    Fintype.prod_sum (fun a : Fin n => fun g : Bool => x g (i a))

lemma restrict_row (l : LogVal K) (hS : S.Nonempty) (hb : b.On S)
    (k : Fin (n+1)) :
    l.Restr ((b^n).tensor (row x k))
      (b.tensor (x true)^(k:ℕ) * b.tensor (x false)^(n-k) *
        Ten.diag K S Bool ^ n) := by
  let t := b.tensor (x true)^(k:ℕ) * b.tensor (x false)^(n-k)
  have ht : t.On S := Box.On.prod (Box.On.pow hb _) (Box.On.pow hb _)
  have hs : Ten.IsStack S (fun _ : Fin n → Bool => (1 : Ten P K))
      (Ten.diag K S Bool ^ n) :=
    ((Ten.isStack_diag K hS Bool).pow n).ofIso fun _ => .piOne ..
  have h' := (hs.mul_left ht).ofIso (fun _ => .mulOne t)
  refine sum_gate l h' (Box.On.pow hb n) (word x k) (fun w => ?_)
  rw [word]
  split
  · exact l.restrict_iso (Ten.Iso.histBin (fun g => b.tensor (x g)) w k ‹_›)
  · exact l.restrict_of_not_nz (fun h => h rfl) _

variable (a : Ten P K)

open Ten.Iso in
def pair (t u : Ten P K) (k : Fin (n+1)) :
    (a^n * (t^(k:ℕ) * u^(n-k))).Iso ((a*t)^(k:ℕ) * (a*u)^(n-k)) := by
  let h := ofEq (congrArg (fun i => a^i) (show n = k + (n-k) by omega))
  exact (((h.trans (powAdd ..)).mul (.refl _)).trans (interchange ..)).trans
    ((mulPow ..).symm.mul (mulPow ..).symm)

abbrev segment (k : Fin (n+1)) : Ten P K :=
  a^n * (b^n).tensor (row x k)

open Ten.Iso in
lemma restrict_segment (l : LogVal K) (hS : S.Nonempty) (hb : b.On S)
    (k : Fin (n+1)) :
    l.Restr (segment x a k)
      ((a*b.tensor (x true))^(k:ℕ) * (a*b.tensor (x false))^(n-k) *
        Ten.diag K S Bool ^ n) :=
  ((LogVal.Restr.refl l _).mul (restrict_row x l hS hb k)).trans
    (l.restrict_iso ((mulAssoc ..).symm.trans ((pair a _ _ k).mul (.refl _))))

abbrev job (n : ℕ) : Ten P K :=
  a^n * b.tensor (x true + x false) ^ n

lemma job_sum (n : ℕ) :
    (job x a n).val =
      ∑ k : Fin (n+1), ((segment x a k).val : (job x a n).I → K) := by
  funext i
  erw [Finset.sum_apply, Ten.mul_val, row_sum, Finset.sum_apply, Finset.mul_sum]
  rfl

lemma film_segment (A : Plan page s) (L : A.J → ℕ)
    (k : ∀ j, Fin (L j + 1)) (F : TF s.Q K) (hS : S.Nonempty) (hb : b.On S)
    {r g p q d : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q)
    (ht : ∀ n, F (A.twist n (a*b.tensor (x true))) ≤
      ((A.mass n*r + p*A.penalty n : ℝ) : WithBot ℝ))
    (hf : ∀ n, F (A.twist n (a*b.tensor (x false))) ≤
      ((A.mass n*r + q*A.penalty n : ℝ) : WithBot ℝ))
    (hd : F (A.twist L (Ten.diag K S Bool)) ≤
      ((A.mass L*g + d*A.penalty L : ℝ) : WithBot ℝ)) :
    F (A.film fun j => segment x a (k j)) ≤
      ((A.mass L*(r+g) + (p+q+d)*A.penalty L : ℝ) : WithBot ℝ) := by
  refine (A.film_le F (fun j => restrict_segment x a F.logVal hS hb (k j))).trans ?_
  let m j : ℕ := k j
  let n j := L j - m j
  refine (A.film_mul_le ..).trans ((add_le_add
    ((A.film_mul_le ..).trans (add_le_add (ht m) (hf n))) hd).trans ?_)
  rw [← WithBot.coe_add, ← WithBot.coe_add, WithBot.coe_le_coe]
  have hm (j) : m j ≤ L j := Nat.lt_succ_iff.mp (k j).isLt
  have hn (j) : n j ≤ L j := Nat.sub_le _ _
  have he : A.mass m + A.mass n = A.mass L := by
    unfold Plan.mass
    simp only [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun _ _ => ?_
    rw [← Nat.cast_add, Nat.add_sub_of_le (hm j)]
  rw [← he]
  linarith only [mul_le_mul_of_nonneg_left (A.penalty_mono hm) hp,
    mul_le_mul_of_nonneg_left (A.penalty_mono hn) hq]

end Interleave

namespace Market
open Interleave

variable {D : Type 1} {scene : D → Scene P}
variable [Field K] {l : LogVal K}
variable [Finite R]
variable (M : Market page scene l)

lemma interleave (a : Ten P K) {b : Box P} (x : Bool → b.I → K)
    {S : Finset P} (hS : S.Nonempty) (hb : b.On S)
    {r g : ℝ} (ht : M.Cheap (a*b.tensor (x true)) r)
    (hf : M.Cheap (a*b.tensor (x false)) r)
    (hd : M.Cheap (Ten.diag K S Bool) g) :
    M.Cheap (a*b.tensor (x true + x false)) (r+g) := by
  classical
  let s₀ := a.support ∪ S
  have ha : a.On s₀ := a.on_iff.mpr Finset.subset_union_left
  have hb' : b.On s₀ := Box.On.mono hb Finset.subset_union_right
  have hs (n) : (job x a n).On s₀ :=
    Box.On.prod (Box.On.pow ha _) (Box.On.pow hb' _)
  obtain ⟨p,hp,ht⟩ := ht
  obtain ⟨q,hq,hf⟩ := hf
  obtain ⟨c,hc,hd⟩ := hd
  have hr : 0 ≤ ∑ p : s₀, M.rad p := Finset.sum_nonneg (fun _ _ => M.rad_nonneg _)
  refine ⟨(p+q+c) + (1 + Nat.card R) * ∑ p : s₀, M.rad p, by positivity,
    fun d F hF A L => ?_⟩
  rw [A.twist_mul, add_mul (p+q+c), ← add_assoc (A.mass L*(r+g))]
  refine A.retiling L F M.rad_nonneg (M.bound hF) (fun j => hs (L j))
    (fun _ k => (segment x a k).val) (fun j => job_sum x a (L j)) ?_
  intro m
  rw [← m.mass_eq, ← m.penalty_eq]
  exact film_segment x a m.plan m.len (fun t => t.2) F hS hb hp hq
    (ht d F hF m.plan) (hf d F hF m.plan) (hd d F hF m.plan m.len)

variable [Nonempty P]

/-- Choose a sum charge given by some upper bound on diagonal price. -/
lemma sum_charge (S : Finset P) :
    ∃ g, ∀ (a : Ten P K) (b : Box P) (_ : b.On S) (u v : b.I → K) r,
      M.Cheap (a*b.tensor u) r → M.Cheap (a*b.tensor v) r →
      M.Cheap (a*b.tensor (u+v)) (r+g) := by
  classical
  let Z := insert Classical.ofNonempty S
  obtain ⟨g,hg⟩ := M.finite (Ten.diag K Z Bool)
  exact ⟨g,fun a _ hb u v _ h₁ h₂ => M.interleave a (fun i => cond i u v)
    (Finset.insert_nonempty ..) (Box.On.mono hb (Finset.subset_insert ..)) h₁ h₂ hg⟩

def charge (S : Finset P) : ℝ := (M.sum_charge S).choose

/-- The twist rate. -/
def rate : Rate l M.charge where
  cheap := M.Cheap
  finite := M.finite
  mono := M.mono
  scalar := M.scalar
  restrict := M.restrict
  mul := M.mul
  add S hb := (M.sum_charge S).choose_spec _ _ hb _ _ _

lemma rate_root : M.rate.Root :=
  fun _ _ n hn => M.root n hn

lemma sharp_single {t : Ten P K} {S} (ht : t.On S)
    (i : R) (hs : ∀ p ∈ S, page p = i) {r : ℝ}
    (h : ∀ d F, M.test d F → ∀ j,
      F (t.push ((scene d).fold j)) = (r : WithBot ℝ)) :
    M.rate.Sharp t r := by
  constructor
  · refine ⟨0, le_rfl, fun d F hF A L => ?_⟩
    rw [zero_mul, add_zero]
    exact (A.single_page L F ht i hs fun _ => h d F hF _).1.le
  · rintro u y ⟨c,hc,hy⟩
    refine ⟨c,hc,fun d F hF A L => ?_⟩
    have := hy d F hF A L
    rw [(A.single_page L F ht i hs fun _ => h d F hF _).2] at this
    cases he : F (A.twist L u)
    · exact bot_le
    · rw [he, ← WithBot.coe_add, WithBot.coe_le_coe] at this
      exact WithBot.coe_le_coe.mpr (by linarith)

end Market

lemma Rate.Exposed.of_sharp [Field K] {l : LogVal K} {C : Finset P → ℝ}
    {T : Rate l C} {G : TF P K} (h : T.Exposed G) {r} {t : Ten P K} (ht : T.Sharp t r) :
    G t = (r : WithBot ℝ) := by
  apply le_antisymm ((h.le t).trans ht.price.le)
  rw [← G.coe_real ht.nz, WithBot.coe_le_coe]
  refine le_of_forall_pos_le_add fun ε hε => ?_
  obtain ⟨a,ha,hc⟩ := h.catalyst {t} (half_pos hε)
  have := hc t (Finset.mem_singleton_self t)
  rw [← G.coe_real ht.nz, ← G.coe_real ha, ← WithBot.coe_add,
    ← WithBot.coe_add, T.price_le_iff] at this
  have := (h.le a).trans (T.price_le (ht.2 a _ (T.commute.mp (this _ (half_pos hε)))))
  rw [← G.coe_real ha,WithBot.coe_le_coe] at this
  linarith

namespace Market

variable {D : Type 1} {scene : D → Scene P}
variable [Field K] {l : LogVal K}
variable [Finite R] [Nonempty P]
variable (M : Market page scene l)

omit [Nonempty P] in
lemma binary_on {p q : P} {S : Finset P} (hp : p ∈ S) (hq : q ∈ S) :
    (Ten.wire K p q Bool).On S :=
  Box.On.prod (Format.leg_on hp Bool) (Format.leg_on hq Bool)

lemma dist_single {G : TF P K} (hG : M.rate.Exposed G)
    (p q : P) (hp : page p = page q) {r : ℝ}
    (h : ∀ d F, M.test d F → ∀ i,
      F.dist ((scene d).fold i p) ((scene d).fold i q) = r) :
    G.dist p q = r := by
  classical
  rw [TF.dist, div_eq_iff log_two_pos.ne', ← WithBot.coe_eq_coe,
    G.coe_real (Ten.wire_nz p q Bool)]
  refine hG.of_sharp (M.sharp_single (S := {p,q})
    (binary_on (by simp) (by simp)) (page q) (by simp [hp]) fun d F hF i => ?_)
  simp [F.wire,h d F hF,Nat.card_eq_fintype_card]

lemma dist_zero {G : TF P K} (hG : M.rate.Exposed G)
    (p q : P)
    (h : ∀ d, ∃ z, ∀ i, (scene d).fold i p = z ∧ (scene d).fold i q = z) :
    G.dist p q = 0 := by
  classical
  apply le_antisymm _ (G.dist_nonneg ..)
  rw [TF.dist,div_le_iff₀ log_two_pos, zero_mul, ← WithBot.coe_le_coe,
    G.coe_real (Ten.wire_nz p q Bool)]
  refine (hG.le _).trans (M.rate.price_le
    ⟨M.rad p, M.rad_nonneg _, fun d F hF A L => ?_⟩)
  obtain ⟨z,hz⟩ := h d
  have ho : F.dist z (scene d).o ≤ M.rad p := by
    rw [F.dist_comm, ← (hz Classical.ofNonempty).1]
    exact M.bound hF _ p
  refine (A.transmit L F _ (r := 0) (fun i => ?_)
    (s₀ := {p,q}) (binary_on (by simp) (by simp))
    z (fun _ => 0) ?_).trans (WithBot.coe_le_coe.mpr ?_)
  · rw [Ten.wire_val]; split <;> simp
  · intro j
    simp [Plan.f,(hz (A.label j)).1,(hz (A.label j)).2]
  · simpa using mul_le_mul ho (A.penalty_ge_log L) A.wins (M.rad_nonneg p)

end Market
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.Envelope
