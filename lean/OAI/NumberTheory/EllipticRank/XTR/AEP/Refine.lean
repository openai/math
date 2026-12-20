module
public import OAI.NumberTheory.EllipticRank.XTR.AEP.Harvest
public import OAI.NumberTheory.EllipticRank.XTR.AEP.Typical

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.XTR.AEP
open Equiv
open scoped Classical
open Leaf

open Real
variable {I S A : Type} [Finite I] {B : ℕ} {q : ℝ}

lemma uniform_read (c : Code I) : Uniform (read c) :=
  (Uniform.equiv c.1).comp
    ((Uniform.equiv (Equiv.piEquivPiSubtypeProd (· ∈ c.2) (fun _ => Bool))).comp Uniform.fst)

omit [Finite I] in
lemma card_read (s : Finset I) :
    Nat.card (Bits s) = 2^s.card := by
  rw [card_bits,Nat.card_eq_fintype_card,Fintype.card_coe]

omit [Finite I] in
lemma log_card_read (s : Finset I) :
    log (Nat.card (Bits s)) = s.card * log 2 := by
  rw [card_read,Nat.cast_pow,Nat.cast_ofNat,log_pow]

omit [Finite I] in
lemma weight_nonneg (c : Code I) : 0 ≤ weight B c :=
  div_nonneg (mul_nonneg (by positivity) (by linarith [log2])) (by positivity)

namespace Ready
variable (r : Ready S I B q)
include r

/-- Sample a reading through which both code outputs approximately factor.
Couple and repair. -/
private lemma refine_aux [Finite A]
    (c d : Code I) (h : ℝ) (hc : weight B c ≤ h) (hd : weight B d ≤ h)
    (X : Bits I → A)
    (xc : Costs (read c) X (10*q*eps q)) (xd : Costs (read d) X (10*q*eps q))
    (sample : ∀ s : Finset I, B*h + 2*slack B q ≤ log (Nat.card (Bits s)) →
      ∃ g : Bits s → A, (law X).tv (law g) ≤ 3*eps q) :
    Both B q h c d := by

  let := Fintype.ofFinite I
  by_cases t : Nat.card I * log 2 / B ≤ h + 4/q^2
  · let u : Code I := (1,Finset.univ)
    have every v : Sub v u := fun x y e =>
      congrArg (read v) (funext fun i => congrFun e ⟨i,Finset.mem_univ _⟩)
    have low : miss (@id (Bits I)) id ≤ rexp (-q) := by rw [miss_self]; positivity
    refine ⟨u,1,1,?_,every _,every _,low,low⟩
    simpa [u,weight,Nat.card_eq_fintype_card] using t
  obtain ⟨n,size,w,b⟩ := r.long h ((weight_nonneg _).trans hc) t
  obtain ⟨s,_,length⟩ := Finset.exists_subsuperset_card_eq
    (Finset.empty_subset (Finset.univ : Finset I)) (by simp : (∅ : Finset I).card ≤ n)
    (by simpa [Nat.card_eq_fintype_card] using size)
  have size' : s.card = n := length.2
  obtain ⟨g,tv⟩ := sample s (by rw [log_card_read,size']; exact b)
  let u0 : Code I := (1,s)
  obtain ⟨σ,m⟩ := couple X (g ∘ read u0)
  rw [show law (g ∘ read u0) = law g from (uniform_read u0).map g] at m
  let u := pull u0 σ
  have xu : Costs X (read u) (6*eps q) := ⟨g,m.trans (by linarith)⟩

  have fix (v) (hv : weight B v ≤ h) (xv : Costs (read v) X (10*q*eps q)) :
      ∃ p, Sub (pull v p) u ∧ miss (p : Bits I → Bits I) id ≤ rexp (-q) := by
    have vs : v.2.card ≤ n := by
      apply Nat.cast_le (α := ℝ) |>.mp
      apply le_of_mul_le_mul_right _ (show 0 < log 2 by linarith [log2])
      have := (div_le_iff₀ (show 0 < (B:ℝ) by linarith [r.blocks])).mp hv
      linarith [r.slack1]
    have dvd : Nat.card (Bits v.2) ∣ Nat.card (Bits s) := by
      rw [card_read,card_read,size']; exact pow_dvd_pow _ vs
    obtain ⟨p,f,k⟩ := (xv.trans xu).repair (uniform_read v) (uniform_read u) dvd
    exact ⟨p,f,k.trans (le_trans (by cash only [r.big,eps_pos q]) r.fine)⟩
  obtain ⟨p,pc,kc⟩ := fix _ hc xc
  obtain ⟨a,pd,kd⟩ := fix _ hd xd
  refine ⟨u,p,a,?_,pc,pd,kc,kd⟩
  change s.card * log 2 / B ≤ _
  rw [size']; exact w

/-- Common refinement (with repairs), rate bound using sum of rates. -/
theorem both (c d : Code I) : Both B q (weight B c + weight B d) c d := by
  let X p := (read c p,read d p)
  have ep := eps_pos q
  have qp := r.pos
  refine r.refine_aux c d _ (le_add_of_nonneg_right (weight_nonneg _))
    (le_add_of_nonneg_left (weight_nonneg _)) X
    ⟨Prod.fst,(miss_self _).le.trans (by positivity)⟩
    ⟨Prod.snd,(miss_self _).le.trans (by positivity)⟩ ?_
  intro s n
  refine ⟨(law X).sample, (law X).tv_sample.trans ?_⟩
  apply le_trans (b := eps q) _ (by linarith)
  let Y := Bits c.2 × Bits d.2
  have p (U : Type) [Finite U] [Nonempty U] : 0 < (Nat.card U : ℝ) :=
    Nat.cast_pos.mpr Nat.card_pos
  change (Nat.card Y : ℝ)/Nat.card (Bits s) ≤ rexp _
  rw [← log_le_iff_le_exp (div_pos (p Y) (p _)), log_div (p Y).ne' (p _).ne']
  unfold Y
  rw [Nat.card_prod,Nat.cast_mul,log_mul (p _).ne' (p _).ne',log_card_read,log_card_read]
  unfold weight at n
  rw [← add_div,mul_div_cancel₀ _ (show (B:ℝ) ≠ 0 by linarith [r.blocks])] at n
  linarith [r.qs, r.slack1]

/-- Common refinement (with repairs) for two fits, rate bound using entropy. -/
theorem both_fits [Finite S] [Nonempty S] [Finite A] (X : S → A) (c d : Code I)
    (hc : Fits B q X c) (hd : Fits B q X d) :
    Both B q (H X) c d := by
  apply r.refine_aux c d _ hc.1 hd.1 _ hc.2 hd.2
  intro s rate
  obtain ⟨g,t⟩ := r.sample_rep X rate
  refine ⟨some ∘ g, (Prob.tv_triangle _ ((law (rep B X)).map some) _).trans ?_⟩
  have k : ((law (rep B X)).map some).tv (law (some ∘ g)) ≤ 2*eps q :=
    (Prob.tv_map _ (law g) some).trans t
  linarith [r.tv_raw X]
