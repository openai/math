module

public import OAI.NumberTheory.BSD.C08.Diag.Profile
public import OAI.NumberTheory.BSD.C08.Diag.Cost
import OAI.NumberTheory.RankCircuits.Cash

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.Cost.Good

open Filter Topology Set Relation Profile

variable {G : PhaseGroup} {C : Cost G} {P Q : Profile G} {ε : ℝ}
variable (g : C.Good)
include g

/-- By scaling arbitrarily small regular bumps and translating a near-peak. -/
theorem bump (x : Z G) (s t ε : ℝ) (hs : 0 ≤ s) (ht : s < t) (hε : 0 < ε) :
    ∃ B, C.Regular B ∧ s < B x ∧ B.height ≤ t ∧ ∀ y, 0 < B y → dist y x < ε := by
  obtain ⟨F,p,hthin,hpos⟩ := g.thin (ε/3) (by cash)
  have hf : 0 < F.height := by
    by_contra! h
    have : F = 0 := by
      ext z
      exact le_antisymm ((F.le_height z).trans h) (F.nonneg z)
    simp [this] at hpos
  have tt : 0 < t := hs.trans_lt ht
  have e : (s/t) * F.height < F.height :=
    (mul_lt_mul_of_pos_right ((div_lt_one tt).mpr ht) hf).trans_le (one_mul _).le
  obtain ⟨y,hy⟩ := exists_lt_of_lt_ciSup e
  have fy : 0 < F y := by cash
  let z := y⁻¹ * x
  have xz : x*z⁻¹ = y := by simp [z]
  let r := t / F.height
  have hr : 0 < r := by unfold r; positivity
  refine ⟨_, g.regular_smul (g.regular_tr p z) r, ?_, ?_, ?_⟩
  · simp only [Profile.smul_apply, tr_apply, xz]
    rw [max_eq_left hr.le]
    rw [div_mul_eq_mul_div,div_lt_iff₀ tt] at hy
    unfold r
    rw [div_mul_eq_mul_div,lt_div_iff₀ hf,mul_comm t]
    exact hy
  · refine ciSup_le fun a => ?_
    simp only [Profile.smul_apply,tr_apply]
    cash [F.le_height (a*z⁻¹)]
  · intro a ha
    simp only [Profile.smul_apply,tr_apply] at ha
    have fa : 0 < F (a*z⁻¹) := by cash
    have d := dist_triangle_right (a*z⁻¹) (x*z⁻¹) 1
    rw [dist_mul_right,xz] at d
    cash only [d,hε,hthin.dist fy,hthin.dist fa]

theorem exhaust (h : P.Lsc) :
    ∃ A : ℕ → Profile G, (∀ n, C.Regular (A n)) ∧ (∀ n, (A n).Inside P) ∧
      Monotone A ∧ ∀ x, Tendsto (fun n => A n x) atTop (𝓝 (P x)) :=
  exhaust_of_bump C.Regular (fun _ p => p.lsc) g.regular_zero
    (fun _ _ => g.regular_sup) g.bump h

theorem interpolate_inside (h : P.Inside Q) (hl : Q.Lsc) :
    ∃ B, C.Regular B ∧ P.Inside B ∧ B.Inside Q := by
  obtain ⟨A,p,i,m,t⟩ := g.exhaust hl
  obtain ⟨n,e⟩ := (h.eventually (fun j => (p j).lsc) m t).exists
  exact ⟨_,p n,e,i n⟩

/-! ## Localized step chains -/

omit g in
private def Step (C : Cost G) (ε : ℝ) (P Q : Profile G) : Prop :=
  C.Regular P ∧ C.Regular Q ∧ P ≤ Q ∧ ∃ z, P z < Q z ∧ (Q - P).Thin z ε

omit g in
private theorem step_of_thin (p : C.Regular P) (q : C.Regular Q) (h : P ≤ Q)
    (hh : ∀ y, Q y ≤ P y + ε) (x : Z G) (loc : ∀ y, P y < Q y → dist y x < ε/2) :
    ReflTransGen (Step C ε) P Q := by
  by_cases eq : ∃ z, P z < Q z
  · obtain ⟨z,hz⟩ := eq
    refine .single ⟨p,q,h,z,hz,?_,?_⟩
    · apply ciSup_le
      intro y
      simp only [sub_apply]
      cash only [hh y,h y]
    · intro y hy
      simp only [sub_apply] at hy
      cash only [loc y (by cash only [hy]), loc z hz, dist_triangle_right y z x]
  · have : Q = P := le_antisymm (fun z => not_lt.1 (fun e => eq ⟨z,e⟩)) h
    exact this ▸ ReflTransGen.refl

private theorem chain_bump (p : C.Regular P) (q : C.Regular Q)
    {F : Profile G} (f : C.Regular F) (hε : 0 < ε)
    (x : Z G) (loc : ∀ y, 0 < F y → dist y x < ε/2) :
    ReflTransGen (Step C ε) P (P ⊔ (F ⊓ Q)) := by
  obtain ⟨n,hn⟩ := exists_nat_gt (F.height / ε)
  have hn' : (0:ℝ) < n := by cash [F.height_nonneg]
  let A (k : ℕ) := P ⊔ (((k:ℝ)/n) • F ⊓ Q)
  have pA (k) : C.Regular (A k) := g.regular_sup p (g.regular_inf (g.regular_smul f _) q)
  have aux (k) : ReflTransGen (Step C ε) P (A k) := by
    induction k with
    | zero =>
      have : A 0 = P := by simp [A]
      rw [this]
    | succ k ih =>
      have grew (y) : A k y ≤ A (k+1) y ∧ A (k+1) y ≤ A k y + F y / n := by
        simp only [A,sup_apply,inf_apply,Profile.smul_apply]
        constructor <;> cash only [F.nonneg y,hn']
      refine ih.trans (step_of_thin (pA _) (pA _) (fun y => (grew y).1) ?_ x ?_)
      · exact fun y => by cash -zeta only [(grew y).2,F.le_height y,hn,hε,hn']
      · exact fun y hy => loc y (by cash -zeta only [(grew y).2,hy,hn'])
  simpa [A,hn'.ne'] using aux n

theorem chain (p : C.Regular P) (q : C.Regular Q) (h : P ≤ Q) (hε : 0 < ε) :
    ReflTransGen (fun A B => C.Regular A ∧ C.Regular B ∧ A ≤ B ∧
      ∃ z, A z < B z ∧ (B - A).Thin z ε) P Q := by
  let Reach (s : Set (Z G)) :=
    ∀ A, C.Regular A → A ≤ Q →
      ∃ B, C.Regular B ∧ A ≤ B ∧ B ≤ Q ∧ ReflTransGen (Step C ε) A B ∧
        ∀ x ∈ s, Q x ≤ B x
  have e : Reach (tsupport Q) := by
    refine IsCompact.induction_on (p := Reach) Q.compact ?_ ?_ ?_ ?_
    · exact fun A a ha => ⟨A,a,le_rfl,ha,.refl,by simp⟩
    · intro s t sub H A a ha
      obtain ⟨B,b,ab,bq,c,r⟩ := H A a ha
      exact ⟨B,b,ab,bq,c, fun x hx => r x (sub hx)⟩
    · intro s t H K A a ha
      obtain ⟨B,b,ab,bq,c,r⟩ := H A a ha
      obtain ⟨D,d,bd,dq,c',r'⟩ := K B b bq
      exact ⟨D,d,ab.trans bd,dq,c.trans c',
        fun x hx => hx.elim (fun h => (r x h).trans (bd x)) (r' x)⟩
    · intro x _
      obtain ⟨F,f,hx,_,loc⟩ := g.bump x Q.height (Q.height+1) (ε/2)
        Q.height_nonneg (by cash) (half_pos hε)
      have nh : {y | Q.height < F y} ∈ 𝓝 x := f.lsc x _ hx
      refine ⟨_,mem_nhdsWithin_of_mem_nhds nh, fun A a ha => ?_⟩
      exact ⟨_,g.regular_sup a (g.regular_inf f q), le_sup_left, sup_le ha inf_le_right,
        g.chain_bump a q f hε x loc, fun y hy => by
          simp only [sup_apply,inf_apply]
          cash only [Q.le_height y, show Q.height < F y from hy]⟩
  obtain ⟨B,_,_,bq,c,r⟩ := e P p h
  have : B = Q := bq.antisymm (by
    intro x
    rcases (Q.nonneg x).eq_or_lt with eq|hx
    · rw [←eq]; exact B.nonneg x
    exact r x (subset_tsupport Q hx.ne'))
  exact this ▸ c

theorem chain_seq (p : C.Regular P) (q : C.Regular Q) (h : P ≤ Q) (hε : 0 < ε) :
    ∃ (n : ℕ) (A : ℕ → Profile G) (z : ℕ → Z G), A 0 = P ∧ A n = Q ∧
      (∀ i, C.Regular (A i)) ∧ Monotone A ∧ (∀ i, A i ≤ Q) ∧
      ∀ i < n, A i (z i) < A (i+1) (z i) ∧ (A (i+1) - A i).Thin (z i) ε := by
  have c := g.chain p q h hε
  clear p h
  induction c using ReflTransGen.head_induction_on with
  | refl => exact ⟨0,fun _ => Q,fun _ => 1,rfl,rfl,fun _ => q,monotone_const,fun _ => le_rfl,
      by simp⟩
  | @head P B step c ih =>
    obtain ⟨p,_,le,z0,inc,thin⟩ := step
    obtain ⟨n,A,z,rfl,en,r,m,l,s⟩ := ih
    let A' (i : ℕ) := match i with
      | 0 => P
      | j+1 => A j
    let z' (i : ℕ) := match i with
      | 0 => z0
      | j+1 => z j
    refine ⟨n+1,A',z',rfl,en,?_,monotone_nat_of_le_succ ?_,?_,?_⟩
    · rintro (_|i)
      · exact p
      · exact r i
    · rintro (_|i)
      · exact le
      · exact m (Nat.le_succ i)
    · rintro (_|i)
      · exact le.trans (l 0)
      · exact l i
    · rintro (_|i) hi
      · exact ⟨inc,thin⟩
      · exact s i (Nat.lt_of_succ_lt_succ hi)

end OAI.NumberTheory.BSD.Cost.Good
