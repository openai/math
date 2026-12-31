module

public import OAI.NumberTheory.Langlands.BlochKato.GCC.Weave.String

/-!
# Ends of a fundamental ladder
-/

set_option autoImplicit false

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.BlochKato.GCC.Weave

open Function
open scoped RealInnerProductSpace

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  {s : Set H} {c : H → H} {V : Type} [AddCommGroup V] [Module ℂ V]
namespace Ladder
variable {L : Ladder s c V} {x m : H} {v : V}

theorem Weight.up_pow (hv : L.Weight m v) (a : s) (n : ℕ) :
    L.Weight (m+(n:ℝ) • (a:H)) ((L.up a ^ n) v) := by
  induction n with
  | zero => simpa using hv
  | succ n ih =>
    rw [pow_succ',Nat.cast_succ,add_smul,one_smul,←add_assoc]
    exact ih.up a

theorem Weight.dn_pow (hv : L.Weight m v) (a : s) (n : ℕ) :
    L.Weight (m-(n:ℝ) • (a:H)) ((L.dn a ^ n) v) := by
  induction n with
  | zero => simpa using hv
  | succ n ih =>
    rw [pow_succ',Nat.cast_succ,add_smul,one_smul,←sub_sub]
    exact ih.dn a

/-- No negative-side fork near the top. -/
theorem High.zero_of_lower (hv : L.High m v) (hx : Strict s x)
    (simple : L.Simple) (nz : v ≠ 0) {b : H} {w : V}
    (hw : L.High b w) (lt : ⟪b,x⟫ < ⟪m,x⟫) : w = 0 := by
  by_contra h
  exact lt.not_ge (hw.bound hx simple h ⟨v,hv.wt,nz⟩)


/-- The basic setup on a fundamental ladder. -/
structure Stage (L : Ladder s c V) (x m : H) (v : V) : Prop where
  high : L.High m v
  nz : v ≠ 0
  strict : Strict s x
  simple : L.Simple
  two (a : s) : ⟪(a:H),c a⟫ = 2
  labels (a : s) : ⟪m,c a⟫ = 0 ∨ ⟪m,c a⟫ = 1
  nil (a b : s) : ∃ n, (commuteWith (L.dn a))^[n] (L.dn b) = 0

namespace Stage
variable (d : Stage L x m v)
include d

theorem bound {b : H} : L.Has b → ⟪b,x⟫ ≤ ⟪m,x⟫ :=
  d.high.bound d.strict d.simple d.nz

theorem nil_high (a : s) : v ∈ (L.dn a).maxGenEigenspace 0 := by
  rw [mem_nil]
  rcases d.labels a with h|h
  · use 1; rw [pow_one]
    apply d.high.zero_of_lower d.strict d.simple d.nz ⟨d.high.wt.dn a,?_⟩
    · rw [inner_sub_left]; exact sub_lt_self _ (d.strict a)
    intro b
    by_cases e : b = a
    · subst b
      rw [L.diag,d.high.up,d.high.wt,h]
      simp
    rw [L.off e,d.high.up,map_zero]
  · use 2; rw [pow_two,Module.End.mul_apply]
    apply d.high.zero_of_lower d.strict d.simple d.nz ⟨(d.high.wt.dn a).dn a,?_⟩
    · rw [inner_sub_left,inner_sub_left]
      exact (sub_lt_self _ (d.strict a)).trans (sub_lt_self _ (d.strict a))
    intro b
    by_cases e : b = a
    · subst b
      rw [L.diag,L.diag,d.high.up,d.high.wt,d.high.wt.dn a,inner_sub_left,h,d.two]
      norm_num
    rw [L.off e,L.off e,d.high.up,map_zero,map_zero]

theorem nil_dn (a : s) (w : V) : ∃ n : ℕ, (L.dn a ^ n) w = 0 := by
  have : L.down {v} ≤ (L.dn a).maxGenEigenspace 0 := by
    apply L.down_le
    rintro l y (e : y = v)
    subst y
    induction l with
    | nil => exact d.nil_high a
    | cons b l ih =>
      obtain ⟨n,h⟩ := d.nil a b
      exact nil_map _ _ n h _ ih
  rw [d.high.cyclic d.simple d.nz] at this
  exact (mem_nil ..).mp (this Submodule.mem_top)

theorem nil_up (a : s) {b : H} {w : V} (hw : L.Weight b w) :
    ∃ n : ℕ, (L.up a ^ n) w = 0 := by
  obtain ⟨n,hn⟩ := exists_nat_gt ((⟪m,x⟫ - ⟪b,x⟫)/⟪(a:H),x⟫)
  rw [div_lt_iff₀ (d.strict a)] at hn
  use n
  by_contra nz
  have h := d.bound ⟨_, hw.up_pow a n, nz⟩
  rw [inner_add_left, real_inner_smul_left] at h
  linarith


omit d in
private theorem last (E : Module.End ℂ V) {u : V} (nz : u ≠ 0)
    (nil : ∃ k : ℕ, (E ^ k) u = 0) :
    ∃ n : ℕ, (∀ i ≤ n, (E ^ i) u ≠ 0) ∧ E ((E ^ n) u) = 0 := by
  obtain ⟨n,hn,he⟩ := last_power (P := fun i => (E ^ i) u ≠ 0)
    (by simpa) (by simpa)
  rw [not_ne_iff,pow_succ'] at he
  exact ⟨n,hn,he⟩

private theorem from_bottom (a : s) {b : H} {u : V} (hu : L.Weight b u)
    (nz : u ≠ 0) (low : L.dn a u = 0) :
    ∃ n : ℕ, ⟪b,c a⟫ = -(n:ℝ) ∧ ∀ i ≤ n, L.Has (b+(i:ℝ) • (a:H)) := by
  obtain ⟨n,hn,he⟩ := last (L.up a) nz (d.nil_up a hu)
  refine ⟨n,?_,fun i hi => ⟨_,hu.up_pow a i,hn i hi⟩⟩
  apply Complex.ofReal_injective
  push_cast
  refine string_end (L.up a) (L.dn a) u _ ?_ ⊥
    (by simp) (by simp) low n (hn n le_rfl) he
  intro i
  rw [eq_sub_iff_add_eq,L.diag, hu.up_pow a i,inner_add_left,
    real_inner_smul_left,d.two,mul_comm _ (2:ℝ)]
  push_cast
  rfl

/-- In particular a reflection that increases height stays in the weight set. -/
theorem reflect_neg (a : s) {b : H} (hb : L.Has b) (neg : ⟪b,c a⟫ < 0) :
    L.Has (b - ⟪b,c a⟫ • (a:H)) := by
  obtain ⟨w,hw,nz⟩ := hb
  obtain ⟨k,hk,low⟩ := last _ nz (d.nil_dn a w)
  obtain ⟨n,e,h⟩ := d.from_bottom a (hw.dn_pow a k) (hk k le_rfl) low
  rw [inner_sub_left,real_inner_smul_left,d.two] at e
  have le : k ≤ n := by
    exact_mod_cast (show (k:ℝ) ≤ n by linarith)
  have eq : ⟪b,c a⟫ = (k:ℝ) - ((n-k:ℕ) :ℝ) := by
    rw [Nat.cast_sub le]
    linarith
  rw [eq,sub_smul,sub_sub_eq_add_sub,add_sub_right_comm]
  exact h _ (Nat.sub_le ..)

end Stage

private theorem finite_short (hx : Strict s x) (hs : s.Finite) (t : ℝ) :
    {l : List s | ⟪(l.map (↑)).sum,x⟫ < t}.Finite := by
  classical
  obtain ⟨ε,pos,le⟩ : ∃ ε : ℝ, 0 < ε ∧ ∀ a : s, ε ≤ ⟪(a:H),x⟫ := by
    rcases s.eq_empty_or_nonempty with rfl | ne
    · exact ⟨1,one_pos,fun a => (a.property).elim⟩
    obtain ⟨a,ha,h⟩ := hs.toFinset.exists_min_image (fun a => ⟪a,x⟫) (by simpa)
    exact ⟨_,hx ⟨a,by simpa using ha⟩,fun b => h _ (by simp)⟩
  have nn (l : List s) : 0 ≤ ⟪(l.map (↑)).sum,x⟫ := by
    induction l with
    | nil => simp
    | cons a l ih =>
      rw [List.map_cons,List.sum_cons,inner_add_left]
      exact add_nonneg (hx a).le ih
  let S (n : ℕ) := {l : List s | ⟪(l.map (↑)).sum,x⟫ < n*ε}
  have fin (n : ℕ) : (S n).Finite := by
    induction n with
    | zero =>
      apply Set.finite_empty.subset
      intro l h
      exact (nn l).not_gt (by simpa [S] using h)
    | succ n ih =>
      have := hs.fintype
      refine (((Set.finite_univ (α := s)).image2 List.cons ih).insert []).subset ?_
      rintro (_|⟨a,l⟩) h
      · exact Set.mem_insert ..
      · refine Set.mem_insert_of_mem _ ⟨a,trivial,l,?_,rfl⟩
        simp only [S, Set.mem_ofPred_eq,List.map_cons,List.sum_cons,inner_add_left,Nat.cast_succ] at *
        linarith [le a]
  obtain ⟨n,hn⟩ := exists_nat_gt (t/ε)
  rw [div_lt_iff₀ pos] at hn
  exact (fin n).subset fun _ h => lt_trans h hn

theorem Stage.finite (d : Stage L x m v) (hs : s.Finite) (t : ℝ)
    (bound : ∀ b, L.Has b → t ≤ ⟪b,x⟫) : Module.Finite ℂ V := by
  let A := (fun l => L.word l v) '' {l : List s | ⟪(l.map (↑)).sum,x⟫ < ⟪m,x⟫-t+1}
  have f : A.Finite := (finite_short d.strict hs _).image _
  have eq : Submodule.span ℂ A = ⊤ := by
    apply top_unique
    rw [← d.high.cyclic d.simple d.nz]
    apply L.down_le
    rintro l u (eq : u = v)
    subst u
    by_cases e : (L.word l) v = 0
    · rw [e]; exact zero_mem _
    have h := bound _ ⟨_,d.high.wt.word l,e⟩
    rw [inner_sub_left] at h
    exact Submodule.subset_span ⟨l,by simp only [Set.mem_ofPred_eq]; linarith, rfl⟩
  exact ⟨eq ▸ Submodule.fg_span f⟩

end Ladder
end OAI.NumberTheory.Langlands.BlochKato.GCC.Weave
