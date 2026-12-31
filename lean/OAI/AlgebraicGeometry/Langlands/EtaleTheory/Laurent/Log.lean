module

public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Forms.Box
public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Laurent.Laurent
public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Forms.Divisor

/-!
# Calculation of forms on blowup charts

Lattice of relative forms: `rel`; lattice of log forms: `log`.
-/

@[expose] public section

noncomputable section

namespace OAI.AlgebraicGeometry.Langlands.EtaleTheory.Laurent

open Forms

variable (K : Type) [CommRing K] {ι : Type} [DecidableEq ι] [Fintype ι]

abbrev boxWeight (J : Set ι) (n : ℕ) (w : ℤ) :
    AddSubgroup (Forms (algebraMap K (Laurent K ι))) :=
  box _ (x K) n (pouch K J w)

abbrev log (J : Set ι) (n : ℕ) := boxWeight K J n (-n)
abbrev rel (J : Set ι) (n : ℕ) := boxWeight K J n (1-n)

variable {K} {J : Set ι}

local notation "τ" => algebraMap K (Laurent K ι)

lemma smul_weight {m n : ℤ} {a} {ω : Forms τ} {p}
    (ha : a ∈ pouch K J m) (hω : ω ∈ boxWeight K J p n) :
    a • ω ∈ boxWeight K J p (m+n) :=
  smul_mem_box (fun _ hb => pouch_mul ha hb) hω

lemma smul_chart {n : ℤ} {a} {ω : Forms τ} {p}
    (ha : a ∈ chart K J) (hω : ω ∈ boxWeight K J p n) :
    a • ω ∈ boxWeight K J p n := by
  simpa using smul_weight (mem_chart.mp ha) hω

lemma mul_weight {m n : ℤ} {α ω : Forms τ} {p q}
    (ha : α ∈ boxWeight K J p m) (hω : ω ∈ boxWeight K J q n) :
    α*ω ∈ boxWeight K J (p+q) (m+n) :=
  mul_mem_box ha hω (fun _ ha _ hb => pouch_mul ha hb)

omit [Fintype ι] in
lemma inv_x_mul (j : ι) :
    χ K (-atom j) * x K j = 1 := by
  rw [x, ← χ_add, neg_add_cancel, χ_zero]

lemma weight_shift {j} (hj : j ∈ J) {ω : Forms τ} {p} {n : ℤ} :
    ω ∈ boxWeight K J p n ↔ x K j • ω ∈ boxWeight K J p (1+n) := by
  constructor
  · exact smul_weight (χ_mem (in_atom J j))
  · intro h
    have := smul_weight (χ_mem (in_neg_atom hj)) h
    rwa [← mul_smul, inv_x_mul, one_smul, ← add_assoc, neg_add_cancel, zero_add] at this

lemma Dx_weight (K : Type) [CommRing K] (J : Set ι) (j : ι) :
    D (algebraMap K (Laurent K ι)) (x K j) ∈ boxWeight K J 1 0 :=
  mem_box (show (1 : Laurent K ι) ∈ chart K J from one_mem _) [j] rfl

lemma D_chart {a} (ha : a ∈ chart K J) : D τ a ∈ log K J 1 := by
  let S : Subalgebra K (Laurent K ι) :=
    { carrier := {a | a ∈ chart K J ∧ D τ a ∈ log K J 1}
      add_mem' := fun h h' => ⟨add_mem h.1 h'.1, by rw [map_add]; exact add_mem h.2 h'.2⟩
      mul_mem' := fun h h' => ⟨mul_mem h.1 h'.1, by
        rw [D_mul]
        exact add_mem (smul_chart h.1 h'.2) (smul_chart h'.1 h.2)⟩
      algebraMap_mem' := fun _ => ⟨(chart K J).algebraMap_mem _, by rw [D_const]; exact zero_mem _⟩ }
  suffices le : chart K J ≤ S from (le ha).2
  apply chart_le
  · intro i
    exact ⟨x_mem i J, box_mono (pouch_mono Set.Subset.rfl
      (by decide : -(1:ℕ) ≤ (0:ℤ))) (Dx_weight K J i)⟩
  · intro i j hj
    refine ⟨ratio_mem hj i,(weight_shift hj).mpr ?_⟩
    rw [eq_sub_iff_add_eq.mpr (D_mul τ (x K j) (χ K _)).symm]
    have e : x K j * χ K (atom i - atom j) = x K i := by
      rw [x, x, ← χ_add, add_sub_cancel]
    rw [e, Nat.cast_one, add_neg_cancel]
    exact sub_mem (Dx_weight K J _) (smul_chart (ratio_mem hj i) (Dx_weight K J _))

variable {A : Type} [CommRing A] {f : K →+* A}

/-- A ring of chart sections. Used with affine rings as well as
intersections of any Čech multidegree. -/
structure Reads (f : K →+* A) (ρ : A →+* Laurent K ι) (J : Set ι) : Prop where
  comm : ∀ k, ρ (f k) = τ k
  lands : ∀ a, ρ a ∈ chart K J
  lifts : ∀ b ∈ chart K J, ∃ a, ρ a = b

namespace Reads

variable {ρ : A →+* Laurent K ι}

omit [DecidableEq ι] in
lemma allows (h : Reads f ρ J) : Allows f τ ρ :=
  .of_comm (RingHom.id K) _ h.comm

lemma lands_log (h : Reads f ρ J) {n} {ω} (hω : ω ∈ grade f n) :
    map ρ h.allows ω ∈ log K J n := by
  induction ω, hω using grade_induction with
  | add _ _ _ _ ih jh => rw [map_add]; exact add_mem ih jh
  | sym a l hl =>
    subst n
    induction l with
    | nil =>
      rw [map_sym]
      exact mem_box (mem_chart.mp (h.lands a)) [] rfl
    | cons b l ih =>
      rw [← D_sym, map_mul, map_D]
      simpa only [log, List.length_cons, Nat.cast_add, neg_add, add_comm]
        using mul_weight (D_chart (h.lands b)) ih

lemma lift_empty (h : Reads f ρ ∅) {n} {ω} (hω : ω ∈ log K ∅ n) :
    ∃ α ∈ grade f n, map ρ h.allows α = ω := by
  choose y hy using fun i : ι => h.lifts _ (x_mem i ∅)
  refine box_induction _ hω ?_ ?_ ?_
  · intro a ha l hl
    obtain ⟨a,rfl⟩ := h.lifts _ (pouch_empty_le _ ha)
    exact ⟨_,sym_mem f a (l.map y) (by simpa), by simp [map_sym,Function.comp_def,hy]⟩
  · exact ⟨0,zero_mem _,map_zero _⟩
  · rintro _ _ ⟨a,ha,rfl⟩ ⟨b,hb,rfl⟩
    exact ⟨_,add_mem ha hb,map_add _ _ _⟩

lemma rel_empty_succ (K ι : Type) [CommRing K] [Fintype ι] [DecidableEq ι] (n : ℕ) :
    rel K (∅ : Set ι) (n+1) = log K ∅ (n+1) := by
  unfold rel log boxWeight
  rw [pouch_empty (by omega : 1 - ((n+1:ℕ):ℤ) ≤ 0),
    pouch_empty (by omega : -((n+1:ℕ):ℤ) ≤ 0)]

variable {B : Type} [CommRing B] {g : K →+* B} {q : A →+* B} {t : A}

lemma lands_rel (h : Reads f ρ J) (s : Cut f g q t) (j : ι) (ht : ρ t = x K j)
    {ω n} (hω : ω ∈ grade f n) (hz : map q s.allows ω = 0) :
    map ρ h.allows ω ∈ rel K J n := by
  have hsm {y} (hy : y ∈ grade f n) :
      map ρ h.allows (t • y) ∈ rel K J n := by
    rw [map_form_smul, ht]
    exact smul_weight (χ_mem (in_atom J j)) (h.lands_log hy)
  cases n with
  | zero =>
    obtain ⟨a,ha,rfl⟩ := s.pieces_zero hω hz
    exact hsm ha
  | succ n =>
    obtain ⟨a,ha,b,hb,rfl⟩ := s.pieces hω hz
    rw [map_add, map_mul, map_D, ht]
    apply add_mem (hsm ha)
    have := mul_weight (Dx_weight K J j) (h.lands_log hb)
    rw [Nat.add_comm, zero_add, show -(n:ℤ) = 1-((n+1:ℕ):ℤ) by omega] at this
    exact this

/-- If q(ω)=0, the product (d(t·b)/t)ω again vanishes under q. -/
lemma step (s : Cut f g q t) {ω n} (hω : ω ∈ grade f n) (hz : map q s.allows ω = 0)
    (b : A) :
    ∃ α ∈ grade f (n+1), map q s.allows α = 0 ∧
      D f (t*b) * ω = t • α := by
  obtain ⟨z,hz',eq,eq'⟩ := s.dlog_mul hω hz
  refine ⟨D f b * ω + b • z, add_mem ?_ ((grade f _).smul_mem b hz'), ?_, ?_⟩
  · simpa [Nat.add_comm] using mul_mem_grade (D_mem f b) hω
  · rw [map_add, map_form_smul, map_mul, hz, eq, mul_zero, smul_zero, add_zero]
  · rw [D_mul, add_mul, smul_mul_assoc, smul_mul_assoc, eq',
      smul_add, smul_comm b t]

lemma lift_rel (h : Reads f ρ J) (s : Cut f g q t)
    {j} (hj : j ∈ J) (ht : ρ t = x K j)
    {n} {ω} (hω : ω ∈ rel K J n) :
    ∃ α ∈ grade f n, map q s.allows α = 0 ∧ map ρ h.allows α = ω := by
  induction n generalizing ω with
  | zero =>
    refine box_induction _ hω ?_ ?_ ?_
    · intro a ha l hl
      cases l <;> simp at hl
      have hb := pouch_mul (χ_mem (in_neg_atom hj)) ha
      obtain ⟨b,eb⟩ := h.lifts _ hb
      refine ⟨_, C_mem f (t*b), ?_, ?_⟩
      · rw [map_C, map_mul, s.zero, zero_mul, map_zero]
      · rw [map_C, map_mul, eb, ht, ← mul_assoc, mul_comm (x K j), inv_x_mul, one_mul]
        rfl
    · exact ⟨0,zero_mem _, map_zero _, map_zero _⟩
    · rintro _ _ ⟨a,ha,ea,rfl⟩ ⟨b,hb,eb,rfl⟩
      exact ⟨_,add_mem ha hb, by rw [map_add,ea,eb,add_zero], map_add _ _ _⟩
  | succ n ih =>
    refine box_induction _ hω ?_ ?_ ?_
    · intro a ha l hl
      rcases l with _ | ⟨i,l⟩
      · simp at hl
      have hb : x K j * a ∈ pouch K J (1-(n:ℤ)) := by
        rw [show 1-(n:ℤ) = 1 + (1-((n+1:ℕ):ℤ)) by omega]
        exact pouch_mul (χ_mem (in_atom J j)) ha
      obtain ⟨y,hy,ey,ey'⟩ := ih (mem_box hb l (by simpa using hl))
      obtain ⟨b,eb⟩ := h.lifts _ (ratio_mem hj i)
      have e : ρ (t*b) = x K i := by rw [map_mul,ht,eb,x,x,← χ_add,add_sub_cancel]
      obtain ⟨z,hz,ez,ez'⟩ := step s hy ey b
      apply_fun map ρ h.allows at ez'
      rw [map_mul,map_form_smul,map_D,e,ey',D_sym,ht,
          ← smul_sym] at ez'
      exact ⟨z,hz,ez,(χ_unit K (atom j)).smul_left_cancel.mp ez'.symm⟩
    · exact ⟨0,zero_mem _, map_zero _, map_zero _⟩
    · rintro _ _ ⟨a,ha,ea,rfl⟩ ⟨b,hb,eb,rfl⟩
      exact ⟨_,add_mem ha hb, by rw [map_add,ea,eb,add_zero], map_add _ _ _⟩

end Reads
end OAI.AlgebraicGeometry.Langlands.EtaleTheory.Laurent
