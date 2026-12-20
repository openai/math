module

public import OAI.NumberTheory.BSD.C11.C.Axis.Base

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace OAI.NumberTheory.BSD.C11.Axis

/-- Normalized weighted Weierstrass coordinates on torsion. -/
structure Frame (k : Type*) [Field k] where
  z : Tors → k
  x : Tors → k
  y : Tors → k
  z_zero : z 0 = 0
  x_zero : x 0 = 1
  y_zero : y 0 = -1
  z_eq_one {r : Tors} : r ≠ 0 → z r = 1
  cubic {r : Tors} : r ≠ 0 → y r ^ 2 = x r ^ 3 - x r
  x_neg (r : Tors) : x (-r) = x r
  y_neg {r : Tors} : r ≠ 0 → y (-r) = -y r
  fiber {r s : Tors} : r ≠ 0 → s ≠ 0 → x r = x s → r = s ∨ r = -s

attribute [simp] Frame.z_zero Frame.x_zero Frame.y_zero

variable {k : Type*} [Field k] {W : Type*} [AddCommGroup W] [Module k W]

/-- A graded system of codes with multiplication by coordinate sections.
Degrees below the threshold `B` are ignored. -/
structure Law (p : Frame k) (B : ℕ) (C : ℕ → AddSubgroup (Tors → W)) : Prop where
  mds {n : ℕ} : B ≤ n → MDS (C n) n
  scalar {n : ℕ} : B ≤ n → ∀ {f}, f ∈ C n → ∀ a : k, a • f ∈ C n
  z {n : ℕ} : B ≤ n → ∀ {f}, f ∈ C n → p.z • f ∈ C (n + 1)
  x {n : ℕ} : B ≤ n → ∀ {f}, f ∈ C n → p.x • f ∈ C (n + 2)
  y {n : ℕ} : B ≤ n → ∀ {f}, f ∈ C n → p.y • f ∈ C (n + 3)

/-- Lower the threshold one step. -/
def step (p : Frame k) (C : ℕ → AddSubgroup (Tors → W)) (n : ℕ) :
    AddSubgroup (Tors → W) :=
  (C (n + 1)).comap (DistribSMul.toAddMonoidHom _ p.z) ⊓
    (C (n + 2)).comap (DistribSMul.toAddMonoidHom _ p.x)

/-- Prolong the system from degrees ≥ B. -/
def prolong (p : Frame k) (B : ℕ) :
    (ℕ → AddSubgroup (Tors → W)) → (ℕ → AddSubgroup (Tors → W)) :=
  (step p)^[B]

lemma mem_step {p : Frame k} {C : ℕ → AddSubgroup (Tors → W)} {n} {f} :
    f ∈ step p C n ↔ p.z • f ∈ C (n + 1) ∧ p.x • f ∈ C (n + 2) :=
  Iff.rfl

lemma MDS.extract_zeros {n : ℕ} {c d : AddSubgroup (Tors → W)}
    (hc : MDS c n) {D : Finset Tors} (hd : MDS d (n + D.card))
    {s : Tors → k} (hs : ∀ t, s t = 0 ↔ t ∈ D)
    (mul : ∀ f ∈ c, s • f ∈ d)
    {g} (hg : g ∈ d) (z : ∀ t ∈ D, g t = 0) :
    ∃ f ∈ c, s • f = g := by
  classical
  obtain ⟨I, sub, card⟩ := D.finite_toSet.infinite_compl.exists_subset_card_eq n
  have dis : Disjoint I D := Finset.disjoint_left.mpr fun _ h => sub h
  obtain ⟨f, hf, he⟩ := hc.interpolate card.le (fun i => (s i)⁻¹ • g i)
  refine ⟨f, hf, hd.unique (I := I ∪ D) ?_ (mul f hf) hg ?_⟩
  · rw [Finset.card_union_of_disjoint dis, card]
  · rintro ⟨t, ht⟩
    change s t • f t = g t
    rcases Finset.mem_union.mp ht with ht|ht
    · exact (congrArg (s t • ·) (he ⟨t,ht⟩)).trans
        (smul_inv_smul₀ (mt (hs t).mp (sub ht)) _)
    · rw [(hs t).mpr ht, zero_smul, z _ ht]

@[simp] lemma Frame.z_mul_self (p : Frame k) : p.z * p.z = p.z := by
  funext t
  by_cases h : t = 0
  · simp [h]
  · simp [p.z_eq_one h]

private lemma Frame.exists_pair (p : Frame k) (I : Finset Tors) :
    ∃ (D : Finset Tors) (a : k), D.card = 2 ∧ Disjoint I D ∧
      ∀ t, (p.x - a • p.z) t = 0 ↔ t ∈ D := by
  classical
  have hfin : (Tors.grid 2 : Set Tors).Finite :=
    Set.finite_coe_iff.mp (inferInstanceAs (Finite (Tors.grid 2)))
  obtain ⟨r, hr⟩ := (hfin.union (I.finite_toSet.union
    (I.finite_toSet.preimage neg_injective.injOn))).exists_notMem
  have r₀ : r ≠ 0 := by
    rintro rfl; exact hr (.inl (Tors.grid _).zero_mem)
  have ne : r ≠ -r := by
    intro e
    apply hr
    refine .inl (Tors.mem_grid.mpr ?_)
    rw [two_nsmul]
    nth_rw 1 [e]
    simp
  refine ⟨{r, -r}, p.x r, Finset.card_pair ne, Finset.disjoint_left.mpr ?_, ?_⟩
  · intro t ht hD
    simp only [Finset.mem_insert, Finset.mem_singleton] at hD
    rcases hD with rfl|rfl
    · exact hr (.inr (.inl ht))
    · exact hr (.inr (.inr ht))
  · intro t
    by_cases h : t = 0
    · simp [h, Ne.symm r₀, r₀]
    simp [p.z_eq_one h, sub_eq_zero]
    refine ⟨p.fiber h r₀, ?_⟩
    rintro (rfl|rfl) <;> simp [p.x_neg]

namespace Law

variable {p : Frame k} {B : ℕ} {C : ℕ → AddSubgroup (Tors → W)}
variable (h : Law p B C)
include h

lemma lift_zero {n : ℕ} (hn : B ≤ n) {f} (hf : f ∈ C (n + 1)) (z : f 0 = 0) :
    ∃ g ∈ C n, p.z • g = f := by
  have hm : MDS (C (n + 1)) (n + ({0} : Finset Tors).card) := by
    rw [Finset.card_singleton]
    exact h.mds (by omega)
  refine (h.mds hn).extract_zeros hm ?_ (fun _ hx => h.z hn hx) hf (by simpa using z)
  intro t
  by_cases ht : t = 0
  · simp [ht]
  · simp [p.z_eq_one ht, ht]

lemma le_step {n : ℕ} (hn : B ≤ n) : C n ≤ step p C n :=
  fun _ hf => ⟨h.z hn hf, h.x hn hf⟩

private lemma via_pair {n : ℕ} (hn : B ≤ n + 1) {f : Tors → W}
    (hz : p.z • f ∈ C (n + 1)) (a : k) :
    f ∈ step p C n ↔ (p.x - a • p.z) • f ∈ C (n + 2) := by
  have ht := h.z hn hz
  rw [← mul_smul, p.z_mul_self] at ht
  have hs := h.scalar (by omega) ht a
  rw [mem_step, and_iff_right hz, sub_smul, smul_assoc]
  exact ⟨fun hx => (C _).sub_mem hx hs, fun hx => by simpa using (C _).add_mem hx hs⟩

private lemma lift_pair {n : ℕ} (hn : B ≤ n + 1)
    {D : Finset Tors} {a : k} (card : D.card = 2)
    (hs : ∀ t, (p.x - a • p.z) t = 0 ↔ t ∈ D)
    {g} (hg : g ∈ C (n + 2)) (z : ∀ t ∈ D, g t = 0) :
    ∃ f ∈ step p C n, (p.x - a • p.z) • f = g := by
  classical
  let s := p.x - a • p.z
  have hm : MDS (C (n + 3)) (n + 1 + D.card) := by
    rw [card]; exact h.mds (by omega)
  have mul (v) (hv : v ∈ C (n + 1)) : s • v ∈ C (n + 3) :=
    (h.via_pair (by omega) (h.z hn hv) a).mp (h.le_step hn hv)
  have zz : ∀ t ∈ D, (p.z • g) t = 0 :=
    fun t ht => by rw [Pi.smul_apply', z t ht, smul_zero]
  obtain ⟨v, hv, e⟩ := (h.mds hn).extract_zeros hm hs mul (h.z (by omega) hg) zz
  change s • v = _ at e
  have e0 : v 0 = 0 := by simpa [Pi.smul_apply', s] using congrFun e 0
  let f := Function.update v 0 (g 0)
  have zf : p.z • f = v := by
    funext t
    rw [Pi.smul_apply']
    by_cases ht : t = 0
    · simp [ht, e0]
    · simp [f, ht, p.z_eq_one ht]
  have sf : s • f = g := by
    funext t
    by_cases ht : t = 0
    · simp [Pi.smul_apply', ht, f, s]
    · simpa [Pi.smul_apply', p.z_eq_one ht, f, ht] using congrFun e t
  exact ⟨f, (h.via_pair hn (zf.symm ▸ hv) a).mpr (sf.symm ▸ hg), sf⟩

private lemma step_unique {n : ℕ} (hn : B ≤ n + 1)
    {I : Finset Tors} (card : I.card = n)
    {f g} (hf : f ∈ step p C n) (hg : g ∈ step p C n)
    (e : ∀ i : I, f i = g i) : f = g := by
  classical
  funext t
  obtain ⟨D, a, cD, dis, hs⟩ := p.exists_pair (insert t I)
  have c : (I ∪ D).card = n + 2 := by
    rw [Finset.card_union_of_disjoint (dis.mono_left (Finset.subset_insert ..)), card, cD]
  let s := p.x - a • p.z
  have eq : s • f = s • g := by
    refine (h.mds (by omega : B ≤ n + 2)).unique c.ge
      ((h.via_pair hn (mem_step.mp hf).1 a).mp hf)
      ((h.via_pair hn (mem_step.mp hg).1 a).mp hg) ?_
    rintro ⟨r, hr⟩
    rcases Finset.mem_union.mp hr with hr|hr
    · exact congrArg (s r • ·) (e ⟨r, hr⟩)
    · change s r • f r = s r • g r
      simp [show s r = 0 from (hs r).mpr hr]
  exact (smul_right_inj (mt (hs t).mp
    (Finset.disjoint_left.mp dis (Finset.mem_insert_self ..)))).mp (congrFun eq t)

private lemma step_mds {n : ℕ} (hn : B ≤ n + 1) : MDS (step p C n) n := by
  classical
  intro I card v
  obtain ⟨D, a, cD, dis, hs⟩ := p.exists_pair I
  have c : (I ∪ D).card = n + 2 := by rw [Finset.card_union_of_disjoint dis, card, cD]
  let s := p.x - a • p.z
  obtain ⟨g, hg, eg⟩ := (h.mds (by omega : B ≤ n + 2)).interpolate c.le
    (fun i => s i • Function.extend Subtype.val v 0 i.val)
  have z (t) (ht : t ∈ D) : g t = 0 := by
    refine (eg ⟨_, Finset.mem_union.mpr (.inr ht)⟩).trans ?_
    simp [show s t = 0 from (hs t).mpr ht]
  obtain ⟨f, hf, ef⟩ := h.lift_pair hn cD hs hg z
  have fv (i : I) : f i = v i := by
    have nz : s i ≠ 0 := mt (hs i).mp (Finset.disjoint_left.mp dis i.prop)
    refine (smul_right_inj nz).mp ((congrFun ef i).trans ?_)
    exact (eg ⟨_, Finset.mem_union.mpr (.inl i.prop)⟩).trans
      (congrArg (s i • ·) (Subtype.val_injective.extend_apply v 0 i))
  exact ⟨f, ⟨hf, fv⟩, fun g' h' =>
    h.step_unique hn card h'.1 hf fun i => (h'.2 i).trans (fv i).symm⟩

private lemma stepped : Law p (B - 1) (step p C) where
  mds hn := h.step_mds (by omega)
  scalar hn f hf a := mem_step.mpr
    ⟨by rw [smul_comm]; exact h.scalar (by omega) (mem_step.mp hf).1 a,
     by rw [smul_comm]; exact h.scalar (by omega) (mem_step.mp hf).2 a⟩
  z hn f hf := h.le_step (by omega) (mem_step.mp hf).1
  x hn f hf := h.le_step (by omega) (mem_step.mp hf).2
  y hn f hf := mem_step.mpr
    ⟨by rw [smul_comm]; exact h.y (by omega) (mem_step.mp hf).1,
     by rw [smul_comm]; exact h.y (by omega) (mem_step.mp hf).2⟩

theorem prolonged : Law p 0 (prolong p B C) := by
  induction B generalizing C with
  | zero => exact h
  | succ b ih => exact ih h.stepped

end Law

/-- To be in the prolongation it suffices that all monomial multiples from
an auxiliary predicate land in the given codes at high enough degrees. -/
lemma mem_prolong {p : Frame k} {C : ℕ → AddSubgroup (Tors → W)}
    (P : ℕ → (Tors → W) → Prop)
    (z : ∀ n f, P n f → P (n+1) (p.z • f))
    (x : ∀ n f, P n f → P (n+2) (p.x • f))
    {B : ℕ} (high : ∀ n, B ≤ n → ∀ f, P n f → f ∈ C n) :
    ∀ n f, P n f → f ∈ prolong p B C n := by
  induction B generalizing C with
  | zero => exact fun n => high n (Nat.zero_le n)
  | succ b ih =>
    refine ih (C := step p C) ?_
    intro n hn f hf
    exact ⟨high _ (by omega) _ (z _ _ hf), high _ (by omega) _ (x _ _ hf)⟩

lemma Law.prolong_eq {p : Frame k} {B : ℕ} {C : ℕ → AddSubgroup (Tors → W)}
    (h : Law p B C) {n : ℕ} (hn : B ≤ n) :
    prolong p B C n = C n :=
  ((h.mds hn).eq_of_le (h.prolonged.mds (Nat.zero_le n)) fun _ hf =>
    mem_prolong (fun n f => B ≤ n ∧ f ∈ C n)
      (fun _ _ ⟨hl, he⟩ => ⟨by omega, h.z hl he⟩)
      (fun _ _ ⟨hl, he⟩ => ⟨by omega, h.x hl he⟩)
      (fun _ _ _ h => h.2) _ _ ⟨hn, hf⟩).symm

lemma prolong_map {V : Type*} [AddCommGroup V] [Module k V]
    {p : Frame k} {B : ℕ}
    {C : ℕ → AddSubgroup (Tors → W)} {D : ℕ → AddSubgroup (Tors → V)}
    (map : (Tors → W) → (Tors → V))
    (sm : ∀ (s : Tors → k) f, s • map f = map (s • f))
    (high : ∀ n, B ≤ n → ∀ f, f ∈ C n → map f ∈ D n) :
    ∀ n f, f ∈ prolong p B C n → map f ∈ prolong p B D n := by
  induction B generalizing C D with
  | zero => exact fun n => high n (Nat.zero_le n)
  | succ b ih =>
    refine ih (C := step p C) (D := step p D) ?_
    intro n hn f hf
    rw [mem_step, sm, sm]
    exact ⟨high _ (by omega) _ (mem_step.mp hf).1,
           high _ (by omega) _ (mem_step.mp hf).2⟩

lemma prolong_test {V : Type*} [AddCommGroup V] [Module k V]
    {p : Frame k} {B : ℕ} {ι : Type*}
    {C : ℕ → AddSubgroup (Tors → W)} {D : ℕ → AddSubgroup (Tors → V)}
    (map : ι → (Tors → W) → (Tors → V))
    (sm : ∀ i (s : Tors → k) f, s • map i f = map i (s • f))
    (high : ∀ n, B ≤ n → ∀ f, f ∈ C n ↔ ∀ i, map i f ∈ D n) :
    ∀ n f, f ∈ prolong p B C n ↔ ∀ i, map i f ∈ prolong p B D n := by
  induction B generalizing C D with
  | zero => exact fun n => high n (Nat.zero_le n)
  | succ b ih =>
    refine ih (C := step p C) (D := step p D) ?_
    intro n hn f
    simp only [mem_step, sm, forall_and]
    rw [high _ (by omega), high _ (by omega)]

end OAI.NumberTheory.BSD.C11.Axis
