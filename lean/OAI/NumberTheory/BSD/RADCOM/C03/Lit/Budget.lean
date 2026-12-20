module
public import OAI.NumberTheory.BSD.RADCOM.C03.Lit.DivFilter
public import OAI.NumberTheory.BSD.RADCOM.C03.Lit.Bill

/-! # Budget predicates on families

Ambient family type is `ℕ → Set KB` (for example `entries A`). No
constraint by default. Predicates for families:

* `Based g`: eventual field of definition fixed and within ground.
* `Low v h`: entrywise local budget, up to `o(D²)` in the exponent.
* `Pays d`: simultaneous global budget up to error of degree `o(D²)`.

The scale for both budget predicates is `dsq D = (D : ℝ) ^ 2`.
All eventualities are along `divFilter` (not an ultrafilter).
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Budget

open Filter

/-- D² as real. -/
def dsq (D : ℕ) : ℝ := (D : ℝ)^2

def Based (g : Ground) (s : ℕ → Set KB) : Prop :=
  ∃ F : NF, ↑F ≤ g ∧ ∀ᶠ D in divFilter, s D ⊆ F

def Low {r : RP} (v : Abs r) (h : ℝ) (s : ℕ → Set KB) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ D in divFilter, ∀ x ∈ s D, v.abs x ≤ Real.exp (dsq D * (h + ε))

/-- The pointwise bound on a single element (no scaling). -/
def Covers (b : Bill) (x : KB) : Prop :=
  ∀ ⦃r⦄ (v : Abs r), v.abs x ≤ Real.exp (b v)

def Pays (d : Bill) (s : ℕ → Set KB) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ D in divFilter,
    ∃ e : Bill, 0 ≤ e ∧ e.deg ≤ ε ∧ ∀ x ∈ s D, Covers (dsq D • (d + e)) x

def entries {m n : ℕ → Type*} (A : ∀ D, Matrix (m D) (n D) KB) (D : ℕ) : Set KB :=
  {x | ∃ i j, A D i j = x}

def values {ι : ℕ → Sort*} (f : ∀ D, ι D → KB) (D : ℕ) : Set KB :=
  Set.range (f D)

def scalar (f : ℕ → KB) (D : ℕ) : Set KB := {f D}

variable {x : KB} {D : ℕ} {m n : ℕ → Type*} {ι : ℕ → Sort*}

lemma mem_entries {A : ∀ D, Matrix (m D) (n D) KB} :
    x ∈ entries A D ↔ ∃ i j, A D i j = x := Iff.rfl

lemma entry_mem (A : ∀ D, Matrix (m D) (n D) KB) (i j) : A D i j ∈ entries A D :=
  ⟨i, j, rfl⟩

@[simp] lemma forall_mem_entries {A : ∀ D, Matrix (m D) (n D) KB} {P : KB → Prop} :
    (∀ x ∈ entries A D, P x) ↔ ∀ i j, P (A D i j) := by

  exact ⟨fun h i j => h _ (entry_mem A i j), by rintro h _ ⟨i,j,rfl⟩; exact h i j⟩

@[simp] lemma entries_subset {A : ∀ D, Matrix (m D) (n D) KB} {s : Set KB} :
    entries A D ⊆ s ↔ ∀ i j, A D i j ∈ s := forall_mem_entries

lemma mem_values {f : ∀ D, ι D → KB} :
    x ∈ values f D ↔ ∃ i, f D i = x := Iff.rfl

lemma value_mem (f : ∀ D, ι D → KB) (i) : f D i ∈ values f D :=
  ⟨i, rfl⟩

@[simp] lemma forall_mem_values {f : ∀ D, ι D → KB} {P : KB → Prop} :
    (∀ x ∈ values f D, P x) ↔ ∀ i, P (f D i) := by simp [values]

@[simp] lemma values_subset {f : ∀ D, ι D → KB} {s : Set KB} :
    values f D ⊆ s ↔ ∀ i, f D i ∈ s := forall_mem_values

@[simp] lemma mem_scalar {f} : x ∈ scalar f D ↔ x = f D := Iff.rfl

@[simp] lemma scalar_subset {f} {s : Set KB} : scalar f D ⊆ s ↔ f D ∈ s :=
  Set.singleton_subset_iff

lemma dsq_nonneg (D : ℕ) : 0 ≤ dsq D := sq_nonneg _
lemma dsq_pos (h : 0 < D) : 0 < dsq D := by unfold dsq; positivity

lemma tendsto_dsq : Tendsto dsq divFilter atTop :=
  ((tendsto_pow_atTop (by decide : 2 ≠ 0)).comp tendsto_natCast_atTop_atTop).mono_left
    divFilter.le_atTop

variable {g h : Ground} {F : NF} {s t : ℕ → Set KB}
variable {u w : ℝ} {a b : Bill} {r : RP} {v : Abs r}

lemma based_nf : Based F s ↔ ∀ᶠ D in divFilter, s D ⊆ F := by
  refine ⟨?_, fun h => ⟨F,le_rfl,h⟩⟩
  rintro ⟨E,he,p⟩
  exact p.mono fun _ h => h.trans (show E ≤ F from WithTop.coe_le_coe.mp he)

lemma Based.eventually_mem (hs : Based F s) : ∀ᶠ D in divFilter, s D ⊆ F :=
  based_nf.mp hs

lemma Based.mono (hs : Based g s) (le : g ≤ h) : Based h s :=
  ⟨_, hs.choose_spec.1.trans le, hs.choose_spec.2⟩

lemma Based.eventually (hs : Based g s) : ∀ᶠ (F : NF) in g.viaNF, Based F s := by
  obtain ⟨E,he,p⟩ := hs
  exact (Ground.viaNF_ge he).mono fun _ le =>
    (based_nf.mpr p).mono (WithTop.coe_le_coe.mpr le)

lemma based_iff_via :
    Based g s ↔ ∀ᶠ (F : NF) in g.viaNF, ∀ᶠ D in divFilter, s D ⊆ F := by
  refine ⟨?_, fun h => (g.viaNF_le.and h).exists⟩
  simpa [based_nf] using @Based.eventually g s

lemma Low.mono (hs : Low v u s) (le : u ≤ w) : Low v w s :=
  fun ε hε => (hs ε hε).mono fun D h x hx =>
    (h x hx).trans (Real.exp_le_exp.mpr
      (mul_le_mul_of_nonneg_left (add_le_add_left le _) (dsq_nonneg D)))

lemma Covers.mono (hx : Covers a x) (le : a ≤ b) : Covers b x :=
  fun _ v => (hx v).trans (Real.exp_le_exp.mpr (le _))

lemma Pays.mono (hs : Pays a s) (le : a ≤ b) : Pays b s := by
  intro ε hε
  filter_upwards [hs ε hε] with D h
  obtain ⟨e,he,p,k⟩ := h
  exact ⟨e,he,p,fun x hx => (k x hx).mono
    (smul_le_smul_of_nonneg_left (add_le_add_left le _) (dsq_nonneg D))⟩

lemma Based.subset (hs : Based g s) (h : ∀ᶠ D in divFilter, t D ⊆ s D) : Based g t := by
  obtain ⟨F,hF,k⟩ := hs
  exact ⟨F,hF,(h.and k).mono fun _ p => p.1.trans p.2⟩

lemma Low.subset (hs : Low v u s) (h : ∀ᶠ D in divFilter, t D ⊆ s D) : Low v u t :=
  fun ε hε => ((hs ε hε).and h).mono fun _ p x hx => p.1 x (p.2 hx)

lemma Pays.subset (hs : Pays a s) (h : ∀ᶠ D in divFilter, t D ⊆ s D) : Pays a t := by
  intro ε hε
  filter_upwards [hs ε hε, h] with D k sub
  obtain ⟨e,he,p,l⟩ := k
  exact ⟨e,he,p,fun x hx => l x (sub hx)⟩

lemma Based.congr (hs : Based g s) (h : s =ᶠ[divFilter] t) : Based g t := hs.subset h.ge
lemma Low.congr (hs : Low v u s) (h : s =ᶠ[divFilter] t) : Low v u t := hs.subset h.ge
lemma Pays.congr (hs : Pays a s) (h : s =ᶠ[divFilter] t) : Pays a t := hs.subset h.ge

lemma Based.union (hs : Based g s) (ht : Based g t) : Based g (fun D => s D ∪ t D) := by
  rw [based_iff_via] at *
  exact (hs.and ht).mono fun _ p =>
    (p.1.and p.2).mono fun _ q => Set.union_subset q.1 q.2

lemma Low.union (hs : Low v u s) (ht : Low v u t) : Low v u (fun D => s D ∪ t D) :=
  fun ε hε => ((hs ε hε).and (ht ε hε)).mono fun _ p x hx => hx.elim (p.1 x) (p.2 x)

lemma Pays.pair (hs : Pays a s) (ht : Pays b t) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ D in divFilter, ∃ e : Bill, 0 ≤ e ∧ e.deg ≤ ε ∧
      (∀ x ∈ s D, Covers (dsq D • (a+e)) x) ∧ (∀ x ∈ t D, Covers (dsq D • (b+e)) x) := by
  filter_upwards [hs _ (half_pos hε), ht _ (half_pos hε)] with D h k
  obtain ⟨e,he,p,c⟩ := h
  obtain ⟨f,hf,q,d⟩ := k
  refine ⟨e+f, add_nonneg he hf, ?_, fun x hx => (c x hx).mono ?_, fun x hx => (d x hx).mono ?_⟩
  · rw [Bill.deg_add]
    exact (add_le_add p q).trans_eq (add_halves ε)
  · exact smul_le_smul_of_nonneg_left (by simpa) (dsq_nonneg D)
  · exact smul_le_smul_of_nonneg_left (by simpa) (dsq_nonneg D)

lemma Pays.union (hs : Pays a s) (ht : Pays a t) : Pays a (fun D => s D ∪ t D) := by
  intro ε hε
  filter_upwards [hs.pair ht hε] with D h
  obtain ⟨e,he,p,c,d⟩ := h
  exact ⟨e,he,p,fun x hx => hx.elim (c x) (d x)⟩

lemma pays_of_covers (h : ∀ᶠ D in divFilter, ∀ x ∈ s D, Covers (dsq D • a) x) : Pays a s :=
  fun _ hε => h.mono fun _ h => ⟨0, le_rfl, by simpa using hε.le, by simpa⟩

@[simp] lemma covers_zero : Covers a 0 := by simp [Covers, Real.exp_nonneg]

lemma low_zero : Low v u (fun _ => {0}) := by simp [Low, Real.exp_nonneg]
lemma pays_zero : Pays a (fun _ => {0}) := pays_of_covers (by simp)
lemma based_zero : Based g (fun _ => {0}) := by simp [based_iff_via]

lemma low_one : Low v 0 (fun _ => {1}) := by
  intro ε hε
  filter_upwards with D
  simpa [Real.one_le_exp_iff] using mul_nonneg (dsq_nonneg D) hε.le

lemma pays_one : Pays 0 (fun _ => {1}) := pays_of_covers (by simp [Covers])
lemma based_one : Based g (fun _ => {1}) := by simp [based_iff_via]

end OAI.NumberTheory.BSD.RADCOM.Budget
