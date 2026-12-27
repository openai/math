module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Model.Trace
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Model.Work

/-!
# Worksheet for evaluation kernels

A job prescribes a kernel on each cell of a tape. It is valid at precision x if
it can be tested on digits at that precision by a trace. Then the pullback along
a digit arrow will define its evaluation kernel in the entropy geometry.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Model
open Ink P2 Count NumberField Filter

variable {σ : Scale}

/-- Workspace for jobs at a place over p. -/
abbrev DeskCell (p : Nat.Primes) (K : Type) [Field K] (c : Coords σ) (n : ℕ) :=
  Work (Ink p) K (c n)

abbrev Lines (K : Type) [Field K] (c : Coords σ) (L : Type) [Field L] (d : Coords σ) :=
  ∀ n, (c n → 𝓞 K) →+ (d n → 𝓞 L)

abbrev Job (p : Nat.Primes) (K : Type) [Field K] (c : Coords σ) :=
  ∀ n, ℝ → Submodule (Ink p) (DeskCell p K c n)

variable (K : Type) [Field K] [NumberField K] (c : Coords σ) (p : Nat.Primes)

lemma digits_dies (x : ℝ) (n : ℕ) : Dies p (digits K c p x n) :=
  Dies.pi fun _ => Dies.pi fun _ => Dies.zmod ..

def printCell (x : ℝ) (n : ℕ) : DeskCell p K c n →ₗ[Ink p] Bits p (digits K c p x n) :=
  Work.encode (Ink p) K _ ((pRadix σ p x) n)

lemma print_surj (x : ℝ) (n : ℕ) : Function.Surjective (printCell K c p x n) :=
  Work.encode_surj _ _ _ _

variable {K c p}
  {L : Type} [Field L] [NumberField L] {d : Coords σ}
  {x y : ℝ}

lemma print_lines (p : Nat.Primes) (e : Lines K c L d) (h : x ≤ y) (n) (z) :
    printCell L d p x n (Work.act (Ink p) (e n) z) =
      Bits.map p (dMap K c L d p h e n) (printCell K c p y n z) := Work.encode_act ..

namespace Job
variable {U V W : Job p K c} {U' : Job p L d}

/-- Eventual cell implication on the belt. -/
def Sub (U V : Job p K c) : Prop := ∀ᶠ n in σ.f, ∀ r ∈ belt p, U n r ≤ V n r

omit [NumberField K] in
lemma Sub.of_le (h : U ≤ V) : Sub U V := Eventually.of_forall fun _ _ _ => h _ _

omit [NumberField K] in
lemma Sub.trans (h : Sub U V) (k : Sub V W) : Sub U W := by
  filter_upwards [h,k] with n hn kn r hr using (hn r hr).trans (kn r hr)

def pull (e : Lines K c L d) (U : Job p L d) : Job p K c :=
  fun n r => (U n r).comap (Work.act _ (e n))

omit [NumberField K] in
lemma pull_id (U : Job p K c) : pull (K := K) (c := c) (fun _ => .id _) U = U := by
  funext n r; ext; rw [pull,Submodule.mem_comap,Work.act_id]

/-- The trace f tests the job at precision x. -/
def Presents (U : Job p K c) (f : Trace p (digits K c p x)) : Prop :=
  ∀ᶠ n in σ.f, ∀ r ∈ belt p, (f.ker n r).comap (printCell K c p x n) = U n r

variable {f g : Trace p (digits K c p x)}

lemma Presents.top : Presents ⊤ (.empty (digits_dies K c p x)) :=
  Eventually.of_forall fun _ _ _ => by rw [Trace.ker_empty, Submodule.comap_top]; rfl

lemma Presents.inf (hf : Presents U f) (hg : Presents V g) :
    Presents (U ⊓ V) (f.concat g) := by
  filter_upwards [hf,hg] with n h k r hr
  rw [Trace.ker_concat, Submodule.comap_inf, h r hr, k r hr]
  rfl

lemma Presents.ker_sub (hf : Presents U f) (hg : Presents V g) (h : U.Sub V) :
    ∀ᶠ n in σ.f, ∀ r ∈ belt p, f.ker n r ≤ g.ker n r := by
  filter_upwards [hf,hg,h] with n hf hg h r hr
  have k := h r hr
  rw [← hf r hr, ← hg r hr] at k
  intro z
  obtain ⟨z,rfl⟩ := print_surj K c p x n z
  exact @k z

lemma Presents.pull {f : Trace p (digits L d p x)} (hf : Presents U' f)
    (e : Lines K c L d) (h : x ≤ y) :
    Presents (pull e U') (f.comp (digits_dies K c p y) (dMap K c L d p h e)) := by
  filter_upwards [hf] with n hf r hr
  rw [Trace.ker_comp, Job.pull, ← hf r hr]
  ext
  simp only [Submodule.mem_comap, print_lines p e h]

lemma Presents.raise (hf : Presents U f) (h : x ≤ y) :
    Presents U (f.comp (digits_dies K c p y) (dMap K c K c p h fun _ => .id _)) := by
  simpa only [pull_id] using hf.pull (K := K) (c := c) (fun _ => .id _) h

/-- Testable on an interval of duration t, using x digits per scale. -/
def Valid (U : Job p K c) (t x : ℝ) : Prop :=
  ∃ f : Trace p (digits K c p x), f.Cap t ∧ U.Presents f

def Finishes (U : Job p K c) (t : ℝ) : Prop := ∃ x, Valid U t x

variable {t : ℝ}

lemma Valid.top : Valid (⊤ : Job p K c) t x := ⟨_,Trace.cap_empty _ _,.top⟩

lemma Valid.inf : U.Valid t x → V.Valid t x → Valid (U ⊓ V) t x := by
  rintro ⟨f,h,hf⟩ ⟨g,k,hg⟩
  exact ⟨_,(Trace.cap_concat _ _ _).mpr ⟨h,k⟩, hf.inf hg⟩

lemma Valid.iInf {ι : Type*} [Finite ι] {U : ι → Job p K c} (h : ∀ i, Valid (U i) t x) :
    Valid (⨅ i, U i) t x := by
  classical
  let := Fintype.ofFinite ι
  rw [← Finset.inf_univ_eq_iInf]
  exact Finset.inf_induction (p := fun u => Valid u t x) Valid.top
    (fun _ h _ => Valid.inf h) (fun i _ => h i)

lemma Valid.mono (h : Valid U t x) {s} (hs : t ≤ s) : Valid U s x :=
  let ⟨f,c,hf⟩ := h; ⟨f,c.mono hs,hf⟩

lemma Valid.raise (h : Valid U t x) (he : x ≤ y) : Valid U t y := by
  obtain ⟨_,c,hf⟩ := h
  exact ⟨_,c,hf.raise he⟩

lemma Valid.pull (h : Valid U' t x) (e : Lines K c L d) : Valid (pull e U') t x := by
  obtain ⟨_,c,hf⟩ := h
  exact ⟨_,c,hf.pull e le_rfl⟩

lemma Valid.finishes (h : Valid U t x) : U.Finishes t := ⟨_,h⟩

lemma Finishes.eventually (h : U.Finishes t) : ∀ᶠ x in atTop, Valid U t x :=
  (eventually_ge_atTop h.choose).mono fun _ hx => h.choose_spec.raise hx

lemma Finishes.mono (h : U.Finishes t) {s} (hs : t ≤ s) : U.Finishes s :=
  ⟨_,h.choose_spec.mono hs⟩

lemma Finishes.pull (h : U'.Finishes t) (e : Lines K c L d) : Finishes (pull e U') t :=
  ⟨_,h.choose_spec.pull e⟩

lemma Finishes.top : Finishes (⊤ : Job p K c) t := ⟨0,.top⟩

lemma Finishes.inf (h : U.Finishes t) (k : V.Finishes t) : Finishes (U ⊓ V) t :=
  let ⟨_,hf,hg⟩ := (h.eventually.and k.eventually).exists; ⟨_,hf.inf hg⟩

lemma Finishes.iInf {ι : Type*} [Finite ι] {U : ι → Job p K c} (h : ∀ i, Finishes (U i) t) :
    Finishes (⨅ i, U i) t :=
  let ⟨_,hv⟩ := (eventually_all.mpr fun i => (h i).eventually).exists
  ⟨_,Valid.iInf hv⟩

/-- Workspace suffix compatibility at shift s. -/
def Splice (U V : Job p K c) (s : ℝ) : Prop :=
  ∀ᶠ n in σ.f, ∀ r ∈ belt p, ∀ z, shade p (σ.k n*r*s) • z ∈ U n r ↔ z ∈ V n r

/-- Can read splice on any common digit group. -/
lemma splice_iff (hf : Presents U f) (hg : Presents V g) (s : ℝ) :
    Splice U V s ↔ ∀ᶠ n in σ.f, ∀ r ∈ belt p, ∀ z,
      shade p (σ.k n*r*s) • z ∈ f.ker n r ↔ z ∈ g.ker n r := by
  refine eventually_congr ?_
  filter_upwards [hf,hg] with n hf hg
  refine forall_congr' fun r => forall_congr' fun hr => ?_
  rw [← hf r hr, ← hg r hr]
  simp only [Submodule.mem_comap,map_smul]
  conv => rhs; rw [(print_surj K c p x n).forall]

lemma splice_shift (hf : Presents U f) (hg : Presents V g) (h : Splice U V t) :
    ∀ᶠ n in σ.f, ∀ r ∈ belt p, f.ker n r ⊓ (Trace.full f.dies t).ker n r =
      (g.shift t).ker n r := by
  filter_upwards [(splice_iff hf hg t).mp h] with n h r hr
  rw [Trace.ker_full _ _ _ hr, Trace.ker_shift _ _ _ hr]
  ext
  rw [Submodule.mem_inf, mem_slide_top, mem_slide]
  constructor
  · rintro ⟨hz,_,rfl⟩
    exact ⟨_,(h r hr _).mp hz,rfl⟩
  · rintro ⟨_,hz,rfl⟩
    exact ⟨(h r hr _).mpr hz,_,rfl⟩

/-- A tower of jobs requiring precision cut `τ + C*t`, with exact
suffix compatibility. -/
structure Steep (U : ℝ → Job p K c) (τ C : ℝ) : Prop where
  valid {t x : ℝ} : 0 ≤ t → τ + C*t < x → Valid (U t) t x
  anti {s t : ℝ} : 0 ≤ s → s ≤ t → Sub (U t) (U s)
  splice {s t : ℝ} : 0 ≤ s → 0 ≤ t → Splice (U (s+t)) (U t) s

variable {T : ℝ → Job p K c} {τ C : ℝ}

lemma Steep.finishes (h : Steep T τ C) (ht : 0 ≤ t) : Finishes (T t) t :=
  (h.valid ht (lt_add_one _)).finishes

lemma Steep.mono (h : Steep T τ C) {τ' C'} (hτ : τ ≤ τ') (hc : C ≤ C') : Steep T τ' C' :=
  { h with valid := fun ht hx =>
      h.valid ht ((add_le_add hτ (mul_le_mul_of_nonneg_right hc ht)).trans_lt hx) }

lemma Steep.iInf {ι : Type*} [Finite ι] {U : ι → ℝ → Job p K c} (h : ∀ i, Steep (U i) τ C) :
    Steep (fun t => ⨅ i, U i t) τ C where
  valid ht hx := Valid.iInf fun i => (h i).valid ht hx
  anti hs ht := by
    filter_upwards [eventually_all.mpr fun i => (h i).anti hs ht] with n hn r hr
    simp only [iInf_apply]
    exact iInf_mono fun i => hn i r hr
  splice hs ht := by
    filter_upwards [eventually_all.mpr fun i => (h i).splice hs ht] with n hn r hr z
    simp only [iInf_apply,Submodule.mem_iInf]
    exact forall_congr' fun i => hn i r hr z

lemma Steep.pull {U : ℝ → Job p L d} (h : Steep U τ C) (e : Lines K c L d) :
    Steep (fun t => pull e (U t)) τ C where
  valid ht hx := (h.valid ht hx).pull e
  anti hs ht := by
    filter_upwards [h.anti hs ht] with n hn r hr
    exact Submodule.comap_mono (hn r hr)
  splice hs ht := by
    filter_upwards [h.splice hs ht] with n hn r hr z
    simp [Job.pull, hn r hr]

section stencil

/-- Interval tests, all at the requested duration. -/
structure Stencil (p : Nat.Primes) (D : Type) [AddCommGroup D] where
  ι : Type
  [finite : Finite ι]
  row : ι → DRow p D
  l : ι → ℝ
  u : ι → ℝ

attribute [instance] Stencil.finite

namespace Stencil
variable {D : Type} [AddCommGroup D] (S : Stencil p D)

def layer (t : ℝ) : Profile p D := { S with d := fun _ => t }

@[simp] lemma cap_layer (t) : (S.layer t).Cap t := fun _ => le_rfl

lemma mem_layer {k r : ℝ} {z : Bits p D} :
    z ∈ (S.layer t).ker k r ↔
      ∀ i, r ∈ Set.Ioc (S.l i) (S.u i) → z ∈ (S.row i).ker (k*r*t) :=
  Profile.mem_ker ..

lemma anti {k r s : ℝ} (hk : 0 ≤ k) (hr : 0 ≤ r) (h : s ≤ t) :
    (S.layer t).ker k r ≤ (S.layer s).ker k r := by
  intro z hz
  rw [mem_layer] at hz ⊢
  exact fun i hi => DRow.ker_anti _ (mul_le_mul_of_nonneg_left h (mul_nonneg hk hr)) (hz i hi)

lemma splice {k r s : ℝ} (hk : 0 ≤ k) (hr : 0 ≤ r) (hs : 0 ≤ s) (z : Bits p D) :
    shade p (k*r*s) • z ∈ (S.layer (s+t)).ker k r ↔ z ∈ (S.layer t).ker k r := by
  simp only [mem_layer, mul_add, DRow.shift _ (mul_nonneg (mul_nonneg hk hr) hs)]

end Stencil

abbrev Pattern (p : Nat.Primes) (K : Type) [Field K] [NumberField K] (c : Coords σ) (x : ℝ) :=
  ∀ n, Stencil p (digits K c p x n)

def Pattern.showAt (S : Pattern p K c x) (t : ℝ) : Trace p (digits K c p x) :=
  ⟨fun n => (S n).layer t,digits_dies K c p x,t,Eventually.of_forall fun n => (S n).cap_layer _⟩

lemma Pattern.cap (S : Pattern p K c x) (t : ℝ) : (S.showAt t).Cap t :=
  Eventually.of_forall fun n => (S n).cap_layer _

lemma steep_pattern (hc : 0 ≤ C) (S : ∀ x, Pattern p K c x)
    (h : ∀ {x t : ℝ}, 0 ≤ t → τ+C*t < x → Presents (T t) ((S x).showAt t)) :
    Steep T τ C where
  valid ht hx := ⟨_,Pattern.cap _ _,h ht hx⟩
  anti {s t} hs ht := by
    have hx := lt_add_one (τ+C*t)
    have hsx := lt_of_le_of_lt (add_le_add_right (mul_le_mul_of_nonneg_left ht hc) τ) hx
    filter_upwards [h (hs.trans ht) hx, h hs hsx] with n ht' hs' r hr
    rw [← ht' r hr, ← hs' r hr]
    exact Submodule.comap_mono ((S _ n).anti (Nat.cast_nonneg _) (belt_pos _ hr).le ht)
  splice {s t} hs ht := by
    have hx := lt_add_one (τ+C*(s+t))
    have htx := lt_of_le_of_lt (add_le_add_right
      (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left hs) hc) τ) hx
    refine (splice_iff (h (add_nonneg hs ht) hx) (h ht htx) s).mpr ?_
    exact Eventually.of_forall fun n _ hr z => (S _ n).splice
      (Nat.cast_nonneg _) (belt_pos _ hr).le hs z

end stencil
end Job
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Model
