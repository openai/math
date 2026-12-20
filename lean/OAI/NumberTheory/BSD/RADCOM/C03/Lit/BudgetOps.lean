module
public import OAI.NumberTheory.BSD.RADCOM.C03.Lit.Budget
import OAI.NumberTheory.BSD.RADCOM.EC.Metric.Kappa

/-! # Budget operations on families

* The predicates `P : Test` like `Pays d` are each closed under
  unions, eventual subsets and moderately many additions. This is
  the class `Stable P`. Closure under varying numbers of additions uses
  predicate `Subexp n` (`n D` at most `exp(o(D²))`).
* Also products: class `Times P Q R`, output `R`. The fees add:
  `Times (Pays a) (Pays b) (Pays (a+b))`.
* `open OAI.NumberTheory.BSD.RADCOM.Budget` and apply generic lemmas, e.g. `val_neg h`
  takes `h : P (values A)` to `P (values (-A))`.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Budget

open Filter Real
open scoped Pointwise

/-- At most exp(o(D²)). -/
def Subexp (n : ℕ → ℕ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ D in divFilter, (n D : ℝ) ≤ exp (dsq D * ε)

lemma tendsto_dsq_mul {ε : ℝ} (h : 0 < ε) :
    Tendsto (fun D => dsq D * ε) divFilter atTop :=
  tendsto_dsq.atTop_mul_const h

lemma subexp_const (c : ℕ) : Subexp (fun _ => c) :=
  fun _ h => (tendsto_exp_atTop.comp (tendsto_dsq_mul h)).eventually (eventually_ge_atTop _)

lemma subexp_id : Subexp (fun D => D) := by
  intro ε h
  filter_upwards [(tendsto_natCast_atTop_atTop.mono_left divFilter.le_atTop).eventually
    (eventually_ge_atTop (1/ε))] with D hD
  apply le_trans _ (add_one_le_exp _)
  refine le_trans ?_ (le_add_of_nonneg_right zero_le_one)
  rw [dsq, sq, mul_assoc]
  exact le_mul_of_one_le_right (Nat.cast_nonneg _) ((div_le_iff₀ h).mp hD)

variable {m n : ℕ → ℕ}

lemma Subexp.down (hn : Subexp n) (le : m ≤ᶠ[divFilter] n) : Subexp m :=
  fun _ h => ((hn _ h).and le).mono fun _ p => (Nat.cast_le.mpr p.2).trans p.1

lemma Subexp.mul (hm : Subexp m) (hn : Subexp n) : Subexp (fun D => m D * n D) := by
  intro ε h
  filter_upwards [hm _ (half_pos h), hn _ (half_pos h)] with D h1 h2
  rw [Nat.cast_mul, ← add_halves ε, mul_add, exp_add]
  exact mul_le_mul h1 h2 (Nat.cast_nonneg _) (exp_nonneg _)

lemma Subexp.pow (hn : Subexp n) (k : ℕ) : Subexp (fun D => n D ^ k) := by
  induction k with
  | zero => simpa using subexp_const 1
  | succ _ ih => simpa only [pow_succ] using ih.mul hn

lemma Subexp.max (hm : Subexp m) (hn : Subexp n) : Subexp (fun D => max (m D) (n D)) := by
  intro ε h
  filter_upwards [hm _ h, hn _ h] with D h1 h2
  rw [Nat.cast_max]
  exact max_le h1 h2

lemma Subexp.add (hm : Subexp m) (hn : Subexp n) : Subexp (fun D => m D + n D) := by
  apply ((subexp_const 2).mul (hm.max hn)).down
  filter_upwards with D
  omega

/-- Sums of at most `n` elements. -/
def sums (s : Set KB) (n : ℕ) : Set KB :=
  {x | ∃ m ≤ n, ∃ f : Fin m → KB, (∀ i, f i ∈ s) ∧ ∑ i, f i = x}

lemma sum_mem_sums {ι : Type*} {s : Set KB} {n : ℕ}
    {t : Finset ι} {f : ι → KB} (hn : t.card ≤ n) (h : ∀ i ∈ t, f i ∈ s) :
    ∑ i ∈ t, f i ∈ sums s n := by
  let e := (Fintype.equivFin ↥t).symm
  refine ⟨_, ?_, fun i => f (e i), fun i => h _ (e i).property, ?_⟩
  · simpa
  · rw [e.sum_comp (fun i => f i.val), ← t.sum_subtype (fun _ => Iff.rfl)]

lemma add_mem_sums {s : Set KB} {x y : KB} (hx : x ∈ s) (hy : y ∈ s) :
    x + y ∈ sums s 2 := by
  refine ⟨2, le_rfl, fun i => if i=0 then x else y, ?_, by simp [Fin.sum_univ_two]⟩
  intro i
  dsimp only
  split <;> assumption

abbrev Test := (ℕ → Set KB) → Prop

class Stable (P : Test) : Prop where
  bzero : P (fun _ => {0})
  bsubset {s t} : P s → (∀ᶠ D in divFilter, t D ⊆ s D) → P t
  bunion {s t} : P s → P t → P (fun D => s D ∪ t D)
  bneg {s} : P s → P (-s)
  bsums {s n} : P s → Subexp n → P (fun D => sums (s D) (n D))

class HasOne (P : Test) : Prop where
  bone : P (fun _ => {1})

class Times (P Q : Test) (R : outParam Test) : Prop where
  bmul {s t} : P s → Q t → R (s*t)

export Stable (bzero bsubset bunion bneg bsums)
export HasOne (bone)
export Times (bmul)

variable {P Q R : Test} {s t : ℕ → Set KB}

section
variable [Stable P]

lemma bcongr (hs : P s) (e : s =ᶠ[divFilter] t) : P t :=
  bsubset hs e.ge

lemma bempty : P (fun _ => ∅) :=
  bsubset bzero (Eventually.of_forall fun _ => Set.empty_subset _)

lemma binsert (hs : P s) : P (fun D => insert 0 (s D)) :=
  bunion bzero hs

lemma badd (hs : P s) (ht : P t) : P (s+t) := by
  apply bsubset (bsums (bunion hs ht) (subexp_const 2))
  filter_upwards with D
  rintro _ ⟨x,hx,y,hy,rfl⟩
  exact add_mem_sums (Or.inl hx) (Or.inr hy)

lemma bsub (hs : P s) (ht : P t) : P (s-t) := by
  apply bsubset (badd hs (bneg ht))
  filter_upwards with D
  rintro _ ⟨x,hx,y,hy,rfl⟩
  exact ⟨x,hx,-y,Set.neg_mem_neg.mpr hy,(sub_eq_add_neg x y).symm⟩

lemma bbiUnion {ι : Type*} {I : Set ι} {f : ι → ℕ → Set KB} (hI : I.Finite)
    (h : ∀ i ∈ I, P (f i)) : P (fun D => ⋃ i ∈ I, f i D) := by
  induction I, hI using Set.Finite.induction_on with
  | empty => simpa using (bempty (P := P))
  | insert ha hs ih =>
    simp only [Set.forall_mem_insert] at h
    simpa only [Set.biUnion_insert] using bunion h.1 (ih h.2)

lemma biUnion {ι : Type*} [Finite ι] {f : ι → ℕ → Set KB} (h : ∀ i, P (f i)) :
    P (fun D => ⋃ i, f i D) := by
  simpa only [Set.biUnion_univ] using bbiUnion (f := f) Set.finite_univ (fun i _ => h i)

end

section
variable {ι : Type*} {l : Filter ι} {p : ι → Test}

lemma stable_via [∀ i, Stable (p i)] (hp : ∀ x, P x ↔ ∀ᶠ i in l, p i x) :
    Stable P where
  bzero := (hp _).mpr (Eventually.of_forall fun _ => bzero)
  bsubset h e := (hp _).mpr (((hp _).mp h).mono fun _ g => bsubset g e)
  bunion h k := (hp _).mpr ((((hp _).mp h).and ((hp _).mp k)).mono fun _ e => bunion e.1 e.2)
  bneg h := (hp _).mpr (((hp _).mp h).mono fun _ g => bneg g)
  bsums h n := (hp _).mpr (((hp _).mp h).mono fun _ g => bsums g n)

end

def Within (r : Set KB) : Test :=
  fun s => ∀ᶠ D in divFilter, s D ⊆ r

section
variable {S : Type*} [SetLike S KB] [SubringClass S KB] {R : S}

instance : Stable (Within R) where
  bzero := by simp [Within]
  bsubset h e := (e.and h).mono fun _ p => p.1.trans p.2
  bunion h k := (h.and k).mono fun _ p => Set.union_subset p.1 p.2
  bneg h := h.mono fun _ h _ hx => neg_mem_iff.mp (h hx)
  bsums h _ := h.mono fun _ h => by
    rintro _ ⟨m,-,f,hf,rfl⟩
    exact sum_mem fun i _ => h (hf i)

instance : HasOne (Within R) := ⟨by simp [Within]⟩

instance : Times (Within R) (Within R) (Within R) where
  bmul h k := (h.and k).mono fun _ p => by
    rintro _ ⟨x,hx,y,hy,rfl⟩
    exact mul_mem (p.1 hx) (p.2 hy)

end

/-- Eventually all entries are integral. -/
def Whole : Test := Within (integralClosure ℤ KB)

lemma whole_iff : Whole s ↔ ∀ᶠ D in divFilter, ∀ x ∈ s D, IsIntegral ℤ x :=
  Iff.rfl

instance : Stable Whole := inferInstanceAs <| Stable (Within (integralClosure ℤ KB))
instance : HasOne Whole := inferInstanceAs <| HasOne (Within (integralClosure ℤ KB))
instance : Times Whole Whole Whole := by unfold Whole; infer_instance

variable {g : Ground}

lemma based_via : Based g s ↔ ∀ᶠ (F : NF) in g.viaNF, Within F s := based_iff_via

instance : Stable (Based g) := stable_via fun _ => based_via
instance : HasOne (Based g) := ⟨based_one⟩

instance : Times (Based g) (Based g) (Based g) where
  bmul h k := based_via.mpr (((based_via.mp h).and (based_via.mp k)).mono fun _ p => bmul p.1 p.2)

lemma Based.inv (hs : Based g s) : Based g (s⁻¹) := by
  rw [based_iff_via] at hs ⊢
  exact hs.mono fun _ h => h.mono fun _ h _ hx => inv_mem_iff.mp (h hx)

variable {r : RP} {v : Abs r} {u w : ℝ} {a b : Bill} {x y : KB}

lemma abs_of_mem_sums {T : Set KB} {M : ℕ}
    (h : ∀ y ∈ T, v.abs y ≤ exp u)
    (hm : (M : ℝ) ≤ exp w) (hx : x ∈ sums T M) :
    v.abs x ≤ exp (u + w * Bill.atRP none v) := by
  obtain ⟨k,hk,f,hf,rfl⟩ := hx
  have : archLoss r (Finset.univ (α := Fin k)).card ≤ exp (w * Bill.atRP none v) := by
    cases r with
    | none => simpa using (Nat.cast_le.mpr hk).trans hm
    | some => simp [Bill.atRP_apply]
  apply (v.sum_le _ (exp_nonneg u) (fun i _ => h _ (hf i))).trans
  rw [add_comm, exp_add]
  exact mul_le_mul_of_nonneg_right this (exp_nonneg _)

instance : Stable (Low v u) where
  bzero := low_zero
  bsubset := Low.subset
  bunion := Low.union
  bneg h _ he := (h _ he).mono fun _ h x hx => by simpa using h (-x) hx
  bsums h hn ε he := by
    filter_upwards [h _ (half_pos he), hn _ (half_pos he)] with D h hm x hx
    apply (abs_of_mem_sums h hm hx).trans
    rw [exp_le_exp]
    have : Bill.atRP none v ≤ 1 := by cases r <;> simp [Bill.atRP_apply]
    apply le_trans (add_le_add le_rfl
      (mul_le_of_le_one_right (mul_nonneg (dsq_nonneg _) (half_pos he).le) this))
    exact le_of_eq (by ring)

instance : HasOne (Low v 0) := ⟨low_one⟩

lemma abs_mul_le (hx : v.abs x ≤ exp u) (hy : v.abs y ≤ exp w) :
    v.abs (x*y) ≤ exp (u+w) := by
  rw [map_mul, exp_add]
  exact mul_le_mul hx hy (v.abs.nonneg _) (exp_nonneg _)

instance : Times (Low v u) (Low v w) (Low v (u+w)) where
  bmul h k ε he := by
    filter_upwards [h _ (half_pos he), k _ (half_pos he)] with D h k
    rintro _ ⟨x,hx,y,hy,rfl⟩
    rw [← add_halves ε, add_add_add_comm, mul_add]
    exact abs_mul_le (h x hx) (k y hy)

@[simp] lemma covers_neg : Covers a (-x) ↔ Covers a x := by simp [Covers]

lemma Covers.mul (hx : Covers a x) (hy : Covers b y) : Covers (a+b) (x*y) :=
  fun _ v => abs_mul_le (hx v) (hy v)

instance : Stable (Pays a) where
  bzero := pays_zero
  bsubset := Pays.subset
  bunion := Pays.union
  bneg h _ he := by
    filter_upwards [h _ he] with D h
    obtain ⟨e,he,p,k⟩ := h
    exact ⟨e,he,p,fun x hx => covers_neg.mp (k _ hx)⟩
  bsums h hn ε he := by
    filter_upwards [h _ (half_pos he), hn _ (half_pos he)] with D h hm
    obtain ⟨e,he0,p,h⟩ := h
    refine ⟨e + (ε/2) • Bill.atRP none, add_nonneg he0
      (smul_nonneg (half_pos he).le (Bill.atRP_nonneg _)), ?_, ?_⟩
    · simpa using (add_le_add p (le_refl (ε/2))).trans_eq (add_halves ε)

    · intro x hx r v
      rw [← add_assoc, smul_add, Bill.add_apply, smul_smul]
      exact abs_of_mem_sums (fun y hy => h y hy v) hm hx

instance : HasOne (Pays 0) := ⟨pays_one⟩

instance : Times (Pays a) (Pays b) (Pays (a+b)) where
  bmul h k ε he := by
    filter_upwards [h _ (half_pos he), k _ (half_pos he)] with D h k
    obtain ⟨e,he0,p,h⟩ := h
    obtain ⟨f,hf0,q,k⟩ := k
    refine ⟨e+f, add_nonneg he0 hf0, ?_, ?_⟩
    · rw [Bill.deg_add]
      exact (add_le_add p q).trans_eq (add_halves ε)
    · rintro _ ⟨x,hx,y,hy,rfl⟩
      rw [add_add_add_comm, smul_add]
      exact (h x hx).mul (k y hy)

/-- Some global budget. -/
def Paid : Test := fun s => ∃ d, Pays d s

lemma Pays.paid (h : Pays a s) : Paid s := ⟨_,h⟩

instance : Stable Paid := by
  refine stable_via (l := atTop) (p := Pays) (fun _ => ⟨?_, Eventually.exists⟩)
  rintro ⟨d,h⟩
  exact (eventually_ge_atTop d).mono fun _ => h.mono

instance : HasOne Paid := ⟨pays_one.paid⟩

instance : Times Paid Paid Paid where
  bmul h k := by
    obtain ⟨_,h⟩ := h
    obtain ⟨_,k⟩ := k
    exact (bmul h k).paid

section Values

variable {ι κ : ℕ → Sort*} {f f' : ∀ D, ι D → KB}

lemma val_congr [Stable P] (h : P (values f)) (e : ∀ᶠ D in divFilter, f D = f' D) :
    P (values f') :=
  bcongr h (e.mono fun _ => congrArg Set.range)

lemma val_of [Stable P] (hs : P s) (h : ∀ᶠ D in divFilter, ∀ i, f D i ∈ s D) :
    P (values f) :=
  bsubset hs (by simpa)

lemma val_comp [Stable P] (h : P (values f)) (r : ∀ D, κ D → ι D) :
    P (values (fun D j => f D (r D j))) :=
  val_of h (Eventually.of_forall fun _ _ => value_mem _ _)

lemma val_zero [Stable P] : P (values (fun D (_ : ι D) => 0)) :=
  val_of bzero (by simp)

lemma val_one [Stable P] [HasOne P] : P (values (fun D (_ : ι D) => 1)) :=
  val_of bone (by simp)

lemma val_neg [Stable P] (h : P (values f)) : P (values (fun D i => -f D i)) :=
  val_of (bneg h) (Eventually.of_forall fun _ _ => Set.neg_mem_neg.mpr (value_mem _ _))

lemma val_add [Stable P] (h : P (values f)) (k : P (values f')) :
    P (values (fun D i => f D i + f' D i)) :=
  val_of (badd h k) (Eventually.of_forall fun _ _ =>
    Set.add_mem_add (value_mem _ _) (value_mem _ _))

lemma val_sub [Stable P] (h : P (values f)) (k : P (values f')) :
    P (values (fun D i => f D i - f' D i)) := by
  simpa only [sub_eq_add_neg] using val_add h (val_neg k)

lemma val_mul [Times P Q R] [Stable R] (h : P (values f)) (k : Q (values f')) :
    R (values (fun D i => f D i * f' D i)) :=
  val_of (bmul h k) (Eventually.of_forall fun _ _ =>
    Set.mul_mem_mul (value_mem _ _) (value_mem _ _))

lemma Based.val_inv (h : Based g (values f)) :
    Based g (values (fun D i => (f D i)⁻¹)) :=
  val_of h.inv (Eventually.of_forall fun _ _ => Set.inv_mem_inv.mpr (value_mem _ _))

end Values

section Scalar

variable {x y : ℕ → KB}

lemma sc_congr [Stable P] (h : P (scalar x)) (e : x =ᶠ[divFilter] y) :
    P (scalar y) :=
  bcongr h (e.mono fun _ => congrArg (fun z : KB => ({z} : Set KB)))

lemma sc_of [Stable P] (hs : P s) (h : ∀ᶠ D in divFilter, x D ∈ s D) :
    P (scalar x) :=
  bsubset hs (by simpa)

lemma scalar_neg (x : ℕ → KB) : scalar (-x) = -scalar x := by
  funext; simp [scalar]

lemma scalar_inv (x : ℕ → KB) : scalar (x⁻¹) = (scalar x)⁻¹ := by
  funext; simp [scalar]

lemma scalar_add (x y : ℕ → KB) : scalar (x+y) = scalar x + scalar y := by
  funext; simp [scalar]

lemma scalar_sub (x y : ℕ → KB) : scalar (x-y) = scalar x - scalar y := by
  funext; simp [scalar]

lemma scalar_mul (x y : ℕ → KB) : scalar (x*y) = scalar x * scalar y := by
  funext; simp [scalar]

lemma sc_zero [Stable P] : P (scalar 0) := bzero
lemma sc_one [HasOne P] : P (scalar 1) := bone

lemma sc_neg [Stable P] (h : P (scalar x)) : P (scalar (-x)) :=
  scalar_neg x ▸ bneg h
lemma sc_add [Stable P] (h : P (scalar x)) (k : P (scalar y)) : P (scalar (x+y)) :=
  scalar_add x y ▸ badd h k
lemma sc_sub [Stable P] (h : P (scalar x)) (k : P (scalar y)) : P (scalar (x-y)) :=
  scalar_sub x y ▸ bsub h k

lemma sc_mul [Times P Q R] (h : P (scalar x)) (k : Q (scalar y)) : R (scalar (x*y)) :=
  scalar_mul x y ▸ bmul h k

lemma Based.sc_inv (h : Based g (scalar x)) : Based g (scalar (x⁻¹)) :=
  scalar_inv x ▸ h.inv

end Scalar
end OAI.NumberTheory.BSD.RADCOM.Budget
