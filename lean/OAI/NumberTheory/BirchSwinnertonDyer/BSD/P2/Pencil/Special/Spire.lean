module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.FiberJets.FiberJets
public import Mathlib.Data.Finsupp.Order

/-!
# Special-fibre Riemann–Roch: abstract calculation
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Pencil.Special

open Module PowerSeries
open scoped Classical

/-!
Here a special fibre is described in terms of graded pieces of a section ring
and local expansions into one-variable power series rings. Effective divisors
are multisets, represented by their multiplicity functions.

The inputs for Riemann–Roch are

* The Hilbert polynomial nd + 1 − g with a one-sided bound at all n.
* For every nonzero section, the divisor of zeros has the expected degree.
* Very ampleness of some power, in concrete separation form.

Rather than constructing negative twists, we will work directly with subspaces of
sections vanishing along arbitrary effective divisors. The version we need is the
dimension formula when the residual degree is at least 2g−1.
-/

variable {C : Type*}

def wt (D : C →₀ ℕ) : ℕ := D.sum (fun _ j ↦ j)

@[simp] lemma wt_zero : wt (0 : C →₀ ℕ) = 0 := Finsupp.sum_zero_index

@[simp] lemma wt_add (D E : C →₀ ℕ) : wt (D + E) = wt D + wt E :=
  Finsupp.sum_add_index (by simp) (by simp)

@[simp] lemma wt_single (x : C) (j : ℕ) : wt (Finsupp.single x j) = j :=
  Finsupp.sum_single_index rfl

lemma wt_mono : Monotone (@wt C) := by
  intro D E h
  obtain ⟨E', rfl⟩ := exists_add_of_le h
  simp

lemma le_wt (D : C →₀ ℕ) (x : C) : D x ≤ wt D := by
  simpa using wt_mono (Finsupp.single_le_iff.mpr (le_rfl (a := D x)))

lemma peel {D : C →₀ ℕ} (h : D ≠ 0) :
    ∃ (E : C →₀ ℕ) (x : C), D = E + Finsupp.single x 1 := by
  obtain ⟨x, hx⟩ := Finsupp.support_nonempty_iff.mpr h
  have : 1 ≤ D x := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hx)
  obtain ⟨E, hE⟩ := exists_add_of_le (Finsupp.single_le_iff.mpr this)
  exact ⟨E, x, hE.trans (add_comm ..)⟩

lemma eq_of_wt {D E : C →₀ ℕ} (h : D ≤ E) (hw : wt E ≤ wt D) : D = E := by
  obtain ⟨F, rfl⟩ := exists_add_of_le h
  rw [wt_add] at hw
  ext x; simp only [Finsupp.add_apply]
  have := le_wt F x
  omega

@[elab_as_elim]
theorem peel_induction {p : (C →₀ ℕ) → Prop} (zero : p 0)
    (add : ∀ D x, p D → p (D + Finsupp.single x 1)) (D : C →₀ ℕ) : p D := by
  induction h : wt D using Nat.strong_induction_on generalizing D with
  | _ n ih =>
    by_cases hD : D = 0
    · exact hD.symm ▸ zero
    obtain ⟨E,x,rfl⟩ := peel hD
    simp only [wt_add, wt_single] at h
    exact add E x (ih _ (by omega : wt E < n) E rfl)

/-- Graded data on a special fibre with point set `C`. -/
structure Spire (k : Type*) [Field k] (I : ℕ → Type*) [∀ n, Fintype (I n)] (C : Type*) where
  d : ℕ
  g : ℕ
  pos : 0 < d
  base : ℕ
  lower (n) : n*d + 1 ≤ Fintype.card (I n) + g
  hilbert {n} : base ≤ n → Fintype.card (I n) + g = n*d + 1
  exp {n} (c : C) : (I n → k) →ₗ[k] k⟦X⟧
  mul {n m} : (I n → k) → (I m → k) → I (n+m) → k
  exp_mul {n m} (c) (s : I n → k) (t : I m → k) :
    exp c (mul s t) = exp c s * exp c t
  zeros {n} {s : I n → k} : s ≠ 0 →
    ∃ D : C →₀ ℕ, wt D = n*d ∧ ∀ c, (exp c s).order = D c
  pad (c) (n) : ∃ s : I n → k, (exp c s).order = 0
  very : ℕ
  tangent (c) : ∃ s : I very → k, (exp c s).order = 1
  separate {c c'} : c ≠ c' → ∃ s : I very → k, (exp c s).order = 0 ∧ 1 ≤ (exp c' s).order

namespace Spire

variable {k : Type*} [Field k] {I : ℕ → Type*} [∀ n, Fintype (I n)]
  (S : Spire k I C)
variable {n m : ℕ} {s : I n → k} {t : I m → k} {D E : C →₀ ℕ}

def z (s : I n → k) : C →₀ ℕ :=
  if h : s = 0 then 0 else (S.zeros h).choose

lemma wt_z (hs : s ≠ 0) : wt (S.z s) = n*S.d := by
  rw [z, _root_.dite_eq_right hs]
  exact (S.zeros hs).choose_spec.1

lemma order (hs : s ≠ 0) (c : C) : (S.exp c s).order = S.z s c := by
  rw [z, _root_.dite_eq_right hs]
  exact (S.zeros hs).choose_spec.2 c

lemma exp_ne (hs : s ≠ 0) (c : C) : S.exp c s ≠ 0 := by
  simp [← order_eq_top, S.order hs]

lemma exp_inj (c : C) : Function.Injective (S.exp (n := n) c) := by
  rw [injective_iff_map_eq_zero]
  exact fun _ e ↦ by_contra fun h ↦ S.exp_ne h c e

lemma mul_ne [Nonempty C] (hs : s ≠ 0) (ht : t ≠ 0) : S.mul s t ≠ 0 := by
  intro h
  obtain ⟨c⟩ := ‹Nonempty C›
  have := mul_ne_zero (S.exp_ne hs c) (S.exp_ne ht c)
  rw [← S.exp_mul, h, map_zero] at this
  exact this rfl

lemma z_mul [Nonempty C] (hs : s ≠ 0) (ht : t ≠ 0) :
    S.z (S.mul s t) = S.z s + S.z t := by
  ext c
  rw [Finsupp.add_apply, ← _root_.ENat.natCast_inj, Nat.cast_add,
    ← S.order (S.mul_ne hs ht), ← S.order hs, ← S.order ht, S.exp_mul, order_mul]

section

variable [Nonempty C]

def mulMap (s : I n → k) (m : ℕ) : (I m → k) →ₗ[k] (I (n+m) → k) where
  toFun := S.mul s
  map_add' x y := S.exp_inj (Classical.arbitrary C) (by simp [S.exp_mul, mul_add])
  map_smul' a t := S.exp_inj (Classical.arbitrary C) (by simp [S.exp_mul])

lemma mul_inj (hs : s ≠ 0) (m : ℕ) : Function.Injective (S.mulMap s m) := by
  rw [injective_iff_map_eq_zero]
  exact fun t ht ↦ by_contra fun h ↦ S.mul_ne hs h ht

end

/-- Through the effective divisor D. -/
def thru (n : ℕ) (D : C →₀ ℕ) : Submodule k (I n → k) :=
  (LinearMap.pi fun c ↦ (FiberJets.jet k (D c)).comp (S.exp c)).ker

lemma mem : s ∈ S.thru n D ↔ ∀ c, D c ≤ (S.exp c s).order := by
  rw [thru, LinearMap.mem_ker, funext_iff]
  exact forall_congr' (fun _ ↦ FiberJets.jet_eq_zero)

lemma mem_iff (hs : s ≠ 0) : s ∈ S.thru n D ↔ D ≤ S.z s := by
  simp only [S.mem, S.order hs, Nat.cast_le]; rfl

lemma thru_zero (n : ℕ) : S.thru n 0 = ⊤ := by ext; simp [S.mem]

lemma thru_anti (n : ℕ) : Antitone (S.thru n) :=
  fun _ _ h _ hs ↦ S.mem.mpr fun c ↦ (Nat.cast_le.mpr (h c)).trans (S.mem.mp hs c)

lemma thru_mul (hs : s ∈ S.thru n D) (ht : t ∈ S.thru m E) :
    S.mul s t ∈ S.thru (n+m) (D+E) := by
  refine S.mem.mpr fun c ↦ ?_
  rw [Finsupp.add_apply, Nat.cast_add, S.exp_mul, order_mul]
  exact add_le_add (S.mem.mp hs c) (S.mem.mp ht c)

/-- Dimension through D. -/
def dim (n : ℕ) (D : C →₀ ℕ) := finrank k (S.thru n D)

lemma dim_zero (n : ℕ) : S.dim n 0 = Fintype.card (I n) := by
  rw [dim, S.thru_zero, finrank_top, finrank_pi]

lemma dim_anti (n : ℕ) : Antitone (S.dim n) :=
  fun _ _ h ↦ Submodule.finrank_mono (S.thru_anti n h)

lemma dim_neg (h : n*S.d < wt D) : S.dim n D = 0 := by
  have : S.thru n D = ⊥ := by
    rw [eq_bot_iff]
    intro s hs
    exact Submodule.mem_bot _ |>.mpr (by_contra fun ne ↦
      h.not_ge ((wt_mono ((S.mem_iff ne).mp hs)).trans (S.wt_z ne).le))
  rw [dim, this, finrank_bot]

lemma fail (hs : s ∈ S.thru n D) (c : C) :
    s ∉ S.thru n (D + Finsupp.single c 1) ↔ (S.exp c s).order = D c := by
  constructor
  · intro hne
    refine le_antisymm ?_ (S.mem.mp hs c)
    rw [← _root_.ENat.lt_natCast_add_one_iff]
    refine lt_of_not_ge fun he ↦ hne (S.mem.mpr fun x ↦ ?_)
    by_cases h : c = x
    · subst x; simpa using he
    · simpa [h] using S.mem.mp hs x
  · intro e ht
    have := S.mem.mp ht c
    rw [e, Nat.cast_le, Finsupp.add_apply, Finsupp.single_eq_same] at this; omega

lemma dim_step (n : ℕ) (D : C →₀ ℕ) (c : C) :
    S.dim n D ≤ S.dim n (D + Finsupp.single c 1) + 1 := by
  let f := ((coeff (D c)).comp (S.exp c)).domRestrict (S.thru n D)
  have h : f.ker.map (S.thru n D).subtype ≤ S.thru n (D + Finsupp.single c 1) := by
    rintro _ ⟨s,hs,rfl⟩
    exact by_contra fun he ↦
      (order_eq_nat.mp ((S.fail s.prop c).mp he)).1 (LinearMap.mem_ker.mp hs)
  rw [dim, ← f.finrank_range_add_finrank_ker, add_comm]
  apply add_le_add
  · simpa only [dim, Submodule.finrank_map_subtype_eq] using Submodule.finrank_mono h
  · simpa using Submodule.finrank_le f.range

lemma dim_plus (n : ℕ) (D E : C →₀ ℕ) : S.dim n D ≤ S.dim n (D+E) + wt E := by
  induction E using peel_induction with
  | zero => simp
  | add E c ih =>
    rw [wt_add, wt_single, ← add_assoc D]
    have := S.dim_step n (D+E) c
    omega

lemma weak (n : ℕ) (D : C →₀ ℕ) :
    n*S.d + 1 ≤ S.dim n D + S.g + wt D := by
  have := S.dim_plus n 0 D
  rw [S.dim_zero, zero_add] at this
  have := S.lower n
  omega

lemma upper [Nonempty C] (n : ℕ) (D : C →₀ ℕ) :
    S.dim n D ≤ n*S.d + 1 - wt D := by
  let E := Finsupp.single (Classical.arbitrary C) (n*S.d + 1 - wt D)
  have hw : wt E = _ := wt_single _ _
  have := S.dim_plus n D E
  rwa [S.dim_neg (D := D+E) (by rw [wt_add, hw]; omega), zero_add, hw] at this

def Hits (n : ℕ) (D : C →₀ ℕ) (c : C) : Prop :=
  ∃ s ∈ S.thru n D, (S.exp c s).order = D c

lemma hits_iff (n : ℕ) (D : C →₀ ℕ) (c : C) :
    S.Hits n D c ↔ S.dim n (D + Finsupp.single c 1) < S.dim n D := by
  have ha := S.thru_anti n (le_self_add (a := D) (b := Finsupp.single c 1))
  constructor
  · rintro ⟨s,hs,he⟩
    exact Submodule.finrank_lt_finrank_of_lt
      (lt_of_le_not_ge ha (fun h ↦ (S.fail hs c).mpr he (h hs)))
  · intro h
    obtain ⟨s,hs,he⟩ := SetLike.exists_of_lt
      (lt_of_le_not_ge ha (fun h' ↦ h.not_ge (Submodule.finrank_mono h')))
    exact ⟨s,hs,(S.fail hs c).mp he⟩

lemma hit_mul {c : C} (h : S.Hits n D c) (h' : S.Hits m E c) :
    S.Hits (n+m) (D+E) c := by
  obtain ⟨s,hs,he⟩ := h
  obtain ⟨t,ht,he'⟩ := h'
  refine ⟨_, S.thru_mul hs ht, ?_⟩
  rw [S.exp_mul, order_mul, he, he', Finsupp.add_apply, Nat.cast_add]

lemma hit_small (c : C) (h : wt D * S.very ≤ n) : S.Hits n D c := by
  induction D using peel_induction generalizing n with
  | zero =>
    obtain ⟨s,he⟩ := S.pad c n
    exact ⟨s, by simp [S.thru_zero], by simpa⟩
  | add D x ih =>
    rw [wt_add, wt_single, add_mul, one_mul] at h
    obtain ⟨m,rfl⟩ : ∃ m, n = m + S.very := ⟨n - S.very, by omega⟩
    refine S.hit_mul (ih (by omega)) ?_
    have make (s : I S.very → k) (hs : 1 ≤ (S.exp x s).order) :
        s ∈ S.thru S.very (Finsupp.single x 1) := by
      refine S.mem.mpr fun y ↦ ?_
      by_cases he : x = y
      · subst y; simpa
      · simp [he]
    by_cases hx : x = c
    · subst x
      obtain ⟨s,he⟩ := S.tangent c
      exact ⟨s, make s he.ge, by simp [he]⟩
    · obtain ⟨s,he,hs⟩ := S.separate (Ne.symm hx)
      exact ⟨s, make s hs, by simp [he,hx]⟩

/-!
### Riemann–Roch in residual degrees ≥ 2g−1

Here is an elementary proof by splitting the twisting power. In large degree n,
assume a minimal obstruction D of weight w: the conditions to vanish on D are
dependent, but drop any one point c and they're independent. Thus sections
through D−c miss that coefficient at c. Split n = a + b. Build D up one point
at a time; impose the conditions at a in this order, at b in reverse order.
Each step costs at most one condition in **total**: otherwise multiply two
sections with exact orders to reach a contradiction. So the sum of codimensions
at a, b is at most w. But the codimension at a is at least
min(w, ad+1) − g (by Hilbert and degree counting). Taking a,b each large,
this forces w ≥ nd+2−2g or w ≤ 2g. The latter case is handled by very ampleness.

Finally arbitrary n reduces to large n by multiplication.
-/

private lemma split (a b : ℕ)
    (miss : ∀ D' c, D' + Finsupp.single c 1 = D → ¬ S.Hits (a+b) D' c) :
    S.dim a 0 + S.dim b 0 ≤ wt D + S.dim a D + S.dim b D := by
  suffices ∀ E F, E + F = D →
      S.dim a 0 + S.dim b F ≤ wt E + S.dim a E + S.dim b D by
    exact this D 0 (add_zero _)
  intro E
  induction E using peel_induction with
  | zero =>
    intro F h; rw [zero_add] at h; simp [h]
  | add E c ih =>
    intro F h
    rw [add_right_comm] at h
    have lo := ih (F + Finsupp.single c 1) (by rwa [← add_assoc])
    rw [wt_add, wt_single]
    by_contra! he
    have := S.dim_step a E c
    have := S.dim_step b F c
    apply miss _ _ h
    apply S.hit_mul <;> rw [S.hits_iff] <;> omega

private def bound := S.base + 4*S.g + 2*S.g*S.very

variable [Nonempty C]

private lemma rr_high (hn : S.bound ≤ n) (hs : wt D + 2*S.g ≤ n*S.d + 1) :
    S.dim n D + S.g + wt D = n*S.d + 1 := by
  unfold bound at hn
  induction hw : wt D using Nat.strong_induction_on generalizing D with
  | _ w ih =>
    by_cases hD : D = 0
    · subst D
      rw [S.dim_zero, S.hilbert (by omega), ← hw, wt_zero, add_zero]
    refine le_antisymm ?_ (hw ▸ S.weak n D)
    by_contra! bad
    have miss (E c) (he : E + Finsupp.single c 1 = D) : ¬ S.Hits n E c := by
      have e : wt E + 1 = wt D := by rw [← he, wt_add, wt_single]
      have := ih (wt E) (by omega) (by omega) rfl
      rw [S.hits_iff, he]
      omega
    obtain ⟨b,rfl⟩ := Nat.exists_eq_add_of_le (show 2*S.g ≤ n by omega)
    have lo := S.split _ _ miss
    rw [S.dim_zero, S.dim_zero] at lo
    have := S.lower (2*S.g); have := S.upper (2*S.g) D
    have := S.lower b; have := S.upper b D
    have := Nat.le_mul_of_pos_right (2*S.g) S.pos
    have := Nat.le_mul_of_pos_right b S.pos
    rw [add_mul] at hs
    have small : wt D ≤ 2*S.g := by omega
    obtain ⟨E,c,he⟩ := peel hD
    rw [he, wt_add] at small
    exact miss E c he.symm (S.hit_small c
      ((Nat.mul_le_mul_right _ (by omega : wt E ≤ 2*S.g)).trans (by omega)))

lemma through_product {f : I m → k} (hf : f ≠ 0) (n : ℕ) (D : C →₀ ℕ) :
    (S.thru n D).map (S.mulMap f n) ≤ S.thru (m+n) (S.z f + D) := by
  rintro _ ⟨s,hs,rfl⟩
  exact S.thru_mul ((S.mem_iff hf).mpr le_rfl) hs

/-- Riemann–Roch in the nonspecial range. -/
theorem rr (h : wt D + 2*S.g ≤ n*S.d + 1) :
    S.dim n D + S.g + wt D = n*S.d + 1 := by
  refine le_antisymm ?_ (S.weak n D)
  obtain ⟨c⟩ := ‹Nonempty C›
  obtain ⟨f,he⟩ := S.pad c S.bound
  have hf : f ≠ 0 := by rintro rfl; simp at he
  have lo : S.dim n D ≤ S.dim (S.bound + n) (S.z f + D) :=
    (Submodule.equivMapOfInjective _ (S.mul_inj hf n) (S.thru n D)).finrank_eq.trans_le
      (Submodule.finrank_mono (S.through_product hf n D))
  have hi := S.rr_high (D := S.z f + D) (Nat.le_add_right _ n)
    (by rw [add_mul, wt_add, S.wt_z hf]; omega)
  rw [add_mul, wt_add, S.wt_z hf] at hi
  omega

theorem hits (h : wt D + 2*S.g ≤ n*S.d) (c : C) : S.Hits n D c := by
  rw [S.hits_iff]
  have hi := S.rr (n := n) (D := D + Finsupp.single c 1)
    (by rw [wt_add, wt_single]; omega)
  rw [wt_add, wt_single] at hi
  have := S.weak n D
  omega

theorem card (h : 2*S.g ≤ n*S.d + 1) :
    Fintype.card (I n) + S.g = n*S.d + 1 := by
  simpa [S.dim_zero] using S.rr (D := 0) (n := n) (by simpa)

theorem principal (hs : s ≠ 0) (h : 2*S.g ≤ m*S.d + 1) :
    (S.mulMap s m).range = S.thru (n+m) (S.z s) := by
  apply Submodule.eq_of_le_of_finrank_eq
  · simpa [S.thru_zero, Submodule.map_top] using S.through_product hs m 0
  rw [LinearMap.finrank_range_of_inj (S.mul_inj hs m), finrank_pi]
  change _ = S.dim (n+m) (S.z s)
  have hi := S.rr (n := n+m) (D := S.z s) (by rw [S.wt_z hs, add_mul]; omega)
  rw [S.wt_z hs, add_mul] at hi
  have := S.card h
  omega

theorem divide (hs : s ≠ 0) {u : I (n+m) → k} (hu : u ≠ 0)
    (h : 2*S.g ≤ m*S.d + 1) (le : S.z s ≤ S.z u) :
    ∃ t, t ≠ 0 ∧ S.mul s t = u := by
  obtain ⟨t,rfl⟩ : u ∈ (S.mulMap s m).range := by rwa [S.principal hs h, S.mem_iff hu]
  exact ⟨t, fun he ↦ hu (by rw [he,map_zero]), rfl⟩

lemma spans (h : wt D + wt E + 2*S.g ≤ n*S.d + 1) (sep : ∀ c, D c = 0 ∨ E c = 0) :
    S.thru n D ⊔ S.thru n E = ⊤ := by
  have hinf : S.thru n D ⊓ S.thru n E ≤ S.thru n (D+E) := by
    rintro u ⟨hu,hu'⟩
    refine S.mem.mpr fun c ↦ ?_
    rcases sep c with h|h
    · simpa [h] using S.mem.mp hu' c
    · simpa [h] using S.mem.mp hu c
  apply Submodule.eq_top_of_finrank_eq
  refine le_antisymm (Submodule.finrank_le _) ?_
  rw [finrank_pi]
  have := S.card (n := n) (by omega)
  have lo := S.rr (D := D+E) (n := n) (by rwa [wt_add])
  rw [wt_add] at lo
  have := S.weak n D; have := S.weak n E
  have := (S.thru n D).finrank_sup_add_finrank_inf_eq (S.thru n E)
  have := Submodule.finrank_mono hinf
  unfold dim at *
  omega

lemma pair (hs : s ≠ 0) {t : I n → k} (ht : t ≠ 0)
    (sep : ∀ c, S.z s c = 0 ∨ S.z t c = 0)
    (h : n*S.d + 2*S.g ≤ m*S.d + 1) (u : I (n+m) → k) :
    ∃ f g, u = S.mul s f + S.mul t g := by
  have low : 2*S.g ≤ m*S.d + 1 := by omega
  have hspan : u ∈ (S.mulMap s m).range ⊔ (S.mulMap t m).range := by
    rw [S.principal hs low, S.principal ht low, S.spans _ sep]
    · trivial
    · rw [S.wt_z hs, S.wt_z ht, add_mul]; omega
  obtain ⟨_,⟨f,rfl⟩,_,⟨g,rfl⟩,he⟩ := Submodule.mem_sup.mp hspan
  exact ⟨f,g,he.symm⟩

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Pencil.Special.Spire
