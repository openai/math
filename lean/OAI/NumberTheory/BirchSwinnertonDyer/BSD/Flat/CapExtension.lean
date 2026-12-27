module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.Operations
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.Envelope.Coefficients
import Mathlib.RingTheory.HahnSeries.Summable

/-! Extend a TF with trivial scalar valuation to a TF over any valued field extension.

We use the safety criterion of `OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.Envelope.Coefficients`. To project
a tree of cheapness witnesses to the ground field, we can retract linearly,
killing negative scores. This replaces each leaf restriction kernel by a
sum of kernel terms, according to the values of the local factors. Although
this costs O(log (number of values)), this loss disappears by taking powers:
new local values are products, so their number grows at most polynomially.

For B6 cold comparison the aim is to have surjective scalar valuation. -/

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat
open H Envelope Envelope.Extend _root_.Filter Filter Topology
open scoped Classical

variable {P K L : Type} [Field K] [Field L] [Algebra K L]
  {F : TF P K} {l : LogVal L}

namespace ColdExt

variable [Fintype P] {a b : Box P} {S T U : Finset L} {c r s : ℝ}

/-- A kernel whose separated entries are products of S-values. -/
def Alphabet (S : Finset L) (k : Ker a b L) : Prop :=
  ∃ f : P → a.I → b.I → L,
    (∀ p i j, f p i j ∈ S) ∧
    (∀ p i j i' j', a.fmt.agrees p i i' → b.fmt.agrees p j j' → f p i j = f p i' j') ∧
    ∀ i j, k.val i j = ∏ p, f p i j

omit [Field L] in
private lemma eventual_mem (x : L) : ∀ᶠ S : Finset L in atTop, x ∈ S :=
  (eventually_ge_atTop ({x} : Finset L)).mono fun _ h => h (by simp)

lemma eventually_alphabet [Nonempty P] (k : Ker a b L) :
    ∀ᶠ S in atTop, Alphabet S k := by
  obtain ⟨f,_,rfl⟩ := (show k.In ⊤ from fun _ _ => trivial).factor
  let g (p : P) (i j) := f p (a.coord p i) (b.coord p j)
  have : ∀ᶠ S : Finset L in atTop, ∀ p i j, g p i j ∈ S := by
    exact eventually_all.mpr fun _ => eventually_all.mpr fun _ =>
      eventually_all.mpr fun _ => eventual_mem _
  filter_upwards [this] with S hS
  exact ⟨g,hS,fun _ _ _ _ _ hi hj =>
    congrArg₂ (f _) (Box.coord_eq.mpr hi) (Box.coord_eq.mpr hj),fun i j => Ker.ofFactors_val ..⟩

lemma Alphabet.prod {a' b' : Box P} {k : Ker a b L} {k' : Ker a' b' L}
    (h : Alphabet S k) (h' : Alphabet T k')
    (mul : ∀ x ∈ S, ∀ y ∈ T, x*y ∈ U) :
    Alphabet U (k.prod k') := by
  obtain ⟨f,hf,ef,rf⟩ := h
  obtain ⟨g,hg,eg,rg⟩ := h'
  refine ⟨fun p i j => f p i.1 j.1 * g p i.2 j.2, fun _ _ _ => mul _ (hf ..) _ (hg ..),
    fun _ _ _ _ _ hi hj => congrArg₂ _ (ef _ _ _ _ _ hi.1 hj.1) (eg _ _ _ _ _ hi.2 hj.2),
    fun i j => ?_⟩
  rw [Ker.prod_val, rf, rg, Finset.prod_mul_distrib]

inductive Tree (F : TF P K) (l : LogVal L) (S : Finset L) (c : ℝ) (b : Box P) :
    (b.I → L) → ℝ → Prop
  | leaf {r : ℝ} (t : Ten P K) (z : L) {k : Ker t.toBox b L} (ha : Alphabet S k)
      (ok : l.Allows k) (h : F t + l z ≤ (r : WithBot ℝ)) :
      Tree F l S c b (z • k.act (send L t).val) r
  | mono {x} {r s : ℝ} : Tree F l S c b x r → r ≤ s → Tree F l S c b x s
  | add {x y} {r : ℝ} : Tree F l S c b x r → Tree F l S c b y r → Tree F l S c b (x+y) (r+c)

lemma tree [Nonempty P] {h : Compatible F l} {x : a.I → L}
    (w : (base h).Tree c a x r) :
    ∀ᶠ S in atTop, Tree F l S c a x r := by
  induction w with
  | @leaf x r w =>
    obtain ⟨t,z,k,hk,hr,hx⟩ := w
    filter_upwards [eventually_alphabet k] with S hS
    exact (show x = _ from hx) ▸ Tree.leaf t z hS hk hr
  | mono _ e ih => exact ih.mono fun _ h => h.mono e
  | add _ _ i j => exact (i.and j).mono fun _ h => h.1.add h.2

lemma Tree.prod {x : a.I → L} {y : b.I → L}
    (hx : Tree F l S c a x r) (hy : Tree F l T c b y s)
    (mul : ∀ x ∈ S, ∀ y ∈ T, x*y ∈ U) :
    Tree F l U c (a.prod b) (fun i => x i.1 * y i.2) (r+s) := by
  induction hx with
  | @leaf r t z k ha hk h =>
    let x := z • k.act (send L t).val
    induction hy with
    | @leaf s t' z' k' ha' hk' h' =>
      let y := z' • k'.act (send L t').val
      have e : (fun i => x i.1 * y i.2) = (z*z') • (k.prod k').act (send L (t*t')).val := by
        funext i
        unfold x y
        rw [show (send L (t*t')).val = (send L t * send L t').val from funext fun _ => map_mul ..]
        rw [Pi.smul_apply, Pi.smul_apply, Pi.smul_apply,
          Ker.prod_act_val (send L t) (send L t') k k' i]
        exact mul_mul_mul_comm ..
      change Tree F l U c (a.prod b) (fun i => x i.1 * y i.2) _
      rw [e]
      refine Tree.leaf (t*t') _ (ha.prod ha' mul) (hk.prod hk') ?_
      rw [F.mul, l.map_mul, add_add_add_comm]; exact add_le_add h h'
    | mono _ e ih => exact ih.mono (add_le_add le_rfl e)
    | @add y y' s _ _ i j =>
      rw [← add_assoc]
      convert i.add j using 1
      exact funext fun _ => mul_add ..
  | mono _ e ih => exact ih.mono (add_le_add e le_rfl)
  | add _ _ i j =>
    rw [add_right_comm]
    convert i.add j using 1
    exact funext fun _ => add_mul ..

/-! ## Projection -/

omit [Algebra K L] in
lemma Alphabet.decompose {k : Ker a b L} (ha : Alphabet S k)
    (π : L → K) :
    ∃ m : (P → S) → Ker a b K, ∀ i j, π (k.val i j) = ∑ u, (m u).val i j := by
  obtain ⟨f,hf,ef,rf⟩ := ha
  let content (i j) (p) : S := ⟨f p i j, hf ..⟩
  let m (u : P → S) : Ker a b K := {
    val i j := ∏ p, if content i j p = u p then 1 else 0
    sep := Format.Sep.prod fun p _ =>
      Format.Local.sep (p := p) fun i j h => by
        rw [show content i.1 i.2 p = content j.1 j.2 p from Subtype.ext (ef _ _ _ _ _ h.1 h.2)] }
  refine ⟨fun u => π (∏ p, u p) • m u, fun i j => ?_⟩
  rw [rf, Finset.sum_eq_single (content i j)]
  · simp [m, content]
  · intro u _ hu
    obtain ⟨p,hp⟩ := Function.ne_iff.mp hu.symm
    have : (m u).val i j = 0 := Finset.prod_eq_zero (Finset.mem_univ p) (_root_.ite_eq_right hp)
    simp [this]
  · simp

lemma project {x : b.I → L} (w : Tree F l S c b x r) (hF : F.Triv) (hc : Allowance F c)
    (π : L →ₗ[K] K) (hπ : ∀ x, l x < 0 → π x = 0) :
    F (b.tensor (π ∘ x)) ≤
      ↑(r + F.width (full P) * Real.log (Finset.univ : Finset (P → S)).card) := by
  induction w with
  | mono _ e ih => exact ih.trans (WithBot.coe_le_coe.mpr (add_le_add e le_rfl))
  | @add x y r _ _ i j =>
    rw [add_right_comm, show π ∘ (x+y) = π ∘ x + π ∘ y from funext fun _ => map_add ..]
    exact hc.add i j
  | @leaf r t z k ha hk h =>
    obtain ⟨m,hm,hb⟩ : ∃ m : (P → S) → Ker t.toBox b K,
        (∀ i j, π (z * k.val i j) = ∑ u, (m u).val i j) ∧
        ∀ u, F (b.tensor ((m u).act t.val)) ≤ (r : WithBot ℝ) := by
      rcases lt_or_ge (l z) 0 with hz | hz
      · refine ⟨fun _ => 0, fun i j => ?_, by simp⟩
        simp only [Ker.zero_val, Finset.sum_const_zero]
        apply hπ
        rw [l.map_mul]
        exact lt_of_le_of_lt (add_le_of_nonpos_right (hk i j)) hz
      obtain ⟨m,hm⟩ := ha.decompose (fun v => π (z*v))
      exact ⟨m,hm,fun u => ((hF.monotone (show _ ≤ t from ⟨m u,rfl⟩)).trans
        (le_add_of_nonneg_right hz)).trans h⟩
    have eq : π ∘ (z • k.act (send L t).val) = ∑ u, (m u).act t.val := by
      let := Fintype.ofFinite t.I
      funext j
      rw [Function.comp_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_apply]
      simp only [Ker.act_apply,finsum_eq_sum_of_fintype]
      rw [Finset.mul_sum,map_sum,Finset.sum_comm (f := fun u i => t.val i * (m u).val i j)]
      exact Finset.sum_congr rfl fun i _ => by
        change π (z * (algebraMap K L (t.val i) * _)) = _
        rw [mul_left_comm,← Algebra.smul_def,map_smul,hm,smul_eq_mul,Finset.mul_sum]
    rw [eq, WithBot.coe_add]
    exact F.sum_le b.on_full _ _ (fun u _ => hb u)

/-! ## Powers -/

def monomial (S : Finset L) (n : ℕ) (e : S → Fin (n+1)) :=
  ∏ x : S, (x : L) ^ (e x : ℕ)

def powers (S : Finset L) (n : ℕ) :=
  Finset.univ.image (monomial S n)

lemma powers_card (S : Finset L) (n : ℕ) : (powers S n).card ≤ (n+1)^S.card := by
  unfold powers
  refine Finset.card_image_le.trans ?_
  simp

lemma powers_nonempty (S : Finset L) (n : ℕ) : (powers S n).Nonempty :=
  Finset.univ_nonempty.image _

lemma powers_mul (S : Finset L) (n : ℕ) (x) (hx : x ∈ powers S n)
    (y) (hy : y ∈ S) : x*y ∈ powers S (n+1) := by
  obtain ⟨e,_,rfl⟩ := Finset.mem_image.mp hx
  let z : S := ⟨y,hy⟩
  apply Finset.mem_image.mpr
  refine ⟨fun i => ⟨e i + (if i=z then 1 else 0), by split <;> omega⟩,Finset.mem_univ _, ?_⟩
  simp only [monomial, pow_add, Finset.prod_mul_distrib]
  rw [Finset.prod_eq_single z (f := fun x : S => (x : L) ^ (if x=z then 1 else (0 : ℕ)))]
  · simp [z]
  · intro i _ ne; simp [ne]
  · simp

lemma Tree.pow {t : Ten P K} (w : Tree F l S c t.toBox (send L t).val r)
    (ht : t.NZ) (n : ℕ) :
    ∃ u : Ten P K, u.NZ ∧ F.real u = n * F.real t ∧
      Tree F l (powers S n) c u.toBox (send L u).val (n*r) := by
  induction n with
  | zero =>
    let u : Ten P K := 1
    have ha : Alphabet (powers S 0) (Ker.id u.toBox L) := by
      have e : 1 ∈ powers S 0 :=
        Finset.mem_image.mpr ⟨0,Finset.mem_univ _,by simp [monomial]⟩
      refine ⟨fun _ _ _ => 1, fun _ _ _ => e, by simp, fun i j => ?_⟩
      have eq : i = j := Subsingleton.elim (α:=Unit) _ _
      simp [Ker.id, Ker.delta_val, eq]
    refine ⟨u,by simp [u],by
      apply WithBot.coe_injective
      rw [F.coe_real (by simp [u])]
      simp [u],?_⟩
    simpa using (Tree.leaf (F:=F) (c:=c) (r:=0) u 1 ha (l.allows_id _) (by simp [u]))
  | succ n ih =>
    obtain ⟨u,hu,he,h⟩ := ih
    rw [Nat.cast_succ, add_mul, add_mul, one_mul, one_mul]
    refine ⟨u*t,hu.mul ht,by rw [F.real_mul hu ht, he],?_⟩
    have e : (send L (u*t)).val = fun i =>
        (send L u).val i.1 * (send L t).val i.2 := funext fun _ => map_mul ..
    rw [e]
    exact h.prod w (powers_mul S n)

omit [Fintype P] in
lemma retract (h : Compatible F l) (hF : F.Triv) :
    ∃ π : L →ₗ[K] K, (∀ x, π (algebraMap K L x) = x) ∧ ∀ y, l y < 0 → π y = 0 := by
  let N : Submodule K L := {
    carrier := {x | l x < 0}
    zero_mem' := by simp
    add_mem' := fun hx hy => lt_of_le_of_lt (l.map_add_le_max ..) (max_lt hx hy)
    smul_mem' := by
      intro k x hx
      by_cases hk : k = 0
      · simp [hk]
      show l (k • x) < 0
      rwa [Algebra.smul_def,l.map_mul,h,hF,LogVal.trivial_of_ne hk, zero_add] }
  let f := N.mkQ.comp (Algebra.linearMap K L)
  have hf : f.ker = ⊥ := by
    rw [LinearMap.ker_eq_bot']
    intro x hx
    have hn : l (algebraMap K L x) < 0 := (Submodule.Quotient.mk_eq_zero N).mp hx
    by_contra ne
    rw [h,hF,LogVal.trivial_of_ne ne] at hn
    exact lt_irrefl _ hn
  obtain ⟨g,hg⟩ := f.exists_leftInverse_of_injective hf
  refine ⟨g.comp N.mkQ, fun x => LinearMap.congr_fun hg x, fun y hy => ?_⟩
  have hz : N.mkQ y = 0 := (Submodule.Quotient.mk_eq_zero N).mpr hy
  simp only [LinearMap.comp_apply,hz,map_zero]

private lemma remove_loss {x C : ℝ}
    (h : ∀ n : ℕ, n*x ≤ C * Real.log (n+1)) : x ≤ 0 := by
  have ht : Tendsto (fun n : ℕ => (n:ℝ)+1) atTop atTop :=
    tendsto_atTop_mono (fun _ => le_add_of_nonneg_right zero_le_one) tendsto_natCast_atTop_atTop
  have hl : Tendsto (fun n : ℕ => Real.log (n+1) / (n+1)) atTop (𝓝 0) :=
    Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp ht
  rw [← mul_zero C, ← add_zero (C*0)]
  refine ge_of_tendsto' ((hl.const_mul C).add (ht.const_div_atTop x)) (fun n => ?_)
  rw [← mul_div_assoc, ← add_div, le_div_iff₀ (by positivity)]
  linarith [h n]

lemma safe [Nonempty P] (h : Compatible F l) (hF : F.Triv) (hc : Allowance F c) :
    Safe h c := by
  intro t r w
  by_cases ht : t.NZ; swap
  · rw [(F.eq_bot_iff _).mpr ht]; exact bot_le
  obtain ⟨S,hS⟩ := (tree w).exists
  obtain ⟨π,hπ,hzero⟩ := retract h hF
  rw [← F.coe_real ht, WithBot.coe_le_coe, ← sub_nonpos]
  refine remove_loss (C:=F.width (full P) * Fintype.card P * S.card) (fun n => ?_)
  obtain ⟨u,hu,he,hw⟩ := hS.pow ht n
  have g := project hw hF hc π hzero
  rw [show π ∘ (send L u).val = u.val from funext (fun _ => hπ _),
    show u.tensor u.val = u from rfl, ← F.coe_real hu, he, WithBot.coe_le_coe,
    Finset.card_univ,Fintype.card_fun,Fintype.card_coe,Nat.cast_pow,Real.log_pow] at g
  rw [mul_sub, sub_le_iff_le_add', mul_assoc _ (S.card : ℝ), ← Real.log_pow, mul_assoc]
  have := F.width_nonneg (full P)
  refine g.trans ?_
  gcongr
  · exact_mod_cast (powers_nonempty S n).card_pos
  · exact_mod_cast powers_card S n

end ColdExt

/-- Extend a trivially-valued tensor functional to an arbitrary
valued field extension. -/
public theorem TF.Triv.extend (hF : F.Triv) (l : LogVal L)
    (hl : ∀ x : K, l (algebraMap K L x) = F.logVal x) :
    ∃ G : TF P L, G.logVal = l ∧ G.pullCoeff (algebraMap K L) = F := by
  apply Envelope.extend_coeff_finite
  intro Q _ f
  have h : Compatible (F.pull f) l := hl
  obtain ⟨c,hc⟩ := exists_allowance (F.pull f)
  refine Safe.extend (h:=h) ?_ hc.nonneg
  let := Fintype.ofFinite Q
  cases isEmpty_or_nonempty Q
  · intro t r w
    have e (i) : (F.pull f).logVal (t.val i) ≤ (r : WithBot ℝ) :=
      (h _).symm.trans_le ((base h).entry_le hc.nonneg w i)
    simpa using (F.pull f).entry_bound t (s := ∅) (fun p => isEmptyElim p) e
  · exact ColdExt.safe h hF hc

open HahnSeries

private def flip : WithTop ℝ → WithBot ℝ
  | ⊤ => ⊥
  | (x : ℝ) => ↑(-x)

private lemma anti : Antitone flip := by
  intro x y; induction x <;> induction y <;> simp [flip]

private def hahn (K : Type) [Field K] : LogVal (HahnSeries ℝ K) where
  toFun x := flip x.orderTop
  map_zero := by rw [orderTop_zero]; rfl
  map_one := by
    rw [orderTop_one]
    change (↑(- (0 : ℝ)) : WithBot ℝ) = _
    simp
  map_mul x y := by
    rw [orderTop_mul]
    induction x.orderTop <;> induction y.orderTop <;>
      simp [← WithTop.coe_add, flip]; exact add_comm ..
  map_add_le_max x y :=
    (anti min_orderTop_le_orderTop_add).trans_eq (anti.map_min ..)

/-- Fixed extension field and surjective valuation over trivial base. -/
public theorem exists_cold_extension (K : Type) [Field K] :
    ∃ (L : Type) (_ : Field L) (_ : Algebra K L) (l : LogVal L),
      (∀ x : K, l (algebraMap K L x) = LogVal.trivial K x) ∧
      ∀ r : ℝ, ∃ x, l x = ↑r := by
  refine ⟨_, inferInstance, inferInstance, hahn K, fun x => ?_, fun r => ?_⟩
  · by_cases hx : x = 0
    · simp [hx]
    rw [LogVal.trivial_of_ne hx]
    change flip _ = _
    rw [← C_eq_algebraMap, C_apply, orderTop_single hx]
    change (↑(- (0 : ℝ)) : WithBot ℝ) = _
    simp
  · refine ⟨single (-r) 1, ?_⟩
    change flip _ = _
    rw [orderTop_single one_ne_zero]
    change (↑(- -r) : WithBot ℝ) = _
    rw [neg_neg]

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat
