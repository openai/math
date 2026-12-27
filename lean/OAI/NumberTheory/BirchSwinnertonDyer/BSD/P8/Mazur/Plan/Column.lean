module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.Mazur.Plan.Ledger
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.Mazur.Samples

/-!
# Coleman maps

Under the generation hypothesis `Plan.Filled`, the ledgers are exactly those obtained by applying forms to the conjugate samples.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.Mazur.Plan

open BSDSpec.Mazur BSDSpec.Kato
open Nat (Primes)
open Common P6
open scoped PowerSeries.WithPiTopology

variable {p : Primes}
variable (s : Plan p)

abbrev collect := pile (s.a : K p) (-1)
abbrev note := sample (s.a : K p) (-1)

/-- Exact integral generation in the supersingular case. -/
def Filled (t : Basin p) : Prop := s.collect = t.floor

lemma Dn_mem (n : ℕ) : s.Dn n ∈ level p n :=
  raw_mem _ _ n

lemma coheres_iff (f : Ledger p) :
    s.Coheres f ↔ Compatible (s.a : K p) (-1) (fun n b => (f n b : K p)) := by
  have inj : Function.Injective (algebraMap (Z p) (K p)) := fun _ _ => Subtype.ext
  have first : (∑ c, f 1 c = (s.a - 2) * f 0 1) ↔
      ∑ c, (f 1 c : K p) = (s.a + -1 - 1 : K p) • (f 0 1 : K p) := by
    rw [show (s.a + -1 - 1 : K p) = s.a - 2 by ring, smul_eq_mul]
    rw [← inj.eq_iff, map_sum, map_mul, map_sub, map_intCast, map_ofNat]
    rfl
  have next (n : ℕ) (b : Deck p (n+1)) :
      (∑ c with drop (n+1) c = b, f (n+1+1) c = s.a * f (n+1) b - f n (drop n b)) ↔
      ∑ c with drop (n+1) c = b, (f (n+1+1) c : K p) =
        (s.a : K p) • (f (n+1) b : K p) + (-1 : K p) • (f n (drop n b) : K p) := by
    rw [smul_eq_mul, smul_eq_mul, neg_one_mul, ← sub_eq_add_neg]
    rw [← inj.eq_iff, map_sum, map_sub, map_mul, map_intCast]
    rfl
  exact ⟨fun h => ⟨first.mp h.first,fun n b => (next n b).mp (h.next n b)⟩,
    fun h => ⟨first.mpr h.first,fun n b => (next n b).mpr (h.next n b)⟩⟩

namespace Filled
variable {s} {t : Basin p} (h : s.Filled t)

include h in
lemma integral (ℓ : t.Ch) (n : ℕ) (b : Deck p n) :
    Whole (t.read ℓ (s.note n b)) :=
  t.read_whole ℓ (h ▸ sample_pile _ _ n b)

def record (ℓ : t.Ch) : Ledger p :=
  fun n b => (h.integral ℓ n b).choose

lemma record_val (ℓ : t.Ch) (n : ℕ) (b : Deck p n) :
    (h.record ℓ n b : K p) = t.read ℓ (s.note n b) :=
  (h.integral ℓ n b).choose_spec

lemma coheres (ℓ : t.Ch) : s.Coheres (h.record ℓ) := by
  rw [coheres_iff]
  simp_rw [record_val]
  exact (compatible_sample s.denom_ne).map (t.read ℓ)

lemma onto {f : Ledger p} (hf : s.Coheres f) :
    ∃ ℓ, h.record ℓ = f := by
  obtain ⟨g,hg⟩ := ((s.coheres_iff f).mp hf).takes s.denom_ne
  have wh : ∀ x ∈ t.floor, Whole (g x) := by
    rw [← h]
    exact sample_whole fun n b => ⟨f n b,(hg n b).symm⟩
  obtain ⟨ℓ,rfl⟩ := t.read_onto g wh
  exact ⟨ℓ,funext fun n => funext fun b =>
    Subtype.ext ((h.record_val ℓ n b).trans (hg n b))⟩

def line (ℓ : t.Ch) : Lines p :=
  (s.exists_prints (h.coheres ℓ)).choose

lemma prints (ℓ : t.Ch) : s.Prints (h.record ℓ) (h.line ℓ) :=
  (s.exists_prints (h.coheres ℓ)).choose_spec

lemma line_add (ℓ e : t.Ch) : h.line (ℓ+e) = h.line ℓ + h.line e := by
  refine s.lines_ext fun n b => ?_
  rw [map_add, map_add, (h.prints _ n).1, (h.prints _ n).1, (h.prints _ n).1]
  apply Subtype.ext
  change (h.record (ℓ+e) _ b : K p) = (h.record ℓ _ b : K p) + h.record e _ b
  rw [record_val,record_val,record_val,map_add]
  rfl

lemma line_winds (a : A p) (ℓ : t.Ch) :
    h.line (dualWinds t.path a ℓ) = lab a • h.line ℓ := by
  refine s.lines_ext fun n b => ?_
  rw [map_smul, smul_eq_mul, mass_lab_mul, (h.prints _ n).1, (h.prints _ n).1]
  apply Subtype.ext
  rw [record_val,record_val,t.read_dual,note, sample_spin, div_eq_mul_inv,
    mul_comm b]

def col (i : Fin 2) : t.Ch →ₗ[Λ p] Ω p :=
  let f : t.Ch →+ Ω p :=
    AddMonoidHom.mk' (fun ℓ => h.line ℓ i) (fun ℓ e => congrFun (h.line_add ℓ e) i)
  { f with
    map_smul' := send_Ω t f (fun a ℓ => congrFun (h.line_winds a ℓ) i) }

lemma col_winds (i : Fin 2) (a : A p) (ℓ : t.Ch) :
    h.col i (dualWinds t.path a ℓ) = lab a * h.col i ℓ :=
  congrFun (h.line_winds a ℓ) i

def branch (k : ℕ) (ℓ : t.Ch) : Row p := crop k (h.line ℓ)

lemma branch_eq (k : ℕ) (ℓ : t.Ch) (i : Fin 2) :
    h.branch k ℓ i = cut k (h.col i ℓ) := rfl

lemma branch_test (k : ℕ) (ℓ : t.Ch) : s.Test k (h.branch k ℓ) :=
  s.test_crop k _ (s.prints_links (h.coheres ℓ) _ (h.prints ℓ))

lemma exists_branch (k : ℕ) {y : Row p} (hy : s.Test k y) :
    ∃ ℓ, h.branch k ℓ = y := by
  obtain ⟨u,hu,rfl⟩ := s.crop_exists k y hy
  obtain ⟨f,hf,he⟩ := s.from_links _ hu
  obtain ⟨ℓ,rfl⟩ := h.onto hf
  rw [← s.unique (h.prints ℓ) he]
  exact ⟨ℓ,rfl⟩

lemma moment (k : ℕ) (ℓ : t.Ch) :
    s.Pass k (mom (dial p) (j p) (t.read ℓ)) (h.branch k ℓ) := by
  rw [pass_iff,branch]
  intro n χ ev he
  rw [← (s.crop_vw _ _ _).1, ← (s.crop_vw _ _ _).2,
    tests_mass _ _ _ _ he, tests_mass _ _ _ _ he]
  simp only [(h.prints ℓ n).1, (h.prints ℓ n).2, record_val, mom]
  refine ⟨rfl, Finset.sum_congr rfl (fun b _ => ?_)⟩
  rw [← seat_drop_inv _ _ (s.Dn_mem n)]
  rfl

lemma moment_iff (k : ℕ) (ℓ : t.Ch) (y : Row p) :
    s.Pass k (mom (dial p) (j p) (t.read ℓ)) y ↔ y = h.branch k ℓ :=
  ⟨fun e => s.pass_unique e (h.moment k ℓ), fun e => e.symm ▸ h.moment k ℓ⟩

section interp
variable {E : WeierstrassCurve ℚ} {log : Log E p}
    (hl : ∀ y, y ∈ t.floor ↔ ∃ x, log x = y)
include hl

lemma onLogs (ℓ : t.Ch) : OnLogs log (t.read ℓ) :=
  fun x => t.read_whole ℓ ((hl _).mpr ⟨x,rfl⟩)

lemma read_of {f : Forms p} (hf : OnLogs log f) : ∃ ℓ, t.read ℓ = f := by
  refine t.read_onto f (fun y hy => ?_)
  obtain ⟨x,rfl⟩ := (hl y).mp hy
  exact hf x

include h in
theorem coleman : Coleman (dial p) log (j p) (eta p) s.a s.g := by
  intro k
  constructor
  · intro f hf
    obtain ⟨ℓ,rfl⟩ := read_of hl hf
    exact ⟨_, h.moment k ℓ, fun y => (h.moment_iff k ℓ y).mp⟩
  · intro y
    constructor
    · intro hy
      obtain ⟨ℓ,rfl⟩ := h.exists_branch k hy
      exact ⟨_,onLogs hl ℓ,h.moment k ℓ⟩
    · rintro ⟨f,hf,hy⟩
      obtain ⟨ℓ,rfl⟩ := read_of hl hf
      rw [(h.moment_iff k ℓ y).mp hy]
      exact h.branch_test k ℓ

end interp

/-! ### Selmer condition -/

/-- Annihilator of the sign kernel. -/
def allow (i : Fin 2) : Submodule (Λ p) t.Xi where
  carrier := {x | ∀ ℓ, h.col i ℓ = 0 → ℓ x = 0}
  zero_mem' := fun _ _ => map_zero _
  add_mem' hx hy ℓ he := by rw [map_add,hx ℓ he,hy ℓ he,add_zero]
  smul_mem' c _ hx ℓ he := hx (c • ℓ) (by rw [map_smul,he,smul_zero])

lemma stable (i : Fin 2) (a : A p) (x : t.Xi) (hx : x ∈ h.allow i) :
    t.path a x ∈ h.allow i :=
  fun ℓ he => hx (dualWinds t.path a ℓ) (by rw [h.col_winds,he,mul_zero])

lemma kernel_iff (ℓ : t.Ch) (i : Fin 2) :
    (∀ k, ∃ y, s.Pass k (mom (dial p) (j p) (t.read ℓ)) y ∧ y i = 0) ↔
      h.col i ℓ = 0 := by
  simp only [h.moment_iff, exists_eq_left, branch_eq]
  constructor
  · exact fun e => cut_ext fun k => by rw [e,map_zero]
  · exact fun e k => by rw [e,map_zero]

lemma win_iff {E : WeierstrassCurve ℚ} {log : Log E p}
    (hl : ∀ y, y ∈ t.floor ↔ ∃ x, log x = y) (i : Fin 2) (y : Sky p) :
    Win (dial p) log (j p) (eta p) s.a s.g i y ↔ t.ask y ∈ h.allow i := by
  constructor
  · intro win ℓ he
    exact (t.read_whole_iff _ _).mp
      (win _ (onLogs hl ℓ) ((h.kernel_iff ℓ i).mpr he))
  · intro hy f hf hk
    obtain ⟨ℓ,rfl⟩ := read_of hl hf
    exact (t.read_whole_iff _ _).mpr (hy ℓ ((h.kernel_iff ℓ i).mp hk))

lemma seen (i : Fin 2) (ℓ : t.Ch)
    (kill : ∀ x ∈ h.allow i, ℓ x = 0) : h.col i ℓ = 0 := by
  refine s.seen_kernel ?_ (AddMonoidHom.mk' h.line h.line_add)
    (fun n b r => t.ask (((p.val : K p)^r)⁻¹ • s.note (n+1) b)) ?_ i ℓ kill
  · intro x
    obtain ⟨y,rfl⟩ := t.surj x
    obtain ⟨r,hr⟩ := t.full y
    rw [isOfFinAddOrder_iff_nsmul_eq_zero]
    exact ⟨_,pow_pos p.property.pos _, by rw [← map_nsmul,(t.ask_zero _).mpr hr]⟩
  · intro e n b r
    change QModZ.padicStep r (mass _ b (s.v _ _ (h.line e))) = _
    rw [(h.prints e n).1, ← QModZ.ofPadic_step, record_val, ← t.read_val, map_smul,
      smul_eq_mul, div_eq_inv_mul]

lemma detects (i : Fin 2) (k : ℕ) (ℓ : t.Ch) (hz : h.branch k ℓ i = 0) :
    ∀ x ∈ h.allow i, ℓ (coin k t.path x) = 0 := by
  intro x hx
  apply hx (CharacterModule.dual (coin k t.path) ℓ)
  rw [send_coin t (h.col i) (h.col_winds i), ← branch_eq, hz, map_zero]

end Filled

/-! ### Trace parity -/

lemma span_parity (ha : s.a = 0) (i : Fin 2) (U : Submodule (K p) (Sky p)) :
    (∀ n, n = 0 ∨ n % 2 = i.val → ∀ b, s.note n b ∈ U) ↔
    (∀ n, n = 0 ∨ n % 2 = i.val → ∀ b, (dial p).seat n b ((dial p).ζ n) ∈ U) := by
  have zero (b) : s.note 0 b ∈ U ↔ (1 : Sky p) ∈ U := by
    rw [note, sample_zero, Algebra.algebraMap_eq_smul_one]
    exact U.smul_mem_iff (div_ne_zero (Nat.cast_ne_zero.mpr p.property.ne_zero) s.denom_ne)
  have step (n : ℕ) (b) (h : ∀ d, s.note (n-1) d ∈ U) :
      s.note (n+1) b ∈ U ↔ (dial p).seat (n+1) b⁻¹ ((dial p).ζ (n+1)) ∈ U := by
    rw [note, sample_next]
    apply U.add_mem_iff_left
    apply U.smul_mem
    apply U.add_mem
    · rw [ha,Int.cast_zero,zero_smul]; exact U.zero_mem
    · exact U.smul_mem _ (h _)
  constructor
  · intro h n hn b
    cases n with
    | zero =>
      rw [ζ_zero,map_one]
      exact (zero 1).mp (h 0 hn 1)
    | succ n =>
      rw [← inv_inv b, ← step n b⁻¹ (h _ (by omega))]
      exact h _ hn _
  · intro h n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro hn b
      cases n with
      | zero =>
        rw [zero]
        have := h 0 hn 1
        rwa [ζ_zero,map_one] at this
      | succ n =>
        rw [step n b (ih (n-1) (by omega) (by omega))]
        exact h _ hn _

def table (p : Primes) (i : Fin 2) : Submodule (K p) (Sky p) :=
  Submodule.span (K p)
    {z | ∃ n b, (n = 0 ∨ n % 2 = i.val) ∧ (dial p).seat n b ((dial p).ζ n) = z}

lemma table_le_iff (ha : s.a = 0) (i : Fin 2) (U : Submodule (K p) (Sky p)) :
    table p i ≤ U ↔ ∀ n, n = 0 ∨ n%2 = i.val → ∀ b, s.note n b ∈ U := by
  rw [span_parity s ha, table, Submodule.span_le]
  exact ⟨fun h n hn b => h ⟨n,b,hn,rfl⟩,
    by rintro h _ ⟨n,b,hn,rfl⟩; exact h n hn b⟩

lemma vanish_iff (t : Basin p) (U : Submodule (K p) (Sky p)) (ℓ : t.Ch) :
    U ≤ LinearMap.ker (t.read ℓ) ↔ QModZ.dual (t.ask.comp U.subtype.toAddMonoidHom) ℓ = 0 := by
  constructor
  · intro h
    apply DFunLike.ext
    intro x
    change ℓ (t.ask x) = 0
    rw [← t.read_val, show t.read ℓ x = 0 from h x.property,map_zero]
  · intro h x hx
    rw [LinearMap.mem_ker]
    by_contra hn
    obtain ⟨c,hc⟩ := NormedField.exists_lt_norm (K p) 1
    have := DFunLike.congr_fun h ⟨_,U.smul_mem (c / t.read ℓ x) hx⟩
    change ℓ (t.ask ((c/t.read ℓ x) • x)) = 0 at this
    rw [← t.read_val, QModZ.ofPadic_eq_zero, map_smul, smul_eq_mul, div_mul_cancel₀ _ hn] at this
    exact hc.not_ge this

namespace Filled
variable {s} {t : Basin p} (h : s.Filled t)

lemma zero_iff_table (ha : s.a = 0) (i : Fin 2) (ℓ : t.Ch) :
    h.col i ℓ = 0 ↔ table p i ≤ LinearMap.ker (t.read ℓ) := by
  change h.line ℓ i = 0 ↔ _
  rw [line_zero s (h.coheres ℓ) _ (h.prints ℓ) ha, table_le_iff s ha]
  refine forall_congr' fun n => forall_congr' fun hn => forall_congr' fun b => ?_
  rw [LinearMap.mem_ker, ← h.record_val]
  exact ⟨fun e => by rw [e]; rfl, fun e => Subtype.ext e⟩

lemma allow_iff (ha : s.a = 0) (i : Fin 2) (x : t.Xi) :
    x ∈ h.allow i ↔ ∃ z : table p i, t.ask z = x := by
  change (∀ ℓ, h.col i ℓ = 0 → ℓ x = 0) ↔
    x ∈ (t.ask.comp (table p i).subtype.toAddMonoidHom).range
  rw [QModZ.mem_range_iff]
  simp_rw [h.zero_iff_table ha, vanish_iff]
  rfl

include h in
theorem traces {E : WeierstrassCurve ℚ} {log : Log E p}
    (hl : ∀ y, y ∈ t.floor ↔ ∃ x, log x = y)
    (ha : s.a = 0) (i : Fin 2) (y : Sky p) :
    Win (dial p) log (j p) (eta p) s.a s.g i y ↔ Traces (dial p) log i y := by
  rw [h.win_iff hl, h.allow_iff ha]
  constructor
  · rintro ⟨z,hz⟩
    have he : y - z.val ∈ t.floor := by rw [← t.ask_zero,map_sub,hz,sub_self]
    obtain ⟨x,hx⟩ := (hl _).mp he
    exact ⟨x,by rw [hx,sub_sub_cancel]; exact z.property⟩
  · rintro ⟨x,hx⟩
    refine ⟨⟨_,hx⟩, ?_⟩
    change t.ask (y-log x) = _
    rw [map_sub,(t.ask_zero _).mpr ((hl _).mpr ⟨x,rfl⟩),sub_zero]

end Filled
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.Mazur.Plan
