module
public import OAI.NumberTheory.BSD.RADCOM.C03.Lit.Bill
public import OAI.NumberTheory.RankCircuits.Place.Height
import OAI.NumberTheory.RankCircuits.Place.Product
import OAI.NumberTheory.ShaFiniteness.Green.Embeddings

/-! # Bills over places of a number field; principal bills -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM

open Filter OAI.NumberTheory.RankCircuits
open scoped BigOperators

variable {r : RP} {F : NF}

namespace RCPlace

variable {K : Type*} [Field K]

def rp : Place K → RP
  | .arch _ => none
  | .fin v => some v.1

/-- Keep the prime and embedding explicit when comparing the two absolute values. -/
def finiteAV (p : Nat.Primes) (σ : FinEmb K p) : AV K (some p) :=
  Emb.av σ

lemma finiteAV_abs (p : Nat.Primes) (σ : FinEmb K p) :
    (finiteAV p σ).abs = (Place.fin ⟨p, σ⟩).abs := by
  ext x
  exact (Emb.abs_av (r := some p) σ x).trans (Place.fin_abs ⟨p, σ⟩ x).symm

def av : (v : Place K) → AV K (rp v)
  | .arch σ => Emb.av (r := none) σ
  | .fin w => finiteAV w.1 w.2

lemma abs_av (v : Place K) : (av v).abs = v.abs := by
  match v with
  | .arch σ => rfl
  | .fin ⟨p, σ⟩ => exact finiteAV_abs p σ

lemma forall_av (P : ∀ {r : RP}, AV K r → Prop) :
    (∀ v, P (av v)) ↔ ∀ ⦃r⦄ (v : AV K r), P v := by
  refine ⟨fun h r v => ?_, fun h _ => h _⟩
  obtain ⟨σ,rfl⟩ := Emb.av_surjective v
  cases r with
  | none => exact h (.arch σ)
  | some p => exact h (.fin ⟨p,σ⟩)

end RCPlace

lemma RP.cofinite_iff {P : RP → Prop} :
    (∀ᶠ r in cofinite, P r) ↔ ∀ᶠ p in cofinite, P (some p) := by
  refine ⟨(show Function.Injective some from fun _ _ => Option.some.inj).tendsto_cofinite.eventually, ?_⟩
  rw [eventually_cofinite, eventually_cofinite]
  exact fun h => ((h.image some).insert none).subset (by rintro (_|p) hp <;> simp_all)

namespace RCPlace

lemma cofinite_av {K : Type*} [Field K] [NumberField K] (P : ∀ {r : RP}, AV K r → Prop) :
    (∀ᶠ v in cofinite, P (av v)) ↔ ∀ᶠ r in cofinite, ∀ v : AV K r, P v := by
  rw [cofinite_place, cofinite_finPlace, RP.cofinite_iff]
  refine ⟨fun h => h.mono fun p hp v => ?_, fun h => h.mono fun _ hp _ => hp _⟩
  obtain ⟨σ,rfl⟩ := Emb.av_surjective v
  exact hp σ

def extend (v : Place F) : Abs (rp v) := (av v).lift

@[simp] lemma restr_extend (v : Place F) : (extend v).restr F = av v :=
  AV.restr_lift _

@[simp] lemma abs_extend (v : Place F) (x : F) : (extend v).abs x = v.abs x := by
  rw [← AV.abs_restr, restr_extend, abs_av]

end RCPlace

namespace Bill
open RCPlace

variable {a : Bill}

lemma cofinite_extend (a : Bill) (F : NF) :
    ∀ᶠ (v : Place F) in Filter.cofinite, a (extend v) = 0 :=
  (cofinite_av (fun {r} (s : Sector F r) => a s.lift = 0)).mpr
    (a.cofinite.mono fun _ h s => h s.lift)

lemma finite_exc (a : Bill) :
    ∃ s : Finset Nat.Primes, ∀ p ∉ s, ∀ v : Abs (some p), a v = 0 := by
  have h := eventually_cofinite.mp (RP.cofinite_iff.mp a.cofinite)
  exact ⟨h.toFinset, by simp⟩

lemma Over.localDeg_eq_expect (ha : a.Over F) (r : RP) :
    a.localDeg r = 𝔼 σ : Emb F r, a σ.av.lift :=
  (ha.localDeg_eq r).trans (AV.sum_weight_mul (fun s : Sector F r => a s.lift))

lemma Over.deg_eq_psum (ha : a.Over F) :
    a.deg = psum (fun v : Place F => a (extend v)) := by
  obtain ⟨s,h⟩ := a.finite_exc
  rw [OAI.NumberTheory.ShaFiniteness.psum_expect s (fun p hp _ => h p hp _), deg,
    tsum_eq_sum (s := Finset.insertNone s), Finset.sum_insertNone]
  · simp_rw [ha.localDeg_eq_expect]
    rfl
  · rintro (_|p) hp
    · simp at hp
    exact localDeg_const (h p (by simpa using hp))

open Real

lemma cofinite_log_abs (x : KB) :
    ∀ᶠ r in Filter.cofinite, ∀ v : Abs r, log (v.abs x) = 0 := by
  obtain ⟨F,hx⟩ := NF.exists_mem x
  let y : F := ⟨x,hx⟩
  have h : ∀ᶠ r in Filter.cofinite, ∀ s : Sector F r, log (s.abs y) = 0 :=
    (cofinite_av (fun {r} (s : Sector F r) => log (s.abs y) = 0)).mp
      (by simpa only [abs_av] using cofinite_log y)
  exact h.mono fun _ hr v => hr (v.restr F)

/-- Principal bill of log absolute values, extending by zero at the element zero. -/
def principal (x : KB) : Bill where
  fn _ v := log (v.abs x)
  cofinite := cofinite_log_abs x
  field := by
    obtain ⟨F,hx⟩ := NF.exists_mem x
    exact ⟨F, fun _ _ _ h => congrArg log (AV.restr_eq_iff.mp h x hx)⟩

@[simp] lemma principal_apply (x : KB) (v : Abs r) : principal x v = log (v.abs x) := rfl

variable {x y : KB}

lemma over_principal (hx : x ∈ F) : (principal x).Over F :=
  fun _ _ _ h => congrArg log (AV.restr_eq_iff.mp h x hx)

@[simp] lemma principal_zero : principal 0 = 0 := by ext; simp
@[simp] lemma principal_one : principal 1 = 0 := by ext; simp
@[simp] lemma principal_inv (x : KB) : principal x⁻¹ = -principal x := by ext; simp

lemma principal_mul (hx : x ≠ 0) (hy : y ≠ 0) : principal (x*y) = principal x + principal y := by
  ext r v
  rw [principal_apply, map_mul, log_mul (v.abs.pos hx).ne' (v.abs.pos hy).ne']
  rfl

@[simp] lemma deg_principal (x : KB) : (principal x).deg = 0 := by
  obtain ⟨F,hx⟩ := NF.exists_mem x
  rw [(over_principal hx).deg_eq_psum]
  let y : F := ⟨x,hx⟩
  change psum (fun v : Place F => principal y (extend v)) = 0
  simpa using psum_log y

end Bill

lemma AV.rp_eq_some {K : Type*} [Field K] (v : AV K r) (p : Nat.Primes) :
    r = some p ↔ v.abs (p.val : K) < 1 := by
  obtain ⟨σ,rfl⟩ := Emb.av_surjective v
  rw [Emb.abs_av, map_natCast]
  cases r with
  | none =>
    have : (1 : ℝ) < p.val := by exact_mod_cast p.prop.one_lt
    simp [this.not_gt]
  | some q =>
    rw [cp_norm_nat_lt]
    simp [Nat.prime_dvd_prime_iff_eq q.prop p.prop]
    exact Subtype.ext_iff

lemma AV.rp_eq {K : Type*} [Field K] {q : RP} {v : AV K r} {w : AV K q}
    (h : v.abs = w.abs) : r = q := by
  have e (p : Nat.Primes) : r = some p ↔ q = some p := by
    rw [v.rp_eq_some, w.rp_eq_some, h]
  cases r with
  | some p => exact ((e p).mp rfl).symm
  | none => cases q; rfl; exact (e _).mpr rfl

lemma AV.congr {K : Type*} [Field K] {q : RP} {v : AV K r} {w : AV K q}
    {α : Sort*} (f : ∀ {r}, AV K r → α) (h : v.abs = w.abs) : f v = f w := by
  obtain rfl := AV.rp_eq h
  rw [AV.abs_injective h]

lemma RCPlace.extend_congr {α : Sort*} (f : ∀ {r}, Abs r → α)
    {v w : Place F} (h : v.abs = w.abs) :
    f (extend v) = f (extend w) :=
  AV.congr (v := av v) (w := av w) (fun s => f s.lift) (by simpa only [abs_av])

end OAI.NumberTheory.BSD.RADCOM
