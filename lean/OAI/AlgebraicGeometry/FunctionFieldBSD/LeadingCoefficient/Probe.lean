module
public import OAI.AlgebraicGeometry.FunctionFieldBSD.LeadingCoefficient.Primary
public import Mathlib.Data.ZMod.Basic

/-!
# A singular perturbation lemma at finite level

The key calculation detecting ℓ-adic leading units via constants Bockstein.
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.FunctionFieldBSD.Index

open Function AddCommGroup

variable {ℓ m : ℕ} [Fact ℓ.Prime]
    {A E G : Type*} [AddCommGroup A] [AddCommGroup E] [AddCommGroup G]

/-- A Bockstein β detecting divisibility when probing a longer-level group G.
A is its reduction (identified with the ℓ^m torsion of G). -/
structure Probes (ℓ m : ℕ) (ι : A →+ G) (β : A →+ E) : Prop where
  primary : ∀ x : G, x ∈ primaryComponent G ℓ
  inj : Injective ι
  range : ∀ x, ℓ^m • x = 0 ↔ ∃ a, ι a = x
  kernel : ∀ a, β a = 0 ↔ ∃ x, ℓ^m • x = ι a


private lemma high_multiple {I : Type*} (x : I → ZMod (ℓ^m))
    {t : ℕ} (ht : t ≤ m) (h : ℓ^t • x = 0) : ∃ y, ℓ^(m-t) • y = x := by
  have hi (i) : ∃ z : ZMod (ℓ^m), ℓ^(m-t) • z = x i := by
    obtain ⟨a,e⟩ := ZMod.intCast_surjective (x i)
    have hx : ℓ^t • x i = 0 := congrFun h i
    have hz : (ℓ^m : ℤ) ∣ ℓ^t * a := by
      rw [← Nat.cast_pow, ← ZMod.intCast_zmod_eq_zero_iff_dvd]
      push_cast
      simpa only [← e, nsmul_eq_mul,Nat.cast_pow] using hx
    obtain ⟨b,hb⟩ := hz
    have : a = ℓ^(m-t) * b := by
      apply mul_left_cancel₀ (pow_ne_zero t (Int.natCast_ne_zero.mpr (Fact.out : ℓ.Prime).ne_zero))
      rw [hb, ← mul_assoc, ← pow_add, Nat.add_sub_of_le ht]
    exact ⟨b, by rw [← e,this,nsmul_eq_mul]; push_cast; rfl⟩
  choose z hz using hi
  exact ⟨z, funext hz⟩

/-- Evaluation with small kernel is injective on sufficiently divisible multiples. -/
private lemma detect {I : Type*} (ev : E →+ (I → ZMod (ℓ^m))) (surj : Surjective ev)
    {t : ℕ} (ht : t ≤ m) (ker : ∀ x, ev x = 0 → ℓ^t • x = 0)
    (kill : ∀ x : E, ℓ^m • x = 0) (x : E) (hx : ev (ℓ^t • x) = 0) :
    ℓ^t • x = 0 := by
  rw [map_nsmul] at hx
  obtain ⟨y,e⟩ := high_multiple (ev x) ht hx
  obtain ⟨z,rfl⟩ := surj y
  have h := ker (x - ℓ^(m-t) • z) (by rw [map_sub,map_nsmul,e,sub_self])
  rwa [smul_sub,← mul_smul,← pow_add, Nat.add_sub_of_le ht, kill, sub_zero] at h


theorem Probes.length {I : Type*} [Finite I] [Finite G]
    {ι : A →+ G} {β : A →+ E} (h : Probes ℓ m ι β)
    (k : (I → ZMod (ℓ^m)) →+ A) (ev : E →+ (I → ZMod (ℓ^m)))
    (kinj : Injective k) (evsur : Surjective ev) (ekill : ∀ x : E, ℓ^m • x = 0)
    {t : ℕ} (ht : 4*t < m)
    (kbig : ∀ a, ℓ^t • a ∈ k.range)
    (evsmall : ∀ x, ev x = 0 → ℓ^t • x = 0)
    (M : (I → ZMod (ℓ^m)) →+ (I → ZMod (ℓ^m)))
    (trace : ∀ x, ev (β (k x)) = M x)
    (small : len ℓ M.ker ≤ t) :
    len ℓ G = len ℓ A + len ℓ M.ker := by
  -- First show ker β is small.
  have Mkill x (hx : M x = 0) : ℓ^t • x = 0 :=
    congrArg Subtype.val (kill_len small (x := ⟨x,hx⟩) ⟨m,Subtype.ext
      (show ℓ^m • x = 0 from ZModModule.char_nsmul_eq_zero _ _)⟩)
  have βkill a (ha : β a = 0) : ℓ^(t+t) • a = 0 := by
    obtain ⟨x,e⟩ := kbig a
    have : M x = 0 := by rw [← trace,e,map_nsmul,ha,smul_zero,map_zero]
    rw [pow_add,mul_smul,← e,← map_nsmul,Mkill _ this,map_zero]
  -- Thus all of G is killed by ℓ^(m+2t), via strict improvement on ℓ^(m+m).
  have kill (x : G) : ℓ^(t+t+m) • x = 0 := by
    refine kill_stop (show t+t+m < m+m by omega) ?_ (h.primary _)
    intro y hy
    rw [pow_add,mul_smul] at hy
    obtain ⟨a,e⟩ := (h.range _).mp hy
    have : β a = 0 := (h.kernel a).mpr ⟨y,e.symm⟩
    rw [pow_add,mul_smul,← e,← map_nsmul,βkill _ this,map_zero]
  let kp := ι.comp (k.comp M.ker.subtype)
  have eq : kp.range = ((ℓ^m) • AddMonoidHom.id G).range := by
    ext
    constructor
    · -- inclusion: M-kernel killed by β via high divisibility
      rintro ⟨⟨x,hx⟩,rfl⟩
      change ∃ y, ℓ^m • y = ι (k x)
      apply (h.kernel _).mp
      have high := kill_mono (show t ≤ m-t by omega) (Mkill x hx)
      obtain ⟨y,e⟩ := high_multiple x (Nat.sub_le ..) high
      rw [Nat.sub_sub_self (by omega)] at e
      have mx : ev (β (k x)) = 0 := (trace x).trans hx
      rw [← e,map_nsmul,map_nsmul] at mx ⊢
      exact detect ev evsur (by omega) evsmall ekill _ mx
    · -- conversely every ℓ^m multiple lies in k-image and is β-killed
      rintro ⟨y,rfl⟩
      have mid : ℓ^m • ℓ^(m-t) • y = 0 := by
        rw [← mul_smul,← pow_add]
        exact kill_mono (by omega) (kill y)
      obtain ⟨a,e⟩ := (h.range _).mp mid
      obtain ⟨x,ex⟩ := kbig a
      have eq : ι (k x) = ℓ^m • y := by
        rw [ex,map_nsmul,e,← mul_smul,← pow_add,Nat.add_sub_of_le (by omega)]
      have : β (k x) = 0 := (h.kernel _).mpr ⟨y,eq.symm⟩
      have mx : M x = 0 := by rw [← trace,this,map_zero]
      exact ⟨⟨x,mx⟩,eq⟩
  have kin : Injective kp := h.inj.comp (kinj.comp M.ker.subtype_injective)
  have ex : Exact ι ((ℓ^m) • AddMonoidHom.id G) := h.range
  rw [len_exact ℓ ex,len_range_inj ℓ h.inj]
  change _ +len ℓ ((ℓ^m) • AddMonoidHom.id G).range = _
  rw [← eq]
  exact congrArg (_ + ·) (len_range_inj ℓ kin)


/-- Recover a finite ℓ-primary group length from a reduction smaller than the
precision. -/
theorem length_reduction [Finite G]
    (gp : ∀ x : G, x ∈ primaryComponent G ℓ)
    (f : G →+ A) (hf : Surjective f)
    (red : Exact ((ℓ^m) • AddMonoidHom.id G) f)
    (small : len ℓ A < m) : len ℓ G = len ℓ A := by
  let g := (ℓ^m) • AddMonoidHom.id G
  have eq : len ℓ A = len ℓ g.ker := by
    have e := len_exact ℓ red
    rw [len_range_surj ℓ hf] at e
    change _ = len ℓ g.range + _ at e
    have := len_ker_add_range ℓ g
    omega
  have ht : len ℓ g.ker ≤ m-1 := by omega
  have hz (x : G) (hx : ℓ^m • x = 0) : ℓ^(m-1) • x = 0 :=
    congrArg Subtype.val (kill_len (ℓ := ℓ) (n := m-1) (by omega) (x := (⟨x,hx⟩ : g.ker))
      ⟨m,Subtype.ext hx⟩)
  have : Surjective g.ker.subtype := by
    have := len_nonneg ℓ A
    exact fun x => ⟨⟨x,kill_mono (Nat.sub_le ..)
      (kill_stop (by omega) hz (gp x))⟩,rfl⟩
  exact (len_bijective ℓ ⟨g.ker.subtype_injective,this⟩).symm.trans eq.symm

end OAI.AlgebraicGeometry.FunctionFieldBSD.Index
