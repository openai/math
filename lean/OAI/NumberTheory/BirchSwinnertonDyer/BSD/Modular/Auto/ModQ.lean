module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Auto.Hecke
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Auto.Vectors

/-!
# Local action at first principal level
-/

public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular

namespace Auto

open GL2 hiding smul_zero
open LocalLevel

variable {q : Nat.Primes} {V : Type*} {x : V}

/-- A lift of a matrix mod q to the local maximal compact. -/
def liftK (q : Nat.Primes) (g : GL2 (ZMod q)) : GL2 ℤ_[q] :=
  (reduceK_surjective g).choose

@[simp] theorem reduce_liftK (g : GL2 (ZMod q)) : reduceK q (liftK q g) = g :=
  (reduceK_surjective g).choose_spec

/-- A lift of a matrix mod q to the adelic group via the local maximal compact. -/
@[expose] def hereF (q : Nat.Primes) (g : GL2 (ZMod q)) : G :=
  hereK q (liftK q g)

namespace FixedAt

variable [MulAction G V] (hx : FixedAt q (ball q 1) x)

include hx

theorem hereK_eq {g h : GL2 ℤ_[q]} (he : reduceK q g = reduceK q h) :
    hereK q g • x = hereK q h • x := by
  rw [smul_eq_iff_eq_inv_smul, ← mul_smul, ← map_inv, ← map_mul, hx]
  rw [mem_ball_one, map_mul, map_inv, he, inv_mul_cancel]

theorem hereF_reduce (g : GL2 ℤ_[q]) :
    hereF q (reduceK q g) • x = hereK q g • x :=
  hx.hereK_eq (reduce_liftK _)

theorem hereF_eq {g h} (he : reduceK q h = g) :
    hereF q g • x = hereK q h • x := he ▸ hx.hereF_reduce h

theorem hereF_one : hereF q 1 • x = x := by
  rw [hx.hereF_eq (map_one _), map_one, one_smul]

theorem hereF_mul (g h : GL2 (ZMod q)) :
    hereF q (g*h) • x = hereF q g • hereF q h • x := by
  rw [← mul_smul]
  unfold hereF
  rw [← map_mul, hx.hereK_eq]
  simp

theorem hereF_inv (g : GL2 (ZMod q)) :
    hereF q g⁻¹ • x = (hereF q g)⁻¹ • x := by
  rw [← smul_eq_iff_eq_inv_smul, ← hx.hereF_mul, mul_inv_cancel, hx.hereF_one]

theorem hereF_pow (g : GL2 (ZMod q)) (n : ℕ) :
    hereF q (g ^ n) • x = hereF q g ^ n • x := by
  induction n with
  | zero => rw [pow_zero, pow_zero, one_smul, hx.hereF_one]
  | succ n ih => rw [pow_succ', hx.hereF_mul, ih, ← mul_smul, pow_succ']

theorem hereF_scalar (hc : Central x) (a : (ZMod q)ˣ) :
    hereF q (scalar a) • x = x := by
  obtain ⟨u,rfl⟩ := reduceUnit_surjective a
  rw [← reduceK_scalar, hx.hereF_reduce, hc]
  simp only [hereK, MonoidHom.comp_apply, includeK_scalar]
  exact here_scalar_mem_center _

theorem hereF_translate (g : GL2 (ZMod q)) :
    FixedAt q (ball q 1) (hereF q g • x) :=
  hx.hereK_translate (by rw [Subgroup.normalizer_eq_top]; trivial)

end FixedAt

theorem LocalLevel.ball_one_le_preimage (H : Subgroup (GL2 (ZMod q))) :
    ball q 1 ≤ preimage q H := by
  rw [LocalLevel.le_def]
  intro g hg
  change reduceK q g ∈ H
  rw [(mem_ball_one g).mp hg]
  exact H.one_mem

theorem fixedAt_preimage_iff [MulAction G V] (H : Subgroup (GL2 (ZMod q))) :
    FixedAt q (preimage q H) x ↔ FixedAt q (ball q 1) x ∧
      ∀ g ∈ H, hereF q g • x = x := by
  constructor
  · intro h
    refine ⟨h.mono (ball_one_le_preimage H), fun g hg => h (liftK q g) ?_⟩
    change reduceK q (liftK q g) ∈ H
    rwa [reduce_liftK]
  · rintro ⟨hx,h⟩ g hg
    rw [← hx.hereF_reduce, h _ hg]

theorem fixedAt_top_iff_hereF [MulAction G V] :
    FixedAt q ⊤ x ↔ FixedAt q (ball q 1) x ∧ ∀ g, hereF q g • x = x := by
  rw [show ⊤ = preimage q ⊤ by apply LocalLevel.ext; rfl, fixedAt_preimage_iff]
  simp

theorem fixedAt_iw_iff_hereF [MulAction G V] :
    FixedAt q (iw q) x ↔ FixedAt q (ball q 1) x ∧
      ∀ g ∈ GL2.borel (ZMod q), hereF q g • x = x := by
  rw [show iw q = preimage q (GL2.borel (ZMod q)) by ext g; exact mem_iw g, fixedAt_preimage_iff]

/-- Pro-q Iwahori (without center). -/
def proIw (q : Nat.Primes) : LocalLevel q := preimage q {
  carrier := Set.range upper
  one_mem' := ⟨0, upper_zero⟩
  mul_mem' := by rintro _ _ ⟨a,rfl⟩ ⟨b,rfl⟩; exact ⟨a+b,upper_add _ _⟩
  inv_mem' := by rintro _ ⟨a,rfl⟩; exact ⟨-a,(inv_upper _).symm⟩
}

theorem mem_proIw (g : GL2 ℤ_[q]) :
    g ∈ (proIw q).sub ↔ ∃ i, upper i = reduceK q g := .rfl

theorem ball_le_proIw : ball q 1 ≤ proIw q := ball_one_le_preimage _

theorem proIw_le_iw : proIw q ≤ iw q := by
  rw [LocalLevel.le_def]
  intro g hg
  obtain ⟨i,h⟩ := (mem_proIw _).mp hg
  rw [mem_iw, ← h]; rfl

theorem fixedAt_proIw_iff [MulAction G V] :
    FixedAt q (proIw q) x ↔ FixedAt q (ball q 1) x ∧
      ∀ i, hereF q (upper i) • x = x := by
  rw [proIw, fixedAt_preimage_iff]
  refine and_congr .rfl ⟨fun h i => h _ ⟨i,rfl⟩, ?_⟩
  rintro h _ ⟨i,rfl⟩
  exact h i

theorem FixedAt.unip_eq [MulAction G V] (hx : FixedAt q (ball q 1) x) (i : ZMod q) :
    unip q i • x = hereF q (upper i) • x :=
  (hx.hereF_eq (by simp)).symm

variable [AddCommGroup V] [DistribMulAction G V]

/-- Unipotent sum in mod q coordinates. -/
def usum (q : Nat.Primes) : AddMonoid.End V where
  toFun x := ∑ i, hereF q (upper i) • x
  map_zero' := by simp
  map_add' _ _ := by simp [Finset.sum_add_distrib]

theorem usum_apply (q : Nat.Primes) (x : V) :
    usum q x = ∑ i, hereF q (upper i) • x := by rfl

theorem usum_smul {M : Type*} [Monoid M] [DistribMulAction M V]
    [SMulCommClass G M V] (q : Nat.Primes) (c : M) (x : V) :
    usum q (c • x) = c • usum q x := by simp only [usum_apply, Finset.smul_sum, smul_comm _ c]

theorem FixedAt.usum (hx : FixedAt q (ball q 1) x) :
    FixedAt q (proIw q) (usum q x) := by
  rw [fixedAt_proIw_iff, usum_apply]
  refine ⟨FixedAt.sum (fun _ _ => hx.hereF_translate _), fun i => ?_⟩
  simp only [Finset.smul_sum, ← hx.hereF_mul, ← upper_add]
  exact Equiv.sum_comp (Equiv.addLeft i) (fun j => hereF q (upper j) • x)

theorem FixedAt.usum_eq (hx : FixedAt q (proIw q) x) :
    Auto.usum q x = q.val • x := by
  simp [usum_apply, (fixedAt_proIw_iff.mp hx).2]

/-- At first principal level, the condition of being killed by the
unipotent sum and its conjugates. -/
structure Super (q : Nat.Primes) (x : V) : Prop where
  fixed : FixedAt q (ball q 1) x
  kill (g) : usum q (hereF q g • x) = 0

namespace Super

theorem iff : Super q x ↔ FixedAt q (ball q 1) x ∧
    ∀ g, ∑ i, hereF q (upper i * g) • x = 0 := by
  constructor
  · rintro ⟨h,he⟩
    simpa only [usum_apply, ← h.hereF_mul] using And.intro h he
  · rintro ⟨h,he⟩
    exact ⟨h, by simpa only [usum_apply, ← h.hereF_mul] using he⟩

theorem kill_one (hx : Super q x) : usum q x = 0 :=
  hx.fixed.hereF_one ▸ hx.kill 1

theorem zero : Super q (0:V) := ⟨.zero, by simp⟩

theorem add {y} (hx : Super q x) (hy : Super q y) : Super q (x+y) :=
  ⟨hx.fixed.add hy.fixed, by simp [smul_add, hx.kill, hy.kill]⟩

theorem smul {M : Type*} [Monoid M] [DistribMulAction M V] [SMulCommClass G M V]
    (hx : Super q x) (c : M) : Super q (c • x) :=
  ⟨hx.fixed.smul c, fun _ => by rw [smul_comm _ c, usum_smul, hx.kill, smul_zero]⟩

theorem translate (hx : Super q x) (g) : Super q (hereF q g • x) :=
  ⟨hx.fixed.hereF_translate g, fun _ => by rw [← hx.fixed.hereF_mul, hx.kill]⟩

end Super

theorem GL2.borel_decompose {R : Type*} [CommRing R] {g : GL2 R}
    (h : g ∈ GL2.borel R) :
    ∃ (a d : Rˣ) (i : R), g = diag a d * upper i := by
  change g 1 0 = 0 at h
  have hu := g.det.isUnit
  rw [det_eq, h, mul_zero, sub_zero] at hu
  simp at hu
  let a := hu.1.unit
  let d := hu.2.unit
  refine ⟨a,d,a⁻¹ * g 0 1,?_⟩
  ext i j
  fin_cases i <;> fin_cases j <;> simp [h,mul_apply,← mul_assoc] <;> rfl

theorem FixedAt.hereF_diag (hx : FixedAt q (ball q 1) x) (hc : Central x)
    (a d : (ZMod q)ˣ) :
    hereF q (diag a d) • x = hereF q (diag (a * d⁻¹) 1) • x := by
  have e : diag a d = diag (a * d⁻¹) 1 * scalar d := by
    rw [← diag_self, diag_mul, inv_mul_cancel_right, one_mul]
  rw [e, hx.hereF_mul, hx.hereF_scalar hc]

theorem FixedAt.iw_of_diag (hx : FixedAt q (proIw q) x) (hc : Central x)
    (he : ∀ a, hereF q (diag a 1) • x = x) :
    FixedAt q (iw q) x := by
  obtain ⟨h,h'⟩ := fixedAt_proIw_iff.mp hx
  refine fixedAt_iw_iff_hereF.mpr ⟨h, fun g hg => ?_⟩
  obtain ⟨a,d,i,rfl⟩ := GL2.borel_decompose hg
  rw [h.hereF_mul, h', h.hereF_diag hc, he]

theorem FixedAt.iw_of_gen (hx : FixedAt q (proIw q) x) (hc : Central x)
    {a : (ZMod q)ˣ} (hg : ∀ b, ∃ n : ℕ, a ^ n = b)
    (he : hereF q (diag a 1) • x = x) :
    FixedAt q (iw q) x := by
  refine hx.iw_of_diag hc fun b => ?_
  obtain ⟨n,rfl⟩ := hg b
  rw [← one_pow n (M := (ZMod q)ˣ), ← diag_pow, (hx.mono ball_le_proIw).hereF_pow]
  exact (MulAction.stabilizer G x).pow_mem he _

namespace FixedAt

theorem usum_diag (hx : FixedAt q (ball q 1) x) (a d : (ZMod q)ˣ) :
    Auto.usum q (hereF q (diag a d) • x) = hereF q (diag a d) • Auto.usum q x := by
  simp only [usum_apply, Finset.smul_sum, ← hx.hereF_mul, diag_upper]
  exact (Equiv.sum_comp (a.mulLeft.trans d⁻¹.mulRight)
    (fun i => hereF q (upper i * diag a d) • x)).symm

theorem usum_upper (hx : FixedAt q (ball q 1) x) (i : ZMod q) :
    Auto.usum q (hereF q (upper i) • x) = Auto.usum q x := by
  simp only [usum_apply, ← hx.hereF_mul, ← upper_add]
  exact Equiv.sum_comp (Equiv.addRight i) (fun i => hereF q (upper i) • x)

theorem usum_borel (hx : FixedAt q (ball q 1) x)
    {g} (hg : g ∈ GL2.borel (ZMod q)) :
    Auto.usum q (hereF q g • x) = hereF q g • Auto.usum q x := by
  obtain ⟨a,d,i,rfl⟩ := GL2.borel_decompose hg
  obtain ⟨h,h'⟩ := fixedAt_proIw_iff.mp hx.usum
  rw [hx.hereF_mul, (hx.hereF_translate _).usum_diag, hx.usum_upper, h.hereF_mul, h']

theorem proIw_diag (hx : FixedAt q (proIw q) x) (a d : (ZMod q)ˣ) :
    FixedAt q (proIw q) (hereF q (diag a d) • x) := by
  obtain ⟨h,h'⟩ := fixedAt_proIw_iff.mp hx
  refine fixedAt_proIw_iff.mpr ⟨h.hereF_translate _, fun i => ?_⟩
  obtain ⟨j,rfl⟩ := (a.mulLeft.trans d⁻¹.mulRight).surjective i
  change hereF q (upper (a * j * (↑(d⁻¹) : ZMod q))) • _ = _
  rw [← h.hereF_mul, ← diag_upper, h.hereF_mul, h']

end FixedAt
end Auto
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular
