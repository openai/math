module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Sonar.OneClass.Shear.Shear
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.FaltingsShort

/-!
# The column-pair version of matrix algebra spanning

From full Galois image on each prime torsion to matrix algebra spanning,
even on restriction to a certain kernel, and even for general m (combine
CRT and a Nakayama argument).

We use pairs of torsion points: they generate additively, and their
**joint** orbit spans all pairs additively.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Sonar.OneClass

open Common Function Module

variable {K G : Type} [Field K] [CommGroup G]
    (E : AV K) (π : GalAbs K →* G)

structure Table (m : ℕ) where
  b : Fin 2 → E.Short m
  spans (S : AddSubgroup (E.Short m)) :
    (∀ i, b i ∈ S) → ∀ x, x ∈ S
  joint (S : AddSubgroup (Fin 2 → E.Short m)) :
    (∀ σ ∈ π.ker, (fun i => E.ρₙ m σ (b i)) ∈ S) → ∀ x, x ∈ S


lemma prime_table [CharZero K] (p : Nat.Primes) (hd : E.dim = 1)
    (hρ : Surjective (E.ρₙ p)) (hπ : ∀ σ, π σ ^ 5 = 1) :
    Nonempty (Table E π p) := by
  let b : Basis (Fin 2) (ZMod p) (E.Short p) :=
    finBasisOfFinrankEq _ _ (by rw [GS.finrank_short, hd, mul_one])
  refine ⟨b, ?_, Shear.span b _ _ hρ hπ⟩
  intro S h x
  rw [← b.sum_repr x]
  refine S.sum_mem fun i _ => ?_
  rw [← ZMod.natCast_zmod_val (b.repr x i), Nat.cast_smul_eq_nsmul]
  exact S.nsmul_mem (h i) _

/-- Reduce generation of an m-torsion group A to generation mod p for
each p dividing m. -/
lemma cover {A : Type} [AddCommGroup A] (S : AddSubgroup A)
    (m : ℕ) [NeZero m] (hm : ∀ x : A, m • x = 0)
    (h : ∀ p : Nat.Primes, p.val ∣ m → ∀ x, ∃ y, x - p.val • y ∈ S)
    (x : A) : x ∈ S := by
  suffices ∀ d : ℕ, d ∣ m → ∀ x, ∃ y, x - d • y ∈ S by
    obtain ⟨y,e⟩ := this m dvd_rfl x
    simpa [hm] using e
  intro d
  induction d using Nat.recOnMul with
  | zero => intro hd; cases NeZero.ne m (zero_dvd_iff.mp hd)
  | one => exact fun _ x => ⟨x, by simp⟩
  | prime p hp => exact h ⟨p,hp⟩
  | mul a b ha hb =>
      intro hd x
      obtain ⟨y,hy⟩ := ha ((dvd_mul_right a b).trans hd) x
      obtain ⟨z,hz⟩ := hb ((dvd_mul_left b a).trans hd) y
      refine ⟨z, ?_⟩
      simpa [smul_sub, mul_smul] using S.add_mem hy (S.nsmul_mem hz a)

variable {m p : ℕ}

/-- Reduction between torsion groups. -/
def lower (hp : p ∣ m) : E.Short m →+ E.Short p where
  toFun x := ⟨(m / p) • x.val, ntors.mem_iff.mpr <| by
    rw [← mul_smul, Nat.mul_div_cancel' hp, ntors.smul_val]⟩
  map_zero' := Subtype.ext (smul_zero _)
  map_add' _ _ := Subtype.ext (smul_add ..)

lemma lower_action (hp : p ∣ m) (σ) (x) :
    lower E hp (E.ρₙ m σ x) = E.ρₙ p σ (lower E hp x) :=
  Subtype.ext (smul_comm (m/p) σ x.val)

variable [CharZero K] [NeZero m]

lemma lower_surj (hp : p ∣ m) : Surjective (lower E hp) := by
  have : NeZero (m / p) := ⟨(Nat.div_pos
    (Nat.le_of_dvd (NeZero.pos m) hp) (Nat.pos_of_dvd_of_pos hp (NeZero.pos m))).ne'⟩
  intro x
  obtain ⟨y,hy⟩ := E.surjective_nsmul _ (m / p) x.val
  refine ⟨⟨y, ntors.mem_iff.mpr ?_⟩, Subtype.ext hy⟩
  rw [← Nat.mul_div_cancel' hp, mul_smul]
  exact (congrArg (p • ·) hy).trans (ntors.smul_val x)

lemma lower_ker (hp : p ∣ m) {x} (hx : lower E hp x = 0) : ∃ y, p • y = x := by
  have : NeZero p := ⟨(Nat.pos_of_dvd_of_pos hp (NeZero.pos m)).ne'⟩
  obtain ⟨y,hy⟩ := E.surjective_nsmul _ p x.val
  refine ⟨⟨y, ntors.mem_iff.mpr ?_⟩, Subtype.ext hy⟩
  rw [← Nat.div_mul_cancel hp, mul_smul]
  exact (congrArg ((m/p) • ·) hy).trans (congrArg Subtype.val hx)

lemma simultaneous (x : ∀ p : Nat.Primes, E.Short p) :
    ∃ y : E.Short m, ∀ (p : Nat.Primes) (hp : p.val ∣ m), lower E hp y = x p := by
  let I := {p : Nat.Primes // p.val ∣ m}
  let e : I → Fin (m+1) := fun p => ⟨p.val.val, Nat.lt_succ_of_le
    (Nat.le_of_dvd (NeZero.pos m) p.prop)⟩
  have : Finite I := Finite.of_injective e fun _ _ h =>
    Subtype.ext (Subtype.ext (congrArg Fin.val h))
  let := Fintype.ofFinite I
  let w (p : I) := ∏ q ∈ Finset.univ.erase p, q.val.val
  have ne (p : I) : (w p : ZMod p.val) ≠ 0 := by
    intro h
    obtain ⟨q,hq,d⟩ := (p.val.prop.prime.dvd_finsetProd_iff _).mp
      ((ZMod.natCast_eq_zero_iff ..).mp h)
    exact (Finset.mem_erase.mp hq).1 (Subtype.ext (Subtype.ext
      ((Nat.prime_dvd_prime_iff_eq p.val.prop q.val.prop).mp d).symm))
  choose y hy using fun p : I => lower_surj E p.prop ((w p : ZMod p.val)⁻¹ • x p.val)
  refine ⟨∑ p, w p • y p, ?_⟩
  suffices ∀ p : I, lower E p.prop (∑ q, w q • y q) = x p.val from fun p hp => this ⟨p,hp⟩
  intro p
  rw [map_sum, Finset.sum_eq_single_of_mem p (Finset.mem_univ _)]
  · rw [map_nsmul, hy, ← Nat.cast_smul_eq_nsmul (ZMod p.val), smul_inv_smul₀ (ne p)]
  · intro q _ h
    have d : p.val.val ∣ w q := Finset.dvd_prod_of_mem (f := fun r : I => r.val.val)
      (Finset.mem_erase.mpr ⟨h.symm, Finset.mem_univ _⟩)
    rw [map_nsmul, ← Nat.cast_smul_eq_nsmul (ZMod p.val),
      (ZMod.natCast_eq_zero_iff ..).mpr d, zero_smul]

theorem table (hd : E.dim = 1)
    (hρ : ∀ p : Nat.Primes, Surjective (E.ρₙ p)) (hπ : ∀ σ, π σ ^ 5 = 1) :
    Nonempty (Table E π m) := by
  let t (p : Nat.Primes) : Table E π p := (prime_table E π p hd (hρ p) hπ).some
  choose b hb using fun i => simultaneous (m := m) E fun p => (t p).b i
  refine ⟨b, ?_, ?_⟩
  · intro S h
    apply cover S m ntors.smul
    intro p hp x
    obtain ⟨y,hy,e⟩ := (t p).spans (S.map (lower E hp))
      (fun i => ⟨_, h i, hb i p hp⟩) (lower E hp x)
    obtain ⟨z,hz⟩ := lower_ker E hp (x := x - y) (by rw [map_sub, e, sub_self])
    exact ⟨z, by simpa [hz]⟩
  · intro S h
    apply cover S m (fun x => funext fun i => ntors.smul (x i))
    intro p hp x
    let f : (Fin 2 → E.Short m) →+ (Fin 2 → E.Short p) :=
      AddMonoidHom.mk' (fun z i => lower E hp (z i)) fun _ _ =>
        funext fun _ => map_add (lower E hp) _ _
    obtain ⟨y,hy,e⟩ := (t p).joint (S.map f)
      (fun σ hσ => ⟨_, h σ hσ, funext fun i =>
        (lower_action E hp σ (b i)).trans (congrArg _ (hb i p hp))⟩) (f x)
    choose z hz using fun i => lower_ker E hp (x := x i - y i)
      ((map_sub ..).trans (sub_eq_zero.mpr (congrFun e i).symm))
    exact ⟨z, by rw [show p.val • z = x - y from funext hz, sub_sub_cancel]; exact hy⟩

variable {E π} (t : Table E π m)

omit [CharZero K] [NeZero m] in
lemma Table.decompose (x : E.Short m) :
    ∃ a b : ℤ, a • t.b 0 + b • t.b 1 = x := by
  let f : ℤ × ℤ →+ E.Short m := AddMonoidHom.mk'
    (fun w => w.1 • t.b 0 + w.2 • t.b 1)
    (fun u v => by simp only [Prod.fst_add, Prod.snd_add, add_smul]; abel)
  have h (i) : t.b i ∈ f.range := by
    fin_cases i
    · exact ⟨(1,0), by simp [f]⟩
    · exact ⟨(0,1), by simp [f]⟩
  obtain ⟨⟨a,b⟩,e⟩ := t.spans _ h x
  exact ⟨a,b,e⟩

omit [CharZero K] [NeZero m] in
include t in
lemma Table.scalar (f : E.Short m →+ E.Short m)
    (h : ∀ σ ∈ π.ker, ∀ x, f (E.ρₙ m σ x) = E.ρₙ m σ (f x)) :
    ∃ a : ℤ, ∀ x, f x = a • x := by
  obtain ⟨a,b,e⟩ := t.decompose (f (t.b 0))
  let g : (Fin 2 → E.Short m) →+ E.Short m := AddMonoidHom.mk'
    (fun x => f (x 0) - (a • x 0 + b • x 1))
    (fun u v => by simp only [Pi.add_apply, map_add, smul_add]; abel)
  have all : ∀ x, x ∈ g.ker := by
    apply t.joint
    intro σ hσ
    simp [g, h σ hσ, ← e]
  refine ⟨a, fun x => ?_⟩
  simpa [g, sub_eq_zero] using all ![x,0]

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Sonar.OneClass
