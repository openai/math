module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Five.Octic
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Gal
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.CohomKummer
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.CRep.H1Restriction

/-!
# Evaluating cocycles on restriction to the octic field
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Five

set_option autoImplicit false

open Common CRep CategoryTheory

variable {L : Type} [Field L] [NumberField L]

attribute [local instance 2000] AlgebraicClosure.instAlgebra

abbrev Gal := GalAbs ℚ
abbrev Ω := AlgebraicClosure ℚ
abbrev W := muRep ℚ 5

def j (L : Type) [Field L] [NumberField L] := GalAbs.lift ℚ L
def emb (L : Type) [Field L] [NumberField L] : L →ₐ[ℚ] Ω := GalAbs.embedding (j L)
def res (L : Type) [Field L] [NumberField L] := GalAbs.restrict (j L)
def sub (L : Type) [Field L] [NumberField L] : Subgroup Gal := (res L).range

structure Test (o : Octic L) (M : CRep ℤ Gal) where
  f : M →ₗ[ℤ] W
  cont : Continuous f
  equiv (h : Gal) (hh : h ∈ sub L) (m) : f (M.ρ h m) = W.ρ h (f m)
  scale (g : Gal) (hg : ∀ x, g (emb L x) = emb L (o.τ x)) (m) :
    W.ρ g (f m) = f (M.ρ g m) + f (M.ρ g m)
  sep (s : Gal) (hs : s (emb L o.i) ≠ emb L o.i) :
    Function.Bijective (fun m => (f m, f (M.ρ s m)))
  five (m : M) : (5:ℕ) • m = 0

namespace Test

variable {o : Octic L} {M : CRep ℤ Gal} (T : Test o M)

def along (L : Type) [Field L] [NumberField L] :
    W.res (res L) ⟶ muRep L 5 := muRep.along _ _

def coeff : M.res (res L) ⟶ muRep L 5 :=
  let u : M.res (res L) ⟶ W.res (res L) :=
    ⟨T.f, fun h => T.equiv _ ⟨h, rfl⟩, T.cont⟩
  u ≫ along L

def ev : M.H1 →ₗ[ℤ] (muRep L 5).H1 :=
  mapH1 (res L) T.coeff

private lemma mem (h : Gal) :
    h ∈ sub L ↔ ∀ x, h (emb L x) = emb L x :=
  GalAbs.mem_range_restrict _ _

private lemma fixed {x : Ω} (hx : ∀ h ∈ sub L, h x = x) :
    ∃ y, emb L y = x := by
  change x ∈ (emb L).fieldRange
  rw [← InfiniteGalois.fixedField_fixingSubgroup (emb L).fieldRange,
    IntermediateField.mem_fixedField_iff]
  rw [show sub L = (emb L).fieldRange.fixingSubgroup from GalAbs.range_restrict _] at hx
  exact hx

include o in
private lemma switch : ∃ s : Gal, s (emb L o.i) ≠ emb L o.i := by
  by_contra! h
  have hb := congrArg (emb L) o.sq
  rw [map_pow, map_neg, map_one] at hb
  have : emb L o.i ∈ (⊥ : IntermediateField ℚ Ω) := by
    rw [← InfiniteGalois.fixedField_fixingSubgroup (⊥ : IntermediateField ℚ Ω),
      IntermediateField.mem_fixedField_iff]
    exact fun s _ => h s
  obtain ⟨q, hq⟩ := this
  change algebraMap ℚ Ω q = _ at hq
  have : q ^ 2 = -1 := by
    apply (algebraMap ℚ Ω).injective
    rw [map_pow, map_neg, map_one, hq, hb]
  nlinarith

private lemma along_bijective : Function.Bijective (along L) :=
  muRep.map_bijective 5 (j L).toRingHom

lemma coeff_surjective : Function.Surjective T.coeff := by
  intro x
  obtain ⟨s, hs⟩ := switch (o:=o)
  obtain ⟨y, rfl⟩ := along_bijective.2 x
  obtain ⟨m, hm⟩ := (T.sep s hs).2 (y, 0)
  exact ⟨m, congrArg (along L) (congrArg Prod.fst hm)⟩

open muRep in
private lemma root (z : M.Z1) {x : Lˣ} (hx : kummer L 5 (.ofMul x) = T.ev (H1.mk z)) :
    ∃ a : Ω, a ^ 5 = emb L x ∧ ∀ h ∈ sub L, val (T.f (z h)) = h a/a := by
  rw [ev, mapH1_mk, kummer_eq_mk_iff] at hx
  obtain ⟨y, hy, h⟩ := hx
  obtain ⟨a, rfl⟩ := GalAbs.lift_surjective (j L) y
  refine ⟨a, embedding_injective (j L) ?_, ?_⟩
  · rw [map_pow, hy]
    exact (GalAbs.embedding_commutes _ _).symm
  rintro _ ⟨g, rfl⟩
  apply embedding_injective (j L)
  change _ = j L (GalAbs.restrict (j L) g a / a)
  rw [map_div₀, GalAbs.restrict_apply]
  exact h g

open muRep in
lemma eigen (c : M.H1) {x : Lˣ} (hx : kummer L 5 (.ofMul x) = T.ev c) :
    ∃ y, o.τ x = (x:L) ^ 2 * y ^ 5 := by
  obtain ⟨z, rfl⟩ := H1.mk_surjective c
  obtain ⟨a, ha, h⟩ := T.root z hx
  have na : a ≠ 0 := by rintro rfl; simpa using ha.symm
  obtain ⟨g, hg⟩ := exists_gal_postcomp (emb L) ((emb L).comp o.τ.toAlgHom)
  let b := a * val (T.f (z g))
  have nb : b ≠ 0 := mul_ne_zero na (val_ne_zero _)
  have fifth : b ^ 5 = emb L x := by rw [mul_pow, pow_val, mul_one, ha]
  suffices ∀ s ∈ sub L, s (g a / b ^ 2) = g a / b ^ 2 by
    obtain ⟨y, hy⟩ := fixed this
    use y
    apply embedding_injective (emb L)
    have e : g (emb L x) = emb L (o.τ x) := hg _
    rw [← e, map_mul, map_pow, map_pow, hy, div_pow, pow_right_comm b, fifth]
    have nx : emb L x ≠ 0 := by simp
    rw [mul_div_cancel₀ _ (pow_ne_zero 2 nx), ← map_pow, ha]
  intro s hs
  let t : Gal := g⁻¹ * s * g
  have ht : t ∈ sub L := by
    rw [mem] at hs ⊢
    intro x
    change g.symm (s (g (emb L x))) = _
    rw [g.symm_apply_eq, hg]
    exact hs _
  have val_eq : val (T.f (M.ρ g (z t))) = s b / b := by
    rw [z.conjugate g (show g * t = s * g by unfold t; group), map_add, map_sub,
      T.equiv s hs, val_add, val_sub, val_ρ, h s hs]
    rw [div_mul_div_comm, ← map_mul]
  have rat : s (g a) / g a = s (b ^ 2) / b ^ 2 := by
    have comm : s (g a) = g (t a) := (g.apply_symm_apply _).symm
    rw [comm, ← map_div₀, ← h t ht, ← val_ρ, T.scale g hg, val_add, val_eq,
      ← pow_two, div_pow, map_pow]
  rw [map_div₀, div_eq_div_iff (by simp [nb]) (pow_ne_zero _ nb)]
  exact ((div_eq_div_iff (by simp [na]) (pow_ne_zero _ nb)).mp rat).trans (mul_comm ..)

private lemma intersect {G : Type} [Group G] (H H' K : Subgroup G)
    (hk : K ≠ ⊤) (h : H ≤ K) (h' : H' ≤ K)
    (hi : H.index = 8) (hi' : H'.index = 8) :
    (H ⊓ H').index.Coprime 5 := by
  have e := (Subgroup.relIndex_mul_index h').trans hi'
  have rk : H'.relIndex K ≠ 0 := by intro z; rw [z, zero_mul] at e; contradiction
  have big : 2 ≤ K.index := by
    have := Subgroup.index_eq_one.not.mpr hk
    have z : K.index ≠ 0 := by intro z; rw [z, mul_zero] at e; contradiction
    omega
  have lo := mt (Subgroup.relIndex_eq_zero_of_le_right h) rk
  have up : H'.relIndex H ≤ 4 :=
    (Subgroup.relIndex_le_of_le_right h rk).trans (by nlinarith)
  rw [← Subgroup.relIndex_mul_index (inf_le_left (b:=H')), Subgroup.inf_relIndex_left, hi]
  have pos : 0 < H'.relIndex H := Nat.pos_of_ne_zero lo
  interval_cases H'.relIndex H <;> decide

private def conjug (L : Type) [Field L] [NumberField L] (s : Gal) : Subgroup Gal :=
  (sub L).comap (MulAut.conj s).toMonoidHom

private lemma index {s : Gal} (hs : s (emb L o.i) ≠ emb L o.i) :
    (sub L ⊓ conjug L s).index.Coprime 5 := by
  have hi : (sub L).index = 8 := (GalAbs.index_range_restrict _).trans o.degree
  apply intersect _ _ (MulAction.stabilizer Gal (emb L o.i)) _ _ _ hi
  · rw [conjug, Subgroup.index_comap_of_surjective _ (MulAut.conj s).surjective, hi]
  · intro h
    exact hs (show s ∈ MulAction.stabilizer Gal (emb L o.i) by rw [h]; trivial)
  · exact fun g hg => (mem g).mp hg o.i
  · have e : s (emb L o.i) = emb L (-o.i) := by
      rw [map_neg]
      refine (sq_eq_sq_iff_eq_or_eq_neg.mp ?_).resolve_left hs
      rw [← map_pow, ← map_pow, o.sq]
      simp
    intro g hg
    have h := (mem (s * g * s⁻¹)).mp hg (-o.i)
    rw [← e] at h
    change s (g (s.symm (s _))) = s _ at h
    rw [s.symm_apply_apply] at h
    exact s.injective h

private lemma fiber (z : M.Z1) (hz : T.ev (H1.mk z) = 0) :
    ∃ b, ∀ h ∈ sub L, T.f (z h) = W.ρ h b - b := by
  rw [ev, mapH1_mk, H1.mk_eq_zero_iff] at hz
  obtain ⟨b, hb⟩ := hz
  obtain ⟨b, rfl⟩ := along_bijective.2 b
  use b
  rintro _ ⟨g, rfl⟩
  apply (along_bijective (L:=L)).1
  change (mapZ1 _ T.coeff z) g = along L ((W.res (res L)).ρ g b - b)
  rw [← hb, map_sub, (along L).comm]
  rfl

private lemma restricted {s : Gal} (hs : s (emb L o.i) ≠ emb L o.i)
    (z : M.Z1) (hz : T.ev (H1.mk z) = 0) :
    ∃ m, ∀ h ∈ sub L ⊓ conjug L s, z h = M.ρ h m - m := by
  obtain ⟨b, hb⟩ := T.fiber z hz
  obtain ⟨m, hm⟩ := (T.sep s hs).2 (b, b+T.f (z s))
  obtain ⟨e, d⟩ := Prod.mk.inj hm
  use m
  rintro h ⟨hh, ht⟩
  apply (T.sep s hs).1
  apply Prod.ext
  · dsimp only
    rw [map_sub, T.equiv _ hh, e, hb _ hh]
  let t := s * h * s⁻¹
  have conj : s * h = t * s := by unfold t; group
  change t ∈ sub L at ht
  dsimp only
  have comm : M.ρ s (M.ρ h m) = M.ρ t (M.ρ s m) := by
    change (M.ρ s * M.ρ h) m = (M.ρ t * M.ρ s) m
    rw [← map_mul, conj, map_mul]
  rw [z.conjugate s conj, map_add, map_sub, T.equiv _ ht, hb _ ht,
    map_sub, map_sub, comm, T.equiv _ ht, d, map_add]
  abel

private lemma transfer (H : Subgroup Gal) [H.FiniteIndex]
    (z : M.Z1) (m : M) (hz : ∀ h ∈ H, z h = M.ρ h m - m) :
    H.index • H1.mk z = 0 := by
  let f : (Gal ⧸ H) → M :=
    Quotient.lift (fun g => M.ρ g m - z g) (by
      intro g g' he
      obtain ⟨h, hh, rfl⟩ : ∃ h ∈ H, g' = g * h :=
        ⟨_, QuotientGroup.leftRel_apply.mp he, (mul_inv_cancel_left g g').symm⟩
      rw [z.mul, hz _ hh, map_sub, map_mul, Module.End.mul_apply]
      abel)
  have hf (g : Gal) (q) : M.ρ g (f q) = f (g • q) + z g := by
    obtain ⟨h⟩ := q
    change M.ρ g (M.ρ h m - z h) = M.ρ (g * h) m - z (g * h) + _
    rw [map_sub, map_mul, Module.End.mul_apply, z.mul]
    abel
  let := Fintype.ofFinite (Gal ⧸ H)
  rw [← map_nsmul, H1.mk_eq_zero_iff]
  refine ⟨∑ q, f q, Z1.ext fun g => ?_⟩
  rw [coboundary_apply, map_sum]
  simp_rw [hf]
  have perm : ∑ q, f (g • q) = ∑ q, f q := Equiv.sum_comp (MulAction.toPerm g) f
  rw [Finset.sum_add_distrib, perm, add_sub_cancel_left, Finset.sum_const,
    Finset.card_univ, ← Nat.card_eq_fintype_card]
  rfl

lemma injective : Function.Injective T.ev := by
  apply (injective_iff_map_eq_zero T.ev).mpr
  rintro c
  obtain ⟨z, rfl⟩ := H1.mk_surjective c
  intro hz
  obtain ⟨s, hs⟩ := switch (o:=o)
  obtain ⟨m, hm⟩ := T.restricted hs z hz
  let H := sub L ⊓ conjug L s
  have e : H.index.gcd 5 = 1 := index hs
  have : H.FiniteIndex := Subgroup.finiteIndex_iff.mpr
    (by intro h; rw [h, Nat.gcd_zero_left] at e; contradiction)
  rw [← one_nsmul (H1.mk z), ← e, gcd_nsmul_eq_zero]
  refine ⟨transfer H z m hm, ?_⟩
  have : (5:ℕ) • z = 0 := Z1.ext (fun _ => T.five _)
  rw [← map_nsmul, this, map_zero]

lemma ker (c : M.H1) {h : GalAbs L} (hc : res L h ∈ c.ker) : h ∈ (T.ev c).ker := by
  obtain ⟨z, rfl⟩ := H1.mk_surjective c
  rw [H1.ker_mk, Z1.mem_ker] at hc
  rw [ev, mapH1_mk, H1.ker_mk, Z1.mem_ker, mapZ1_apply, hc.2, map_zero]
  refine ⟨LinearMap.ext fun x => ?_, rfl⟩
  obtain ⟨m, rfl⟩ := T.coeff_surjective x
  rw [← T.coeff.comm]
  change T.coeff (M.ρ (res L h) m) = _
  rw [hc.1]
  rfl

open muRep FractionalIdeal NumberField
open scoped nonZeroDivisors

lemma line {ι : Type*} (c : ι → M.H1)
    (unram : ∀ i (x : Lˣ), kummer L 5 (.ofMul x) = T.ev (c i) →
      ∀ v : IsDedekindDomain.HeightOneSpectrum (𝓞 L), 10 ∉ v.asIdeal →
      5 ∣ count L v (spanSingleton (𝓞 L)⁰ (x:L))) :
    ∃ k : ι → Fin 5, ∀ i i', k i = k i' → c i = c i' := by
  obtain ⟨y, hy, line⟩ := o.line
  let log := kummer L 5
  let b := log (.ofMul (Units.mk0 y hy))
  have kill (u : Lˣ) : (5:ℕ) • log (.ofMul u) = 0 := by
    rw [← map_nsmul]
    exact (kummer_eq_zero_iff _).mpr ⟨_, rfl⟩
  have ex (i) : ∃ k : Fin 5, T.ev (c i) = k.val • b := by
    obtain ⟨w, hw⟩ := kummer_surjective L 5 (T.ev (c i))
    let x := w.toMul
    obtain ⟨n, z, e⟩ := line x x.ne_zero (T.eigen (x:=x) _ hw) (unram i x hw)
    have nz : z ≠ 0 := by rintro rfl; simp at e
    have ew : w = n • Additive.ofMul (Units.mk0 y hy) + (5:ℕ) • Additive.ofMul (Units.mk0 z nz) :=
      Additive.toMul.injective (Units.ext e)
    have : T.ev (c i) = n • b := by
      rw [← hw, ew, map_add, map_nsmul, map_nsmul, kill, add_zero]
    rw [← Nat.mod_add_div n 5,add_nsmul, mul_nsmul,
      show (5:ℕ) • b = 0 from kill _,smul_zero,add_zero] at this
    exact ⟨⟨n%5, by omega⟩, this⟩
  choose k hk using ex
  exact ⟨k, fun i i' e => T.injective (by rw [hk, hk, e])⟩

end Test
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Five
