module
public import OAI.NumberTheory.BSD.RADCOM.C02.Tape.Maps

/-!
# Product of moduli and CRT
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.Tape

open OAI.NumberTheory.HeckeWeil Ent Filter Function

namespace Modulus

variable (N L : Modulus)

/-- Multiplicative product modulus. -/
def times : Modulus where
  val i := N.val i * L.val i
  pos i := mul_pos (N.pos i) (L.pos i)
  bd := by
    obtain ⟨c,hc⟩ := N.bd
    obtain ⟨d,hd⟩ := L.bd
    refine ⟨c+d, ?_⟩
    filter_upwards [hc,hd] with i hi gi
    rw [Nat.cast_mul, Real.log_mul (N.pos_real i).ne' (L.pos_real i).ne', add_div]
    exact add_le_add hi gi

lemma times_val (i) : (N.times L).val i = N.val i * L.val i := rfl

lemma width_times : (N.times L).width = N.width + L.width := by
  refine tendsto_nhds_unique (N.times L).tendsto_width
    ((N.tendsto_width.add L.tendsto_width).congr fun i => ?_)
  rw [times_val, Nat.cast_mul, Real.log_mul (N.pos_real i).ne' (L.pos_real i).ne', add_div]

end Modulus

variable {M : WeightPlan} {F : Type} [Field F] [NumberField F] {d : Dim M}
variable {N L : Modulus} {i : ℕ}


lemma encode_times_zero (h : (N.val i).Coprime (L.val i)) {x : Vec F d i}
    (hN : encode F d N i x = 0) (hL : encode F d L i x = 0) :
    encode F d (N.times L) i x = 0 := by
  obtain ⟨y,hy⟩ := encode_ker N hN
  obtain ⟨z,hz⟩ := encode_ker L hL
  obtain ⟨a,b,hab⟩ := h.isCoprime
  rw [← one_smul ℤ x, ← hab, add_smul, mul_smul, mul_smul,
    Nat.cast_smul_eq_nsmul, Nat.cast_smul_eq_nsmul]
  nth_rw 1 [hz]
  rw [hy, ← mul_smul (N.val i), ← mul_smul (L.val i), mul_comm (L.val i),
    ← Modulus.times_val, map_add, map_zsmul, map_zsmul, map_nsmul, map_nsmul,
    cell_smul_eq_zero dvd_rfl, cell_smul_eq_zero dvd_rfl, smul_zero, smul_zero, add_zero]

/-- Reduction pair. -/
def crtMap (F : Type) [Field F] [NumberField F] (d : Dim M) (N L : Modulus) :
    RHom (label F d (N.times L)) (label F d N ×ₑ label F d L) :=
  fun i => ((Op.id F d).reduce _ N i).prod ((Op.id F d).reduce _ L i)


lemma crtMap_encode (N L : Modulus) (x : Vec F d i) :
    crtMap F d N L i (encode F d (N.times L) i x) =
      (encode F d N i x, encode F d L i x) := by
  unfold crtMap
  rw [AddMonoidHom.prod_apply, Op.reduce_encode, Op.reduce_encode]
  · rfl
  · exact dvd_mul_left ..
  · exact dvd_mul_right ..

lemma crtMap_injective (h : (N.val i).Coprime (L.val i)) :
    Injective (crtMap F d N L i) := by
  rw [injective_iff_map_eq_zero]
  intro x
  obtain ⟨x,rfl⟩ := encode_surjective _ x
  rw [crtMap_encode]
  exact fun hx => encode_times_zero h (congrArg Prod.fst hx) (congrArg Prod.snd hx)

lemma crtMap_bijective (h : (N.val i).Coprime (L.val i)) :
    Bijective (crtMap F d N L i) := by
  rw [Nat.bijective_iff_injective_and_card]
  refine ⟨crtMap_injective h, ?_⟩
  change Nat.card (Cell F d (N.times L) i) = Nat.card (Cell F d N i × Cell F d L i)
  simp only [Nat.card_prod, card_cell, Modulus.times_val, mul_pow]

end OAI.NumberTheory.BSD.RADCOM.Tape
