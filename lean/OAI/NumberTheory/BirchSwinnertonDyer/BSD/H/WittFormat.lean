module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.DRow
import Mathlib.GroupTheory.FiniteAbelian.Basic

/-!
# Coordinates for finite digit groups
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.H

open Ink

/-- Bounded p-group. -/
def Dies (p : Nat.Primes) (D : Type*) [AddCommGroup D] : Prop :=
  ∃ k : ℕ, ∀ x : D, ((p : ℕ)^k) • x = 0

namespace Dies

variable {p : Nat.Primes} {D D' : Type*} [AddCommGroup D] [AddCommGroup D']

lemma zmod (p : Nat.Primes) (k : ℕ) : Dies p (ZMod ((p:ℕ)^k)) :=
  ⟨k, fun _ => by rw [nsmul_eq_mul, ZMod.natCast_self, zero_mul]⟩

lemma of_injective (h : Dies p D') (f : D →+ D') (hf : Function.Injective f) :
    Dies p D := by
  obtain ⟨k,hk⟩ := h
  exact ⟨k, fun x => hf (by rw [map_nsmul, map_zero, hk])⟩

lemma of_surjective (h : Dies p D) (f : D →+ D') (hf : Function.Surjective f) :
    Dies p D' := by
  obtain ⟨k,hk⟩ := h
  exact ⟨k, fun x => by obtain ⟨y,rfl⟩ := hf x; rw [← map_nsmul, hk, map_zero]⟩

lemma prod (h : Dies p D) (h' : Dies p D') : Dies p (D × D') := by
  obtain ⟨k,hk⟩ := h
  obtain ⟨l,hl⟩ := h'
  refine ⟨k+l, fun x => Prod.ext ?_ ?_⟩
  · rw [pow_add, mul_comm, mul_smul]; simp [hk]
  · rw [pow_add, mul_smul]; simp [hl]

lemma pi {ι : Type*} [Finite ι] {D : ι → Type*} [∀ i, AddCommGroup (D i)]
    (h : ∀ i, Dies p (D i)) : Dies p (∀ i, D i) := by
  choose k hk using h
  obtain ⟨m,hm⟩ := (Set.finite_range k).bddAbove
  refine ⟨m, fun x => funext fun i => ?_⟩
  rw [← Nat.sub_add_cancel (hm (Set.mem_range_self i)), pow_add, mul_smul]
  simp [hk]

end Dies

namespace Bits

/-- Presentation of a digit group by cyclic coordinates. -/
structure Format (p : Nat.Primes) (D : Type) [AddCommGroup D] where
  ι : Type
  [fintype : Fintype ι]
  k : ι → ℕ
  e : D ≃+ (∀ i, ZMod ((p:ℕ)^k i))

attribute [instance] Format.fintype

variable {p : Nat.Primes} {D : Type} [AddCommGroup D]

lemma format_nonempty [Finite D] (h : Dies p D) : Nonempty (Format p D) := by
  obtain ⟨ι,_,n,_,⟨e⟩⟩ := AddCommGroup.equiv_directSum_zmod_of_finite' D
  let f := e.trans (DirectSum.addEquivProd _)
  obtain ⟨k,hk⟩ := h.of_surjective f.toAddMonoidHom f.surjective
  have H (i) : ∃ l, n i = (p:ℕ)^l := by
    have hz : ((p:ℕ)^k) • (1 : ZMod (n i)) = 0 := congrFun (hk 1) i
    rw [nsmul_eq_mul, mul_one, ZMod.natCast_eq_zero_iff, Nat.dvd_prime_pow p.2] at hz
    obtain ⟨l,_,hl⟩ := hz
    exact ⟨l,hl⟩
  choose l hl using H
  exact ⟨⟨ι,l,f.trans (AddEquiv.piCongrRight fun i => (ZMod.ringEquivCongr (hl i)).toAddEquiv)⟩⟩

def format [Finite D] (h : Dies p D) : Format p D := (format_nonempty h).some

namespace Format

variable (F : Format p D)

include F in
lemma dies : Dies p D := (Dies.pi (fun i => Dies.zmod p (F.k i))).of_injective F.e F.e.injective

def coord (i : F.ι) : D →+ ZMod ((p:ℕ)^F.k i) :=
  (Pi.evalAddMonoidHom (fun j => ZMod ((p:ℕ)^F.k j)) i).comp F.e

def row (i : F.ι) : DRow p D :=
  (DRow.cast p (F.k i)).comp (F.coord i)

@[simp] lemma row_k (i : F.ι) : (F.row i).k = F.k i := rfl

@[simp] lemma row_read (i : F.ι) (x : D) :
    (F.row i).read x = (F.coord i x).val := rfl

lemma card :
    Nat.card D = (p:ℕ) ^ (∑ i, F.k i) := by
  rw [Nat.card_congr F.e.toEquiv, Nat.card_pi]
  simp [Nat.card_eq_fintype_card, ZMod.card, Finset.prod_pow_eq_pow_sum]

lemma sum_k :
    ∑ i, (F.k i : ℝ) = Real.log (Nat.card D) / Real.log p := by
  rw [F.card, Nat.cast_pow, Real.log_pow, mul_div_cancel_right₀ _ (logp_pos p).ne',
    Nat.cast_sum]

def split : Bits p D ≃ₗ[Ink p] (∀ i, Bits p (ZMod ((p:ℕ)^F.k i))) :=
  (Bits.equiv p F.e).trans (Bits.pi p _)

lemma split_apply (x) (i) : F.split x i = Bits.map p (F.coord i) x := by
  rw [split, LinearEquiv.trans_apply, Bits.pi_apply, Bits.equiv_apply, coord, map_comp]; rfl

lemma mem_ker (x : Bits p D) (i : F.ι) (b : ℝ) :
    x ∈ (F.row i).ker b ↔ F.split x i ∈ slide b (⊤ : Submodule (Ink p) _) := by
  rw [row, DRow.ker_comp, Submodule.mem_comap, DRow.cast_ker, split_apply]

lemma iInf_ker (b : ℝ) :
    ⨅ i, (F.row i).ker b = slide b ⊤ := by
  apply le_antisymm _ (le_iInf fun i => (F.row i).slide_le_ker)
  intro x hx
  have hy (i : F.ι) := Ink.mem_slide_top.mp ((F.mem_ker x i b).mp (Submodule.mem_iInf _ |>.mp hx i))
  choose y hy' using hy
  obtain ⟨z,rfl⟩ := F.split.surjective y
  exact Ink.mem_slide_top.mpr ⟨z,F.split.injective (by rw [map_smul]; exact funext hy')⟩

end Format

lemma cycle_eq_zero_of_forall (k : ℕ) (x : Bits p (ZMod ((p:ℕ)^k)))
    (h : ∀ b, x ∈ slide b (⊤ : Submodule (Ink p) _)) : x = 0 := by
  obtain ⟨y,rfl⟩ := cycle_surjective _ _ x
  rw [cycle_zero_iff, Nat.cast_pow]
  apply Font.Depth.pow_dvd
  intro b
  have hx : cycle p ((p:ℕ)^k) y ∈ (DRow.cast p k).ker b :=
    DRow.slide_le_ker _ (h b)
  exact (DRow.fits_cast_cycle ..).mem_ker.mp hx

lemma eq_zero_of_forall [Finite D] (h : Dies p D) {x : Bits p D}
    (hx : ∀ b, x ∈ slide b (⊤ : Submodule (Ink p) _)) : x = 0 := by
  let F := format h
  apply F.split.injective
  rw [map_zero]
  exact funext fun i => cycle_eq_zero_of_forall _ _ fun b =>
    (F.mem_ker x i b).mp (DRow.slide_le_ker _ (hx b))

lemma shade_smul_mem_slide_iff [Finite D] (h : Dies p D) {x : Bits p D} {a b : ℝ} (ha : 0 ≤ a) :
    shade p a • x ∈ slide (a+b) (⊤ : Submodule (Ink p) _) ↔
      x ∈ slide b (⊤ : Submodule (Ink p) _) := by
  simp only [← (format h).iInf_ker, Submodule.mem_iInf, DRow.shift _ ha]

lemma regular [Finite D] (h : Dies p D) (a : ℝ) :
    IsSMulRegular (Bits p D) (shade p a) := by
  rw [← shade_posPart]
  intro x y he
  change shade p a⁺ • x = shade p a⁺ • y at he
  exact sub_eq_zero.mp (eq_zero_of_forall h fun b =>
    (shade_smul_mem_slide_iff h (posPart_nonneg a)).mp (by rw [smul_sub, he, sub_self]; exact zero_mem _))

lemma iInf_slide [Finite D] (h : Dies p D) :
    ⨅ b, slide b (⊤ : Submodule (Ink p) (Bits p D)) = ⊥ := by
  refine le_bot_iff.mp ?_
  exact fun _ hx => eq_zero_of_forall h (Submodule.mem_iInf _ |>.mp hx)

end Bits

namespace DRow

variable {p : Nat.Primes} {D : Type} [AddCommGroup D] [Finite D]

lemma exists_full (h : Dies p D) : ∃ S : Finset (DRow p D),
    ∀ b, ⨅ r ∈ S, r.ker b = slide b ⊤ := by
  classical
  let F := Bits.format h
  exact ⟨Finset.univ.image F.row, fun b => by
    simp only [Finset.mem_image, Finset.mem_univ, true_and]
    change ⨅ r ∈ Set.range F.row, r.ker b = _
    rw [iInf_range, F.iInf_ker]⟩

/-- A finite set of rows giving full depth tests at every b, on a finite p-group. -/
def full (p : Nat.Primes) (D : Type) [AddCommGroup D] [Finite D] : Finset (DRow p D) := by
  classical
  exact if h : Dies p D then (exists_full h).choose else ∅

lemma iInf_full (h : Dies p D) (b : ℝ) :
    ⨅ r ∈ full p D, r.ker b = slide b ⊤ := by
  rw [full, _root_.dite_eq_left h]
  exact (exists_full h).choose_spec b

lemma iInf_ker (h : Dies p D) (b : ℝ) :
    ⨅ r : DRow p D, r.ker b = slide b ⊤ :=
  le_antisymm (by rw [← iInf_full h]; exact le_iInf₂ fun r _ => iInf_le _ r) (le_iInf fun r => r.slide_le_ker)

end DRow
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.H
