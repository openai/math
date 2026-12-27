module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.RegImage.Extraction
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Comparator.RegImage.Packet
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.SampleSpec.Core
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.ChipAligned

import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Flight

/-!
# Unpacking signed columns
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Comparator.RegImage.PairProof

open Common Plate BSDSpec.RegImage

open Cord ExtQ P6.SampleSpec
open scoped TensorProduct

lemma reindexes (V : P4.Coeff) (n : ℕ) :
    Reindexes (profile V) (profile (V.shift n)) n (Equiv.refl _) :=
  ⟨V.shift_conj n, fun p g => V.shift_act n p g⟩

variable {V U : Cord meshQ} {A : P4.Coeff} (f : Coordinates V A)

/-- Turn coordinates into kernel elements, up to orientation. -/
def back (ε : ℚ) : (A.ι → ℚ) →ₗ[ℚ] V.space :=
  ε • f.coord.symm.toLinearMap

theorem back_bijective {ε : ℚ} (hs : ε * ε = 1) :
    Function.Bijective (back f ε) := by
  have h : Function.Involutive (fun w : V.space => ε • w) := by intro x; simp [smul_smul,hs]
  exact h.bijective.comp f.coord.symm.bijective

variable {K : Type} [Field K] [CharZero K]

theorem sum_send (ε : ℚ) (x : K ⊗[ℚ] V.space) :
    ∑ j, f.send K x j ⊗ₜ[ℚ] back f ε (Pi.single j 1) = ε • x := by
  induction x using induction_emb with
  | emb w =>
    have ht (q : ℚ) (v : V.space) :
        (q : K) ⊗ₜ[ℚ] v = emb K (q • v) := by
      rw [map_smul]
      change _ = q • (1 : K) ⊗ₜ[ℚ] v
      rw [TensorProduct.smul_tmul', Rat.smul_def,mul_one]
    simp only [f.send_emb,ht,← map_sum,← map_smul,← Pi.single_smul,smul_eq_mul,mul_one,
      Finset.univ_sum_single]
    simp [back]
  | add a b ha hb =>
    simp [TensorProduct.add_tmul, Finset.sum_add_distrib, ha,hb, smul_add]
  | smul a x hx =>
    simp only [map_smul, Pi.smul_apply,← TensorProduct.smul_tmul', ← Finset.smul_sum, hx, smul_comm a ε]

variable {i : V.space →ₗ[ℚ] U.space} {p : U.space →ₗ[ℚ] ℚ}

theorem sum_send_seq (ε : ℚ) (x : K ⊗[ℚ] V.space) :
    ∑ j, f.send K x j ⊗ₜ[ℚ] (i ∘ₗ back f ε) (Pi.single j 1) =
      i.baseChange K (ε • x) := by
  rw [← sum_send f, map_sum]
  simp

def accords (x : (unit meshQ).Ext V) (m : BSDSpec.Samples.Mark (profile A)) : Prop :=
  f.Aligned x ((markEquiv A).symm m)

theorem accords_mark (x : (unit meshQ).Ext V) (c : V.Letter) :
    accords f x (markEquiv A (f.mark c)) ↔ Matches x c := by
  rw [accords, Equiv.symm_apply_apply]
  constructor
  · rintro ⟨d,h,e⟩
    obtain rfl := f.mark_injective e
    exact h
  · exact fun h => ⟨_,h,rfl⟩

theorem mark_surj :
    Function.Surjective (fun c => markEquiv A (f.mark c)) := by
  refine (markEquiv A).surjective.comp ?_
  intro s
  refine ⟨⟨(f.send ℂ).symm s.arch, fun ℓ g => (f.send _).symm (s.z ℓ g)⟩,
    P4.Symbol.ext ?_ ?_⟩
  · rw [Coordinates.mark_arch]; exact (f.send ℂ).apply_symm_apply _
  · funext ℓ g; rw [Coordinates.mark_z]; exact (f.send _).apply_symm_apply _

theorem extraction
    (h : V.SeqQ U (unit meshQ) i p) (hv : V.Negative) (hu : U.Honest)
    {ε κ : ℚ} (hs : ε * ε = 1) (hk : κ ≠ 0) :
    Extraction (profile A) (packet U) (i ∘ₗ back f ε) p κ
      (accords f (ε • (κ • h.cls))) where
  injective := (h.inj ()).comp (back_bijective f hs).injective
  middle y := (h.ex () y).trans (back_bijective f hs).surjective.exists
  gal_pr := h.right.aug_gal hu
  gal_slot ℓ g x := by
    obtain ⟨x,rfl⟩ := (f.send _).surjective x
    rw [actQ_eq, ← f.send_gal, columns, columns]
    erw [sum_send_seq f (i := i) ε x, sum_send_seq f (i := i) ε (V.gal ℓ g x)]
    change U.gal ℓ g _ = _
    rw [← h.left.gal hv.toHonest hu, map_rat_smul]
  real_lift := h.exists_real_lift hu
  F_lift := by
    obtain ⟨v,hv',hp⟩ := h.exists_F_lift hu
    exact ⟨v,⟨hv',hp⟩,fun y ⟨hy,e⟩ => h.F_ext hv hu hy hv' (e.trans hp.symm)⟩
  marks m := by
    obtain ⟨c,rfl⟩ := mark_surj f m
    have hs' : ε ≠ 0 := fun h0 => zero_ne_one (by rwa [h0,zero_mul] at hs)
    rw [← mark_smul, ← map_smul, accords_mark, smul_comm ε κ,
      matches_smul_iff κ hk, ← matches_smul_iff ε hs',smul_smul,hs,one_smul,h.matches_iff hv hu]
    simp only [columns,mark_arch,mark_z,f.mark_arch,f.mark_z,Letter.arch_smul,Letter.z_smul,
      Pi.smul_apply,← sum_send_seq f]
    rfl

open Mesh Sing
open scoped Common.Analytic

local notation "here" => arch (placeQ ())

theorem coord_fetch (E : EC ℚ) (n : ℕ) (x) :
    (E.coordinates n).coord x = E.fetchEquiv here ℚ x := by
  funext j
  have h := (E.coordinates n).send_emb (K := ℚ) x j
  rw [E.coordinates_send, Rat.cast_id] at h
  change E.fetch _ ℚ (inflateN (E.pt here) ℚ 1 (1 ⊗ₜ[ℚ] x)).val j = _ at h
  rw [inflateN_tmul,one_smul] at h
  change E.fetch _ ℚ (bCoeff _ _ x.val) j = _ at h
  rw [E.fetch_bCoeff] at h
  simpa [E.fetchEquiv_apply] using h.symm

/-- Untwisted inverse of ε times fetch. -/
def rep (E : EC ℚ) (ε : ℚ) : (E.cofShape → ℚ) →ₗ[ℚ] E.qp.cordOne.space :=
  ε • (E.fetchEquiv here ℚ).symm.toLinearMap

theorem rep_eq (E : EC ℚ) (ε : ℚ) (n : ℕ) :
    rep E ε = back (E.coordinates n) ε := by
  have : (E.coordinates n).coord = E.fetchEquiv here ℚ :=
    LinearEquiv.ext (coord_fetch E n)
  rw [back,this]
  rfl

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Comparator.RegImage.PairProof
