module

public import OAI.ArithmeticGeometry.Langlands.Viaduct.Badge.Sleeve
public import OAI.NumberTheory.Langlands.TransverseStable
public import OAI.NumberTheory.Langlands.WireSys.OfCategory
import OAI.NumberTheory.Langlands.AFExact

/-!
# Internal stable resources yield matching high-rank pair of maps
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

open OAI.NumberTheory.Langlands

/-! ## Internal stable resources -/

namespace OAI.ArithmeticGeometry.Langlands.Viaduct.Badge

open scoped Ac
open Filter

variable {D : Ac.{0}} [Tensor D] [Abel D] [Measured D] [TensorMeasured D]

variable (D)

abbrev whole := WireSys.ofCategory D

abbrev stable := batteryFilter (len D)

structure FlexPack : Prop where
  packs : Packs (whole D).mass
  compress : (TFun.id D).Compresses (len D)

variable {D}

instance : (stable D).NeBot :=
  batteryFilter.neBot (len_tUnit D) len_tObj

namespace FlexPack

variable (h : FlexPack D)
include h

lemma iso {X Y : D} (e : len D X = len D Y) :
    ∀ᶠ T in stable D, Nonempty (IsoA (X ⊗ₒ T) (Y ⊗ₒ T)) :=
  h.compress.iso ((TFun.id D).covered X) ((TFun.id D).covered Y) e

lemma split {X Y : D} {f : Mor X Y} (i : f.Monic) :
    ∀ᶠ T in stable D, ∃ s, (f ▷ₐ T) ≫ₐ s = aid _ :=
  h.compress.mono ((TFun.id D).covered Y) i

end FlexPack

variable {W : Ac.{0}} [Tensor W] {r : W → ℝ} {F : TFun W D}

/-- Compression on a dense functor gives internal compression. -/
theorem inside (d : F.SubquotDense) (c : F.Compresses r) :
    (TFun.id D).Compresses (len D) where
  mass _ := rfl
  all_sizes x hx := by
    obtain ⟨X, e⟩ := c.all_sizes x hx
    exact ⟨F X, (c.mass X).trans e⟩
  ambient {U X i} Y m e := by
    have := c.neBot
    obtain ⟨Z, mz, ⟨f⟩, s, g⟩ :=
      ((batteryFilter.mass r).and ((c.iso (d U) (d Y) e).and (c.mono (d X) m))).exists
    refine ⟨F Z, (c.mass Z).trans mz, s ≫ₐ f.hom, ?_⟩
    erw [← Mor.seq_assoc, g, Mor.aid_seq]
    exact f.hom_isIso

end OAI.ArithmeticGeometry.Langlands.Viaduct.Badge

/-! ## Stably align two maps of high column rank -/

namespace OAI.ArithmeticGeometry.Langlands.Viaduct.Badge

open scoped Ac
open Filter

variable {D : Ac.{0}} [Tensor D] [Abel D] [Measured D] [TensorMeasured D]

namespace FlexPack

open CategoryTheory.Langlands

variable {U V T X : D}

omit [Tensor D] [Measured D] [TensorMeasured D] in
private lemma coord {a : Mor T U} {p : Mor U X} (s : ShortExactA a p)
    (split : ∃ r, a ≫ₐ r = aid T) (d : IsoA X V) :
    ∃ e : IsoA U (bip T V), a ≫ₐ e.hom = bip.inl := by
  obtain ⟨r, hr⟩ := split
  have hi : Mor.IsIso (a ≫ₐ r) := by rw [hr]; exact .aid T
  refine ⟨(s.lift_isIso hi d.hom_isIso).iso, ?_⟩
  rw [Mor.IsIso.iso_hom]
  apply bip.ext_in
  · simp [hr]
  · rw [Mor.seq_assoc, bip.lift_snd, ← Mor.seq_assoc, s.exact.seq_eq_zero]
    simp

variable (h : FlexPack D)
include h

lemma align {a b : Mor T U} (ma : a.Monic) (mb : b.Monic) :
    ∀ᶠ X in stable D, ∃ e : IsoA (U ⊗ₒ X) (U ⊗ₒ X),
      (a ▷ₐ X) ≫ₐ e.hom = b ▷ₐ X := by
  have sa : ShortExactA a a.range.proj := ⟨ma, a.exact_range, a.range.proj_epic⟩
  have sb : ShortExactA b b.range.proj := ⟨mb, b.exact_range, b.range.proj_epic⟩
  have g := add_left_cancel (((len D).add sa).symm.trans ((len D).add sb))
  apply (((h.split ma).and (h.split mb)).and (h.iso g)).mono
  rintro X ⟨⟨fa, fb⟩, ⟨d⟩⟩
  obtain ⟨e, he⟩ := coord (tRight_exact X sa) fa d
  obtain ⟨e', he'⟩ := coord (tRight_exact X sb) fb (.refl _)
  refine ⟨e.trans e'.symm, ?_⟩
  rw [IsoA.trans_hom, IsoA.symm_hom, ← Mor.seq_assoc]
  erw [he, ← he', Mor.seq_assoc, e'.hom_inv, Mor.seq_aid]
  rfl

lemma splitQ (K : Sb T) : ∀ᶠ X in stable D, ∃ s, s ≫ₐ (K.proj ▷ₐ X) = aid _ :=
  h.compress.epi ((TFun.id D).covered T) K.proj_epic

omit h in
private lemma into {K : Sb T} {s : Mor (K.quot ⊗ₒ X) (T ⊗ₒ X)}
    (hs : s ≫ₐ (K.proj ▷ₐ X) = aid _) {a : Mor T U} (ha : a.ker ≤ K) :
    Mor.Monic (s ≫ₐ (a ▷ₐ X)) := by
  have z : a.ker.incl ≫ₐ K.proj = 0 := by
    apply Mor.ext
    intro x
    simpa using ha (a.ker.incl_mem x)
  have z' : (a.ker.incl ▷ₐ X) ≫ₐ (K.proj ▷ₐ X) = 0 := by
    rw [← wr_seq, z]
    exact (tRight X).map_zero _ _
  have e := (tRight_exact X).map_exact a.exact_ker
  apply Mor.monic_iff.mpr
  intro x hx
  rw [Mor.seq_apply] at hx
  obtain ⟨y, hy⟩ := e.exists_of_eq_zero hx
  rw [← Mor.aid_apply x]
  erw [← hs, Mor.seq_apply, ← hy, ← Mor.seq_apply, z', Mor.zero_apply]

omit h [Abel D] [Measured D] [TensorMeasured D] in
private lemma flatten {a b : Mor T U} {s : Mor V (T ⊗ₒ X)} {Y}
    {e : IsoA ((U ⊗ₒ X) ⊗ₒ Y) ((U ⊗ₒ X) ⊗ₒ Y)}
    (g : ((s ≫ₐ (a ▷ₐ X)) ▷ₐ Y) ≫ₐ e.hom = (s ≫ₐ (b ▷ₐ X)) ▷ₐ Y) :
    ∃ d : IsoA (U ⊗ₒ (X ⊗ₒ Y)) (U ⊗ₒ (X ⊗ₒ Y)),
      ((s ▷ₐ Y) ≫ₐ (tAssoc ..).hom) ≫ₐ
        (((a ▷ₐ (X ⊗ₒ Y)) ≫ₐ d.hom) - (b ▷ₐ (X ⊗ₒ Y))) = 0 := by
  refine ⟨(tAssoc ..).symm.trans (e.trans (tAssoc ..)), ?_⟩
  have n (f : Mor T U) :
      ((s ▷ₐ Y) ≫ₐ (tAssoc ..).hom) ≫ₐ (f ▷ₐ (X ⊗ₒ Y)) =
        (((s ≫ₐ (f ▷ₐ X)) ▷ₐ Y) ≫ₐ (tAssoc ..).hom) := by
    rw [wr_seq, Mor.seq_assoc, Mor.seq_assoc, tAssoc_nat, tMap_aid]
  rw [Mor.seq_sub, sub_eq_zero, ← Mor.seq_assoc, n, n, IsoA.trans_hom,
    IsoA.trans_hom, IsoA.symm_hom, Mor.seq_assoc, IsoA.hom_inv_seq, ← Mor.seq_assoc, g]

/-- Error rank charged to kernel lengths. -/
lemma thread (a b : Mor T U) :
    ∃ Z, len D Z = 1 ∧ ∃ d : IsoA (U ⊗ₒ Z) (U ⊗ₒ Z),
      (len D).rk (((a ▷ₐ Z) ≫ₐ d.hom) - (b ▷ₐ Z)) ≤
        2 * len D T - (len D).rk a - (len D).rk b := by
  let K := a.ker ⊔ b.ker
  have ev : ∀ᶠ X in stable D, len D X = 1 := batteryFilter.mass (len D)
  obtain ⟨X, mx, s, hs⟩ := (ev.and (h.splitQ K)).exists
  have ma := into hs (show a.ker ≤ K from le_sup_left)
  have mb := into hs (show b.ker ≤ K from le_sup_right)
  obtain ⟨Y, my, e, he⟩ := (ev.and (h.align ma mb)).exists
  obtain ⟨d, hd⟩ := flatten he
  have mz : len D (X ⊗ₒ Y) = 1 := by rw [len_tObj, mx, my, one_mul]
  refine ⟨_, mz, d, ?_⟩
  have f : Mor.Monic (s ▷ₐ Y) := (tRight_exact Y).map_monic (.of_seq ma)
  have bound := (len D).rk_add_le_of_seq_zero hd
  rw [(len D).rk_monic (f.seq (tAssoc ..).hom_monic), len_tObj T, mz,
    mul_one, len_tObj, my, mul_one, len_tObj, mx, mul_one] at bound
  linarith only [bound, (len D).sb_add_quot K, (len D).sb_sup_le a.ker b.ker,
    (len D).ker_add_rk a, (len D).ker_add_rk b]

end FlexPack

end OAI.ArithmeticGeometry.Langlands.Viaduct.Badge
