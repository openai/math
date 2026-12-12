module

public import OAI.AlgebraicGeometry.ZilberPink.Transfer.Tile
public import OAI.AlgebraicGeometry.ZilberPink.Transfer.Optimality

/-!
# Tile API
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink
open AG Set

open OAI.NumberTheory.Transcendence.Groups (FI)
namespace Tile
variable (T : Tile)
variable {r s : ℕ} {J : FI}

@[fun_prop] lemma qmorph_coord (i : Fin r) : QMorph (T.coord i) :=
  qmorph_pi_iff.mpr fun _ => qmorph_apply _
@[fun_prop] lemma qmorph_reindex (f : Fin s → Fin r) : QMorph (T.reindex f) :=
  qmorph_pi_iff.mpr fun _ => qmorph_apply _
@[fun_prop] lemma qmorph_fst : QMorph (T.fst (r := r) (J := J)) :=
  qmorph_pi_iff.mpr fun _ => qmorph_apply _
@[fun_prop] lemma qmorph_snd : QMorph (T.snd (r := r) (J := J)) :=
  qmorph_pi_iff.mpr fun _ => qmorph_apply _

@[fun_prop] lemma morph_coord (i : Fin r) : Morph (T.coord i) := (T.qmorph_coord _).morph
@[fun_prop] lemma morph_reindex (f : Fin s → Fin r) : Morph (T.reindex f) := (T.qmorph_reindex _).morph
@[fun_prop] lemma morph_fst : Morph (T.fst (r := r) (J := J)) := T.qmorph_fst.morph
@[fun_prop] lemma morph_snd : Morph (T.snd (r := r) (J := J)) := T.qmorph_snd.morph

def pair (x : T.Pow r) (y : J → ℂ) : T.Ext r J := Sum.elim x y

@[simp] lemma fst_pair (x : T.Pow r) (y : J → ℂ) : T.fst (T.pair x y) = x := rfl
@[simp] lemma snd_pair (x : T.Pow r) (y : J → ℂ) : T.snd (T.pair x y) = y := rfl
@[simp] lemma pair_fst_snd (z : T.Ext r J) : T.pair (T.fst z) (T.snd z) = z :=
  funext (by rintro (_|_) <;> rfl)

lemma ext_pair {z w : T.Ext r J} (h : T.fst z = T.fst w) (k : T.snd z = T.snd w) : z = w := by
  rw [← T.pair_fst_snd z, h, k, T.pair_fst_snd]

@[fun_prop] lemma morph_pair {S : Type} [Var S] {f : S → T.Pow r} {g : S → J → ℂ}
    (hf : Morph f) (hg : Morph g) : Morph (fun x => T.pair (f x) (g x)) :=
  morph_pi_iff.mpr (by rintro (_|_); exact hf.apply _; exact hg.apply _)

@[fun_prop] lemma qmorph_pair {S : Type} [Var S] [QForm S] {f : S → T.Pow r} {g : S → J → ℂ}
    (hf : QMorph f) (hg : QMorph g) : QMorph (fun x => T.pair (f x) (g x)) :=
  qmorph_pi_iff.mpr (by rintro (_|_); exact hf.apply _; exact hg.apply _)

lemma base_eq (r : ℕ) : T.base r = ⋂ i, T.coord i ⁻¹' T.M := ext fun _ => by rw [mem_iInter]; rfl

lemma fst_image_subset {Z : Set (T.Ext r J)} (h : Z ⊆ T.space r J) :
    T.fst '' Z ⊆ T.base r := image_subset_iff.mpr h

lemma amp_stable : ClosureInvariant (T.amp (r := r) (J := J)) :=
  fun _ => (amplitude_stable _).congr (zcl_image_zcl T.morph_fst)

@[simp] lemma amp_zcl (Z : Set (T.Ext r J)) : T.amp (zcl Z) = T.amp Z := T.amp_stable Z

lemma amp_mono {Z W : Set (T.Ext r J)} (h : Z ⊆ W) : T.amp Z ≤ T.amp W :=
  amplitude_mono _ (image_mono h)

@[simp] lemma defectZ_zcl (Z : Set (T.Ext r J)) : T.defectZ (zcl Z) = T.defectZ Z := by
  rw [defectZ, amp_zcl, dimZ_zcl]; rfl

lemma opt_min {Z X : Set (T.Ext r J)} (h : ZI Z) (hs : Z ⊆ X) :
    ∃ W, T.Opt X W ∧ Z ⊆ W ∧
      ∀ U, ZI U → Z ⊆ U → U ⊆ X → T.defectZ W ≤ T.defectZ U :=
  exists_optimalFor_min T.amp_stable h hs

lemma opt_ge {Z X : Set (T.Ext r J)} (h : ZI Z) (hs : Z ⊆ X) :
    ∃ W, T.Opt X W ∧ Z ⊆ W ∧ T.defectZ W ≤ T.defectZ Z :=
  exists_optimalFor T.amp_stable h hs

variable {T}
namespace Spec
variable (hs : T.Spec)
include hs

lemma zc_base : ZC (T.base r) := by
  rw [base_eq]; exact zc_iInter fun _ => hs.closedM.preimage (T.morph_coord _)

lemma defined_base : Defined (T.base r) := by
  rw [base_eq]; exact defined_iInter fun _ => hs.definedM.preimage (T.qmorph_coord _)

lemma zc_space : ZC (T.space r J) := hs.zc_base.preimage T.morph_fst

lemma defined_space : Defined (T.space r J) := hs.defined_base.preimage T.qmorph_fst

lemma sp {Z : Set (T.Pow r)} (h : ZI Z) (hz : Z ⊆ T.base r) : T.special r (T.scl Z) :=
  (hs.least h hz).1.1

lemma sp_fst {Z : Set (T.Ext r J)} (h : ZI Z) (hz : Z ⊆ T.space r J) :
    T.special r (T.scl (T.fst '' Z)) :=
  hs.sp (h.image T.morph_fst) (T.fst_image_subset hz)

lemma minimal {Z W : Set (T.Pow r)} (hW : T.special r W) (h : Z ⊆ W) :
    T.scl Z ⊆ W :=
  specialClosure_min_zcl _ hW (zcl_minimal h (hs.closed hW))

lemma amp_le {Z : Set (T.Ext r J)} {W : Set (T.Pow r)} (hW : T.special r W)
    (h : Z ⊆ T.fst ⁻¹' W) : T.amp Z ≤ dimZ W :=
  dimZ_mono (hs.minimal hW (image_subset_iff.mpr h))

end Spec

variable {X Z W : Set (T.Ext r J)} {n m : ℕ}

lemma Opt.ltZ (h : T.Opt X Z) (hW : ZI W) (hWX : W ⊆ X) (hZW : Z ⊂ W) :
    T.defectZ Z < T.defectZ W :=
  h.lt_of_ssubset T.amp_stable hW hWX hZW

lemma Opt.lt_amp (h : T.Opt X Z) (hW : ZI W) (hWX : W ⊆ X) (hZW : Z ⊂ W) :
    T.amp Z < T.amp W := by
  have := dimZ_mono hZW.1
  have := h.lt_of_ssubset T.amp_stable hW hWX hZW
  omega

lemma Opt.comp (h : T.Opt X Z) (hs : T.Spec) (hz : Z ⊆ T.space r J) :
    Comp (X ∩ T.fst ⁻¹' T.scl (T.fst '' Z)) Z := by
  refine ⟨h.irr, subset_inter h.subset
    (image_subset_iff.mp (subset_specialClosure _)), ?_⟩
  intro U hU hZU hU'
  by_contra hne
  have hlt := h.lt_amp hU (hU'.trans inter_subset_left) ⟨hZU,fun a => hne (hZU.antisymm a)⟩
  exact hlt.not_ge (hs.amp_le (hs.sp_fst h.irr hz) (hU'.trans inter_subset_right))

section

variable {ι : Type} (P : Set (MvPolynomial ι ℤ))

lemma zeros_eq : zeros P = ⋂ p ∈ P, (fun x => MvPolynomial.aeval x p) ⁻¹' {(0 : ℂ)} := by
  ext; rw [mem_iInter₂]; rfl

lemma Cheap.mono {p : MvPolynomial ι ℤ} (h : Cheap n p) (le : n ≤ m) : Cheap m p :=
  ⟨h.1.trans le,fun _ => (h.2 _).trans le⟩

variable [Finite ι]

lemma zc_zeros : ZC (zeros P) := by
  rw [zeros_eq]
  exact zc_iInter fun p => zc_iInter fun _ =>
    zc_singleton.preimage (by fun_prop)

lemma defined_zeros : Defined (zeros P) := by
  rw [zeros_eq]
  have h : Defined ({0} : Set ℂ) := defined_singleton.mpr fun _ => by simp
  exact defined_iInter fun p => defined_iInter fun _ => h.preimage (by fun_prop)

end

lemma IntInput.subset (h : T.IntInput n X) : X ⊆ T.space r J := by
  obtain ⟨_, _, rfl⟩ := h; exact inter_subset_left

lemma IntInput.zc (h : T.IntInput n X) (hs : T.Spec) : ZC X := by
  obtain ⟨_, _, rfl⟩ := h; exact hs.zc_space.inter (zc_zeros _)

lemma IntInput.defined (h : T.IntInput n X) (hs : T.Spec) : Defined X := by
  obtain ⟨_, _, rfl⟩ := h; exact hs.defined_space.inter (defined_zeros _)

lemma IntInput.mono (h : T.IntInput n X) (le : n ≤ m) : T.IntInput m X := by
  obtain ⟨P,h,rfl⟩ := h; exact ⟨P,fun _ hp => (h _ hp).mono le,rfl⟩

lemma IntOutput.mono (h : T.IntOutput n Z) (le : n ≤ m) : T.IntOutput m Z := by
  obtain ⟨_,h,k⟩ := h; exact ⟨_, h.mono le, k⟩

lemma Bound.mono {n' m' : ℕ} (h : T.Bound n m) (hn : n' ≤ n) (hm : m ≤ m') :
    T.Bound n' m' :=
  fun r J pos hr hJ X Z hX hZ =>
    (h r J pos (hr.trans hn) (hJ.trans hn) X Z (hX.mono hn) hZ).mono hm

end Tile
end OAI.AlgebraicGeometry.ZilberPink
