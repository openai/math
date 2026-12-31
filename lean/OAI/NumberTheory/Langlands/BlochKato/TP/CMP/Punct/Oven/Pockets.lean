module

public import OAI.NumberTheory.Langlands.BlochKato.TP.CMP.Punct.Oven.Bill
import OAI.NumberTheory.Langlands.BlochKato.TP.CMP.Punct.Oven.Heated

/-!
# Permanent tests

For depth a (clamped to nonnegative), take pin cuts at depth a
on every tested axis except z, on which we use a permanent pin.
We will use these pockets as finite resolution denominators.

We also allow a fork, replacing one pin by a leaf. Admissibility
means that, in conjunction with the other pins, the leaf is guarded
by a pin. This allows pockets to compare over a leaf shift, reflecting
a deep denominator up to explicitly quantified loss.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.CMP.Punct
namespace Oven

open Studio Filter Function

variable {K : Type} [Group K] [TopologicalSpace K] [IsTopologicalGroup K]
  [CompactSpace K] [MeasurableSpace K] [BorelSpace K] (F : Oven K)
  {A B : Finset ℕ} {i j : ℕ} {c d e : Paint K} {a b : ℝ}

variable {B' : Finset ℕ} {C : Set (Paint K)}

theorem den_mono (h : A ⊆ B) (de : d ≤ e) : F.den A d C ≤ F.den B e C :=
  iSup_mono fun _ => iSup_mono fun _ => F.V_mono h (by gcongr)

theorem den_insert :
    F.den A d (insert c C) = F.V A (d-c) ⊔ F.den A d C :=
  iSup_insert ..

theorem den_away (h : F.Away A c) : F.den A (d+c) C = F.den A d C :=
  iSup_congr fun _ => iSup_congr fun _ => by
    rw [← sub_add_eq_add_sub]
    exact F.V_plus h

def depth (a : ℝ) (i : ℕ) : ℝ := if i = F.z then F.b i else max a 0

def tooth (a : ℝ) (i : ℕ) := F.pin i (F.depth a i)

def comb (B : Finset ℕ) (a : ℝ) : Set (Paint K) := F.tooth a '' B

abbrev pocket (A : Finset ℕ) (d) (B : Finset ℕ) (a : ℝ) :=
  F.den A d (F.comb B a)

theorem depth_nonneg (a i) : 0 ≤ F.depth a i := by
  unfold depth; split
  · exact (F.pos _).le
  exact le_max_right ..

theorem tooth_nonneg (a i) : 0 ≤ F.tooth a i := F.pin_nonneg (F.depth_nonneg ..)

theorem tooth_mono (hab : a ≤ b) (i) : F.tooth a i ≤ F.tooth b i := by
  apply needle_mono
  unfold depth; split
  · exact le_rfl
  exact max_le_max hab le_rfl

theorem tooth_mem (hi : i ∈ B) (a) : F.tooth a i ∈ F.comb B a := ⟨_,hi,rfl⟩

theorem tooth_axes (hi : i ∈ B) (a) : (F.tooth a i).axes ⊆ B := needle_axes _ _ hi

theorem comb_paid (B a) : F.Paid B (F.comb B a) (∏ i ∈ B, F.depth a i) := by
  obtain ⟨l,h,p,u,c,r⟩ := exists_tags_fee F.t (shortRoad K) B
    (fun i => Pole.pin K (drop F.v (F.depth a i)))
    (fun _ _ => (Pole.pin_nonneg _).mpr (drop_nonneg _ (F.depth_nonneg ..)))
  exact ⟨l,h,p,u,c, by simpa [t] using r⟩

theorem comb_anchored (B a) : F.Anchored B (F.comb B a) :=
  fun _ hi => ⟨_, F.depth_nonneg .., F.F.guard_mem (F.tooth_mem hi a) (F.tooth_nonneg ..)⟩

theorem comb_insert :
    F.comb (insert i B) a = insert (F.tooth a i) (F.comb B a) := by simp [Set.image_insert_eq, comb]

theorem pocket_le : F.pocket A d B a ≤ F.V A d :=
  Fuel.deno_sub _ _ (fun _ hc => (F.comb_paid B a).reg.nonneg hc)

theorem pocket_one (hi : i ∈ B) : F.V A (d-F.tooth a i) ≤ F.pocket A d B a :=
  Fuel.single _ _ (F.tooth_mem hi a)

theorem pocket_insert :
    F.pocket A d (insert i B) a = F.V A (d-F.tooth a i) ⊔ F.pocket A d B a := by
  rw [pocket, comb_insert, den_insert]

theorem pocket_bound {q : Submodule F.E.R F.F.A}
    (h : ∀ i ∈ B, F.V A (d-F.tooth a i) ≤ q) : F.pocket A d B a ≤ q := by
  apply iSup₂_le
  rintro _ ⟨_,hi,rfl⟩; exact h _ hi

theorem pocket_empty (A d a) : F.pocket A d ∅ a = ⊥ :=
  le_bot_iff.mp (F.pocket_bound (by simp))

theorem pocket_mono {A' : Finset ℕ} (h : A ⊆ A') (de : d ≤ e)
    (k : B ⊆ B') (ab : a ≤ b) : F.pocket A d B b ≤ F.pocket A' e B' a :=
  F.pocket_bound fun _ hi =>
    (F.V_mono h (sub_le_sub de (F.tooth_mono ab _))).trans (F.pocket_one (k hi))

abbrev fork (A : Finset ℕ) (i : ℕ) (d c : Paint K) (a : ℝ) :=
  F.den (insert i A) d (insert c (F.comb A a))

structure Prong (A : Finset ℕ) (i : ℕ) (c : Paint K) (a g : ℝ) : Prop where
  leaf : Leaf A i c
  nn : 0 ≤ g
  guard : F.F.Guard (insert c (F.comb A a)) (F.pin i g)

theorem fork_eq :
    F.fork A i d c a = F.V (insert i A) (d-c) ⊔ F.pocket (insert i A) d A a :=
  F.den_insert

theorem pin_prong (hi : i ∉ A) (hb : 0 ≤ b) (a) : F.Prong A i (F.pin i b) a b :=
  ⟨Leaf.pin F hi hb,hb,F.F.guard_mem (Set.mem_insert _ _) (F.pin_nonneg hb)⟩

namespace Prong

variable {F} {g : ℝ} (h : F.Prong A i c a g)
include h

theorem paid : F.Paid (insert i A) (insert c (F.comb A a))
    (F.price i c * ∏ j ∈ A, F.depth a j) :=
  (F.comb_paid A a).add h.leaf

theorem anchored : F.Anchored (insert i A) (insert c (F.comb A a)) :=
  (F.comb_anchored A a).add h.nn h.guard

theorem fork_le : F.fork A i d c a ≤ F.V (insert i A) d :=
  Fuel.deno_sub _ _ (fun _ hc => h.paid.reg.nonneg hc)

theorem ensures (hv : F.Ready (insert i A) d) :
    F.V (insert i A) (d-F.pin i g) ≤ F.fork A i d c a :=
  (h.paid.fresh hv).guard h.guard

theorem deep (hv : F.Ready (insert i A) d) (ab : a ≤ b) (bg : g ≤ F.depth b i) :
    F.pocket (insert i A) d (insert i A) b ≤ F.fork A i d c a := by
  rw [pocket_insert]
  refine sup_le ((F.V_sub (sub_le_sub le_rfl (needle_mono _ bg))).trans (h.ensures hv)) ?_
  rw [fork_eq]
  exact (F.pocket_mono le_rfl le_rfl le_rfl ab).trans le_sup_right

theorem reflect (hv : F.Ready (insert i A) d) (ab : a ≤ b)
    (bg : F.depth a i + g ≤ F.depth b i) :
    F.V (insert i A) d ⊓ F.pocket (insert i A) (d+c) (insert i A) b ≤
      F.pocket (insert i A) d (insert i A) a := by
  let s := F.tooth a i
  have g' : F.V (insert i A) ((d+c) - F.tooth b i) ≤
      F.fork A i ((d+c) - s) c a := by
    apply le_trans _ (h.ensures ((hv.plus h.leaf.axes).less
      (F.tooth_axes (Finset.mem_insert_self ..) a)))
    apply F.V_sub
    rw [sub_sub]; apply sub_le_sub le_rfl
    unfold tooth; rw [← map_add]
    exact needle_mono _ bg
  rw [fork_eq, show d+c-s-c = d-s by abel] at g'
  have low := sub_le_self (d+c) (F.tooth_nonneg a i)
  have upper : F.pocket (insert i A) (d+c) (insert i A) b ≤
      F.V (insert i A) (d-s) ⊔ F.pocket (insert i A) (d+c) A a := by
    rw [pocket_insert]
    exact sup_le (g'.trans (sup_le_sup le_rfl (F.den_mono le_rfl low)))
      ((F.pocket_mono le_rfl le_rfl le_rfl ab).trans le_sup_right)
  rw [F.pocket_insert (d := d)]
  refine (inf_le_inf le_rfl upper).trans ?_
  have low' : F.V (insert i A) (d-s) ≤ F.V (insert i A) d :=
    F.V_sub (sub_le_self _ (F.tooth_nonneg ..))
  rw [sup_comm (F.V _ (d-s)), ← inf_sup_assoc_of_le _ low', sup_comm (_ ⊓ _)]
  have b := F.comb_paid A a
  exact sup_le_sup le_rfl ((F.fresh hv b.fin b.reg
    (fun c hc => (b.axes c hc).trans (Finset.subset_insert ..))).reflect (b.monic h.leaf))

theorem tight (hv : F.Ready A d) (hi : i ∈ F.I) (hw : F.w d i ≤ F.price i c) :
    F.V A d ⊓ F.fork A i d c a ≤ F.pocket A d A a :=
  (F.comb_paid A a).tight hv (F.comb_anchored _ _) h.leaf hi h.anchored hw

theorem cover (hv : F.Ready A d) (hi : i ∈ F.I) (hw : F.price i c ≤ F.w d i) :
    F.V (insert i A) d ≤ F.V A d ⊔ F.fork A i d c a :=
  (F.comb_paid A a).cover hv (F.comb_anchored _ _) h.leaf hi h.anchored hw

end Prong

theorem tight (hv : F.Ready A d) (hi : i ∉ A) (hi' : i ∈ F.I)
    (hw : F.w d i ≤ F.depth a i) :
    F.V A d ⊓ F.pocket (insert i A) d (insert i A) a ≤ F.pocket A d A a := by
  rw [pocket, comb_insert]
  exact (F.pin_prong hi (F.depth_nonneg ..) a).tight hv hi' (by simpa)

end Oven
end OAI.NumberTheory.Langlands.BlochKato.TP.CMP.Punct
