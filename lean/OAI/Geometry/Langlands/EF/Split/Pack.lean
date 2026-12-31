module

public import OAI.Geometry.Langlands.EF.SplitAPI.SplitAPI
public import OAI.Geometry.Langlands.EF.Compactor
import OAI.Geometry.Langlands.EF.Split.Hole
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import OAI.Geometry.Langlands.EF.FS.FastSum

/-!
# Packing sparse posts by contraction with tags

Part of the Euclidean flats proof.
-/


set_option autoImplicit false

noncomputable section

namespace OAI.Geometry.Langlands.EF.Split

namespace Pack

abbrev Duo (m s : ℕ) (A : Type) := Row (Fin m) A × Row (Fin s) A

variable {u w s : ℕ} {A : Type} [Bits A] (C : Compactor)
  (hw : 1 + width A + u ≤ w)
  (hs : 2 ^ u ≤ s)
  (hl : Nat.clog 2 s ≤ 2 * u)

include hw hl in
theorem tc_pack :
    TC (2 * C.c * s * w) (compact C (n := s) (A := A)) := by
  refine (tc_compact C).mono ?_
  have hj : 1 + width A + Nat.clog 2 s + 1 ≤ 2 * w := by omega
  linear_combination C.c * s * hj

include hw hs hl in
/-- Pair of rows; right row may be longer. -/
theorem one :
    Can u w 1 ((6 * C.c + 8) * s * w)
      (fun z : Duo (2 ^ u) s A => bag z.1 = bag z.2)
      (fun z => (bag z.1).Nodup) := by
  let a : A := bits.symm (fun _ => false)
  have hF : Can u w 0 s (fun z : Duo (2 ^ u) s A => Fits (2 ^ u) z.2) :=
    .basic ((tv_fits _).rewire .snd)
  have hG := (Hole.active C hw).comp
    (TC.fst.pair ((tc_resize (n := s) a _).comp .snd))
  have ht := (hF.restrict.both hG).comp (TC.fst.pair ((tc_pack C hw hl).comp .snd))
  refine Can.monoV (ht.congrD (fun _ hx => hx) ?_) ?_
  · intro z _
    dsimp only
    constructor
    · rintro ⟨hf, h⟩
      rwa [hf.bag_resize, bag_compact] at h
    · intro h
      have hf : Fits (2 ^ u) (compact C z.2) := (packed_compact _ _).fits (by
        rw [bag_compact, ← h]
        simpa using card_bag_le z.1)
      exact ⟨hf, by rw [hf.bag_resize, bag_compact, h]⟩
  · have h1 : 1 ≤ w := by omega
    linear_combination (4 * C.c + 7) * w * hs + s * h1

variable {n : ℕ} (k : ℕ)

include hw hs hl in
theorem manyPrefix :
    Can u w k ((6 * C.c + 9) * n * s * w)
      (fun z : Fin n → Duo (2 ^ u) s A => ∀ i, bag (z i).1 = bag (z i).2)
      (fun z => (∀ i, (bag (z i).1).Nodup) ∧ ∀ i, k ≤ i.val → bag (z i).1 = 0) := by
  let D (z : Fin n → Duo (2 ^ u) s A) :=
    (∀ i, (bag (z i).1).Nodup) ∧ ∀ i, k ≤ i.val → bag (z i).1 = 0
  let j := Fin.castLE (min_le_left n k)
  have hP : Can u w (Nat.card (Fin (min n k)) * 1)
      (Nat.card (Fin (min n k)) * ((6 * C.c + 8) * s * w))
      (fun z => ∀ i, bag (z (j i)).1 = bag (z (j i)).2) D :=
    .pi fun i =>
      ((one C hw hs hl).comp (.rewire (.eval (j i)))).weaken fun _ hx => hx.1 _
  have hQ : Can u w 0 (n * s) (fun z : Fin n → Duo (2 ^ u) s A =>
      ∀ i, k ≤ i.val → bag (z i).2 = 0) := by
    apply Can.basic
    simp_rw [iv_forall]
    refine (TV.finprod (n := fun _ => s) ?_).mono (by simp [FS.sum_const])
    intro i
    by_cases hi : k ≤ i.val
    · have he (z : Row (Fin s) A) : (k ≤ i.val → bag z = 0) ↔ Fits 0 z := by
        simp [hi, bag_eq_zero, Fits]
      simp_rw [he]
      exact (tv_fits _).rewire (Rewire.snd.comp (.eval i))
    · simp [hi]
      exact TV.one.mono (Nat.zero_le _)
  refine Can.mono ((hP.both hQ.restrict).congrD (fun _ hx => hx) ?_) (by simp) ?_
  · intro z hz
    constructor
    · rintro ⟨hp, hq⟩ i
      by_cases hi : k ≤ i.val
      · rw [hz.2 i hi, hq i hi]
      · exact hp ⟨i.val, by omega⟩
    · intro he
      exact ⟨fun _ => he _, fun i hi => (he i).symm.trans (hz.2 i hi)⟩
  · rw [Nat.card_fin]
    have h1 : 1 ≤ w := by omega
    linear_combination ((6 * C.c + 8) * s * w) * min_le_left n k +
      (n * s) * h1

/-- Flag: the bag is nonzero. -/
def occupied {A : Type} {m : ℕ} (z : Row (Fin m) A) : Bool :=
  !(same (fun j => (z j).1) (fun _ => false))

theorem occupied_false {A : Type} {m : ℕ} (z : Row (Fin m) A) :
    occupied z = false ↔ bag z = 0 := by
  simp [occupied, funext_iff, bag_eq_zero]

include hw hs hl in
/-- A pool of pairs where at most `k` left bags are nonzero. -/
theorem many {ι : Type} [Fintype ι] (hn : Fintype.card ι = n)
    (hn' : Nat.clog 2 n + 1 ≤ 4 * s * w) :
    Can u w k ((12 * C.c + 15) * n * s * w)
      (fun z : ι → Duo (2 ^ u) s A => ∀ i, bag (z i).1 = bag (z i).2)
      (fun z => (∀ i, (bag (z i).1).Nodup) ∧
        Fintype.card {i // occupied (z i).1 = true} ≤ k) := by
  let e := (Fintype.equivFinOfCardEq hn).symm
  let X := ι → Duo (2 ^ u) s A
  let f (z : X) (j : Fin n) := occupied (z (e j)).1
  have h1 : 1 ≤ w := by omega
  have hm : 1 ≤ 2 ^ u := Nat.one_le_pow _ _ (by decide)
  have hf : TC (6 * n * s * w) (fun z => (f z, fun j => z (e j))) := by
    unfold f occupied
    tvolume
    simp [FS.sum_const]
    linear_combination n*(2*hm + 6*hs + 6*s*h1)
  have ht := (C.tc_pull n (Duo (2 ^ u) s A)).comp hf
  refine Can.monoV (((manyPrefix C hw hs hl k).comp ht).congrD ?_ ?_) ?_
  · intro z hz
    refine ⟨fun _ => hz.1 _, fun i hi => ?_⟩
    rw [← occupied_false, Bool.eq_false_iff]
    change ¬ f z (C.perm (f z) i) = true
    rw [C.spec, not_lt]
    exact le_trans (by
      rw [Nat.card_eq_fintype_card, Fintype.card_congr
        (Equiv.subtypeEquiv e (q := fun i => occupied (z i).1 = true) (fun _ => Iff.rfl))]
      exact hz.2) hi
  · intro z _
    exact ((C.perm (f z)).trans e).forall_congr_right (q := fun i => bag (z i).1 = bag (z i).2)
  · simp [Duo, Row]
    have hw' : 1 + width A ≤ w := by omega
    linear_combination C.c * n * (hn' + (1 + width A)*hs + 2*s*hw')

abbrev Chops (b c m s : ℕ) (A : Type) :=
  Fin b → Row (BitVec c × Fin m) A × Row (Fin s) A

variable {b c : ℕ}

def Sparse (k : ℕ) {m : ℕ} {A : Type} (z : Chops b c m s A) : Prop :=
  (∀ i, (bag (z i).1).Nodup) ∧ Fintype.card
    {p : Fin b × BitVec c // occupied (fun j => (z p.1).1 (p.2, j)) = true} ≤ k

include hw hs hl in
/-- Left rows chopped up into colored pieces; guess colors on the right. -/
theorem chopped (hc : c ≤ w) (hn : Nat.clog 2 (b * 2 ^ c) + 1 ≤ 4 * s * w) :
    Can u w k ((12 * C.c + 26) * (b * 2 ^ c) * s * w)
      (fun z : Chops b c (2 ^ u) s A => ∀ i, bag (z i).1 = bag (z i).2)
      (Sparse k) := by
  let X := Chops b c (2 ^ u) s A × (Fin b → Fin s → BitVec c)
  let f (x : X) (p : Fin b × BitVec c) : Duo (2 ^ u) s A :=
    (fun j => (x.1 p.1).1 (p.2, j), slice (x.1 p.1).2 (x.2 p.1) p.2)
  have tf : TC (6 * (b * 2 ^ c) * s * w) f := by
    have e (r t : BitVec c) : decide (r = t) = same r t := by
      apply Bool.eq_iff_iff.mpr
      simp
    unfold f slice
    simp_rw [e]
    tvolume
    simp [FS.sum_const, card_word]
    have h1 : 1 ≤ w := by omega
    linear_combination b*2^c*s*(2*h1 + 4*hc)
  have hm := ((many C hw hs hl k (by simp [card_word]) hn).comp tf).weaken
    (E := fun x => Sparse k x.1) (by
      intro x hx
      refine ⟨fun p => ?_, hx.2⟩
      simpa only [bag_slice_fst] using nodup_bag_slice _ Prod.fst p.2 (hx.1 p.1))
  have hd : Can u w 0 (4 * b * s * c) (fun x : X =>
      ∀ i j, ((x.1 i).2 j).1 = false → x.2 i j = 0) := by
    apply Can.basic
    have e (v : Bool) (t : BitVec c) :
        (v = false → t = 0) ↔ (bif v then 0 else t) = 0 := by cases v <;> simp
    simp_rw [e, iv_forall]
    tvolume
    simp [FS.sum_const]
    exact le_of_eq (by ring)
  let R (x : X) := ∀ i, Coloring (x.1 i).1 (x.1 i).2 Prod.fst 0 (x.2 i)
  have hcR := (hm.both hd.restrict).congrD (Q := R) (fun _ hx => hx) (by
    intro x _
    simp only [f, R, Coloring, bag_slice_fst, Prod.forall, forall_and]
    exact and_comm)
  refine Can.monoV ((hcR.guessD ?_).congrD (fun _ hx => hx) ?_) ?_
  · intro z hz g g' h h'
    exact funext fun i => Coloring.unique (hz.1 i) (h i) (h' i)
  · intro z hz
    constructor
    · rintro ⟨_, h⟩ i
      exact (h i).sound
    · intro h
      choose g hg using fun i => Coloring.complete (hz.1 i) (h i) Prod.fst 0
      exact ⟨g, hg⟩
  · simp
    have hK : 1 ≤ 2 ^ c := Nat.one_le_pow _ _ (by decide)
    linear_combination 5*b*s*(hc + w*hK)

/-- Length of row before chopping. -/
abbrev big (c m : ℕ) := 2 ^ c * m

def ord (c m : ℕ) : BitVec c × Fin m ≃ Fin (big c m) :=
  ((wrd c).symm.prodCongr (.refl _)).trans finProdFinEquiv

/-- Bound for number of occupied pieces after chopping packed rows. -/
theorem chop_le {m : ℕ} {A : Type} (x : Fin b → Row (Fin (big c m)) A)
    (hp : ∀ i, Packed (x i)) :
    Fintype.card {p : Fin b × BitVec c //
      occupied (fun j => x p.1 (ord c m (p.2, j))) = true} * m ≤
        (∑ i, (bag (x i)).card) + b * m := by
  let O := {p : Fin b × BitVec c // occupied (fun j => x p.1 (ord c m (p.2, j))) = true}
  have h (p : O) (j : Fin m) : (ord c m (p.val.2, j)).val < (bag (x p.val.1)).card + m := by
    have hh := p.property
    rw [← Bool.not_eq_false, occupied_false, bag_eq_zero] at hh
    simp only [not_forall, Bool.not_eq_false] at hh
    obtain ⟨t, ht⟩ := hh
    have := (hp p.val.1 _).mp ht
    have val (k : Fin m) : (ord c m (p.val.2, k)).val =
        k.val + m * ((wrd c).symm p.val.2).val := rfl
    rw [val] at this ⊢
    omega
  let f (r : O × Fin m) : Σ i, Fin ((bag (x i)).card + m) :=
    ⟨r.1.val.1, ⟨_, h r.1 r.2⟩⟩
  have hf : Function.Injective f := by
    intro r t e
    have e₁ := congrArg Sigma.fst e
    have e₂ := (ord c m).injective
      (show ord c m (r.1.val.2, r.2) = ord c m (t.1.val.2, t.2) from
        Fin.ext (congrArg (·.2.val) e))
    rw [Prod.mk.injEq] at e₂
    exact Prod.ext (Subtype.ext (Prod.ext e₁ e₂.1)) e₂.2
  simpa [Fintype.card_sigma, Finset.sum_add_distrib, O] using Fintype.card_le_of_injective f hf

include hw in
theorem whole (hc : c ≤ u) (hb : b.log2 ≤ 2 ^ u) :
    let s := big c (2 ^ u)
    Can u w (128 * b) ((14 * C.c + 26) * (b * 2 ^ c) * s * w)
      (fun z : Fin b → Duo s s A => ∀ i, bag (z i).1 = bag (z i).2)
      (fun z => (∀ i, (bag (z i).1).Nodup) ∧
        ∑ i, (bag (z i).1).card ≤ 64 * b * 2 ^ u) := by
  intro s
  have hc' : c ≤ w := by omega
  have hm : 0 < 2 ^ u := by positivity
  have hK : 1 ≤ 2 ^ c := Nat.one_le_pow _ _ (by decide)
  have hs : 2 ^ u ≤ s := Nat.le_mul_of_pos_left _ hK
  have hl : Nat.clog 2 s ≤ 2 * u := by
    rw [show s = 2 ^ (c+u) from (pow_add ..).symm, Nat.clog_pow _ _ (by decide)]
    omega
  have hn : Nat.clog 2 (b * 2 ^ c) + 1 ≤ 4 * s * w := by
    have h : Nat.clog 2 (b * 2 ^ c) ≤ b.log2 + 1 + c := by
      rw [Nat.clog_le_iff_le_pow (by decide), pow_add]
      exact Nat.mul_le_mul_right _ Nat.lt_log2_self.le
    have h₁ : s ≤ s * w := Nat.le_mul_of_pos_right _ (by omega)
    have h₂ : w ≤ s * w := Nat.le_mul_of_pos_left _ (by omega)
    rw [mul_assoc]
    omega
  let f (z : Fin b → Duo s s A) (i : Fin b) :=
    let y := compact C (z i).1
    (fun j => y (ord c (2 ^ u) j), (z i).2)
  have tf : TC (b * (2 * C.c * s * w)) f := by
    unfold f
    tvolume [tc_pack C hw hl]
    simp [FS.sum_const]
  have e (z : Fin b → Duo s s A) i : bag (f z i).1 = bag (z i).1 :=
    (bag_equiv _ _).trans (bag_compact ..)
  refine Can.monoV (((chopped C hw hs hl (128*b) hc' hn).comp tf).congrD ?_ ?_) ?_
  · intro z hz
    refine ⟨fun i => by rw [e]; exact hz.1 i, ?_⟩
    apply le_of_mul_le_mul_right _ hm
    refine (chop_le (c := c) (fun i => compact C (z i).1)
      (fun i => packed_compact _ _)).trans ?_
    simp only [bag_compact]
    refine (Nat.add_le_add_right hz.2 _).trans ?_
    ring_nf
    omega
  · intro z _
    simp_rw [e]
    rfl
  · linear_combination 2*C.c*b*s*w*hK

variable {v : ℕ}

def left (x : Post u c v) : Row (Topic u c) (Topic u c × BitVec v) :=
  fun j => ((x.1 j).1, j, (x.1 j).2)

theorem can_pack (hw : 1 + (u + c + v) + u ≤ w) (hc : c ≤ u) (hb : b.log2 ≤ 2 ^ u) :
    Can u w (128 * b) ((14 * C.c + 26) * (b * 2 ^ c) * big c (2 ^ u) * w)
      (fun x : Fin b → Post u c v => ∀ i, (x i).Matches)
      (fun x => ∑ᶠ i, (x i).load ≤ 64 * b * 2 ^ u) := by
  let e : Fin (big c (2 ^ u)) ≃ Topic u c :=
    Fintype.equivOfCardEq (by simp [Topic, big, card_word, mul_comm])
  let f (x : Fin b → Post u c v) (i : Fin b) :=
    (fun j => left (x i) (e j), fun j => (x i).2 (e j))
  have tf : TC 0 f := by unfold f left; tvolume; simp
  refine ((whole C (w := w) (by simpa [Topic] using hw) hc hb).comp tf).congrD ?_ ?_
  · intro x hx
    simp only [f, bag_equiv]
    constructor
    · intro i
      rw [nodup_bag]
      exact fun j _ k _ he => congrArg Prod.fst he
    · simp only [card_bag, ← Nat.card_eq_fintype_card]
      rw [finsum_eq_sum_of_fintype] at hx
      exact hx
  · intro x _
    refine forall_congr' fun i => ?_
    simp only [f, bag_equiv]
    exact eq_comm.trans (bag_eq_iff _ _)

end Pack

open Filter

/-- Packing interface from a compactor. -/
public theorem pack (C : Compactor) (W V c : ℕ) (hW : V + 3 ≤ W) :
    ∃ D : ℕ, ∀ᶠ u : ℕ in atTop, ∀ B : ℕ, B.log2 ≤ 2 ^ u →
      ∃ X : (Fin B → Post u c (V * u)) × (Fin (128 * B) → TagPins u (W * u)) → ℤ,
        TV (D * B * u * 2 ^ u) X ∧
        ∀ x : Fin B → Post u c (V * u), ∑ᶠ i, (x i).load ≤ 64 * B * 2 ^ u →
          iv (∀ i, (x i).Matches) = ∑ᶠ y, X (x, y) * ∏ᶠ j, tag (y j) := by
  refine ⟨(14 * C.c + 26) * 2^c * 2^c * W + 128 * (1 + W + W), ?_⟩
  filter_upwards [eventually_ge_atTop (c+1)] with u hu
  intro B hb
  have hw : 1 + (u + c + V * u) + u ≤ W * u := by
    linear_combination u*hW + hu
  obtain ⟨X, hv, hx⟩ := Pack.can_pack C hw (by omega) hb
  refine ⟨X, hv.mono ?_, hx⟩
  simp [TagPins, card_word, Pack.big]
  exact le_of_eq (by ring)

end OAI.Geometry.Langlands.EF.Split
