module

public import OAI.NumberTheory.Langlands.BlochKato.TP.CMP.Punct.Oven.Stripe
public import OAI.NumberTheory.Langlands.BlochKato.TP.CMP.Punct.Oven.Row

/-!
# Radial block parameters
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.CMP.Punct
namespace Oven

open Studio Filter Function
open scoped _root_.Topology Classical

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K]
  [MeasurableSpace K] [BorelSpace K] (F : Oven K)
  {A B : Finset ℕ} {i j : ℕ} {c d e : ℕ → Paint K} {a b : ℝ}

abbrev Axis := ↥(F.I.erase F.z)

theorem openAx (i : F.Axis) : F.OpenAxis i.val :=
  (Finset.mem_erase.mp i.prop).symm

abbrev toAx (h : F.OpenAxis i) : F.Axis := ⟨i,Finset.mem_erase.mpr h.symm⟩

open Finset

def active (t : F.Axis → WithTop ℝ) :=
  insert F.z ((univ.filter (fun k => t k = ⊤)).image Subtype.val)

variable {t t' : F.Axis → WithTop ℝ}

theorem active_sub (t) : F.active t ⊆ F.I := by
  apply insert_subset F.perm
  intro _ h
  obtain ⟨k,-,rfl⟩ := mem_image.mp h
  exact (F.openAx k).1

theorem active_z (t) : F.z ∈ F.active t := mem_insert_self ..

theorem mem_active (k : F.Axis) : k.val ∈ F.active t ↔ t k = ⊤ := by
  simp [active,(F.openAx k).2]


theorem compare_set (z : F.z ∈ B) (p : A ⊆ F.I)
    (h : ∀ i : F.Axis, i.val ∈ A → i.val ∈ B) : A ⊆ B := by
  intro i a
  by_cases e : i = F.z
  · rwa [e]
  exact h (F.toAx ⟨p a,e⟩) a

theorem active_eq (z : F.z ∈ A) (p : A ⊆ F.I)
    (h : ∀ i : F.Axis, t i = ⊤ ↔ i.val ∈ A) : F.active t = A :=
  Subset.antisymm (F.compare_set z (F.active_sub _) fun _ => by rw [mem_active,h]; exact id)
    (F.compare_set (F.active_z _) p fun _ => by rw [mem_active,h]; exact id)

theorem act_mono : Monotone F.active := by
  intro _ _ h
  refine F.compare_set (F.active_z _) (F.active_sub _) fun i => ?_
  rw [mem_active,mem_active]
  exact fun x => top_unique (x.ge.trans (h i))

@[simp] theorem active_top : F.active ⊤ = F.I :=
  F.active_eq F.perm le_rfl fun i => iff_of_true rfl (F.openAx i).1

theorem active_bounded (h : ∀ i, t i ≠ ⊤) : F.active t = {F.z} :=
  F.active_eq (by simp) (singleton_subset_iff.mpr F.perm) fun i => by simp [h,(F.openAx i).2]

theorem active_update {k : F.Axis} (hk : t k = ⊤) (u : WithTop ℝ) :
    F.active t = insert k.val (F.active (update t k u)) := by
  apply F.active_eq (mem_insert_of_mem (F.active_z _))
    (insert_subset (F.openAx _).1 (F.active_sub _))
  intro l
  rw [mem_insert,mem_active,← Subtype.ext_iff]
  by_cases e : l = k <;> simp [e,hk]

end Oven

namespace Oven.Stripe

section
variable {ι : Type} {s s' : ι → ℝ} {t t' : ι → WithTop ℝ}

def Live (s : ι → ℝ) (t : ι → WithTop ℝ) := ∀ i, (s i : WithTop ℝ) < t i

theorem live_top : Live s ⊤ := fun _ => WithTop.coe_lt_top _

theorem Live.mono (h : Live s t) (f : s' ≤ s) (g : t ≤ t') : Live s' t' :=
  fun i => (WithTop.coe_le_coe.mpr (f i)).trans_lt ((h i).trans_le (g i))

variable [DecidableEq ι] {i : ι}
open Function

theorem Live.lo (h : Live s t) {b : ℝ} (hb : s i < b) : Live s (update t i b) := by
  intro j; by_cases e : j = i
  · simpa [e]
  simpa [e] using h j

theorem Live.hi (h : Live s t) (y : t i = ⊤) (b : ℝ) : Live (update s i b) t := by
  intro j; by_cases e : j = i
  · simp [e,y]
  simpa [e] using h j
end

open Studio Filter Function
open scoped _root_.Topology Classical
open Finset Octave.Tile
variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Stabilizers K]
  [MeasurableSpace K] [BorelSpace K]
  {F : Oven K} [F.Oiled] {O : Octave K F.v} (S : Stripe O)
  {s s' : F.Axis → ℝ} {t t' : F.Axis → WithTop ℝ}
  {i j k l : F.Axis} {a b r u : ℝ}

abbrev mass (i : F.Axis) := (S.tile i).mass

def tab (i : F.Axis) : WithTop ℝ → ℝ :=
  WithTop.recTopCoe 0 fun b => b * S.mass i - F.b i

def rib (i : F.Axis) (a : ℝ) (b : WithTop ℝ) :=
  F.air i (S.tab i b) - S.post i a

def twist (s : F.Axis → ℝ) (t : F.Axis → WithTop ℝ) :=
  ∑ i, S.rib i (s i) (t i)

omit [F.Oiled] in
theorem lower (f : s' ≤ s) (g : t ≤ t') :
    F.Lower (F.active t') (S.twist s t) (S.twist s' t') := by
  apply lower_sum
  intro i _
  unfold rib post
  simp only [sub_eq_add_neg]
  refine Lower.add ?_ (.of_le (neg_le_neg (post_mono _ (f i))))
  by_cases e : t' i = ⊤
  · exact .air ((F.mem_active i).mpr e)
  refine .of_le (F.air_mono ?_)
  have h := g i
  generalize t' i = b at *
  generalize t i = a at *
  cases b with
  | top => contradiction
  | coe b =>
    cases a with
    | top => simp at h
    | coe a =>
      exact sub_le_sub (mul_le_mul_of_nonneg_right (WithTop.coe_le_coe.mp h)
        (mass_pos _).le) le_rfl

theorem rib_pass {A : Finset ℕ} (z : F.z ∈ A) (p : A ⊆ F.I)
    (hi : i.val ∈ A) (a b) : F.Pass A (S.rib i a b) := by
  rw [rib,sub_eq_add_neg]
  exact (F.air_pass hi (p hi) _).add ((S.tile i).post_pass (F.openAx i).2 p hi z _).neg

omit [F.Oiled] in
theorem rib_price (i : F.Axis) (a b : ℝ) :
    F.Price i (S.rib i a b) ((b-a) * S.mass i - F.b i) := by
  rw [rib,sub_eq_add_neg,show (b-a)*S.mass i - F.b i = S.tab i b + -(a*S.mass i) by
    change _ = b * S.mass i - F.b i + _; ring]
  exact (F.air_price ..).add ((S.tile i).price (F.openAx i).2 _).neg

private theorem partial_wide (R : Finset F.Axis) (ni : i ∉ R) :
    F.Wide i (∑ j ∈ R, S.rib j (s j) (t j)) (F.b i) := by
  induction R using Finset.induction with
  | empty => simpa using F.wide_zero (i := i)
  | @insert j R y ih =>
    obtain ⟨e,h⟩ : i ≠ j ∧ i ∉ R := by simpa using ni
    rw [sum_insert y,add_comm]
    nth_rw 1 [←add_zero (F.b i)]
    apply (ih h).add
    have p := S.rib_pass (A := {j.val,F.z}) (by simp)
      (insert_subset (F.openAx j).1 (singleton_subset_iff.mpr F.perm))
      (i := j) (by simp) (s j) (t j)
    exact p.free (by simp [show i.val ≠ j.val from fun h => e (Subtype.ext h), (F.openAx i).2])

theorem girth (hb : t i = (b : WithTop ℝ)) :
    F.girth (S.twist s t) i = (b - s i) * S.mass i := by
  rw [twist,← sum_erase_add _ _ (mem_univ i),hb]
  simpa using ((S.partial_wide (s := s) (t := t) _ (notMem_erase i univ)).add
    (S.rib_price i (s i) b)).girth

theorem good (h : Live s t) : F.Good (F.active t) (S.twist s t) := by
  unfold twist
  generalize (univ : Finset F.Axis) = R
  induction R using Finset.induction with
  | empty => simpa using good_zero (F.active_sub t)
  | @insert i R ni ih =>
    rw [sum_insert ni,add_comm]
    by_cases e : i.val ∈ F.active t
    · exact ih.plus (S.rib_pass (F.active_z t) (F.active_sub t) e _ _)
    have pass := S.rib_pass (mem_insert_of_mem (F.active_z t))
      (insert_subset (F.openAx i).1 (F.active_sub t)) (i := i) (mem_insert_self ..)
    have y : t i ≠ ⊤ := by rwa [Ne, ← mem_active]
    obtain ⟨u,v⟩ := WithTop.ne_top_iff_exists.mp y
    rw [←v]
    apply ih.spectator e (F.openAx i).2 (pass ..) (S.rib_price ..)
    rw [(S.partial_wide _ ni).girth, add_sub_cancel]
    exact mul_pos (sub_pos.mpr (WithTop.coe_lt_coe.mp (by rw [v]; exact h i))) (mass_pos _)

section
omit [F.Oiled]

omit [Stabilizers K] in
private theorem change_i {G : Type} [AddCommGroup G] (i : F.Axis)
    (f g : F.Axis → G) (h : ∀ j, j ≠ i → f j = g j) :
    ∑ j, f j = (∑ j, g j) + (f i-g i) := by
  rw [←sum_erase_add _ f (mem_univ i),←sum_erase_add _ g (mem_univ i),
      add_assoc,add_sub_cancel]
  congr 1
  exact sum_congr rfl (fun j e => h j (mem_erase.mp e).1)

theorem twist_right (s) (ht : t i = ⊤) (c : WithTop ℝ) :
    S.twist s (update t i c) = S.twist s t + F.air i (S.tab i c) := by
  rw [twist, twist,change_i i _ (fun j => S.rib j (s j) (t j)) (fun _ h => by rw [update_of_ne h]),
    update_self, ht, rib, rib, show S.tab i ⊤ = 0 from rfl, map_zero]
  abel

theorem twist_left (s t) (i : F.Axis) (b : ℝ) :
    S.twist (update s i b) t = S.twist s t - S.post i (b - s i) := by
  rw [twist, twist,change_i i _ (fun j => S.rib j (s j) (t j)) (fun _ h => by rw [update_of_ne h]),
    update_self, rib, rib,map_sub]
  abel

end

def block (s t) := S.pane (F.active t) (S.twist s t)

def knot (s t) (i j : F.Axis) (r) := S.net (F.active t) (S.twist s t) i j r

theorem block_mono (f : s' ≤ s) (g : t ≤ t') : S.block s t ≤ S.block s' t' :=
  (S.lower f g).pane S (F.act_mono g)

theorem knot_mono (f : s' ≤ s) (g : t ≤ t') :
    S.knot s t i j r ≤ S.knot s' t' i j r :=
  (S.lower f g).net S (F.act_mono g)

theorem knot_anti (h : a ≤ b) : S.knot s t i j b ≤ S.knot s t i j a := S.net_anti h

theorem knot_symm : S.knot s t i j r = S.knot s t j i r := S.symm

theorem block_solid (h : Live s t) : Solid (S.block s t) := S.pane_solid (S.good h)

theorem flag (h : Live s t) (hi : t i = ⊤) :
    F.Flag (F.active t) (S.twist s t) i :=
  ⟨S.good h,F.active_z t, (F.mem_active _).mpr hi,(F.openAx i).2⟩

theorem two (h : Live s t) (hi : t i = ⊤) (hj : t j = ⊤) (ij : i ≠ j) :
    F.Pair (F.active t) (S.twist s t) i j :=
  ⟨S.flag h hi,S.flag h hj, fun e => ij (Subtype.ext e)⟩

theorem knot_le (h : Live s t) (hi : t i = ⊤) (hj : t j = ⊤) (ij : i ≠ j) :
    S.knot s t i j r ≤ S.block s t := S.net_le (S.two h hi hj ij)

theorem knot_zero (h : Live s t) (hi : t i = ⊤) (hj : t j = ⊤) (ij : i ≠ j)
    (p : r ≤ 0) : S.knot s t i j r = S.block s t := S.net_zero (S.two h hi hj ij) p

theorem start (h : Live s t) (w : s i < b) :
    F.Opening (F.active (update t i b)) i (S.twist s (update t i b)) :=
  ⟨S.good (h.lo w), by simp [mem_active], (F.openAx i).1,(F.openAx i).2⟩

theorem start_width (hb : b = s i + r) :
    F.girth (S.twist s (update t i b)) i = r * S.mass i := by
  rw [S.girth (update_self ..),hb,add_sub_cancel_left]

private theorem pane_air (hi : t i = ⊤) (d) (c) :
    S.pane (F.active t) (d + F.air i c) = S.pane (F.active t) d := by
  unfold pane; rw [F.box_air ((F.mem_active _).mpr hi)]

private theorem larger (hi : t i = ⊤) (s b) (k l r) :
    S.net (insert i.val (F.active (update t i b))) (S.twist s (update t i b)) k l r =
      S.net (F.active t) (S.twist s t) k l r := by
  rw [← F.active_update hi,S.twist_right _ hi,S.net_air ((F.mem_active _).mpr hi)]

private theorem large (hi : t i = ⊤) (s b) :
    S.pane (insert i.val (F.active (update t i b))) (S.twist s (update t i b)) =
      S.block s t := by
  rw [← F.active_update hi,S.twist_right _ hi,S.pane_air hi]
  rfl

theorem divide (h : Live s t) (hi : t i = ⊤) (w : s i < b) :
    S.block s (update t i b) ⊔ S.block (update s i b) t = S.block s t ∧
    Disjoint (S.block s (update t i b)) (S.block (update s i b) t) := by
  have e := S.split (S.start h w) (S.girth (update_self ..)) (F.active_z _)
  rw [← S.twist_left,S.large hi,S.large hi] at e
  exact e

theorem exchange (h : Live s t) (hi : t i = ⊤) (hj : t j = ⊤) (ij : i ≠ j)
    (rp : 0 < r) :
    S.block s (update t i (↑(s i+r))) ⊔ S.knot s t i j r = S.block s t ∧
    Disjoint (S.block s (update t i (↑(s i+r)))) (S.knot s t i j r) := by
  have w := lt_add_of_pos_right (s i) rp
  have e := S.complement (S.start h w) (S.start_width rfl) (S.flag (h.lo w) (i := j)
    (by rwa [update_of_ne ij.symm]))
  rw [S.larger hi,S.large hi] at e
  exact e

theorem straddle (h : Live s t) (hi : t i = ⊤) (hj : t j = ⊤) (ij : i ≠ j)
    (hk : t k = ⊤) (hl : t l = ⊤) (kl : k ≠ l) (ik : i ≠ k) (il : i ≠ l)
    (rp : 0 < r) :
    S.knot s t k l u ≤ S.knot s (update t i (↑(s i+r))) k l u ⊔ S.knot s t i j r := by
  have w := lt_add_of_pos_right (s i) rp
  have e := S.across (S.start h w) (S.start_width rfl)
    (S.flag (h.lo w) (i := j) (by rwa [update_of_ne ij.symm]))
    (S.two (h.lo w) (by rwa [update_of_ne ik.symm]) (by rwa [update_of_ne il.symm]) kl)
    (t := u)
  rw [S.larger hi,S.larger hi] at e
  exact e

theorem chop (h : Live s t) (hi : t i = ⊤)
    (hk : t k = ⊤) (hl : t l = ⊤) (kl : k ≠ l) (ik : i ≠ k) (il : i ≠ l)
    (w : s i < b) :
    S.knot s t k l r ≤ S.knot s (update t i b) k l r ⊔ S.knot (update s i b) t k l r := by
  have e := S.separate (S.start h w) (S.girth (update_self ..))
    (S.two (h.lo w) (by rwa [update_of_ne ik.symm]) (by rwa [update_of_ne il.symm]) kl)
    (t := r)
  rw [← S.twist_left, S.larger hi,S.larger hi] at e
  exact e

end Oven.Stripe
end OAI.NumberTheory.Langlands.BlochKato.TP.CMP.Punct
