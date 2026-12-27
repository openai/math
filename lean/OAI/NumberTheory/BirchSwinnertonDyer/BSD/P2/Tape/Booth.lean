module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Tape.Unison
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Tape.Growth
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.LatticeGap
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.H.Depth.Length


@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory Filter Topology

namespace BSD.P2.Tape
open SharedCat H

variable {A : Arith} {F : Level} {X Y Z : A.C}

structure Booth (A : Arith) (F : Level) where
  v : Place F
  s : ℝ
  hs : 0 ≤ s

variable [Shifts A] {T : Tape A}

namespace Booth

variable (i : Booth A F)

def Allowed (p : Nat.Primes) := i.v.below ℚ ≠ .finite p

abbrev d := A.shiftAt F i.v i.s

/-- On wide tapes, the kernel for projection onto the pin quotient. -/
def base (T : Tape A) (X : A.C) : T.ChoirLine X :=
  fun a => cylL (T.mute i.v i.s a) X

/-- Passing pair of cuts in a pin quotient and a local reduction,
represented by their preimages under projection. Only what happens at wide tapes
is relevant; in particular, no requirements on the family outside this domain. -/
structure Cast (U : T.ChoirLine X) (M : Subobject X) : Prop where
  lower {a} (ha : i.d.cost ≤ a) : i.base T X a ≤ U a
  move {p : Nat.Primes} (hp : i.Allowed p) {a b} (ha : i.d.cost ≤ a) (h : a ≤ b) :
    pullCut (T.noiseRadix X p a b) (U b) = U a
  local_le : i.d.down X ≤ M
  passes {a} (ha : i.d.cost ≤ a) : T.Reads F (U a) M

structure ExactCast (U : T.ChoirLine X) (M : Subobject X) : Prop extends i.Cast U M where
  /-- codimension = colength -/
  tight {a} (ha : i.d.cost ≤ a) : dirDist ⊤ (U a) = dgap ⊤ M

omit [Shifts A] in
lemma allowed : ∀ᶠ p in cofinite, i.Allowed p := off_place_eventually i.v

variable {p : Nat.Primes} {a b : ℝ}
    {U V : T.ChoirLine X} {M N : Subobject X}

lemma off (hp : i.Allowed p) (r : ℝ) : i.d.Coprm (A.shiftP p r) :=
  off_place A hp i.s r

omit [Shifts A] in
lemma codim_pair (R S : Cut X) :
    dirDist ⊤ (R ⊓ S) + dirDist ⊤ (R ⊔ S) = dirDist ⊤ R + dirDist ⊤ S := by
  rw [dirDist_inf, top_inf_eq, add_assoc]
  congr 1
  rw [← dirDist_add_dirDist le_top (le_sup_right (a := R) (b := S)), dirDist_sup, dirDist_self,
    sup_idem, zero_add, add_comm]

variable [H.Good A] [T.Good] [T.Detection]

omit [H.Good A] [T.Detection] in
lemma codim_base (ha : i.d.cost ≤ a) :
    dirDist ⊤ (i.base T X a) = i.d.cost * mass X := by
  rw [base, cylL, ← tensorCut_top_top, dirDist_tensorCut_right, size_cut_top,
    dirDist_top_left, size_cut_top, T.mass_obj, T.size_mute _ i.hs,
    posPart_of_nonneg (i.d.cost_nonneg.trans ha), posPart_of_nonneg (sub_nonneg.mpr ha)]
  unfold d
  ring

lemma slides (hp : i.Allowed p) : Slides (i.base T X) p := by
  intro a b h
  simp only [base, cylL, noiseRadix, pullCut_whiskerRight, T.pull_mute h i.hs hp]

lemma codim_move (ha : i.d.cost ≤ a) (h : a ≤ b) (hp : i.Allowed p)
    {R} (hR : i.base T X b ≤ R) :
    dirDist ⊤ (pullCut (T.noiseRadix X p a b) R) = dirDist ⊤ R := by
  let f := T.noiseRadix X p a b
  have m := dirDist_pullCut_le f ⊤ R
  rw [pullCut_top] at m
  have n := dirDist_pullCut_le f R (i.base T X b)
  have z := dirDist_add_dirDist le_top (pullCut_mono f hR)
  rw [i.slides hp h] at z n
  rw [i.codim_base ha, ← i.codim_base (T := T) (ha.trans h), ← dirDist_add_dirDist le_top hR] at z
  exact le_antisymm m (by linarith only [n,z])

lemma dir_move (ha : i.d.cost ≤ a) (h : a ≤ b) (hp : i.Allowed p)
    {R S} (hR : i.base T X b ≤ R) (hS : i.base T X b ≤ S) :
    dirDist (pullCut (T.noiseRadix X p a b) R) (pullCut (T.noiseRadix X p a b) S) =
      dirDist R S := by
  have z := i.codim_move ha h hp (le_inf hR hS)
  rw [pullCut_inf, dirDist_inf, top_inf_eq, dirDist_inf, top_inf_eq, i.codim_move ha h hp hR] at z
  exact add_left_cancel z

lemma sup_move (ha : i.d.cost ≤ a) (h : a ≤ b) (hp : i.Allowed p)
    {R S} (hR : i.base T X b ≤ R) (hS : i.base T X b ≤ S) :
    pullCut (T.noiseRadix X p a b) (R ⊔ S) =
      pullCut (T.noiseRadix X p a b) R ⊔ pullCut (T.noiseRadix X p a b) S := by
  let f := T.noiseRadix X p a b
  have z := codim_pair (pullCut f R) (pullCut f S)
  rw [← pullCut_inf, i.codim_move ha h hp (le_inf hR hS), i.codim_move ha h hp hR,
    i.codim_move ha h hp hS, ← codim_pair R S] at z
  symm
  refine eq_of_le_of_size_eq (sup_le (pullCut_mono _ le_sup_left)
    (pullCut_mono _ le_sup_right)) ?_
  have e := (add_left_cancel z).trans (i.codim_move ha h hp (hR.trans le_sup_left)).symm
  simpa only [dirDist_top_left, sub_right_inj] using e

variable {i}

lemma Cast.codim (c : i.Cast U M) (ha : i.d.cost ≤ a) :
    dirDist ⊤ (U a) = dirDist ⊤ (U i.d.cost) := by
  obtain ⟨p,hp⟩ := i.allowed.exists
  rw [← c.move hp le_rfl ha, i.codim_move le_rfl ha hp (c.lower ha)]

lemma Cast.dir (c : i.Cast U M) (k : i.Cast V N) (ha : i.d.cost ≤ a) :
    dirDist (U a) (V a) = dirDist (U i.d.cost) (V i.d.cost) := by
  obtain ⟨p,hp⟩ := i.allowed.exists
  rw [← c.move hp le_rfl ha, ← k.move hp le_rfl ha,
    i.dir_move le_rfl ha hp (c.lower ha) (k.lower ha)]

variable [Neutral X]

omit [H.Good A] [T.Detection] in
lemma Cast.inf (c : i.Cast U M) (k : i.Cast V N) :
    i.Cast (fun a => U a ⊓ V a) (M ⊓ N) where
  lower ha := le_inf (c.lower ha) (k.lower ha)
  move hp _ _ ha h := by rw [pullCut_inf, c.move hp ha h, k.move hp ha h]
  local_le := le_inf c.local_le k.local_le
  passes ha := (c.passes ha).inf (k.passes ha)

lemma Cast.sup (c : i.Cast U M) (k : i.Cast V N) :
    i.Cast (fun a => U a ⊔ V a) (M ⊔ N) where
  lower ha := (c.lower ha).trans le_sup_left
  move hp _ _ ha h := by
    rw [i.sup_move ha h hp (c.lower (ha.trans h)) (k.lower (ha.trans h)),
      c.move hp ha h, k.move hp ha h]
  local_le := c.local_le.trans le_sup_left
  passes ha := (c.passes ha).sup (k.passes ha)

omit [H.Good A] [T.Detection] [Neutral X] in
private lemma Cast.compare (c : i.Cast U M) {e : ℝ} {q} (hp : i.Allowed p) (hq : i.Allowed q)
    (hab : a ≤ b) (hae : a ≤ e) (hb : i.d.cost ≤ b) (he : i.d.cost ≤ e) :
    pullCut (T.noiseRadix X p a b) (U b) = pullCut (T.noiseRadix X q a e) (U e) := by
  have bt : b ≤ b-a+e := by linarith
  have et : e ≤ b-a+e := by linarith
  rw [← c.move hp he et, ← c.move hq hb bt, ← pullCut_comp, ← pullCut_comp,
    T.noise_comm X p q hab bt (d := e) (by abel)]

omit [T.Detection] in
lemma Cast.extend (c : i.Cast U M) :
    ∃ W, T.Judged F W M ∧ (∀ a, i.d.cost ≤ a → W a = U a) ∧
      ∀ q, i.Allowed q → Slides W q := by
  obtain ⟨p,hp⟩ := i.allowed.exists
  let W : T.ChoirLine X := fun a =>
    pullCut (T.noiseRadix X p a _) (U (max a i.d.cost))
  have w {a b : ℝ} {q} (hq : i.Allowed q) (h : a ≤ b) (hb : i.d.cost ≤ b) :
      W a = pullCut (T.noiseRadix X q a b) (U b) :=
    c.compare hp hq (le_max_left ..) h (le_max_right ..) hb
  have slides q (hq : i.Allowed q) : Slides W q := by
    intro a b h
    have k := le_max_left b i.d.cost
    rw [w hq k (le_max_right ..), ← pullCut_comp, T.noise_comp X q h k,
      ← w hq (h.trans k) (le_max_right ..)]
  refine ⟨W, ⟨i.allowed.mono slides, fun a => ?_⟩, fun a ha =>
    (w hp le_rfl ha).trans (c.move hp ha le_rfl), slides⟩
  exact (c.passes (le_max_right ..)).pull_radix p (le_max_left ..) (i.off hp) c.local_le

end Booth

end BSD.P2.Tape

end OAI.NumberTheory.BirchSwinnertonDyer
