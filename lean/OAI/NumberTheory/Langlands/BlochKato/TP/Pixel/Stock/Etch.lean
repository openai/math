module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Pixel.Scrip

/-!
# Pixel: stock echo

P9 TP.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Pixel

set_option linter.unusedSectionVars false

open Real TimeGroup Set Filter _root_.Topology
open scoped NNReal

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Stabilizers K]
  [MeasurableSpace K] [BorelSpace K] [SecondCountableTopology K] [HasContact K]


variable {B : Type} [Fintype B]

namespace Stock

variable (s : Stock K B)

open Light

abbrev Label := s.Bin s.shift

def stretch (n : ℕ) : ℝ≥0 := n + 1

def deep (i : s.Label) (n : ℕ) := stretch n • s.ink i n

def echo (R : Rates K) (side : Bool) (Y : Pin) : Echo K where
  I := s.Label
  P := s.P
  F i := s.ink i 0
  tag := s.tag
  side := side
  fee := Y
  r := s.pay R Y
  deep := s.deep

variable (R : Rates K) (side : Bool) (Y : Pin)

lemma echo_loss : (s.echo R side Y).loss ≤ s.err :=
  le_trans (max_le (s.loss_mass s.shift 0) (s.loss_moment s.shift 0)) s.start.le

lemma echo_sampled (b : B) :
    (s.echo R side Y).Sampled (fun x => s.f x b) (s.err / 2) :=
  fun i _ h => (dist_le_pi_dist _ _ b).trans (s.ink_close i h)

variable {R side Y}

lemma ok [R.Valid] (p : s.Pays R side Y) : (s.echo R side Y).OK R where
  nonneg := (Pin.width_nonneg p.nn).trans s.width
  large := s.rate_at p.nn (s.bound.mono le_rfl le_rfl (s.T_le_L 0))
  small i := s.rate_at p.nn (s.ink_bound i 0)
  pos i := s.tag_pos i
  le i := s.ink_le i 0
  sep _ _ ne := s.ink_disjoint ne 0
  fee := p.nn
  width := s.width
  split i := by
    classical
    change s.Label at i
    let D := Finset.univ.erase i
    refine ⟨_,(s.pile_bound D 0).gentle,
      fun j ne => s.pile_ge D (Finset.mem_erase.mpr ⟨ne, Finset.mem_univ _⟩) _,
      s.split p (s.ink_bound i 0) (s.pile_bound D 0) (s.ink_le i _) (s.pile_le D _) ?_⟩
    intro x y a b
    obtain ⟨j,hj,h⟩ := s.pile_pos D b
    exact s.ink_gap (Finset.mem_erase.mp hj).1.symm a h

private lemma smul_le {a b : ℝ≥0} {F G : Profile K} (h : a ≤ b) (f : F ≤ G) :
    a • F ≤ b • G :=
  fun x => mul_le_mul (show (a : ℝ) ≤ b from h) (f x) (F.nonneg _) b.coe_nonneg

variable (i : s.Label)

lemma deep_mono : Monotone (s.deep i) :=
  fun _ _ h => smul_le (by unfold stretch; gcongr) (s.ink_mono i h)

lemma deep_taller (n) (a : ℝ≥0) : ∃ m, a • s.deep i n ≤ s.deep i m := by
  obtain ⟨k,h⟩ := exists_nat_gt (a * stretch n)
  refine ⟨max k n,?_⟩
  unfold deep
  rw [smul_smul]
  apply smul_le _ (s.ink_mono i (le_max_right ..))
  exact h.le.trans (le_add_of_le_of_nonneg (by exact_mod_cast le_max_left k n) (by positivity))

lemma ink_le_deep (n) : s.ink i n ≤ s.deep i n := by
  simpa [deep] using smul_le (show 1 ≤ stretch n by simp [stretch]) (le_refl (s.ink i n))

lemma deep_ink {n x} (p : 0 < s.deep i n x) : 0 < s.ink i n x :=
  pos_of_mul_pos_right p (stretch n).coe_nonneg

lemma deep_trace {n x} (p : 0 < s.deep i n x) : 0 < s.P x :=
  (s.deep_ink i p).trans_le (s.ink_le i n x)

lemma deep_close {n x} (p : 0 < s.deep i n x) (b : B) :
    |s.f x b - s.f (s.tag i) b| ≤ s.err / 2 :=
  (dist_le_pi_dist _ _ b).trans (s.ink_close i (s.deep_ink i p))

lemma chamber [R.Valid] (p : s.Pays R side Y) {v} (c : s.Clear v) :
    (s.echo R side Y).Chamber R v where
  comb := s.ok p
  gentle j n := (s.ink_bound j n).gentle.smul _
  mono := s.deep_mono
  start j := s.ink_le_deep j 0
  stretch := s.deep_taller
  apart n j k ne h := by
    obtain ⟨a,b,o,f,g⟩ := contact_alias h
    have e := c o (s.deep_trace j f) (s.deep_trace k g)
    have t := s.ink_gap (n := n) ne (s.deep_ink j f) (s.deep_ink k g)
    rw [e,dist_self] at t
    exact (s.r_pos n).not_ge t
  dense ε h := by
    obtain ⟨n,hn⟩ := s.recover h
    refine ⟨n, lt_of_le_of_lt ?_ ((s.loss_mass s.shift n).trans_lt hn)⟩
    exact sub_le_sub le_rfl (Finset.sum_le_sum (fun j _ =>
      Profile.mass_le_mass (le_inf (s.ink_le j n) (s.ink_le_deep j n))))

end Stock

end OAI.NumberTheory.Langlands.BlochKato.TP.Pixel
