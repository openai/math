module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Jump.Primary
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Jump.Track

/-! # Exact spectra on the secondary scale

The primary meter supports, within an envelope, give exact spectral
supports on frequency polytopes. The tropical tubes of triangular
regions impose *exact* halfspace inequalities.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open Filter Topology Set _root_.CategoryTheory CategoryTheory

namespace BSD.P3.Jump
open SharedCat Common.Hodge Clip

variable {p : Nat.Primes} {C : Type*} [Category* C] [Abelian C]
    [Length C] [Length.Complete C] {ι : Type} [Fintype ι]

structure Scale (p : Nat.Primes) (ι : Type) where
  a : Tracks ι
  T : ℕ → Tri ι (Cp p)

namespace Scale

variable (s : Scale p ι) (W : Window p C)

def meter (n : ℕ) : Meter p ι where
  ori := s.a.atN p n
  A := s.a.A
  s := fun i => (s.a i).scale p n
  T := s.T n
  spos i := (s.a i).scale_pos ..
  aperture i := (s.a i).aperture ..

/-- Triangular region of given weights. -/
def zone (w : ι → ℝ) : Zone p ι :=
  fun n => (s.T n).region ((s.meter n).wgt (heat p n) w)

def ray (g : Clip ι) : Subobject W.room := W.cloud s.a (s.zone g.w) g.b

abbrev box := Icc 0 s.a.A

def Fits (S) := ∀ᶠ n in atTop, (s.meter n).Fits S

def exactSpec (hs : List (Clip ι)) : Subobject W.room :=
  amp.cut fun n => (s.meter n).exactSpec W hs


variable (ha : s.a.Sep)
include ha

lemma ray_eq (g) :
    s.ray W g = amp.cut fun n => (s.meter n).slopeSpec W (heat p n) [g] :=
  amp.cut_congr ((ha.has p).mono fun n hn =>
    ((s.meter n).slopeSpec_single W hn (heat p n) g).symm)

lemma size_exactSpec {hs} (hf : s.Fits (cut hs)) :
    size (s.exactSpec W hs) = frac s.a.A (cut hs) * len W.room := by
  rw [amp.len_obj]
  refine amp.size_eq _ (tendsto_const_nhds.congr' ?_)
  filter_upwards [ha.has p, hf] with n hn hf using
    ((s.meter n).size_exactSpec W hn hf).symm

lemma slope_eq {hs} (hf : s.Fits (cut hs)) :
    s.exactSpec W hs = amp.cut fun n => (s.meter n).slopeSpec W (heat p n) hs := by
  refine eq_of_le_of_size_le (amp.cut_le ((ha.has p).mono fun n hn =>
    (s.meter n).exactSpec_le_slope W hn (heat_pos p n).le hs)) ?_
  rw [size_exactSpec _ _ ha hf, amp.len_obj]
  have hd : Antitone (fun n => W.D / heat p n) :=
    fun _ _ h => div_le_div_of_nonneg_left W.D_nonneg (heat_pos _ _) (heat_mono _ h)
  exact amp.size_le _
    ((slack_fraction hd (tendsto_const_nhds.div_atTop (heat_lim _)) _ hs).mul_const _)
    ((ha.has p).mono fun n hn => (s.meter n).size_slopeSpec_le W hn (heat_pos p n) hs)


lemma exactSpec_le_ray {hs} {g} (h : g ∈ hs) :
    s.exactSpec W hs ≤ s.ray W g := by
  rw [s.ray_eq _ ha]
  refine amp.cut_le ((ha.has p).mono fun n hn => le_trans ?_
    ((s.meter n).exactSpec_le_slope W hn (heat_pos p n).le _))
  apply (s.meter n).exactSpec_mono' W hn
  intro x hx
  rw [mem_cut_cons, cut_nil]
  exact ⟨hx g h,trivial⟩

lemma exactSpec_single {g} (hf : s.Fits (cut [g])) :
    s.exactSpec W [g] = s.ray W g := by rw [s.ray_eq _ ha, ← s.slope_eq _ ha hf]

lemma exactSpec_nil : s.exactSpec W [] = ⊤ := by
  rw [← amp.cut_top]
  exact amp.cut_congr ((ha.has p).mono fun n hn => (s.meter n).exactSpec_nil W hn)

lemma exactSpec_mono {hs ks} (hf : s.Fits (cut hs))
    (h : s.box ∩ cut hs ⊆ cut ks) :
    s.exactSpec W hs ≤ s.exactSpec W ks := by
  apply amp.cut_le
  filter_upwards [ha.has p, hf] with n hn hf using
    (s.meter n).exactSpec_mono W hn hf h

omit ha in
lemma Fits.mono {s : Scale p ι} {S T} (hf : s.Fits T) (h : S ⊆ T) : s.Fits S :=
  Eventually.mono hf (fun _ hn => hn.mono h)


lemma ray_full (hf : s.Fits univ) {e} (he : ∀ x ∈ s.box, e.holds x) : s.ray W e = ⊤ := by
  rw [← s.exactSpec_single W ha (hf.mono (subset_univ _)), ← s.exactSpec_nil W ha]
  apply le_antisymm
  · rw [s.exactSpec_nil W ha]
    exact le_top
  · refine s.exactSpec_mono W ha (by simpa) fun x hx => ?_
    rw [mem_cut_cons, cut_nil]
    exact ⟨he _ hx.1,trivial⟩

lemma exactSpec_pair {e : Clip ι} (hf : s.Fits (cut [e])) (he : e.w ≠ 0) (g) :
    s.exactSpec W [g,e] = s.ray W g ⊓ s.ray W e := by
  apply le_antisymm (le_inf (s.exactSpec_le_ray W ha (by simp))
    (s.exactSpec_le_ray W ha (by simp)))
  have h' : s.Fits (cut [g,e]) := hf.mono (fun _ hx => ((mem_cut_cons ..).mp hx).2)
  rw [← s.exactSpec_single W ha hf, s.slope_eq W ha h', s.ray_eq W ha,
    exactSpec, ← amp.cut_inf]
  apply amp.cut_le
  filter_upwards [ha.has p, hf] with n hn hf using
    (s.meter n).inf_env W hn hf he (heat_pos p n).le _


lemma exactSpec_split {hs} (hf : s.Fits (cut hs)) (g) :
    s.exactSpec W hs = s.exactSpec W (g :: hs) ⊔ s.exactSpec W (-g :: hs) := by
  unfold exactSpec
  rw [← amp.cut_sup]
  refine amp.cut_congr ?_
  filter_upwards [ha.has p, hf] with n hn hf using (s.meter n).split_cons W hn hf _

lemma exactSpec_disjoint {hs} (hf : s.Fits (cut hs)) {g} (hg : g.w ≠ 0) :
    Disjoint (s.exactSpec W (g :: hs)) (s.exactSpec W (-g :: hs)) := by
  have hf' (k) : s.Fits (cut (k :: hs)) := hf.mono (fun _ hx => ((mem_cut_cons ..).mp hx).2)
  have h := size_inf_add_size_sup (s.exactSpec W (g :: hs)) (s.exactSpec W (-g :: hs))
  rw [← s.exactSpec_split W ha hf, s.size_exactSpec W ha hf,
    s.size_exactSpec W ha (hf' _), s.size_exactSpec W ha (hf' _),
    ← add_mul, frac.add_clip _ _ hg] at h
  simpa [disjoint_iff] using h

end Scale

/-- A frequency chart diagonalizes triangular tube conditions within a frame.
The frame is a triangular tube itself, for an envelope halfspace. -/
structure Chart (W : Window p C) (ι : Type) [Fintype ι] where
  s : Scale p ι
  sep : s.a.Sep
  e : Clip ι
  ew : e.w ≠ 0
  fits : s.Fits (cut [e])
  frame : Subobject W.room
  scene : s.ray W e = frame


namespace Chart

variable {W : Window p C} (c : Chart W ι)

abbrev ray := c.s.ray W

def cell (hs : List (Clip ι)) := c.s.exactSpec W (hs ++ [c.e])

def domain := {x ∈ c.s.box | c.e.holds x}

lemma fitsCell (hs) : c.s.Fits (cut (hs ++ [c.e])) :=
  c.fits.mono (by rw [cut_append]; exact inter_subset_right)

lemma cell_nil : c.cell [] = c.frame :=
  (c.s.exactSpec_single W c.sep c.fits).trans c.scene

lemma cell_single (g) : c.cell [g] = c.ray g ⊓ c.frame := by
  rw [← c.scene]
  exact c.s.exactSpec_pair W c.sep c.fits c.ew g

lemma cell_mono {hs ks} (h : ∀ x ∈ c.domain, x ∈ cut hs → x ∈ cut ks) :
    c.cell hs ≤ c.cell ks := by
  apply c.s.exactSpec_mono W c.sep (c.fitsCell _)
  rw [cut_append, cut_append]
  rintro x ⟨hb,hx,he⟩
  exact ⟨h x ⟨hb, he c.e (by simp)⟩ hx, he⟩

lemma cell_le (hs) : c.cell hs ≤ c.frame :=
  (c.cell_mono (ks := []) (by simp)).trans_eq c.cell_nil

lemma split (hs g) : c.cell hs = c.cell (g :: hs) ⊔ c.cell (-g :: hs) :=
  c.s.exactSpec_split W c.sep (c.fitsCell _) g

lemma disjoint (hs) {g} (hg : g.w ≠ 0) :
    Disjoint (c.cell (g :: hs)) (c.cell (-g :: hs)) :=
  c.s.exactSpec_disjoint W c.sep (c.fitsCell _) hg


lemma size_cell (hs) :
    size (c.cell hs) = frac c.s.a.A (c.domain ∩ cut hs) * len W.room := by
  rw [cell, c.s.size_exactSpec W c.sep (c.fitsCell _)]
  congr 1
  unfold frac
  rw [cut_append]
  congr 2
  ext x
  simp only [mem_inter_iff,mem_cut_cons,cut_nil,domain,_root_.Set.mem_ofPred,Scale.box,
    mem_univ, and_true]
  tauto

lemma cell_eq_bot {hs} (h : ∀ x ∈ c.domain, x ∉ cut hs) : c.cell hs = ⊥ := by
  rw [← size_eq_zero, size_cell,
    show c.domain ∩ cut hs = ∅ from eq_empty_iff_forall_notMem.mpr fun _ hx =>
      h _ hx.1 hx.2]
  simp [frac]

lemma cell_cons (g hs) : c.cell (g :: hs) = c.cell [g] ⊓ c.cell hs := by
  have h₁ (g) : c.cell (g :: hs) ≤ c.cell [g] := c.cell_mono (by simp; tauto)
  refine le_antisymm (le_inf (h₁ g) (c.cell_mono (by simp))) ?_
  by_cases hg : g.w = 0
  · by_cases hb : g.b ≤ 0
    · exact inf_le_right.trans (c.cell_mono (by simp [Clip.holds, hg, hb]))
    · rw [show c.cell [g] = ⊥ from c.cell_eq_bot (by simp [Clip.holds, hg, hb]), bot_inf_eq]
      exact bot_le
  rw [inf_comm, c.split hs g, sup_inf_assoc_of_le _ (h₁ g),
    ((c.disjoint [] hg).symm.mono_left (h₁ _)).eq_bot, sup_bot_eq]


lemma cell_append (hs ks) : c.cell (hs ++ ks) = c.cell hs ⊓ c.cell ks := by
  induction hs with
  | nil => rw [List.nil_append, cell_nil, inf_eq_right.mpr (c.cell_le ks)]
  | cons g hs ih => rw [List.cons_append, cell_cons, ih, c.cell_cons g hs, inf_assoc]

/-- Support implies region test. The region may be justified *pointwise*,
using different bounded triangular weights on different parts. -/
lemma cell_le_cloud (hs : List (Clip ι)) (U : Zone p ι) (b : ℝ)
    (h : ∀ᶠ n in atTop, ∃ v : ι → ℝ, 0 ≤ v ∧ (∀ y ∈ U n, ∀ i, ‖y i‖ ≤ 1) ∧
      ∀ y ∈ U n, ∃ w ≤ v, y ∈ c.s.zone w n ∧
        ∀ x ∈ c.domain, x ∈ cut hs → b ≤ w ⬝ᵥ x) :
    c.cell hs ≤ W.cloud c.s.a U b := by
  apply amp.cut_le
  filter_upwards [c.sep.has p, c.fitsCell hs, h] with n hn hf hn'
  obtain ⟨v,hv,hu,hw⟩ := hn'
  refine (c.s.meter n).exactSpec_le_tube W hn hf _ (heat_pos p n).le _ hu v hv fun y hy => ?_
  obtain ⟨w,hle,hm,hb⟩ := hw y hy
  refine ⟨w,hle,hm,fun x hx => ?_⟩
  rw [cut_append] at hx
  exact hb x ⟨hx.1,hx.2.2 _ (by simp)⟩ hx.2.1


end Chart

namespace Scale

variable (s : Scale p ι) (W : Window p C)

/-- Finite slope triangular tube. -/
def soft (r : ℝ) (g : Clip ι) : Subobject W.room :=
  amp.cut fun n => (s.meter n).slopeSpec W r [g]

def region (r : ℝ) (w : ι → ℝ) : Zone p ι :=
  fun n => (s.T n).region ((s.meter n).wgt r w)

variable (ha : s.a.Sep) (hf : s.Fits univ)
include ha hf

lemma ray_le_soft {r} (hr : 0 ≤ r) (g) : s.ray W g ≤ s.soft W r g := by
  rw [← s.exactSpec_single W ha (hf.mono (subset_univ _))]
  exact amp.cut_le ((ha.has p).mono fun n hn =>
    (s.meter n).exactSpec_le_slope W hn hr [g])

lemma soft_le_ray {r} (hr : 0 < r) (g) :
    s.soft W r g ≤ s.ray W (slack (W.D / r) g) := by
  rw [← s.exactSpec_single W ha (hf.mono (subset_univ _))]
  apply amp.cut_le
  filter_upwards [ha.has p, hf] with n hn hf using
    (s.meter n).leakage W hn hr [g] (hf.mono (subset_univ _))


omit hf in
lemma soft_eq (r) (g) :
    s.soft W r g = amp.cut (fun n => W.tube (s.a.atN p n) {(s.region r g.w n, r*g.b)}) :=
  amp.cut_congr ((ha.has p).mono fun n hn => (s.meter n).slopeSpec_single W hn r g)

omit hf in
lemma soft_mono {s' : Scale p ι} (he : s'.a = s.a) {r r'} {g g' : Clip ι}
    (h : ∀ᶠ n in atTop, s'.region r' g'.w n ⊆ s.region r g.w n)
    (hb : r' * g'.b ≤ r * g.b) :
    s.soft W r g ≤ s'.soft W r' g' := by
  rw [s.soft_eq W ha, s'.soft_eq W (he ▸ ha), he]
  apply amp.cut_le
  filter_upwards [ha.has p, h] with n hn hu
  exact W.tube_mono hn (by simpa [Prod.le_def] using And.intro hu hb)

end Scale
end BSD.P3.Jump

end OAI.NumberTheory.BirchSwinnertonDyer
