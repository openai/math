module
public import OAI.NumberTheory.BSD.C07.Pair.One.Results
public import OAI.NumberTheory.BSD.C07.Pair.Stable
public import OAI.NumberTheory.BSD.C07.Pair.Multi.RankTools
public import OAI.NumberTheory.BSD.C07.Pair.Multi.Scalar
import OAI.NumberTheory.RankCircuits.Cash

/-!
# Packing on one pair modulo a vertical packet

The `shell` operation builds a cone from a family of tail costs.
For a decreasing stable family, construct subcuts (`pack`) contributing
asymptotically an explicit integral, hence a lower bound on the shell
length. The calculation works even projected modulo a single vertical
packet. Record also a saturation result in case of equality.
-/

@[expose] public section
noncomputable section
open OAI.NumberTheory.HeckeWeil.AR Set MeasureTheory Filter
open scoped Topology
namespace OAI.NumberTheory.BSD.C07.Multi

variable {L : Type*} [RankLat L] {G : Type*}

/-- First-pair cone with tails. -/
def shell (p : Coupling L G) (Z : ℝ → L) : L :=
  ⨆ (g : G) (b : ℝ) (_ : 0 ≤ b) (c : ℝ) (_ : 0 ≤ c), p.rect g b c ⊓ Z (b+c)

variable {p : Coupling L G} {Z : ℝ → L}

lemma shell_le {x : L}
    (h : ∀ g b, 0 ≤ b → ∀ c, 0 ≤ c → p.rect g b c ⊓ Z (b+c) ≤ x) :
    shell p Z ≤ x := by
  simpa only [shell, iSup_le_iff]

lemma le_shell (g : G) {b c : ℝ} (hb : 0 ≤ b) (hc : 0 ≤ c) :
    p.rect g b c ⊓ Z (b+c) ≤ shell p Z := by
  unfold shell
  exact le_iSup₂_of_le g b (le_iSup₂_of_le hb c (le_iSup_of_le hc le_rfl))

lemma shell_inf_le (U : L) :
    shell p (fun q => Z q ⊓ U) ≤ shell p Z ⊓ U := by
  refine shell_le fun g b hb c hc => ?_
  rw [← inf_assoc]
  exact inf_le_inf (le_shell g hb hc) le_rfl

/-- Good tail. -/
structure Tail (p : Coupling L G) (Z : ℝ → L) : Prop where
  anti : Antitone Z
  stable (q : ℝ) : p.Stable (Z q)

section

variable {U : L}

lemma Tail.inf (hz : Tail p Z) (hU : p.Stable U) : Tail p (fun q => Z q ⊓ U) :=
  ⟨fun _ _ h => inf_le_inf (hz.anti h) le_rfl, fun q => (hz.stable q).inf hU⟩

lemma Tail.sup (hz : Tail p Z) (hU : p.Stable U) : Tail p (fun q => Z q ⊔ U) :=
  ⟨fun _ _ h => sup_le_sup (hz.anti h) le_rfl, fun q => (hz.stable q).sup hU⟩

lemma Tail.shell_sup_le [Infinite G] (hz : Tail p Z)
    (hvh : p.v.Comm p.h) (hU : p.Stable U) :
    shell p (fun q => Z q ⊔ U) ≤ shell p Z ⊔ U := by
  refine shell_le fun g b hb c hc => ?_
  rw [p.rect_inf_sup hvh (hz.stable _) hU]
  exact sup_le_sup (le_shell g hb hc) inf_le_right

end

/-- Data of a packet to work modulo. -/
structure Trim (p : Coupling L G) where
  g : G
  d : ℝ
  nonneg : 0 ≤ d
  small : d ≤ p.v.width / 4

namespace Trim
variable (w : Trim p)

def Y : L := p.v.pkt w.g w.d
def radius : ℝ := harm (p.v.width - w.d) p.h.width
def scale : ℝ := p.v.width - w.d + p.h.width
def weight : ℝ := w.scale / (p.v.width * p.h.width)
def score (Z : ℝ → L) : ℝ := w.weight * ∫ q in 0..w.radius, len (Z q)

def mesh (n : ℕ) : ℝ := w.scale / n

lemma lt : w.d < p.v.width := by cash [p.v.pos, w.small]
lemma pos : 0 < p.v.width - w.d := sub_pos.mpr w.lt

lemma radius_pos : 0 < w.radius := harm_pos w.pos p.h.pos

lemma radius_left : w.radius ≤ p.v.width :=
  (harm_le_left w.pos p.h.pos).trans (sub_le_self _ w.nonneg)

lemma scale_pos : 0 < w.scale := add_pos w.pos p.h.pos

lemma mesh_nonneg (n : ℕ) : 0 ≤ w.mesh n :=
  div_nonneg w.scale_pos.le (Nat.cast_nonneg n)

lemma mesh_lim : Tendsto w.mesh atTop (𝓝 0) :=
  tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop

def strand (Z : ℝ → L) (g : G) (b : ℝ) : L :=
  ⨆ c ∈ Icc 0 (w.radius - b), p.rect g b c ⊓ Z (b+c)

lemma strand_le (Z : ℝ → L) (g : G) (b : ℝ) :
    w.strand Z g b ≤ p.rect g b (w.radius - b) :=
  iSup₂_le fun _ hc => inf_le_left.trans (p.rect_mono g le_rfl hc.2)

variable [Infinite G]

def labels (n : ℕ) : Finset G :=
  ((finite_singleton w.g).infinite_compl.exists_subset_card_eq n).choose

lemma fresh (n : ℕ) : w.g ∉ w.labels n := fun h =>
  ((finite_singleton w.g).infinite_compl.exists_subset_card_eq n).choose_spec.1
    (show w.g ∈ (w.labels n : Set G) from h) rfl

lemma card (n : ℕ) : (w.labels n).card = n :=
  ((finite_singleton w.g).infinite_compl.exists_subset_card_eq n).choose_spec.2

/-- Fresh-label packing. -/
def pack (Z : ℝ → L) (n : ℕ) : L :=
  (w.labels n).sup fun g => w.strand Z g (w.mesh n)

lemma pack_le {n : ℕ} {x : L}
    (h : ∀ g ∈ w.labels n, ∀ c ∈ Icc 0 (w.radius - w.mesh n),
      p.rect g (w.mesh n) c ⊓ Z (w.mesh n + c) ≤ x) :
    w.pack Z n ≤ x :=
  Finset.sup_le fun g hg => iSup₂_le (h g hg)

lemma le_pack {n : ℕ} {g : G} (hg : g ∈ w.labels n)
    {c : ℝ} (hc : c ∈ Icc 0 (w.radius - w.mesh n)) :
    p.rect g (w.mesh n) c ⊓ Z (w.mesh n + c) ≤ w.pack Z n := by
  unfold pack
  apply le_trans _ (Finset.le_sup hg)
  exact le_iSup₂_of_le c hc le_rfl

lemma pack_le_shell (Z : ℝ → L) (n : ℕ) : w.pack Z n ≤ shell p Z :=
  w.pack_le fun g _ _ hc => le_shell g (w.mesh_nonneg n) hc.1

lemma len_strand (hvh : p.v.Comm p.h) (hz : Tail p Z) (g : G)
    {b : ℝ} (hb : b ∈ Icc 0 w.radius) :
    len (w.strand Z g b) =
      (b / (p.v.width * p.h.width)) * ∫ q in b..w.radius, len (Z q) := by
  let k := b / (p.v.width * p.h.width)
  calc
    _ = ∫ c in 0..(w.radius - b), k * len (Z (b+c)) := by
      refine len_braid (x := p.rect g b) (y := fun c => Z (b+c))
        (sub_nonneg.mpr hb.2)
        (fun _ _ _ _ h => p.rect_mono _ le_rfl h)
        (fun _ _ _ _ h => hz.anti (by gcongr)) ?_
      intro r hr s _
      have hb' : b ∈ Icc 0 p.v.width := ⟨hb.1, hb.2.trans w.radius_left⟩
      have hr' : r ∈ Icc 0 p.h.width :=
        ⟨hr.1, hr.2.trans ((sub_le_self _ hb.1).trans (harm_le_right w.pos p.h.pos))⟩
      dsimp only [k]
      rw [inf_comm, (hz.stable _).len_inf_rect_of_mem hvh g hb' hr']
      ring
    _ = _ := by
      rw [intervalIntegral.integral_const_mul,
        intervalIntegral.integral_comp_add_left (fun q => len (Z q)),
        add_zero, add_sub_cancel]

variable {a : Age L} {ν : ℝ}

lemma gap_pack (hvh : p.v.Comm p.h) (hgood : p.DiagGood a ν) (hz : Tail p Z)
    {n : ℕ} (hn : 0 < n) (hm : w.mesh n ≤ w.radius) :
    gap (w.pack Z n) w.Y =
      w.weight * ∫ q in w.mesh n..w.radius, len (Z q) := by
  let b := w.mesh n
  let c := w.radius - b
  have hb : 0 ≤ b := w.mesh_nonneg n
  have hc : 0 ≤ c := sub_nonneg.mpr hm
  have hbc : b + c = w.radius := by unfold c; abel
  have hsize : n * b = w.scale :=
    mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr hn.ne')
  have hdir : gap ((w.labels n).sup fun g => p.rect g b c) w.Y =
      ∑ g ∈ w.labels n, len (p.rect g b c) := by
    have hb' : b ∈ Icc 0 p.v.width := ⟨hb, hm.trans w.radius_left⟩
    have hc' : c ∈ Icc 0 p.h.width :=
      ⟨hc, (sub_le_self _ hb).trans (harm_le_right w.pos p.h.pos)⟩
    rw [Y, hgood.direct (w.labels n) (fun _ => b) (fun _ => c)
      w.g (w.fresh n) w.nonneg w.lt
      (fun _ _ => hb) (fun _ _ => hc) (fun _ _ => hbc.le)]
    · simp only [p.len_rect_of_mem hvh _ hb' hc', Finset.sum_const, nsmul_eq_mul]
      ring
    · simpa only [Finset.sum_const, w.card, nsmul_eq_mul, scale] using hsize.le

  calc
    _ = ∑ g ∈ w.labels n, len (w.strand Z g b) :=
      shrink_direct (w.labels n) (fun g => w.strand Z g b) (fun g => p.rect g b c)
        w.Y (fun g _ => w.strand_le Z g b) hdir
    _ = _ := by
      change _ = w.weight * ∫ q in b..w.radius, len (Z q)
      simp only [w.len_strand hvh hz _ ⟨hb, hm⟩, Finset.sum_const, w.card, nsmul_eq_mul]
      rw [weight, ← hsize]
      ring

lemma limit (hvh : p.v.Comm p.h) (hgood : p.DiagGood a ν) (hz : Tail p Z) :
    Tendsto (fun n => gap (w.pack Z n) w.Y) atTop (𝓝 (w.score Z)) := by
  refine ((tendsto_integral_len hz.anti w.radius w.mesh_lim).const_mul w.weight).congr' ?_
  filter_upwards [eventually_gt_atTop 0,
    (tendsto_order.1 w.mesh_lim).2 _ w.radius_pos] with n hn hm
  exact (w.gap_pack hvh hgood hz hn hm.le).symm

/-- Universal lower bound. -/
lemma lower (hvh : p.v.Comm p.h) (hgood : p.DiagGood a ν) (hz : Tail p Z) :
    w.score Z ≤ gap (shell p Z) w.Y :=
  le_of_tendsto (w.limit hvh hgood hz) (.of_forall fun n =>
    gap_mono_left (w.pack_le_shell Z n) _)

/-- Sharpness iff asymptotic coverage. -/
lemma eq_iff (hvh : p.v.Comm p.h) (hgood : p.DiagGood a ν) (hz : Tail p Z) :
    gap (shell p Z) w.Y = w.score Z ↔
      Covered atTop (fun n => w.pack Z n ⊔ w.Y) (shell p Z) := by
  rw [Covered.modulo_iff w.Y (.of_forall fun n => (w.pack_le_shell Z n).trans le_sup_left)]
  refine ⟨fun h => h.symm ▸ w.limit hvh hgood hz, ?_⟩
  exact fun h => tendsto_nhds_unique h (w.limit hvh hgood hz)

lemma gap_const {U : L} (hU : p.Stable U) :
    gap U w.Y = w.score (fun _ => U) := by
  rw [gap_eq, Y, hU.1.len_inf_pkt, max_eq_left w.nonneg,
    min_eq_right ((div_le_one p.v.pos).mpr w.lt.le),
    score, intervalIntegral.integral_const, smul_eq_mul, sub_zero]
  have he : w.weight * w.radius = 1 - w.d / p.v.width := by
    rw [weight, scale, radius, harm]
    have h := add_pos w.pos p.h.pos
    have hv := p.v.pos
    have hh := p.h.pos
    field_simp
  rw [← mul_assoc, he]
  ring

/-- Deviations can only grow subadditively; equality gives sharp
intersection and the distributive triple modulo the packet. -/
lemma saturation (hvh : p.v.Comm p.h) (hgood : p.DiagGood a ν)
    (hz : Tail p Z) (he : gap (shell p Z) w.Y = w.score Z)
    {U : L} (hU : p.Stable U) :
    gap (shell p Z ⊓ U) w.Y = w.score (fun q => Z q ⊓ U) ∧
      (shell p Z ⊔ w.Y) ⊓ (shell p Z ⊔ U) = shell p Z ⊔ (w.Y ⊓ U) := by
  have hadd : gap (shell p Z) w.Y + gap U w.Y =
      w.score (fun q => Z q ⊓ U) + w.score (fun q => Z q ⊔ U) := by
    rw [he, w.gap_const hU]
    unfold score
    rw [← mul_add, ← mul_add, integral_len_inf_add_sup (Z' := fun _ => U)
      hz.anti (fun _ _ _ => le_rfl)]
  obtain ⟨hm, -, hd⟩ := gap_saturation _ _ _ hadd
    ((w.lower hvh hgood (hz.inf hU)).trans (gap_mono_left (shell_inf_le U) _))
    ((w.lower hvh hgood (hz.sup hU)).trans (gap_mono_left (hz.shell_sup_le hvh hU) _))
  exact ⟨hm, hd⟩

end Trim
end OAI.NumberTheory.BSD.C07.Multi
