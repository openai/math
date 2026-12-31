module

public import OAI.NumberTheory.Langlands.BlochKato.Convolution.Flow
public import OAI.NumberTheory.Langlands.BlochKato.Convolution.Tender
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.BandBasic
import OAI.NumberTheory.Langlands.MPZoomBasic
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.MP.MPMetric
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.CellOps
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.TriangleBasic
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.SlotMDS
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Ivl.CutCylSize

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.Convolution

open Langlands

open Langlands.ArithmeticIntersections.Packet Langlands.TimeGroup Set _root_.Filter _root_.MeasureTheory
open scoped Pointwise Topology NNReal ENNReal

variable {G : Type} [TopologicalSpace G] [MeasurableSpace G] [Group G]
  [IsTopologicalGroup G] [BorelSpace G] [CompactSpace G] {S : Space}

/-!
## Trim and knee calculations

The second packet Q is paired to a cut P of a wider packet R. A
slot of mass width(Q) zooms to one of mass width(R) − width(P).
Trimming the former by a strip mass leaves the packet T.
-/

section

/-- Choice of pitch, second chart and slot to trim. -/
structure Sail (k : TimeGroup G) (Q : Chart G ℝ) where
  pos : 0 < Q.width
  f : MP G ℝ
  mass : f.mass = Q.width

namespace Sail

variable {k : TimeGroup G} {Q : Chart G ℝ} (s : Sail k Q) (R : Chart G ℝ)

def g : MP G ℝ := s.f.zoom k⁻¹
def trim (j : Strip G) : MP G ℝ := ((Q.width - j.mass) / Q.width).toNNReal • s.f
abbrev P := R.cut s.g
abbrev T (j) := Q.cut (s.trim j)

theorem mass_zoom (k : TimeGroup G) (f : MP G ℝ) :
    (f.zoom k⁻¹).mass = scale k * f.mass := by
  rw [MP.mass_zoom, scale_inv, div_inv_eq_mul, mul_comm]

theorem mass_g : s.g.mass = scale k * Q.width := by rw [g, mass_zoom, s.mass]

theorem width_P : (s.P R).width = R.width - scale k * Q.width := by
  rw [P, Chart.width_cut, s.mass_g]

theorem width_T : ∀ᶠ j in thin k, (s.T j).width = j.mass := by
  filter_upwards [(Strip.tendsto_mass_thin k).eventually (gt_mem_nhds s.pos)] with j hj
  rw [T, Chart.width_cut, trim, MP.mass_smul,
    Real.coe_toNNReal _ (div_nonneg (sub_nonneg.mpr hj.le) s.pos.le),
    s.mass, div_mul_cancel₀ _ s.pos.ne']
  ring

theorem tendsto_trim : Tendsto s.trim (thin k) (𝓝 s.f) := by
  have h : Tendsto (fun j : Strip G => ((Q.width - j.mass) / Q.width).toNNReal) (thin k) (𝓝 1) := by
    have c : Continuous (fun r : ℝ => ((Q.width - r) / Q.width).toNNReal) := by fun_prop
    simpa [Function.comp_def, s.pos.ne'] using (c.tendsto 0).comp (Strip.tendsto_mass_thin k)
  unfold trim
  simpa using h.smul_const s.f

theorem knee {x : MP G ℝ} (hx : x.mass < R.width) :
    Knee (thin k) k Strip.mass R.width Q.width (fun _ => x) s.trim x s.f where
  tendsto_left := tendsto_const_nhds
  tendsto_right := s.tendsto_trim
  left := (Knee.const (Band.thin k) hx (show (0 : MP G ℝ).mass < Q.width by simpa using s.pos)).left
  right := s.width_T.mono fun j hj => (hj.symm.trans (Chart.width_cut ..)).le

/-- Single epoch sail. -/
def Single (i : ℝ) : Prop := ∀ a ∈ s.f.support, a = i

theorem single (k : TimeGroup G) (i : ℝ) (hq : 0 < Q.width) :
    ∃ s : Sail k Q, s.Single i := by
  obtain ⟨f, hf⟩ := exists_profile_mass G hq.le
  exact ⟨⟨hq, _, (MP.mass_single i f).trans hf⟩, fun _ h =>
    Finset.mem_singleton.mp (Finsupp.support_single_subset h)⟩

variable {s R} {i : ℝ}

theorem Single.trim (h : s.Single i) (hi : i < 0) (j) : (s.trim j).Fresh 0 := by
  intro a ha
  exact (h _ ((Finsupp.support_smul ..) ha)).trans_lt hi

theorem Single.good {u : Set Wire} (h : s.Single i) (hi : i < 0) (hr : Good i u R) :
    Good i u (s.P R) := by
  have e (a) (ha : a ∈ s.g.support) : a = i := h a (by rwa [g, MP.support_zoom] at ha)
  refine ⟨hr.fresh.cut (fun a ha => (e _ ha).trans_lt hi), fun a ha => ?_, hr.away⟩
  change a ∈ (R.base + s.g).support at ha
  exact (Finset.mem_union.mp (Finsupp.support_add ha)).elim (hr.epoch _) (e _)

end Sail

end

/-!
## Matching the two projections of a seam

Source box on P, Q. Destination box on R, T. The kernels on
 the seam are nearly the same. The destination is nearly filled
 by projection of the seam.
-/

section

structure Draft (A : Slots G ℝ S) (u : Set Wire) {k : TimeGroup G} {Q : Chart G ℝ}
    (s : Sail k Q) (R : Chart G ℝ) : Prop extends Spread A u R Q where
  pos : 0 < (s.P R).width

variable {A : Slots G ℝ S} {u : Set Wire} {k : TimeGroup G} {R Q : Chart G ℝ} {s : Sail k Q}
  {x y : Cut S}

namespace Draft

variable (d : Draft A u s R)
include d

abbrev wing (_ : Draft A u s R) (j : Strip G) := A.tri R Q j.profile
abbrev source (_ : Draft A u s R) := A.box (s.P R) Q
abbrev dest (_ : Draft A u s R) (j) := A.box R (s.T j)

theorem src : Spread A u (s.P R) Q := (d.symm.cut _).symm
theorem dst (j) : Spread A u R (s.T j) := d.cut _

theorem posR : 0 < R.width := by
  have h := d.pos
  rw [s.width_P] at h
  exact (mul_pos (scale_pos k) s.pos).trans (sub_pos.mp h)

theorem hi (j) : d.wing j ≤ (d.dest j).hi := (A.has_tri R Q _).2

theorem rk_T : ∀ᶠ j in thin k, (A.obj (s.T j)).rk = j.mass :=
  s.width_T.mono fun j h => by rw [d.a.mds.rk_obj, h, max_eq_left j.mass_pos.le]

private theorem lim_rank :
    Tendsto (fun j => (d.dest j).rk / j.mass) (thin k) (𝓝 R.width) := by
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [d.rk_T] with j e
  change R.width = (A.obj R ⊗ᵥ A.obj (s.T j)).rk / _
  rw [Ivl.rk_tensor (A.bare_obj _) (d.dst j).separate.symm, e, d.a.mds.rk_obj,
    max_eq_left d.posR.le, mul_div_cancel_right₀ _ j.mass_pos.ne']

private theorem lim_gap :
    Tendsto (fun j => (d.wing j).gap (d.dest j).lo / j.mass) (thin k) (𝓝 R.width) := by
  have a := d.a.band_size (Band.thin k) d.ne d.posR s.pos
  have b := d.a.kernel_size (Band.thin k) d.ne d.posR s.pos
    (s.knee R (x := 0) (by simpa using d.posR))
  have c := a.sub b
  simp only [MP.mass_zero, s.mass, zero_add, add_sub_cancel_right, Slots.kernel,
    Chart.cut_zero, ← sub_div, ← Ivl.gap_eq_size_sub_size] at c
  exact c

/-- Near-surjectivity. -/
theorem fills :
    Near k (fun j => (d.dest j).hi) (fun j => (d.dest j).lo ⊔ d.wing j) := by
  have c := d.lim_rank.sub d.lim_gap
  rw [sub_self] at c
  apply c.congr
  intro j
  have h : (d.dest j).Has ((d.dest j).lo ⊔ d.wing j) :=
    ⟨le_sup_left, sup_le (d.dest j).has_lo.2 (d.hi _)⟩
  rw [← sub_div, Ivl.gap_hi_eq h, Ivl.size, Cut.gap_eq, sup_comm]

/-- Kernel comparison for the two projections with further slot cuts. -/
theorem match_slot {f g : MP G ℝ}
    (hf : f.mass < (s.P R).width) (hg : g.mass < Q.width) :
    let X := (A.box ((s.P R).cut f) (Q.cut g)).lo
    let Y := fun j => (A.box (R.cut (f + g.zoom k⁻¹)) (s.T j)).lo
    Near k (fun j => Y j ⊓ d.wing j) (fun _ => X) ∧
    Near k (fun j => X ⊓ d.wing j) Y := by
  rw [s.width_P] at hf
  have h₁ : (s.g + f).mass < R.width := by rw [MP.mass_add, s.mass_g]; linarith
  have h₂ : (f + g.zoom k⁻¹).mass < R.width := by
    rw [MP.mass_add, Sail.mass_zoom]
    linarith [mul_lt_mul_of_pos_left hg (scale_pos k)]
  have eq : s.g + f + g.zoom k⁻¹ = f + g.zoom k⁻¹ + s.f.zoom k⁻¹ := by
    rw [add_assoc, add_comm]
    rfl
  have k₁ := Knee.const (Band.thin k) h₁ hg
  have k₂ := s.knee R h₂
  have a := d.a.kernel_gap (Band.thin k) d.ne d.posR s.pos k₂ k₁ (by rw [eq]; simp)
  have b := d.a.kernel_gap (Band.thin k) d.ne d.posR s.pos k₁ k₂ (by rw [eq]; simp)
  simp only [Sail.P, Chart.cut_cut]
  simp only [inf_comm _ (d.wing _)]
  exact ⟨Near.trans_le a (fun _ => inf_le_right), Near.trans_le b (fun _ => inf_le_right)⟩

theorem matched :
    Near k (fun j => (d.dest j).lo ⊓ d.wing j) (fun _ => d.source.lo) ∧
    Near k (fun j => d.source.lo ⊓ d.wing j) (fun j => (d.dest j).lo) := by
  simpa only [Chart.cut_zero, MP.zoom_zero, add_zero] using
    d.match_slot (f := 0) (g := 0) (by simpa using d.pos) (by simpa using s.pos)

end Draft

end

/-!
## Coverage along a seam
-/

section

variable {k : TimeGroup G} {u : Set Wire}

theorem Near.mark {X Y : Strip G → Cut S} (h : Near k X Y) {E : Cut S} (m : Marker u E)
    (dx : ∀ j, Apart u (X j)) (dy : ∀ j, Apart u (Y j)) :
    Near k (fun j => X j ⊗ᵤ E) (fun j => Y j ⊗ᵤ E) := by
  have l := (show Tendsto .. from h).mul_const E.rk
  rw [zero_mul] at l
  apply l.congr
  intro j
  rw [m.gap (dx j) (dy j), div_mul_eq_mul_div]

variable {A : Slots G ℝ S} {R Q : Chart G ℝ} {s : Sail k Q} {x y z : Cut S}

namespace Draft

/-- Target prescription x is covered by y on the source packet pair. -/
def Carry (d : Draft A u s R) (x y : Cut S) : Prop :=
  Near k (fun j => cyl A R (s.T j) x)
    (fun j => y ⊓ d.wing j ⊔ (d.dest j).lo)

variable {d : Draft A u s R}

theorem Carry.mono (h : d.Carry x y) (le : y ≤ z) : d.Carry x z :=
  Near.trans_le h fun _ => sup_le_sup (inf_le_inf le le_rfl) le_rfl

variable (d)
include d

theorem lower (y) : Lower A u R (d.Carry · y) where
  floor := Near.of_le fun j => (Ivl.cyl_lo ..).le.trans le_sup_right
  sup hx hy h h' := Near.of_le_of (fun j => ((d.dst j).cyl_sup hx hy).le) (Near.sup_left h h')
  approx hx h := Near.approx fun ε he => by
    obtain ⟨x', hx', c, le⟩ := h ε he
    refine ⟨_, c, ?_⟩
    filter_upwards [d.rk_T] with j e
    rw [(d.dst j).cyl_gap hx hx', e]
    exact mul_le_mul_of_nonneg_right le j.mass_pos.le

theorem test (hx : Member A u R x) (hy : d.source.lo ≤ y) :
    d.Carry x y ↔ Near k (fun j => cyl A R (s.T j) x ⊓ d.wing j) (fun _ => y) :=
  Near.cover_iff (d.matched.1.trans_le fun _ => hy)
    (Near.of_le_of (fun _ => (hx.cyl _).2) d.fills) (.of_forall fun _ => (hx.cyl _).1)

theorem meet (hx : Member A u R x) (hy : d.source.lo ≤ y) (hz : d.source.lo ≤ z)
    (c : d.Carry x y) (c' : d.Carry x z) : d.Carry x (y ⊓ z) :=
  (d.test hx (le_inf hy hz)).mpr (((d.test hx hy).mp c).inf_right ((d.test hx hz).mp c'))

theorem top (hx : Member A u R x) : d.Carry x d.source.hi :=
  (d.test hx d.source.has_lo.2).mpr (Near.of_le fun j => inf_le_right.trans (d.hi j))

theorem mark {E : Cut S} (m : Marker u E) (hx : Member A u R x)
    (dx : Apart u x) (dy : Apart u y) (c : d.Carry x y) :
    d.Carry (x ⊗ᵤ E ⊔ (A.obj R).lo) (y ⊗ᵤ E) := by
  have a (j : Strip G) := dy.infK (d.tri_away j.profile)
  have b j := (d.dst j).box.loK
  have g := Near.mark c m (fun j => (d.dst j).cyl_apart dx) (fun j => (a j).supK (b j))
  refine Near.of_le_of (fun j => (m.cyl_mark (d.dst j) hx dx).le) ?_
  refine Near.sup_left (g.trans_le ?_) (Near.of_le fun _ => le_sup_right)
  intro j
  refine (m.sup (a j) (b j)).le.trans (sup_le_sup ?_ (m.le _))
  exact le_inf (Cut.tensor_mono inf_le_left le_rfl) ((m.le _).trans inf_le_right)

/-- Mixed-slot coverage before marking. -/
theorem mixed {f g : MP G ℝ} (hf : f.mass < (s.P R).width) (hg : g.mass < Q.width) :
    d.Carry (A.slot R (f + g.zoom k⁻¹))
      (cyl A (s.P R) Q (A.slot (s.P R) f) ⊔ cyl A Q (s.P R) (A.slot Q g)) := by
  rw [d.test (.slot d.a _) ((d.src.has_left f).1.trans le_sup_left), ← d.src.lo_both]
  exact Near.of_le_of
    (fun j => inf_le_inf ((d.dst j).lo_left _).ge le_rfl)
    (d.match_slot hf hg).1

theorem single_slot (f) : d.Carry (A.slot R f) (cyl A (s.P R) Q (A.slot (s.P R) f)) := by
  rcases lt_or_ge f.mass (s.P R).width with hf|hf
  · have c := d.mixed (g := 0) hf (by simpa using s.pos)
    rw [MP.zoom_zero, add_zero] at c
    apply c.mono
    rw [← d.src.lo_both, Chart.cut_zero, d.src.lo_left]
  rw [(d.a.mds.slot_full _).mpr hf, cyl, Ivl.cyl_hi]
  exact d.top (.slot d.a _)

end Draft

theorem Marker.expand {P : Chart G ℝ} {E : Cut S} (m : Marker u E) (s : Spread A u P Q)
    (hx : Member A u P x) (dx : Apart u x) :
    cyl A P Q x ⊗ᵤ E ≤ cyl A P Q (x ⊗ᵤ E ⊔ (A.obj P).lo) := by
  rw [m.cyl_mark s hx dx]
  exact le_sup_left

namespace Draft

def Looks (d : Draft A u s R) : Prop :=
  ∀ D : A.Divisor, d.Carry (D R) (cyl A (s.P R) Q (D (s.P R)))

theorem recipe {d : Draft A u s R} (hd : d.Looks) (g : Generated A u R (s.P R) x y) :
    d.Carry x (cyl A (s.P R) Q y) := by
  apply g.lift d.a (fun x y => d.Carry x (cyl A (s.P R) Q y))
  · exact fun _ _ => d.lower _
  · exact fun _ _ _ _ _ _ h c => c.mono (cyl_mono _ _ _ h)
  · intro x y z hx hy hz h h'
    rw [d.src.cyl_inf hy hz]
    exact d.meet hx (hy.cyl _).1 (hz.cyl _).1 h h'
  · intro D E h h'
    have m : Marker u E := ⟨d.loc, h, h'⟩
    exact (d.mark m (.div _) (d.div D) (d.src.cyl_apart (d.src.div D)) (hd D)).mono
      (m.expand d.src (.div _) (d.src.div D))
  · intro f E h h'
    have m : Marker u E := ⟨d.loc, h, h'⟩
    exact (d.mark m (.slot d.a _) (d.slot f) (d.src.cyl_apart (d.src.slot f)) (d.single_slot f)).mono
      (m.expand d.src (.slot d.a _) (d.src.slot f))

/-- Coverage of a merged lower witness. -/
theorem covered {d : Draft A u s R} {x' : Cut S} (hd : d.Looks)
    (rx : Generated A u R (s.P R) x' x) (hy : Member A u Q y) (hz : Member A u R z)
    (cov : Covered A u k (s.P R) Q R x y x' z) :
    d.Carry z (cyl A (s.P R) Q x ⊔ cyl A Q (s.P R) y) := by
  have l := d.lower (cyl A (s.P R) Q x ⊔ cyl A Q (s.P R) y)
  obtain ⟨B, mb, cb, big⟩ := l.greatest d.a
  apply l.mono hz mb _ cb
  apply cov B (big x' (rx.fst d.a) ((recipe hd rx).mono le_sup_left))
  intro E he heu f g hf hg leX leY
  have m : Marker u E := ⟨d.loc, he, heu⟩
  have left := d.src.cyl_apart (d.src.slot f)
  have right := d.src.symm.cyl_apart (d.src.symm.slot g)
  refine le_trans le_sup_left (big _ ((Member.slot d.a _).mark d.a he heu) ?_)
  apply (d.mark m (.slot d.a _) (d.slot _) (left.supK right) (d.mixed hf hg)).mono
  rw [m.sup left right]
  apply sup_le_sup
  · exact (m.expand d.src (.slot d.a _) (d.src.slot f)).trans
      (cyl_mono _ _ _ (sup_le leX (rx.snd d.a).has.1))
  · exact (m.expand d.src.symm (.slot d.a _) (d.src.symm.slot g)).trans
      (cyl_mono _ _ _ (sup_le leY hy.has.1))

end Draft

end

end OAI.NumberTheory.Langlands.BlochKato.Convolution
