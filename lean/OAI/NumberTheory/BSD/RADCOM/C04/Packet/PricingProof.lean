module
public import OAI.NumberTheory.BSD.RADCOM.C04.Packet.Pricing
public import OAI.NumberTheory.BSD.RADCOM.C04.Packet.Shortening
public import OAI.NumberTheory.BSD.RADCOM.C04.Slot.Theory
import OAI.NumberTheory.BSD.RADCOM.C04.Packet.Estimate
import OAI.NumberTheory.BSD.RADCOM.C04.Packet.Fundamentals
import OAI.NumberTheory.BSD.RADCOM.C04.Slot.PeriodGeneric
import OAI.NumberTheory.BSD.RADCOM.C04.Slot.DepthBasic
import OAI.NumberTheory.BSD.RADCOM.C04.Fan.Sheet
import OAI.NumberTheory.BSD.RADCOM.C04.Fan.Density
import OAI.NumberTheory.BSD.RADCOM.C03.Coh.Visible
import OAI.NumberTheory.BSD.RADCOM.HMat.Countable

/-!
# Proof of pricing service

For countable control, test single-site grids on a countable supply
of boxes. Regularity on these gives regularity for rational packet
depths at cost width (by comparison enlarging span); and then at
all widths (via radix). Arbitrary boxes can be subdivided into
subboxes of supply boxes, so regularity propagates by exact packet
restriction and joint detection.
-/

namespace OAI.NumberTheory.BSD.RADCOM

namespace Sheet.Table.IsRFPacket

variable {W : Coh} [W.Zonal] {P : GoodSet} {E : Curve} {a : ℝ} {σ : W.RFPacket E}
    {F : W.C.RF} (h : F.IsRFPacket P a σ) (l : F.PeriodRF P)

include h l

lemma res_fan (B C w) :
    FanMap (W.η.ob (F.S B w)) (W.η.ob (F.S C w))
      (W.η.arr (F.res B C w)) a (σ B w) (σ C w) :=
  ⟨W.η.arr_on ((l.res_hom B C).on w), h.fan _ _, h.fan _ _, h.map_res B C w⟩

lemma rad_fan (B p u v) :
    FanMap (W.η.ob (F.S B u)) (W.η.ob (F.S B v))
      (W.η.arr ((F.slot B).rad p u v)) a (σ B u) (σ B v) :=
  ⟨W.η.arr_on (by wt), h.fan _ _, h.fan _ _, h.map_rad B p u v⟩

lemma reg_res {B C w g b} (le : C ≤ B) (r : W.Reg (F.S B w) (σ B w g b)) :
    W.Reg (F.S C w) (σ C w g b) := by
  rw [← (h.res_fan l ..).map_of_epi (l.epi_eta_res le w)]
  exact (W.integral_eta (l.bundle_S ..) (l.bundle_S ..) (by wt)).reg_map r

lemma reg_rad {B u g b} (r : W.Reg (F.S B u) (σ B u g b)) (v) :
    W.Reg (F.S B v) (σ B v g b) := by
  obtain ⟨p, hp⟩ := P.exists_mem
  rcases le_total u v with le | le
  · rw [← (h.rad_fan l ..).map_of_epi (l.isogeny_rad hp B le).generic.epi]
    exact (W.integral_eta (l.bundle_S ..) (l.bundle_S ..) (by wt)).reg_map r
  · rw [← (h.rad_fan l ..).comap_of_mono (l.isogeny_rad hp B le).generic.mono]
    exact (W.integral_eta (l.bundle_S ..) (l.bundle_S ..) (by wt)).reg_comap r

lemma reg_split {ι : Type} [Fintype ι] {B : Box} {C : ι → Box} (part : B.Split C)
    {w g b} (r : ∀ i, W.Reg (F.S (C i) w) (σ (C i) w g b)) :
    W.Reg (F.S B w) (σ B w g b) := by
  let X := W.η.ob (F.S B w)
  let f i := W.η.arr (F.res B (C i) w)
  have m : fmeet X.full Finset.univ (fun i => (f i).ker) = ⊥ := by
    apply le_bot_iff.mp
    rw [← (l.iso_jointRes part w).mono.ker]
    rw [l.valid.ker_arr_jointRes_iff]
    exact ⟨fmeet_le_self .., fun i => fmeet_le _ _ (Finset.mem_univ i)⟩
  have p := h.fan B w
  have eq := map_fmeet_of_mem (s := Finset.univ) (f := fun i => (f i).ker)
    (fun u => u ⊔ σ B w g b)
    (fun _ _ hu hv => p.inf_sup hu hv g b)
    (fun _ _ => FanStable.inf)
    p.stable_hi
    (fun i _ => (h.res_fan l ..).ker_stable)
  rw [m, bot_sup_eq, sup_eq_left.mpr (p.le_hi g b)] at eq
  rw [eq]
  refine fmeet_mem (fun _ _ => Coh.Reg.inf) (l.bundle_S ..).reg_full (fun i _ => ?_)
  rw [← (h.res_fan l B (C i) w).comap g b]
  exact (W.integral_eta (l.bundle_S ..) (l.bundle_S ..) (by wt)).reg_comap (r i)

omit l in
lemma cont (B w g) : Continuous (σ B w g) :=
  (h.fan B w).continuous_of_dist (.ofLen bot_le)
    (fun x _ y _ => (OAI.NumberTheory.HeckeWeil.AR.d1_eq_sub x y).symm) g

end Sheet.Table.IsRFPacket

namespace PacketRF

open WallDom

/-- Countable supply of boxes of full allowed bandwidth. -/
noncomputable def box (q : ℚ) (i : ℕ) : Box :=
  (Band.ofEll q 0.54 (by norm_num) le_rfl).box i

lemma box_cover {B : Box} (le : B.ell ≤ 0.5) : ∃ q i, B ≤ box q i := by
  unfold Band.ell at le
  obtain ⟨q, lo, hi⟩ := exists_rat_btwn (show B.hi - 0.54 < B.lo by linarith)
  obtain ⟨i, lt⟩ := exists_nat_gt B.h
  exact ⟨q, i, ⟨hi.le, (sub_lt_iff_lt_add.mp lo).le⟩, lt.le.trans (le_max_left ..)⟩

section
variable [SlotTheory] [Shortening]
    {W : Coh} [W.Coords] {P : GoodSet} [W.RRegular P] {E : Curve}
    {q : PacketRF W P E} {s : Finset ℕ} {c K : ℝ} {A : HMat ℕ} {v : QRow ℕ}

def tests (E : Curve) (s : Finset ℕ) : Set (GridTest E) :=
  ⋃ (A : HMat ℕ) (_ : (rat s).Valid A ∧ A.PosDefOn s),
    ⋃ (v : QRow ℕ) (_ : PacketRow s v),
      ⋃ (q : ℚ) (i : ℕ) (n : ℕ) (_ : 0 < n) (g : E.grid (2 ^ n)),
        {GridTest.point A v (box q i) g}

omit [SlotTheory] [Shortening] in
lemma tests_countable : (tests E s).Countable := by
  have ca : {A : HMat ℕ | (rat s).Valid A ∧ A.PosDefOn s}.Countable :=
    (HMat.countable_entriesIn qRat).mono (fun _ h => h.1.2)
  have cv : {v | PacketRow s v}.Countable :=
    (QMat.countable_entriesIn qRat).mono (fun _ (h : PacketRow _ _) => h.entries)
  refine ca.biUnion (fun _ _ => cv.biUnion (fun _ _ => ?_))
  iterate 5 refine Set.countable_iUnion (fun _ => ?_)
  exact Set.countable_singleton _

omit [SlotTheory] [Shortening] in
lemma tests_valid : ∀ r ∈ tests E s, r.Valid s := by
  intro r hr
  simp only [tests, Set.mem_iUnion, Set.mem_singleton_iff] at hr
  obtain ⟨A, ap, v, hv, q, i, n, pos, g, rfl⟩ := hr
  exact GridTest.valid_point ap.1 ap.2 hv pos _ _

lemma basic_tests (h : q.Laws s c)
    (r : ∀ r ∈ tests E s, W.Reg (q.S r.A r.B r.B.mass) (q.gridCut s r)) :
    q.Basic s c where
  toLaws := h
  reg {A v} a hv B w g b rb := by
    by_cases pd : A.PosDefOn s
    swap
    · exact h.vacuous a pd hv B w g b
    have l := (q.rf_laws A).toPeriodRF
    have p := h.packet a pd hv
    obtain ⟨ι, inst, C, part, fine⟩ := B.exists_split_fine (show 0 < 0.5 by norm_num)
    refine p.reg_split l part (fun i => ?_)
    obtain ⟨t, j, le⟩ := box_cover (fine i)
    refine p.reg_res l le (p.reg_rad l (h.reg_by_tests a pd hv (box t j) ?_ g rb) w)
    intro A' n a' pd' pos k
    refine r (.point A' v (box t j) k) ?_
    simp only [tests, Set.mem_iUnion, Set.mem_singleton_iff]
    exact ⟨A', ⟨a', pd'⟩, v, hv, t, j, n, pos, k, rfl⟩

omit [SlotTheory] [Shortening] in
lemma cut_visible (h : q.Basic s c) (a : (rat s).Valid A)
    (hv : PacketRow s v) (B w g b) :
    W.Visible (q.S A B w) (q.cut A B w v g b) := by
  by_cases pd : A.PosDefOn s
  · refine Rat.denseRange_cast.induction_on b ?_ (fun _ => (h.reg a hv B w g (.cast _)).visible)
    exact (W.isClosed_visible _).preimage ((h.packet a pd hv).cont B w g)
  · exact (h.vacuous a pd hv B w g b).visible

lemma all_reg (h : q.Full s c K) (a : (rat s).Valid A) (hv : PacketRow s v) :
    (q.rf A).RFPacketReg (q.packet A v) := by
  by_cases pd : A.PosDefOn s
  · intro B w g b
    have p := h.packet a pd hv
    exact p.reg_rad (q.rf_laws A).toPeriodRF (h.estimate a pd hv B g (p.cont ..)
      (.inl (div_mul_cancel₀ b (hv.span_pos pd).ne').symm)).1 w
  · exact h.vacuous a pd hv

end

public theorem pricing [SlotTheory] [Shortening] : Pricing where
  visible h := cut_visible h
  reg_gridCut h := h.grid_reg
  price_nonneg h := h.price_nonneg'
  price_zero h := h.price_zero'
  priceBound_iff h := h.priceBound_iff'
  controls _ _ := ⟨tests _ _, tests_countable, tests_valid, basic_tests⟩
  packet_reg h := all_reg h
  qdeg_cut_le h a pd hv B g _ _ hb :=
    (h.estimate a pd hv B g ((h.packet a pd hv).cont ..) hb).2

end PacketRF
end OAI.NumberTheory.BSD.RADCOM
