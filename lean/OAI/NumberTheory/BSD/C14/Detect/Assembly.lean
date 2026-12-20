module

public import OAI.NumberTheory.BSD.C14.Detect.Spec
public import OAI.NumberTheory.BSD.C15.Correction.Correction
public import OAI.NumberTheory.BSD.C13.Change.Tab
public import OAI.NumberTheory.BSD.C07.Horiz.Packets.Spec
public import OAI.NumberTheory.BSD.C14.Detect.Packer
import OAI.NumberTheory.BSD.C14.Unary
import OAI.NumberTheory.BSD.C14.Detect.Signal
import OAI.NumberTheory.BSD.C14.Detect.Venue
import OAI.NumberTheory.BSD.C14.Detect.Chute
import OAI.NumberTheory.BSD.C14.Detect.LiftOff
import OAI.NumberTheory.BSD.C14.Detect.Lines
import OAI.NumberTheory.BSD.Cat.Neutral.Closure
import OAI.NumberTheory.BSD.Cat.Neutral.Semistable
import OAI.NumberTheory.BSD.C15.Mixed.ShapeAPI

/-!
# Assembly of detection

Choose fixed output width sufficiently large (`Ramp`), and a fee bound for
all unary interpolation packets (`Budget`). For sufficiently large parameter
(`Ready`), the signed-price and other input data then lead through interpolation
(`peeled`) to speed with support on the torsion packets (`knot`) over rectangle
sectors. Transfer and conclude the return (`home`).
-/

set_option autoImplicit false
noncomputable section

namespace OAI.NumberTheory.BSD.C14.Detect
open ShaFiniteness Stage Obj HeckeWeil.AR Mixed Horiz Filter
open scoped HeckeWeil.AR.DualLen

namespace Flight
variable {ι : Type} [Fintype ι] (f : Flight ι)

private abbrev V : Shape := f.z.line 0 f.s.f

private abbrev plane : Plane := ⟨f.s, f.y.z, f.z.z, f.yz.z⟩

private lemma loft : f.plane.Loft f.Y f.V (f.Y + f.V) f.w :=
  ⟨f.w_pos.le, (f.yv.line ..).join (f.zv.line ..) f.yz.line, f.yv.unary .., f.zv.unary ..⟩

variable {X : Case} {S : ArithSys} (F : Mixed.Bank X S) (u : Param)

private abbrev knot (t : u.Γ) : (F.obj f.Y).DCut :=
  F.J f.Y f.tor (-(f.s.M • u.asDyad t)) f.s.r

end Flight

private abbrev mark {u : Param} (e : Fin u.d → ℤ) (j : Key u) : u.Γ :=
  ∑ i, e i • j i

variable {X : Case} {S : ArithSys} (F : Mixed.Bank X S) (a : Sizes) (w : ℚ)

private def Budget (K : ℝ) : Prop :=
  ∀ i n g,
    (F.vo i n 0 (a.wide w)).DGood (F.vp i n 0 _ g a.h) ∧
    (F.vo i n 0 (a.wide w)).fee (F.vp i n 0 _ g a.h) ≤ K * (F.vo i n 0 (a.wide w)).rank

variable {a w} [C13.TabAPI]

private lemma budget [PktAPI] (h : Ramp a w) : ∃ K, 0 ≤ K ∧ Budget F a w K :=
  F.vp_cheap (a.h_pos.trans h.lt) (by exact_mod_cast a.h_pos.le) (by exact_mod_cast h.lt.le)

private lemma pos (i n) {c : ℚ} (hc : 0 < c) : 0 < (F.vo i n 0 c).rank := by
  rw [F.rank_vo i n 0 hc]
  exact_mod_cast hc

private lemma frac (h : Ramp a w) (i n g) :
    len (F.vp i n 0 (a.wide w) g a.h) = fracY a w * (F.vo i n 0 (a.wide w)).rank := by
  rw [← F.gPanel_pkt i n 0 (a.h_pos.trans h.lt), Panel.len_pkt_of_mem,
    F.gPanel_width, DCut.len_top, mul_comm]
  · rfl
  · rw [F.gPanel_width]
    exact ⟨by exact_mod_cast a.h_pos.le, by exact_mod_cast h.lt.le⟩

variable {u : Param} {K : ℝ} (h : Ready a w u K) (cheap : Budget F a w K)
include cheap

include h in
private lemma affordable (i n g) :
    let B := F.vo i n 0 (a.wide w)
    let x := F.vp i n 0 (a.wide w) g a.h
    B.DGood x ∧ B.fee x ≤ tol * u.T * len x ∧ 0 < len x := by
  have p := pos F i n (a.h_pos.trans h.toRamp.lt)
  dsimp only
  rw [frac F h.toRamp]
  refine ⟨(cheap i n g).1, (cheap i n g).2.trans ?_, mul_pos h.toRamp.frac_pos p⟩
  rw [← mul_assoc, mul_right_comm tol]
  exact mul_le_mul_of_nonneg_right h.packet p.le

variable [SplitAPI] [TorsAPI] [AC.BarePlace.EvalGap]
  (port : Port F) (p : Nat.Primes)
  (r : Row X u) (b : Blocks (r.Z F).DCut (Key u))
  {e : Fin u.d → ℤ} (he : IsEdge e)
  (hs : (⨆ i, (S.place p).dspec u.T _ (b.block i)) = ⊤)
include port

section Signals

variable [MulAPI]

include hs in
private lemma peeled {wrd : Word S.A} {B : Frames wrd} (s : Separator u B.B) {q : Purse B.B}
    {I} (frame : B.Frame (r.Z F) I) (probe : Reg (Fin a.m))
    (lift : B.Lifted (S.place p) u.T q) (sc : s.Cheap) (sd : s.Detects a.m)
    (small : s.Small a.m (F.vo r.dir 0 0 a.f)
      (fun t => F.vp r.dir 0 0 _ (u.asDyad t) (2 * (a.h : ℝ))))
    (d : Disjoint s.I probe.bits) (disj : Disjoint I (bits (s.I ∪ probe.bits)))
    (price : Signed.Price s q (frame.sendBlocks b) probe e) :
    let f := flight h r he
    Fast (S.place p) u.T (tol*u.T) (r.Z F ⊗ᵦ F.obj f.Y)
      (bind b.block (f.knot F u ∘ mark e)) := by
  intro f
  have hy : 0 < a.wide w := f.U_pos
  let n := step r
  have py := pos F r.dir n hy
  have yn := F.neutral_vo r.dir n 0 hy
  have pv := pos F r.dir 0 a.f_pos
  have vn := F.neutral_vo r.dir 0 0 a.f_pos
  obtain ⟨x⟩ := beacon s probe _ lift frame b.block (frame.sendBlocks b) (fun _ => rfl)
    py yn pv vn _ sc sd small d disj e price
  have dn := vn.tens x.neutral
  obtain ⟨venue⟩ := venue b (S.n_place p) u.T_pos hs frame.pos frame.neutral py yn
    (by rw [AC.Bundle.rank_tens]; exact mul_pos pv x.pos) dn
  obtain ⟨roof⟩ := roof x h py pv dn venue (fun t => F.vp r.dir n 0 _ (u.asDyad t) a.h)
    (f.knot F u) (fun t => frac F h.toRamp r.dir n (u.asDyad t))
    (fun t => cheap r.dir n (u.asDyad t))
    (F.splitIso f.loft.join).fiber (fun t z => GraphTest.pull
      (J := fun g => F.vp r.dir n 0 (a.wide w) g a.h)
      (Q := fun g => F.vp r.dir 0 0 a.f g (2 * (a.h : ℝ)))
      u.asDyad
      (f.loft.graphTest port (F.gPanel r.dir n 0 hy) rfl (F.gPanel r.dir 0 0 a.f_pos)
        rfl rfl rfl (u.asDyad t) (u.asDyad z)))
  exact roof.peel (S.n_place p) u.T_pos tol_pos tol_lt.le frame.neutral yn frame.pos py

end Signals

variable [Correction] [RotateAPI]

private lemma home (tab : r.Tabbed F b)
    (speed : let f := flight h r he
             Fast (S.place p) u.T (tol*u.T) (r.Z F ⊗ᵦ F.obj f.Y)
               (bind b.block (f.knot F u ∘ mark e))) :
    Return F p (u.T / w) w r.dir (a.M * ∑ j, e j * r.b j) := by
  let f := flight h r he
  have ha : 0 < (u.wid : ℚ) := f.A_pos
  have hy : 0 < a.wide w := f.U_pos
  have rn : (F.obj f.rest).Neutral :=
    (F.splitIso f.join_rest).neutral_iff.mpr ((F.neutral_turn r.dir r.z r.b (half_pos ha)).tens
      (F.neutral_vo r.dir (step r) 0 (half_pos hy)))
  have chip_eq : (f.chip : ℝ) = (u.wid : ℝ) / Fintype.card u.Γ := by
    change (chip u : ℝ) = _
    rw [chip, ← Nat.card_eq_fintype_card, u.card_Γ]
    push_cast
    rfl
  have hv : (f.d : ℝ) = 1e-300 * (w : ℝ) :=
    (Rat.cast_mul δ w).trans (by rw [cast_δ])
  rw [Return, ← hv]
  apply Fast.returning _ u.T_pos (F.neutral_vo r.dir 0 f.c h.pos) (by exact_mod_cast h.pos)
  apply f.transfer port (flight_label h r he) (S.n_place p) rn (fun j i => u.asDyad (j i))
    _ _ (affordable F h cheap r.dir 0 0) speed
  · intro j i
    rw [chip_eq]
    exact tab j i
  · intro j
    rw [Function.comp_apply, Flight.knot, mark, map_sum]
    simp_rw [map_zsmul]
    exact le_rfl

omit cheap port
variable [PktAPI] [MulAPI]

public theorem via_port
    (ports : ∀ {X : Case} {S : ArithSys} (F : Mixed.Bank X S), Port F) :
    Theorem where
  detect F p a := by
    filter_upwards [Ramp.eventually a] with w hw
    obtain ⟨K,hk,cheap⟩ := budget F hw
    filter_upwards [hw.ready hk] with u h
    intro wrd B s q r b I frame probe e tab hs lift sc sd small d disj he price
    exact home F h cheap (ports F) p r b he tab
      (peeled F h cheap (ports F) p r b he hs s frame probe lift sc sd small d disj price)

end OAI.NumberTheory.BSD.C14.Detect
