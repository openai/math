module

public import OAI.NumberTheory.Langlands.BlochKato.MarkerBridge.Act
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Mega.Tensor
import OAI.NumberTheory.Langlands.Port.Laws
import OAI.NumberTheory.Langlands.LMS.Basic
import OAI.NumberTheory.Langlands.Mark.Register

/-!
# Local gates and tensor
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.MarkerBridge

open ArithmeticIntersections Packet Mega Mark

open scoped Pointwise Ac

variable {R : Arith} {W : Wires R} {M : Mega W} {r : Regs finiteKit.groupoid R}
variable (m : MarkerBridge r M)
variable {a b : Word} {A B : Lab finiteKit} {z : Set Wire}
variable {c : Circuit}

theorem cover (hz : Zone z) {w : Set Wire} (hw : w.Finite) (h : w ⊆ z) :
    ∃ (a : Word) (e : a.Placement), w ⊆ e.range ∧ e.range ⊆ z := by
  obtain ⟨a,e,he⟩ := Word.Placement.exists_cover _ hw
  obtain ⟨g,hg,hz'⟩ := hz.can_move (.of_finite hw) e.local_range h
  refine ⟨a,g • e,?_⟩
  rw [Word.Placement.range_smul]
  exact ⟨fun i hi => ⟨i,he hi,hg i hi⟩, hz'⟩

variable (j : M.Split z)

theorem gate_factor_left (hz : Zone z) (hc : Moves z c) :
    ∃ u, j.inl.insertIso u = m.gate c := by
  obtain ⟨w,h,rw,mw⟩ := hc.exists_reg
  obtain ⟨_,e,he,he'⟩ := cover hz rw.finite h
  obtain ⟨k,hk⟩ := j.sideL.land e he'
  obtain ⟨u,hu⟩ := m.gate_factor e (mw.mono he)
  rw [← hk, Port.insertIso_trans] at hu
  exact ⟨_,hu⟩

variable [M.Quality] [LMS.CompletionTheory.{0}]
variable {v : M.S.Place} (s : Arith.Specialization v)

theorem turn_inl (u : j.A.Iso j.A) (x : v.system j.A) (y : v.system j.B) :
    M.turn v (j.inl.insertIso u.toIsoA) (j.combine v x y) =
      j.combine v (v.system.act u x) y := by
  have e : (⟨j.inl.insertIso u.toIsoA,rfl⟩ : M.hubRow.Iso M.hubRow) =
      j.rowIso.symm.trans ((u.mul (.refl _)).trans j.rowIso) := by
    rw [Split.inl, ← Port.inl_ofIso, Port.insertIso_trans, Port.insertIso_inl, Port.insertIso_ofIso]
    rfl
  unfold Split.combine
  rw [turn_act, e, LMS.act_trans, LMS.act_trans, LMS.act_symm_act, LMS.act_mul, LMS.act_refl]

variable {s} [s.Good]

theorem lives_drive (hc : Moves z c) {x : M.Ref s} (hx : Lives z x) :
    Lives z (m.drive c x) := by
  obtain ⟨w,h,rw,mw⟩ := hc.exists_reg
  obtain ⟨w',h',l,sx⟩ := hx
  exact ⟨_,Set.union_subset h h',(Local.of_finite rw.finite).union l,
    m.supports_drive (mw.mono Set.subset_union_left) (sx.mono Set.subset_union_right)⟩

theorem drive_tensor_zone (hz : Zone z) (hz' : Zone zᶜ)
    (hc : Moves z c) {x y : M.Ref s} (hx : Lives z x) (hy : Lives zᶜ y) :
    m.drive c (x.tensor y) = (m.drive c x).tensor y := by
  obtain ⟨j⟩ := M.quality.split hz hz'
  obtain ⟨u',hu⟩ := m.gate_factor_left j hz hc
  let u : j.A.Iso j.A := ⟨u',rfl⟩
  obtain ⟨a,ea⟩ := j.exists_sendL hz hx
  obtain ⟨b,eb⟩ := j.exists_sendR hz' hy
  have e : j.sendL v (v.system.act u a) = (m.drive c x).pt := by
    rw [pt_drive, ← ea, ← j.combine_zero_right v a, ← hu, turn_inl j u, j.combine_zero_right]
  apply Cell.ext
  rw [pt_drive,j.pt_tensor hz hz' hx hy ea eb,j.pt_tensor hz hz' (m.lives_drive hc hx) hy e eb,←hu]
  exact turn_inl j u a b

theorem drive_tensor {a b} (la : Local a) (lb : Local b) (d : Disjoint a b)
    (hc : Moves a c) {x y : M.Ref s} (hx : Supports a x) (hy : Supports b y) :
    m.drive c (x.tensor y) = (m.drive c x).tensor y := by
  obtain ⟨z,hz,hz',ha,hb⟩ := exists_zone la lb d
  exact m.drive_tensor_zone hz hz' (hc.mono ha) ⟨_,ha,la,hx⟩ ⟨_,hb,lb,hy⟩

theorem drive_local (lz : Local z) (hc : Moves zᶜ c) {x : M.Ref s} (hx : Supports z x) :
    m.drive c x = x := by
  obtain ⟨w,h,rw,mw⟩ := hc.exists_reg
  have := m.drive_tensor (.of_finite rw.finite) lz (le_compl_iff_disjoint_right.mp h) mw
    (x := 0) (fun g _ => Ref.smul_zero g) hx
  simpa using this

theorem holds_driver (lz : Local z) (x : M.Ref s) :
    letI := m.driver s; Holds z x ↔ Supports z x := by
  let := m.driver s
  exact ⟨fun h => h.1,fun h => ⟨h,fun _ hc => m.drive_local lz hc h⟩⟩

variable (s) in
theorem nominal_driver : letI := m.driver s; Nominal (M.Ref s) := by
  intro x
  obtain ⟨a,l,h⟩ := x.supported
  exact ⟨a,l,(m.holds_driver l _).mpr h⟩

end OAI.NumberTheory.Langlands.BlochKato.MarkerBridge
