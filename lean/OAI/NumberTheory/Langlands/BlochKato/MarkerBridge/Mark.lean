module

public import OAI.NumberTheory.Langlands.BlochKato.MarkerBridge.Drive
import OAI.NumberTheory.Langlands.BlochKato.Landing
import OAI.NumberTheory.Langlands.Port.TensorLaws
import OAI.NumberTheory.Langlands.Port.Laws

/-!
# Landing registers as references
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

/-- Extended marker register. -/
abbrev panel (_m : MarkerBridge r M) (A : Lab finiteKit) : Row M.S.B :=
  (M.m.bundle (r.bundle A)).row
    (zero_lt_one.trans_eq ((r.rank_bundle A).symm.trans (M.m.rank_eq _).symm))

def socket (f : A.Gate B) : (m.panel A).Iso (m.panel B) :=
  ⟨M.m.bundleT.iso (r.bGate f),rfl⟩

def union (A B : Lab finiteKit) :
    (m.panel A * m.panel B).Iso (m.panel (A.prod B)) :=
  ⟨(M.m.bundleT.mul _ _).trans (M.m.bundleT.iso (r.bMul A B)),rfl⟩

variable [M.Quality] [LMS.CompletionTheory.{0}]
variable {v : M.S.Place} (s : Arith.Specialization v)

abbrev access (p : Place A) (e : a.Placement) (he : p.wires ⊆ e.range) :
    Port (m.panel A).obj (M.wordRow a).obj :=
  (m.raw p e he).map M.m.bundleT

set_option backward.isDefEq.respectTransparency.types false in
omit [LMS.CompletionTheory] in
theorem access_times (p : Place A) (q : Place B) (d)
    (e : a.Placement) (f : b.Placement)
    (de : Disjoint e.range f.range) (he hf) (h : (p.times q d).wires ⊆ (e.pair f de).range) :
    (Port.ofIso (m.union A B).toIsoA).trans (m.access (p.times q d) (e.pair f de) h) =
      ((m.access p e he).tensor (m.access q f hf)).trans (Port.ofIso (M.pairIso a b).toIsoA) := by
  simp only [access, union, Port.ofIso_trans, Port.trans_assoc, ← Port.map_ofIso,
    ← Port.map_trans, m.raw_times p q d e f de he hf]
  exact Port.map_tensor ..

variable (v) in
abbrev enter (p : Place A) : v.system (m.panel A) → v.system M.hubRow :=
  (m.land p).sys v

theorem enter_eq (p : Place A) (e : a.Placement) (he : p.wires ⊆ e.range) (x) :
    m.enter v p x = M.placedPt e ((m.access p e he).sys v x) := by
  rw [enter, ← m.land_raw p e he]
  exact Port.sys_trans (B := M.wordRow a) ..

/-- Landing a placed local register. -/
def mark (p : Place A) (x : v.system (m.panel A)) : M.Ref s :=
  ⟨m.enter v p x, by
    obtain ⟨a,e,h⟩ := Word.Placement.exists_cover _ p.finite
    rw [m.enter_eq p e h]
    exact (M.placed _ _ _).reached⟩

theorem pt_mark (p : Place A) (x) :
    (m.mark s p x).pt = (m.land p).sys v x := rfl

theorem mark_eq (p : Place A) (e : a.Placement) (he : p.wires ⊆ e.range) (x) :
    m.mark s p x = M.placed s e ((m.access p e he).sys v x) :=
  Cell.ext (m.enter_eq p e he x)

@[simp] theorem mark_zero (p : Place A) : m.mark s p 0 = 0 :=
  Cell.ext (Port.sys_zero ..)

theorem similarity_mark (p : Place A) : BT.Similarity (m.mark s p) 1 := by
  obtain ⟨a,b,c⟩ := Port.sim_sys (A := m.panel A) (B := M.hubRow) v (m.land p)
  exact ⟨a,b,fun x t => Cell.ext (c x t)⟩

theorem isometry_mark (p : Place A) : Isometry (m.mark s p) :=
  (m.similarity_mark s p).isometry rfl

theorem mark_relabel (p : Place A) (f : A.Gate B) (x) :
    m.mark s (p.relabel f) (v.system.act (m.socket f) x) = m.mark s p x := by
  apply Cell.ext
  rw [pt_mark, pt_mark, ← Port.sys_ofIso, ← Port.sys_trans]
  have h := m.land_relabel p f
  rw [Port.map_ofIso] at h
  erw [h]

variable [s.Good]

theorem drive_mark {p q : Place A} (h : p.Sends q c) (x) :
    m.drive c (m.mark s p x) = m.mark s q x := by
  apply Cell.ext
  rw [pt_drive, pt_mark, pt_mark, turn, ← Port.sys_trans, m.gate_sends h]

theorem drive_mark_gate (p : Place A) (f : A.Gate A) (x) :
    m.drive (p.gate f.toEquiv) (m.mark s p x) =
      m.mark s p (v.system.act (m.socket f) x) := by
  nth_rw 1 [← m.mark_relabel s p f]
  apply m.drive_mark
  refine ⟨p.read_gate _, ?_⟩
  intro y z
  have h := (p.moves_gate f.toEquiv).off
  exact ⟨fun e => (h y).symm.trans (e.trans (h z)),
         fun e => (h y).trans (e.trans (h z).symm)⟩

@[simp] theorem smul_mark (g : Sym) (p : Place A) (x) :
    g • m.mark s p x = m.mark s (g • p) x := by
  obtain ⟨a,e,h⟩ := Word.Placement.exists_cover _ p.finite
  have k : (g • p).wires ⊆ (g • e).range := by
    rw [Place.wires_smul,Word.Placement.range_smul]
    exact Set.smul_set_mono h
  rw [m.mark_eq s p e h, m.mark_eq s _ _ k, smul_placed, access, access,
    m.raw_sym g p (g • p) rfl (by simp) e h k]

theorem supports_mark (p : Place A) (x) : Supports p.wires (m.mark s p x) :=
  fun g hg => by rw [smul_mark,p.supports g hg]

theorem tensor_mark (p : Place A) (q : Place B) (d) (x y) :
    (m.mark s p x).tensor (m.mark s q y) =
      m.mark s (p.times q d) (v.system.act (m.union A B) (v.system.mul x y)) := by
  obtain ⟨z,hz,hz',hp,hq⟩ := exists_zone (.of_finite p.finite) (.of_finite q.finite) d
  obtain ⟨a,e,he,le⟩ := cover hz p.finite hp
  obtain ⟨b,f,hf,lf⟩ := cover hz' q.finite hq
  have de := disjoint_compl_right.mono le lf
  have h : (p.times q d).wires ⊆ (e.pair f de).range := by
    rw [Place.wires_times, Word.Placement.range_pair]
    exact Set.union_subset_union he hf
  rw [m.mark_eq s p e he, m.mark_eq s q f hf, m.mark_eq s _ _ h, tensor_placed _ _ e f de,
    ← Port.sys_ofIso, ← Port.sys_trans, m.access_times p q d e f de he hf]
  erw [Port.sys_trans (B := M.wordRow a * M.wordRow b), Port.sys_tensor, Port.sys_ofIso]
  rfl

end OAI.NumberTheory.Langlands.BlochKato.MarkerBridge
