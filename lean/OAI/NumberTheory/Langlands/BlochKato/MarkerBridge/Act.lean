module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Mega.Nominal
public import OAI.NumberTheory.Langlands.MarkerBasic
public import OAI.NumberTheory.Langlands.Mark.Rename
import OAI.NumberTheory.Langlands.Mark.Register
import OAI.NumberTheory.Langlands.Port.Swap
import OAI.NumberTheory.Langlands.BlochKato.Landing

/-!
# Gate action on references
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

theorem exists_kick {c : Circuit} (hc : Moves z c) :
    ∃ (A : Lab finiteKit) (p : Place A) (f : A.Gate A),
      p.wires ⊆ z ∧ p.gate f.toEquiv = c := by
  obtain ⟨t,ht,rt,mt⟩ := hc.exists_reg
  obtain ⟨A,p,rfl⟩ := rt.exists_place
  obtain ⟨e,h⟩ := p.exists_gate mt
  exact ⟨_,p,⟨e,trivial⟩,ht,h⟩

theorem gate_factor (e : a.Placement) (hc : Moves e.range c) :
    ∃ u, (M.land e).insertIso u = m.gate c := by
  obtain ⟨_,p,f,h,rfl⟩ := exists_kick hc
  rw [m.gate_place, ← m.land_raw p e h, Port.insertIso_trans]
  exact ⟨_,rfl⟩

variable [M.Quality] [LMS.CompletionTheory.{0}]
variable {v : M.S.Place} (s : Arith.Specialization v)

private theorem placed_extend (e : b.Placement) (f : a.Ar b)
    (x : v.system (M.wordRow a)) :
    ∃ y, M.placedPt e y = M.placedPt (e.pull f) x := by
  unfold placedPt
  rw [M.quality.land_pull,
    Port.sys_trans (B := M.wordRow b)]
  exact ⟨_,rfl⟩

private theorem turn_gate_placed (e : a.Placement) (hc : Moves e.range c)
    (x : v.system (M.wordRow a)) :
    ∃ y, M.turn v (m.gate c) (M.placedPt e x) = M.placedPt e y := by
  obtain ⟨u,h⟩ := m.gate_factor e hc
  rw [turn_placedPt, ← h, ← Port.ofIso_trans_port, Port.sys_trans (B := M.wordRow a)]
  exact ⟨_,rfl⟩

variable [s.Good]

theorem turn_gate_sun (c) (x) (t) :
    M.turn v (m.gate c) (M.sunPt s x t) = M.sunPt s (m.actuator.act c x) t :=
  turn_sunPt s _ (m.repCut_act ..).symm _

theorem carries (c) : Mega.Carries s Set.univ Set.univ (m.gate c) := by
  apply Mega.Carries.mk
  · intro p _ t
    rw [m.turn_gate_sun]
    exact (M.sun _ _ _).reached
  · intro a e _ x
    obtain ⟨t,ft,mt⟩ := c.exists_moves
    obtain ⟨b,f,hf⟩ := Word.Placement.exists_cover _ ft
    obtain ⟨d,g,k,l,rfl,rfl⟩ := e.amalg f
    obtain ⟨y,ey⟩ := placed_extend g k x
    obtain ⟨_,r⟩ := m.turn_gate_placed g (mt.mono (hf.trans (g.pull_subset l))) y
    rw [← ey,r]
    exact (M.placed _ _ _).reached

variable {s}

def drive (c : Circuit) (x : M.Ref s) : M.Ref s := (m.carries s c).map x

theorem pt_drive (c) (x : M.Ref s) : (m.drive c x).pt = M.turn v (m.gate c) x.pt := rfl

@[simp] theorem drive_zero (c) : m.drive c (0 : M.Ref s) = 0 := Cell.ext (turn_zero _)

variable (s) in
theorem similarity_drive (c) : BT.Similarity (m.drive (s := s) c) 1 :=
  (m.carries s c).similarity

@[simp] theorem drive_one (x : M.Ref s) : m.drive 1 x = x := by
  apply Cell.ext
  rw [pt_drive, m.gate_one, turn_refl]

theorem drive_mul (c d) (x : M.Ref s) : m.drive (c*d) x = m.drive c (m.drive d x) := by
  apply Cell.ext
  rw [pt_drive, pt_drive, pt_drive, m.gate_mul, turn_trans]

variable (s) in
abbrev driver : MulAction Circuit (M.Ref s) where
  smul := m.drive
  one_smul := m.drive_one
  mul_smul := m.drive_mul

theorem conj_drive (g : Sym) (c d : Circuit) (h : ∀ q : Config, g • c q = d (g • q))
    (x : M.Ref s) : g • m.drive c x = m.drive d (g • x) := by
  obtain ⟨u,k⟩ := M.quality.lifts g
  apply Cell.ext
  rw [← k.turn, pt_drive, pt_drive, ← k.turn, ← turn_trans, m.gate_conj k c d h, turn_trans]

variable (s) in
theorem compatible_driver : letI := m.driver s; Compatible (M.Ref s) := by
  let := m.driver s
  exact ⟨m.conj_drive,fun _ fs ms _ hg _ h x =>
    Cell.ext (((m.gate_rename _ fs ms _ hg _ h).turn x).symm)⟩

theorem smul_drive (g : Sym) (c : Circuit) (x : M.Ref s) :
    g • m.drive c x = m.drive (g • c) (g • x) :=
  m.conj_drive g _ _ (by simp [Circuit.smul_apply]) _

theorem supports_drive (hc : Moves z c) {x : M.Ref s} (hx : Supports z x) :
    Supports z (m.drive c x) :=
  fun g hg => by rw [smul_drive,hc.supports g hg,hx g hg]

variable (s)

@[simp] theorem drive_sun (c) (p) (t) :
    m.drive c (M.sun s p t) = M.sun s (m.actuator.act c p) t :=
  Cell.ext (m.turn_gate_sun ..)

end OAI.NumberTheory.Langlands.BlochKato.MarkerBridge
