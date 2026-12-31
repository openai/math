module
public import OAI.Geometry.PlaneColoring.Pipes.Case.Rules
public import OAI.Geometry.PlaneColoring.Pipes.Score.Naturality

/-! For a matching ticket, transform the score into square coordinates
and locate the observations used by the SAT encoding. -/

noncomputable section
namespace OAI.Geometry.PlaneColoring.Pipes.Panel
open Book Sound

variable {H : Cover}

@[expose] public section

def panel (z : Place) : Place :=
  let g := z.f.frame
  ⟨g.pt z.x, g.sgn z.a, g.sgn z.b, 0⟩

/-- Both readings along an oriented edge. -/
def pair (s : Score H) (x : ℂ) (a : Ang) (f : Bool) : Pipe :=
  if f then s.pipe (x + dir a) (a + 3) else s.pipe x a

/-- Probes of the encoding (frame slot of `z` irrelevant). -/
def read (s : Score H) (z : Place) (k : Ticket) (r t : Bool) : Bool → Pipe :=
  let x := if k.sp.valid && r then z.x + dir z.a else z.x
  if t then pair s (x + dir z.b) (if r then z.a + 3 else z.a)
  else pair s x (if k.sp.valid || r then z.b else z.a)

structure Exact (s : Score H) (z : Place) (k : Ticket)
    : Prop extends Case.Setup k (read s z k) where
  angle : k.d = gapI (gap z.a z.b)
  hub : k.sp.valid → s.pipe z.x z.a = (k.sp.pivot false).decode

end

public lemma pair_twins (s : Score H) (x a) : Wire.Twins (pair s x a) :=
  fun h => s.spin_pipe ((s.pipe_on ..).mp h)

lemma twins (s : Score H) (z k r t) : Wire.Twins (read s z k r t) := by
  simp only [read]; split <;> exact pair_twins _ _ _

lemma panel_pos (z : Place) (i : Ix) :
    (panel z).pos i = z.f.frame.pt (z.pos i) := by
  unfold panel Place.pos
  split_ifs <;> simp [Frame.pt_add_dir]

lemma panel_dir (z : Place) (i : Ix) (j : Bool) :
    (panel z).dir i j = z.f.frame.sgn (z.dir i j) := by
  unfold panel Place.dir
  split_ifs <;> simp [Frame.sgn_add]

variable {s : Score H} {z : Place} {k : Ticket}

structure Corners (s : Score H) (z : Place) (k : Ticket) : Prop where
  angle : k.d = gapI (gap z.a z.b)
  corner {i : Ix} {g : GI} {p q : Q} :
    k.square.corner i = ⟨true, g, p, q⟩ →
    p.valid ∧ q.valid ∧ p.ty = q.ty ∧
    (s.pipe (z.pos i) (z.dir i false)).turn g.frame⁻¹ = p.decode ∧
    (s.pipe (z.pos i) (z.dir i true)).turn g.frame⁻¹ = q.decode
  reach {i : Ix} {j : Bool} :
    (k.square.corner i).reached → ((k.square.corner i).pipe j).on →
    (k.square.corner (otherIx i j)).reached

lemma corners [Sound] [Census s] (m : Match s z k.square) :
    Corners (s.turn z.f.frame) (panel z) k where
  reach := m.reach
  angle := by
    have : k.d = k.square.d := by unfold Ticket.square; split <;> rfl
    rw [this, m.gap]
    simp only [Place.gap, panel, gap_sgn]
  corner {i g p q} e := by
    have h := m.corner i (by rw [e])
    rw [e] at h
    obtain ⟨_, _, v, hx, hf, he⟩ := h
    have hp : v.pipe (z.dir i false) = p := he false
    have hq : v.pipe (z.dir i true) = q := he true
    change v.f = g.inv.comp z.f at hf
    rw [← hp, ← hq]
    refine ⟨v.pipe_valid _, v.pipe_valid _, by simp, ?_, ?_⟩ <;>
      rw [panel_pos, panel_dir, Score.turn_pipe, View.pipe_decode, hx, hf,
        frame_comp, frame_inv, Pipe.turn_mul]

lemma pos_zero (z : Place) : z.pos 0 = z.x := by
  change z.x + 0 + 0 = _; simp

lemma exact_quiet (h : Quiet k) (m : Corners s z k) : Exact s z k := by
  have hv : ¬ k.sp.valid := by
    rw [h.sp]
    exact (by decide : ∀ t, ¬ (quietTag t).valid) _
  have e : k.square.corner 0 = ⟨true, 0, k.a, k.b⟩ := by
    rw [Ticket.square, ite_eq_right hv]; rfl
  obtain ⟨ha, hb, ty, ea, eb⟩ := m.corner e
  refine { mode := .inl h
           valid := ?_
           leg_ty := ?_
           top_ty := fun r l => (Case.quiet_off h r l).elim
           reach := fun r l => (Case.quiet_off h r l).elim
           twins := twins s z k
           eq := ?_
           angle := m.angle
           hub := fun l => (hv l).elim }
  · intro r t he
    cases t
    · cases r; exact ha; exact hb
    · exact (Case.quiet_off h r he).elim
  · intro r
    rw [Case.legTy, ite_eq_right hv, h.sp]
    rw [(by decide : ∀ t, (quietTag t - 90).setWidth 2 = t)]
    cases r; exact rfl; exact ty.symm
  · intro r t he
    cases t
    · rw [pos_zero] at ea eb
      simp [Case.frame, Case.base, read, hv] at ea eb ⊢
      cases r; exact ea; exact eb
    · exact (Case.quiet_off h r he).elim

lemma pos_lo (z : Place) (r) :
    z.pos (Pivot.lo r) = if r then z.x + dir z.a else z.x := by
  cases r; exact pos_zero z
  exact add_zero _

lemma pos_hi (z : Place) (r) :
    z.pos (Pivot.hi r) = (if r then z.x + dir z.a else z.x) + dir z.b := by
  rw [Pivot.hi, Place.pos_other, pos_lo]
  cases r <;> rfl

variable [Sound]

lemma exact_active (h : Active k) (m : Corners s z k) : Exact s z k := by
  have lo r := m.corner (Pivot.square_lo k h.valid r)
  have e r (l : (k.leg r).on) := (Pivot.square_hi k h.valid r).trans (ite_eq_left l)
  have hi r l := m.corner (e r l)
  refine { mode := .inr h
           valid := ?_
           leg_ty := ?_
           top_ty := fun r l => (hi r l).2.2.1
           reach := ?_
           twins := twins s z k
           eq := ?_
           angle := m.angle
           hub := ?_ }
  · intro r t he
    cases t
    · exact (lo r).2.1
    · exact (hi r he).1
  · intro r
    rw [← (lo r).2.2.1, Case.legTy, ite_eq_left h.valid]
    cases r
    · rfl
    · rw [(pivot_true h.valid).1]; rfl
  · intro r l t
    have n := m.reach (i := Pivot.hi r) (j := false) (by rw [e r l])
      (by rw [e r l]; exact t)
    rw [Pivot.other_hi, Pivot.square_hi k h.valid] at n
    split at n; assumption
    exact (Bool.false_ne_true n).elim

  · intro r t he
    have b : Case.base k.sp r = k.sp.g r := by
      cases r
      · simp [Case.base, Spine.g_false]
      · simp [Case.base, h.valid, (pivot_true h.valid).2]
    simp only [read, Case.frame, b, h.valid, Bool.true_and, Bool.true_or]
    cases t
    · have v := (lo r).2.2.2.2
      rw [pos_lo] at v
      cases r <;> exact v
    · have v := (hi r he).2.2.2.1
      rw [pos_hi, frame_comp] at v
      cases r <;> exact v
  · intro _
    have v := (lo false).2.2.2.1
    rw [pos_lo, Spine.g_false, frame_zero, inv_one, Pipe.turn_one] at v
    exact v

public lemma of_match [Census s] (h : Quiet k ∨ Active k) (m : Match s z k.square) :
    Exact (s.turn z.f.frame) (panel z) k :=
  h.elim (fun a => exact_quiet a (corners m)) (fun a => exact_active a (corners m))

end OAI.Geometry.PlaneColoring.Pipes.Panel
