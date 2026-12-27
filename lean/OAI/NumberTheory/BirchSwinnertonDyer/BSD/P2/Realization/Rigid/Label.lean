module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.IntRectScale
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Realization.Rigid.Lift

/-!
## Real label tests on subspaces

Labels accepted by a closed subspace of a rectangle form a closed linear subspace of
continuous functions, containing all constants. Membership is local.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Realization.Rigid

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Probe Stone RAb P3.Mask P3.Vol

variable {R : Realization} {U V : R.sat.C}

section Field
variable {P : Probe.{0}} {B : P.Stone} {q p : B.Privacy}

def forget (e : q ≤ p) : q.WR ⟶ p.WR :=
  q.Rkernel.desc p.Rkernel.π (fun _ _ hx => (Privacy.RRead.of_le hx e).Rcls_eq_zero)

@[simp]
theorem forget_Rcls (e : q ≤ p) {U : P.C} (x : B.RL U) :
    forget e (q.Rcls x) = p.Rcls x :=
  q.Rkernel.desc_π ..

theorem part_le_Rcls {A D : q.WR.Part}
    (h : ∀ ⦃U⦄ (x : B.RL U), A (q.Rcls x) → D (q.Rcls x)) : A ≤ D := by
  intro U w hw
  apply D.of_loc
  apply (q.loc_Rcls w).mono
  rintro V a ⟨x,he⟩
  have hay := A.res a hw
  rw [← he] at hay ⊢
  exact h x hay

theorem part_ext_Rcls {A D : q.WR.Part}
    (h : ∀ ⦃U⦄ (x : B.RL U), A (q.Rcls x) ↔ D (q.Rcls x)) : A = D :=
  le_antisymm (part_le_Rcls fun _ x => (h x).mp) (part_le_Rcls fun _ x => (h x).mpr)

theorem forget_preimage (e : q ≤ p) :
    (p.RGroup q).part = Part.preimage ⊥ (forget e) := by
  apply part_ext_Rcls
  intro U x
  rw [Privacy.RGroup_iff e, Part.preimage_apply, forget_Rcls, Part.bot_apply]
  refine ⟨fun h => p.WR.sheaf.sep (h.mono ?_), p.of_Rcls_eq_zero⟩
  intro V a hx
  simpa using hx.Rcls_eq_zero

theorem closed_RGroup [P.Saturated] (e : q ≤ p) :
    q.WArch.gauge.IsClosed (p.RGroup q) := by
  rw [Balls.IsClosed, forget_preimage e]
  exact p.WArch.gauge.closed_bot.preimage (Ban.continuous _)

end Field

variable {D : R.Rect} (Z : (R.V D).arch.Space)

/-- A space in the ambient real labels. -/
abbrev ambient := Z.part.image (forgetBox R D)

theorem ambient_closed : R.q.up.WArch.gauge.Closed (ambient Z) := by
  unfold ambient
  have hc : R.q.up.WArch.gauge.IsClosed (Subobject.mk (forgetBox R D)) := by
    unfold forgetBox
    rw [Subobject.mk_arrow]
    exact closed_RGroup (R.q_le_field _)
  rw [← Balls.closed_induced_iff hc]
  have e : R.q.up.WArch.gauge.toBalls.induced (forgetBox R D) = (R.V D).arch.gauge.toBalls := by
    refine Balls.ext fun r => ?_
    change (R.q.up.WArch.ball r).preimage (forgetBox R D) = _
    rw [Privacy.WArch_ball]
    exact (R.V_ball _ r).symm
  rw [e]
  exact Z.closed

def Reads (x : R.B.up.RL U) : Prop := ambient Z (R.q.up.Rcls x)

variable {Z} {x y : R.B.up.RL U}

namespace Reads

theorem iff_exists :
    Reads Z x ↔ ∃ z, Z.part z ∧ forgetBox R D z = R.q.up.Rcls x := by
  unfold Reads ambient
  exact Part.image_apply_of_mono ..

theorem iff {z} (e : forgetBox R D z = R.q.up.Rcls x) :
    Reads Z x ↔ Z.part z := by
  unfold Reads ambient
  rw [← e, ← Part.preimage_apply,Part.preimage_image_of_mono]

theorem pull (hx : Reads Z x) (a : V ⟶ U) : Reads Z (R.B.up.Rpull a x) := by
  simpa [Reads] using (ambient Z).res a hx

theorem of_loc (h : Loc (fun a => Reads Z (R.B.up.Rpull a x))) : Reads Z x :=
  (ambient Z).of_loc (h.mono fun _ h => by simpa [Reads] using h)

theorem quiet (hx : R.q.up.RRead x) : Reads Z x := by
  rw [Reads,hx.Rcls_eq_zero]; exact (ambient Z).zero

theorem const (r : ℝ) : Reads Z (ContinuousMap.const (R.B.up.X U) r) :=
  quiet (Privacy.RRead_const _ _)

theorem zero : Reads Z (0 : R.B.up.RL U) := const _

theorem add (hx : Reads Z x) (hy : Reads Z y) : Reads Z (x+y) := by
  rw [Reads, map_add]; exact (Z.sub.isGroup_part.image _).add hx hy

theorem sub (hx : Reads Z x) (hy : Reads Z y) : Reads Z (x-y) := by
  rw [Reads, map_sub]; exact (Z.sub.isGroup_part.image _).sub hx hy

theorem smul (hx : Reads Z x) (r : ℝ) : Reads Z (r • x) := by
  obtain ⟨z,hz,e⟩ := iff_exists.mp hx
  refine iff_exists.mpr ⟨_,Z.stable.scalar_mem r hz,?_⟩
  rw [← Privacy.rsmul_Rcls,←e]
  exact congrArg (fun f => f z) (R.V_scalar _ r)

theorem isClosed : IsClosed {x : R.B.up.RL U | Reads Z x} := by
  apply isClosed_of_closure_subset
  intro x hx
  apply ambient_closed Z
  rw [Balls.cl_apply]
  intro r hr
  obtain ⟨y,hy,d⟩ := Metric.mem_closure_iff.mp hx (r/2) (half_pos hr)
  change (ambient Z + R.q.up.WArch.ball r).has _
  let z := x-y+ContinuousMap.const _ (r/2)
  have hb : ∀ u, z u ∈ Set.Icc 0 r := by
    intro u
    have h : |x u - y u| < r/2 := by
      have h := (x-y).norm_coe_le_norm u
      rw [← dist_eq_norm_sub] at h
      exact h.trans_lt d
    change x u - y u + r / 2 ∈ _
    constructor <;> linarith [(abs_lt.mp h).1,(abs_lt.mp h).2]
  have e : R.q.up.Rcls x = R.q.up.Rcls y + R.q.up.Rcls z := by
    simp [z]
  rw [Privacy.WArch_ball, e]
  exact Part.mem_add hy (Privacy.Rball_Rcls _ hb)

end Reads

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Realization.Rigid
