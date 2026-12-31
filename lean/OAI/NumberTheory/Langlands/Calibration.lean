module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Period.Weighed
import OAI.NumberTheory.Langlands.WeightMonodromy.Period.Concert
import OAI.NumberTheory.Langlands.WeightMonodromy.Period.Pitch
import OAI.NumberTheory.Langlands.WeightMonodromy.Period.Kit.RightSection

noncomputable section

/-!
# First stage

Switch from trace coordinates to the period column on each side,
then trim the outputs and dust auxiliary scratch. The result hears
all raw probes as pitches with their tag coefficients.
-/

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Period

open PageMatrix OpMat

variable {r : Run} {M : ℕ → Type}

namespace Ink

variable {R : Type} [Ring R] (z : Ink r M R) (P : Pens r)

private def flip (b : Bool) : Matrix r.C.Ax r.C.Ax R :=
  onRow ((z.dye b).mapMatrix (P.U b)) * ((z.medium b).dry_J.unit⁻¹).val

private theorem flip_plain (b) : Plain z.post.proj (z.flip P b) := by
  unfold flip
  refine (z.plain_dye _).onRow.mul (Plain.unit_inv ?_)
  rw [IsUnit.unit_spec]
  exact (z.medium b).dry_plain _

private theorem flip_unit (h : P.Valid) (hz : z.Honest .first) (b) :
    IsUnit (z.flip P b) := by
  unfold flip
  exact ((h.unit_U b _ (hz b)).1.map _).mul (Units.isUnit _)

private theorem flip_onset (b) (g : r.Face M) :
    z.flip P b * z.post.onsetCol g b = z.line g (P.U b) := by
  have h := (z.medium b).dry_J.unit.inv_mul
  rw [IsUnit.unit_spec] at h
  rw [flip, ← (z.medium b).onset, line_eq, Matrix.mul_assoc,
    ← Matrix.mul_assoc ((z.medium b).dry_J.unit⁻¹).val, h, Matrix.one_mul]

private theorem flips_src (g k) :
    z.post.crop r.initialCrop * (r.C.sides (z.flip P) * z.post.srcCol g k) =
    z.pitch g P.U r.initialCrop k := by
  rw [Postal.srcCol, Canvas.sides_stack]
  simp_rw [← Matrix.mul_assoc (z.flip P _), z.flip_onset]
  rfl

end Ink

namespace Studio

structure Overture (s : Studio r M) (f : r.Frame M) (P : Pens r) (x : s.S) : Prop where
  calm : s.Calm .first x
  bare : s.Bare x
  cue (g h k) (keys : r.C.Tags → r.Tincture M false) (piv : ∃ i, keys i = 1) :
    s.Cue (r.port g k h) x (s.post.keyCol keys)
      (s.ink.pitch (r.breeze M h * f g) P.U r.initialCrop k)

variable {s : Studio r M} {f : r.Frame M} {P : Pens r} {x : s.S}

/-- Opening moves. -/
theorem Awake.overture (hx : s.Awake f x) (reg : s.Regular)
    (hz : s.ink.Honest .first) (hP : P.Valid) :
    ∃ y, s.Overture f P y := by
  have hf := s.ink.flip_unit P hP hz
  obtain ⟨u, hu⟩ := r.C.sides_unit _ hf
  have hpl : Plain s.post.proj u.val := hu.symm ▸ Plain.sides _ (s.ink.flip_plain P)
  obtain ⟨x₁, h₁⟩ := reg.switch hpl x
  obtain ⟨x₂, h₂⟩ := reg.cut r.initialCrop x₁
  obtain ⟨y, hy⟩ := reg.dust x₂
  refine ⟨y, ?_, ⟨fun θ => (hy θ).pos, fun θ => (hy θ).neg⟩, ?_⟩
  · intro θ ht
    have ha := (hx.fresh θ ht).switch (h₁ θ) _ (hf true) (by rw [hu, Canvas.sides_inc])
    exact (ha.cut h₂).dust (hy θ)
  · intro g h k keys piv
    have hl := (hx.begins g h k keys piv).switch (h₁ _)
    rw [hu] at hl
    rw [← s.ink.flips_src]
    exact (hl.cut h₂).dust (hy _)

variable (hx : s.Overture f P x)

include hx

theorem Overture.ferry (g h k) :
    s.Cue (r.port g k h) x (r.C.button k)
      (s.ink.pitch (r.breeze M h * f g) P.U r.initialCrop k) := by
  let v : r.C.Tags → r.Tincture M false := fun j => if j = k then 1 else 0
  have e : s.post.keyCol v = r.C.button k := by
    ext j i
    by_cases hj : j = k <;> simp [Postal.keyCol, v, hj]
  rw [← e]
  exact hx.cue _ _ _ _ ⟨k, ite_eq_left rfl⟩

theorem Overture.herm (g h u) :
    s.Cue (r.port g 0 h) x (s.ink.echo u)
      (s.ink.pitch (r.breeze M h * f g) P.U r.initialCrop 0) := by
  let a : r.Tincture M false := fun i _ => u i
  let v : r.C.Tags → _ := fun j => a ^ j.val
  have e : s.post.keyCol v = s.ink.echo u := by
    ext
    simp only [Postal.keyCol, asCol_apply, Function.comp_apply, v, Ink.echo_apply,
      Ink.dye_num, map_pow]
    rfl
  rw [← e]
  exact hx.cue _ _ _ _ ⟨0, by simp [v]⟩

end Studio

end OAI.NumberTheory.Langlands.WeightMonodromy.Period

/-!
# Entering the second window

Two transfers simultaneously:

* static recipe probes realizing the pitch columns at the old and
  new windows;
* Hermite moving probes recovering a whole tag block.
-/

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Period

open PageMatrix

variable {r : Run} {M : ℕ → Type}

set_option backward.isDefEq.respectTransparency.types false in
theorem Canvas.button_eq (C : Canvas) {R : Type} [Semiring R] (k : C.Tags) :
    C.button (R := R) k = inc (cell k) := by
  ext
  rw [button_apply]
  simp [inc, cell, Matrix.one_apply]

theorem Pens.hShip_port (P : Pens r) (g s) :
    P.hShip g s = r.port g 0 (P.hSail s) := by
  funext i
  change Harbor.mk _ 0 _ = Harbor.mk _ (r.shift i 0) _
  rw [show r.shift i 0 = 0 from r.c.shift_zero _]

namespace Studio

variable {s : Studio r M} {θ : r.Ship} {x : s.S}

theorem Cue.probe {v} {H : Harness r M} {G}
    (h : s.Cue θ x v (s.ink.gate H G * v)) :
    0 ≤ pairing x (s.probe θ H G v) := by
  rw [Studio.probe, Canvas.flagCol, Matrix.add_mul, Matrix.mul_assoc]
  exact h.bound

theorem cue_button {k} {H : Harness r M} {G}
    (h : 0 ≤ pairing x (s.probe θ H G (r.C.button k))) :
    s.Cue θ x (r.C.button k) (s.ink.gate H G * r.C.button k) := by
  constructor
  · rw [Canvas.button_eq]
    exact ⟨_, prj_inc _⟩
  · rw [Studio.probe, Canvas.flagCol, Matrix.add_mul, Matrix.mul_assoc] at h
    exact h

structure Interlude (s : Studio r M) (f : r.Frame M) (P : Pens r) (x : s.S) : Prop where
  calm : s.Calm .second x
  ferry (g h k) :
    s.Cue (r.port g k h) x (r.C.button k)
      (s.ink.pitch (r.breeze M h * f g) P.U r.initialCrop k)
  herm (g) :
    s.Heard (P.hShip' g) x (s.ink.gate (Run.hermFeed (f g)) P.h')

end Studio

namespace Triptych

variable {T : Triptych r M} {f : r.Frame M} {P : Pens r}

theorem Weighed.honest (we : T.Weighed f) (w) : (T.stage w).ink.Honest w := we.truth w

variable (we : T.Weighed f) (tr : T.Transfers P) (pv : P.Valid)

include we tr pv

theorem enter {x} (hx : T.first.Overture f P x) :
    T.second.Interlude f P (T.fall .herm x) := by
  refine ⟨we.calm .herm hx.calm, fun g h k => ?_, fun g => ?_⟩
  · rw [← Ink.ferry]
    apply Studio.cue_button
    refine le_trans ?_ (tr.steady .herm _ (r.docked_port ..) _ _ _ _)
    have h₀ := hx.ferry g h k
    rw [← Ink.ferry] at h₀
    exact h₀.probe
  · refine tr.herm _ (Run.hermFeed (f g)) _ hx.bare fun s => ?_
    apply Studio.Cue.probe
    rw [Ink.herm_source _ pv (we.honest _), Pens.hShip_port]
    exact hx.herm ..

theorem interlude : ∃ y, T.second.Interlude f P y := by
  obtain ⟨_, hx⟩ := we.awake
  obtain ⟨_, h⟩ := hx.overture (we.regular _) (we.honest _) pv
  exact ⟨_, enter we tr pv h⟩

end Triptych

end OAI.NumberTheory.Langlands.WeightMonodromy.Period

/-!
# Extracting the monodromy mass

At the Hermite targets isolate tag one (the linear term). As a
function of mask coordinates this gives a plain matrix split onto
the first ND suffix. The choir lemma thus recovers its mass to
within leakage.
-/

namespace OAI.NumberTheory.Langlands

theorem Hits.post {A D R : Type*} [Ring R] [Fintype A] [Fintype D]
    {L : Matrix D A R} {e k b : Matrix D D R}
    (h : Hits L e) (hk : k * e = b) (hb : IsIdempotentElem b) :
    Hits (k * L) b where
  left := by
    rw [← h.left, ← Matrix.mul_assoc k, hk, ← Matrix.mul_assoc, hb.eq]
  right := by
    obtain ⟨t, ht⟩ := h.right
    exact ⟨t, by rw [Matrix.mul_assoc, ht, hk]⟩

namespace WeightMonodromy.Period

open PageMatrix OpMat

variable {r : Run} {M : ℕ → Type} {R : Type} [Ring R]

theorem Run.tag_one (r : Run) : (1 : r.C.Tags) ≠ 0 := by
  have h : 1 < r.C.m + 1 := Nat.succ_lt_succ r.c.m_pos
  intro e
  have h₀ := congrArg Fin.val e
  change 1 % _ = 0 at h₀
  rw [Nat.mod_eq_of_lt h] at h₀
  cases h₀

private theorem initial_pane (p : Postal r.kit M R) :
    p.panel r.initialCrop false * pane r.P.first.coᶜ (1 : R) =
    pane r.P.first.coᶜ p.fringe := by
  rw [Postal.panel_initial, ite_eq_right (by decide), add_mul, pane_mul, pane_mul]
  change pane (r.P.first.co ∩ r.P.first.coᶜ) (1 * (1 : R)) + _ = _
  simp [pane_empty]

namespace Ink

variable (z : Ink r M R) (P : Pens r)

private noncomputable def lead : Matrix r.C.Ax r.C.Ax R :=
  z.post.panel r.initialCrop false * (z.medium false).mixer (z.tone (P.h' false 1))

private theorem lead_plain : Plain z.post.proj (z.lead P) := by
  unfold lead
  refine Plain.mul ?_ ((z.medium false).mixer_plain _ (z.plain_dye _))
  unfold Postal.panel
  exact (Plain.pane _ (map_one _)).add (Plain.pane _ (z.post.proj_hi ..))

variable {P}

private theorem lead_hits (pv : P.Valid) (hz : z.Honest .second) :
    Hits (z.lead P) (pane r.P.first.coᶜ z.post.fringe) := by
  rw [lead, pv.h_one, map_mul, tone_coeff]
  exact ((z.medium false).mixer_hits _ r.P.first_N (hz.good pv.unit_W).unit).post
    (initial_pane _) (pane_idem _ z.post.fringe_idem)

private theorem lead_tap (pv : P.Valid) (g : r.Face M) :
    z.gate (Run.hermFeed g) P.h' * z.post.noteCol (r.tapNote M 1) =
      inc (R := R) (r.C.out false) * (z.lead P * z.post.motif (r.pose false g)) := by
  rw [Postal.noteCol_tap, ← Canvas.button_eq]
  apply r.C.out_ext
  intro b
  rw [z.herm_high _ _ _ _ r.tag_one, ← Matrix.mul_assoc]
  cases b with
  | false =>
    rw [prj_inc, Matrix.one_mul, line, Liquid.stroke_mix, lead, Matrix.mul_assoc]
  | true =>
    rw [pv.h_zero' _ r.tag_one, line_zero, (r.C.apart_out (by decide)).prj_inc]
    simp

end Ink

namespace Triptych

variable {T : Triptych r M} {P : Pens r} {f : r.Frame M} {x : T.second.S}

theorem accent (loud : r.c.Loud) (we : T.Weighed f) (pv : P.Valid)
    (hx : T.second.Interlude f P x) (θ) (dock : r.Docked .second θ) :
    T.second.Won θ x T.second.post.prize := by
  let z := T.second.ink
  let g := r.seek false
  have hc := we.choir .second (fun i => P.hShip' (g i)) (fun i => P.docked_hShip' _) false
  exact hc.win_side (we.regular _) loud hx.calm _ (fun i => hx.herm _)
    _ (z.lead_plain P) _ (fun i => z.lead_tap pv _) (z.lead_hits pv (we.honest _)) dock

end Triptych

end OAI.NumberTheory.Langlands.WeightMonodromy.Period

/-!
# Final columns

Drop everything but the coinvariant rows in the second window, and
transfer, supplying the final-window columns.
-/

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Period

open PageMatrix

variable {r : Run} {M : ℕ → Type} {P : Pens r}

namespace Ink

variable {R : Type} [Ring R] {z : Ink r M R}
    (pv : P.Valid) (hz : z.Honest .third)

def glaze : Glaze z.post where
  l := z.medium
  U b := z.tone (P.V b)
  good b := hz.good (pv.unit_V b)
  prefix_eq := z.medium_prefix

theorem finish_target (g k) :
    z.gate (Run.finishFeed g) (P.f' k) * r.C.button k =
    (glaze pv hz).song g * inc (R := R) (cell k) := by
  apply r.C.out_ext
  intro b
  rw [finish_part, Glaze.song_cell, Honest.match_line _ hz (pv.f_target k b),
    line, map_mul, tone_jump]
  rfl

end Ink

namespace Triptych

variable {T : Triptych r M} {f : r.Frame M}
    (loud : r.c.Loud) (we : T.Weighed f) (tr : T.Transfers P) (pv : P.Valid)

include we tr pv

private theorem hears {x y}
    (hx : T.second.Interlude f P x)
    (hy : T.second.Cuts r.coCrop x y) (g) :
    T.third.Heard (P.fShip' g) (T.fall .finish y)
      ((Ink.glaze pv (we.honest .third)).song (f g)) := by
  apply Studio.heard_of_cues
  intro k
  rw [← Ink.finish_target, ← Canvas.button_eq]
  apply Studio.cue_button
  refine tr.finish _ _ _ _ fun s => ?_
  have h := (hx.ferry g (P.fSail k s) k).cut hy
  rw [Ink.crop_pitch, ← Ink.finish_source _ pv (we.honest _)] at h
  exact h.probe

include loud

theorem concert : ∃ z x, T.third.Concert z x := by
  obtain ⟨x, hx⟩ := interlude we tr pv
  obtain ⟨y, hy⟩ := (we.regular .second).cut r.coCrop x
  refine ⟨Ink.glaze pv (we.honest .third), T.fall .finish y,
    we.calm .finish (hx.calm.cut hy), fun θ dock => ?_, fun b _ => ?_⟩
  · exact we.prize dock ((accent loud we pv hx θ dock.second).prize_cut hy)
  · let g := r.seek b
    exact ⟨fun i => P.fShip' (g i), fun i => f (g i),
      we.choir .third _ (fun i => P.docked_fShip' _) b,
      fun i => hears we tr pv hx hy _⟩

end Triptych

end OAI.NumberTheory.Langlands.WeightMonodromy.Period

/-!
# The local calibration theorem

Combining the final columns with either endgame.
-/

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Period

private theorem PowerWager.lifts {r : Run} {R : Type} [Ring R] {M : ℕ → Type}
    (w : PowerWager r) (p : Postal r.kit M R) : w.Lifts p := by
  obtain ⟨g, _, hg⟩ := r.kit.exists_section M false r.b r.B (fun i => w.c i w.a)
    (.of_forall fun i => ⟨r.c.b_le _, fun h => h (r.c.B_le _) (w.inject i)⟩)
  obtain ⟨h₁, h₂⟩ := hg R p
  refine ⟨p.ev g, ⟨_, rfl⟩, h₂, ?_⟩
  rw [← mul_assoc, ← mul_assoc]
  exact h₁

public theorem calibration : Calibration := by
  intro r M T f P loud we tr pv
  obtain ⟨_, _, h⟩ := Triptych.concert loud we tr pv
  exact ⟨fun w => h.rank (we.regular _) loud w,
    fun w => h.power (we.regular _) loud w (w.lifts _)⟩

end OAI.NumberTheory.Langlands.WeightMonodromy.Period
