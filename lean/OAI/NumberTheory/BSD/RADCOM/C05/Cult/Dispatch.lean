module
public import OAI.NumberTheory.BSD.RADCOM.C05.Cult.Spokes
public import OAI.NumberTheory.BSD.RADCOM.C05.Post.Cross
public import OAI.NumberTheory.BSD.RADCOM.C05.Post.PP

@[expose] public noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.C05.Post.Cult.Wheel
open Sheet Arr OAI.NumberTheory.HeckeWeil.AR

variable {T : Tower} {C : Sheet} [C.Tensor] {W : World T C} {c : Carrier C}
variable (w : Wheel)

/-- Pack from a source. -/
abbrev post (W : World T C) (c : Carrier C) : Ev (Pack C w.N) :=
  fun s F A => w.pack ((c.grid W s).wall F) A

def rawSend (U : Slots W c) : Ev C.Cut :=
  fun s F A => (w.post W c s F A).send (U.val s F A)

def rawRead (i : Fin w.N) (U : Slots W c) : Ev C.Cut :=
  fun s F A => (w.post W c s F A).read i (U.val s F (w.gap + A))

def send (U : Slots W c) : Slots W c :=
  ⟨(w.rawSend U).shift (-w.gap) ⊓ c.full W, Set.mem_Iic.mpr inf_le_right⟩

def read (i : Fin w.N) (U : Slots W c) : Slots W c :=
  ⟨w.rawRead i U ⊓ c.full W, Set.mem_Iic.mpr inf_le_right⟩

theorem mono : Monotone (w.send (W := W) (c := c)) := by
  intro U V h s F A
  change w.rawSend U s F (-w.gap + A) ⊓ _ ≤ w.rawSend V s F (-w.gap + A) ⊓ _
  exact inf_le_inf ((w.post W c s F _).mono (h _ _ _)) le_rfl

variable {s : Finset ℕ} {A B : HMat ℕ} {U : Slots W c}

section
variable {F : Face} (e : B = A + w.gap)
  (ty : (w.post W c s F A).Typed (c.X W s F A) (c.X W s F B))
include e ty

theorem send_eval (U : Slots W c) :
    (w.send U).val s F B = (w.post W c s F A).send (U.val s F A) := by
  change w.rawSend U s F (-w.gap + B) ⊓ c.full W s F B = _
  rw [show -w.gap + B = A by rw [e]; abel]
  exact inf_eq_left.mpr (ty.send _)

theorem read_eval (U : Slots W c) (i) :
    (w.read i U).val s F A = (w.post W c s F A).read i (U.val s F B) := by
  change (w.post W c s F A).read i (U.val s F (w.gap + A)) ⊓ c.full W s F A = _
  rw [add_comm, ← e]
  exact inf_eq_left.mpr (ty.read i _)

end

variable [C.Length] [C.Linear KB] [T.BasicLaws] [C.Compatible KB] [C.Biexact] [g : W.Good]
include g

private theorem word (hc : c.Valid W s) {l} (hl : (W.k.dom s true).Steps l) :
    Mat W s c (c.shift (Wall.weight l)) (fun t F A => ((c.grid W t).wall F).act l A) := by
  induction l with
  | nil =>
    simp only [Wall.weight_nil, Carrier.shift_zero, WallRep.act_nil]
    exact Mat.id hc
  | cons p l ih =>
    obtain ⟨hp,hl⟩ := WallDom.steps_cons.mp hl
    rw [Wall.weight_cons, add_comm, ← Carrier.shift_shift]
    refine (((ih hl).shift (Kinds.valid_wt hp)).comp (Mat.wall hc hp)).congr ?_
    intro t F A _
    rw [Ev.shift_apply, add_comm, WallRep.act_cons]

variable (he : w.e ∈ s)
include he

private theorem mat_m (hc : c.Valid W s) (i) :
    Mat W s c (c.shift w.gap) (fun t F A => (w.post W c t F A).m i) := by
  rw [← w.minor_wt i]
  exact word hc (w.steps he i)

private theorem shadow (hc : c.Valid W s) (i) :
    Term W s (c.shift w.gap) (fun t F A => (w.post W c t F A).shadow i) := by
  have hp := w.step (k := W.k) he (i : ℤ) w.d_pos.le
  have M := Mat.wall_shift hc hp ((w.gap_valid he).sub_wt hp)
  rw [sub_add_cancel] at M
  refine M.im.congr ?_
  intro t F A _
  rw [sub_add_eq_add_sub, add_comm w.gap A]
  rfl

theorem term_send (hu : Term W s c U.val) : Term W s c (w.send U).val := by
  have vg := w.gap_valid (k := W.k) he
  have hm (i) := hu.map (w.mat_m he hu.valid i)
  have raw : Term W s (c.shift w.gap) (w.rawSend U) :=
    Term.sup_finset (a := Finset.univ) (hu.valid.shift vg) (fun i _ => hm i)
  have h := raw.shift vg.neg
  rw [Carrier.shift_shift, add_neg_cancel, Carrier.shift_zero] at h
  exact h.clamp

theorem term_read (i) (hu : Term W s c U.val) : Term W s c (w.read i U).val :=
  (((hu.shift (w.gap_valid he)).sup (w.shadow he hu.valid i)).comap
    (w.mat_m he hu.valid i)).clamp

omit he [T.BasicLaws] [C.Compatible KB] [C.Biexact] in
private theorem map_word (hu : Term W s c U.val) (ha : W.Valid s A)
    {l} (hl : (W.k.dom s true).Steps l) :
    (((c.grid W s).wall ∅).act l A).map (U.val s ∅ A) ≤ U.val s ∅ (A + Wall.weight l) := by
  induction l generalizing A with
  | nil =>
    rw [WallRep.act_nil, Wall.weight_nil, add_zero, Ob.map_id]
    exact inf_le_left
  | cons p l ih =>
    obtain ⟨hp,hl⟩ := WallDom.steps_cons.mp hl
    rw [WallRep.act_cons, Wall.weight_cons, ← add_assoc, map_comp]
    exact (map_mono _ (hu.wall (.base hu.valid.has ha) hp)).trans (ih (ha.add_wt hp) hl)

variable (ha : W.Valid s A) (e : B = A + w.gap)
include ha e

omit [T.BasicLaws] [C.Compatible KB] [C.Biexact] in
private theorem map_m (hu : Term W s c U.val) (i) :
    ((w.post W c s ∅ A).m i).map (U.val s ∅ A) ≤ U.val s ∅ B := by
  rw [e, ← w.minor_wt i]
  exact map_word hu ha (w.steps he i)

omit [T.BasicLaws] [C.Compatible KB] [C.Biexact] in
theorem send_le (hu : Term W s c U.val) :
    (w.send U).val s ∅ B ≤ U.val s ∅ B := by
  change w.rawSend U s ∅ (-w.gap + B) ⊓ _ ≤ _
  rw [show -w.gap + B = A by rw [e]; abel]
  apply inf_le_of_left_le
  unfold rawSend Pack.send Pack.bundle
  exact Finset.sup_le fun i _ => w.map_m he ha e hu i

theorem split [C.Ranked] {b : ℝ} (hb : 0 ≤ b) (hd : b ≤ w.d)
    (hz : c.full W s ∅ (A - b • w.axis) = ⊥)
    (hu : Term W s c U.val)
    {E} (eqn : E + b • w.axis = B)
    (len : len (U.val s ∅ B) ≤ len (U.val s ∅ A) + len (U.val s ∅ E)) (i) :
    (w.read i U).val s ∅ A = U.val s ∅ A := by
  subst B
  have h := hu.valid.regular hu.valid.has.refl
  have n := (World.On.base hu.valid.has ha).face
  have ty := w.pack_typed he ha (h.wall n).typed
  rw [w.read_eval rfl ty]
  refine w.exact_read he ha (h.wall n) (h.lex n) hb hd hz (U.property _ _ _)
    (w.map_m he ha rfl hu i) eqn (U.property _ _ _) ?_ len
  have ve : W.Valid s E := by
    rw [eq_sub_of_add_eq eqn]
    exact (ha.add (w.gap_valid he)).sub ((w.axis_valid he).real_smul b)
  have t := hu.wall (.base hu.valid.has ve) (w.step he i hb)
  rwa [spoke_wt, eqn] at t

variable (hc : c.Valid W s) (hz : c.full W s ∅ (A - w.d • w.axis) = ⊥)
include hc hz

private theorem post_ready : (w.post W c s ∅ A).Ready (c.X W s ∅ A) (c.X W s ∅ B) := by
  subst B
  have h := hc.regular hc.has.refl
  have n := (World.On.base hc.has ha).face
  exact w.ready he ha (h.wall n) (h.lex n) hz

theorem send_len (U : Slots W c) :
    len ((w.send U).val s ∅ B) = w.N * len (U.val s ∅ A) := by
  have h := w.post_ready he ha e hc hz
  rw [w.send_eval e h.toTyped]
  exact h.len_send (U.property _ _ _)

theorem read_len (U : Slots W c) : ∃ i,
    len ((w.send ⊤ ⊓ U).val s ∅ B) ≤ w.N * len ((w.read i U).val s ∅ A) := by
  have h := w.post_ready he ha e hc hz
  obtain ⟨i, hi⟩ := h.read_estimate (Nat.zero_lt_one.trans w.gt) (U.val s ∅ B)
  refine ⟨i, ?_⟩
  change len ((w.send (⊤ : Slots W c)).val s ∅ B ⊓ U.val s ∅ B) ≤ _
  rw [w.send_eval e h.toTyped, w.read_eval e h.toTyped]
  exact hi

end OAI.NumberTheory.BSD.RADCOM.C05.Post.Cult.Wheel
