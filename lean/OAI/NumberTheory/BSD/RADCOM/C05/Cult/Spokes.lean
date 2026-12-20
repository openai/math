module
public import OAI.NumberTheory.BSD.RADCOM.C05.Cult.Pack
public import OAI.NumberTheory.BSD.RADCOM.C05.Cult.Wheel
public import OAI.NumberTheory.BSD.RADCOM.C04.Wall.Word
public import OAI.NumberTheory.BSD.RADCOM.C05.Coupling.KindsBasic

@[expose] public noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.C05.Post.Cult.Wheel
open Sheet Arr OAI.NumberTheory.HeckeWeil.AR

variable {C : Sheet} {R : WallRep C ℤ} {A : HMat ℕ}

section
variable {D : WallDom} (dc : D.Closed) (ty : R.Typed D) {q : Wall ℤ}
include dc ty

private theorem im_zero (ha : D.Valid A) (hq : D.Step q)
    (hz : (R.X (A - q.wt)).full = ⊥) :
    R.im q A = ⊥ := by
  rw [WallRep.im, ← map_full (ty.into dc ha hq).src, hz, map_bot]

private theorem comap_act_im (lx : R.Lex D)
    (ha : D.Valid A) {l} (hl : D.Steps l) (hq : D.Step q)
    (alt : ∀ p ∈ l, p.Alt q) :
    (R.act l A).comap (R.im q (A + Wall.weight l)) = R.im q A := by
  induction l generalizing A with
  | nil =>
    rw [WallRep.act_nil, Wall.weight_nil, add_zero, Ob.comap_id,
      inf_eq_left.mpr (ty.im_le dc ha hq)]
  | cons p l ih =>
    obtain ⟨hp,hl⟩ := WallDom.steps_cons.mp hl
    have hb := dc.step ha hp
    rw [WallRep.act_cons, Wall.weight_cons, ← add_assoc,
      comap_comp ((ty.on ha hp).tgt.trans (ty.act dc hb hl).src.symm),
      ih hb hl (fun _ hr => alt _ (List.mem_cons_of_mem _ hr))]
    exact (lx.cleans dc hp hq (alt _ List.mem_cons_self)).d hb
end

variable (w : Wheel)

def spoke (j : ℤ) (t : ℝ) : Wall ℤ := ⟨.unitRow w.e, j, t⟩

def minor (i : Fin w.N) : List (Wall ℤ) :=
  (Finset.univ.erase i).toList.map (fun j => w.spoke j w.d)

/-- Source A, target A + gap. -/
def pack (R : WallRep C ℤ) (A : HMat ℕ) : Pack C w.N where
  m i := R.act (w.minor i) A
  shadow i := R.im (w.spoke i w.d) (A + w.gap)

theorem axis_eq : w.axis = (QMat.unitRow w.e).sq := by
  rw [axis, ← QMat.adj_unitRow, QMat.cov_adj]

theorem spoke_wt (j t) : (w.spoke j t).wt = t • w.axis := by
  rw [axis_eq]; rfl

theorem minor_mem (i p) :
    p ∈ w.minor i ↔ ∃ j : Fin w.N, j ≠ i ∧ w.spoke j w.d = p := by
  simp [minor]

theorem minor_wt (i) : Wall.weight (w.minor i) = w.gap := by
  simp [minor, Wall.weight, Function.comp_def, spoke_wt]
  rw [← Nat.cast_smul_eq_nsmul ℝ, smul_smul, Nat.cast_sub w.gt.le, Nat.cast_one,
    mul_comm _ w.d, d_mul]
  rfl

variable {k : Kinds} {s : Finset ℕ} (he : w.e ∈ s)
include he

theorem step (j) {t} (ht : 0 ≤ t) : (k.dom s true).Step (w.spoke j t) :=
  ⟨Kinds.RayOn.unitRow he, trivial, ht⟩

theorem steps (i) : (k.dom s true).Steps (w.minor i) := by
  intro p hp
  obtain ⟨_, _, rfl⟩ := (minor_mem ..).mp hp
  exact w.step he _ w.d_pos.le

theorem axis_valid : k.Valid s true w.axis := by
  rw [axis_eq]
  exact (Kinds.RayOn.unitRow he).sq.real

theorem gap_valid : k.Valid s true w.gap :=
  (w.axis_valid he).real_smul _

variable (ha : k.Valid s true A)
include ha

theorem pack_typed (ty : R.Typed (k.dom s true)) :
    (w.pack R A).Typed (R.X A) (R.X (A + w.gap)) where
  on i := by
    rw [← w.minor_wt i]
    exact ty.act (k.dom_closed ..) ha (w.steps he i)

variable (laws : R.Laws (k.dom s true)) (lx : R.Lex (k.dom s true))
include laws lx

theorem clear {b : ℝ} (hb : 0 ≤ b) (hz : (R.X (A - b • w.axis)).full = ⊥) (i : Fin w.N) :
    ((w.pack R A).m i).comap (R.im (w.spoke i b) (A + w.gap)) = ⊥ := by
  have d := k.dom_closed s true
  have h := w.step (k := k) he i hb
  rw [← w.minor_wt i]
  apply (comap_act_im d laws.typed lx ha (w.steps he i) h ?_).trans
  · apply im_zero d laws.typed ha h
    rwa [spoke_wt]
  · intro p hp
    obtain ⟨j, hne, rfl⟩ := (minor_mem ..).mp hp
    exact ⟨rfl, fun e => hne (Fin.ext (Int.ofNat_inj.mp e))⟩

theorem ready (hz : (R.X (A - w.d • w.axis)).full = ⊥) :
    (w.pack R A).Ready (R.X A) (R.X (A + w.gap)) where
  toTyped := w.pack_typed he ha laws.typed
  clear := w.clear he ha laws lx w.d_pos.le hz
  others {i j} h := by
    change (R.act (w.minor j) A).im ≤ R.im (w.spoke i w.d) (A + w.gap)
    rw [← w.minor_wt j, ← WallRep.actInto_at]
    have d := k.dom_closed s true
    have g := w.steps (k := k) he j
    exact laws.actInto_im_le d (d.steps ha g) g ((minor_mem ..).mpr ⟨i, Ne.symm h, rfl⟩)

/-- Reading can be exact if we can account for enough length using an
additional (perpendicular to the summand in question) image. Think
of a spectator splitting off with width b at source and b+H at target;
an additional wall of width b enters the target from spectator width H. -/
theorem exact_read [C.Length] [C.Ranked] {b : ℝ} (hb : 0 ≤ b) (hd : b ≤ w.d)
    (hz : (R.X (A - b • w.axis)).full = ⊥)
    {i : Fin w.N} {U V} (hu : U ≤ (R.X A).full) (hv : ((w.pack R A).m i).map U ≤ V)
    {E} (eqn : E + b • w.axis = A + w.gap) {Z} (hz' : Z ≤ (R.X E).full)
    (hv' : (R.d (w.spoke i b) E).map Z ≤ V)
    (len : len V ≤ len U + len Z) :
    (w.pack R A).read i V = U := by
  let p := w.spoke i b
  have d := k.dom_closed s true
  have h := w.step (k := k) he i hb
  have ht := ha.add (w.gap_valid he)
  have e : E + p.wt = A + w.gap := by rwa [spoke_wt]
  have e' := eq_sub_of_add_eq e
  have ve : k.Valid s true E := e' ▸ ht.sub_wt h
  refine Pack.read_eq ?_ hv ?_ (w.clear he ha laws lx hb hz i) (len.trans (add_le_add le_rfl ?_))
  · rwa [((w.pack_typed he ha laws.typed).on i).src]
  · exact laws.im_anti d ht h (w.step he _ w.d_pos.le) ⟨rfl, rfl⟩ hd

  have mono : (R.d p E).Mono := by
    let q := w.spoke ((i : ℤ) + 1) w.H
    have g := w.step (k := k) he ((i : ℤ) + 1) w.H_pos.le
    have alt : p.Alt q := ⟨rfl, Ne.symm (ne_of_gt (lt_add_one _))⟩
    apply Pack.mono_of_clear
    apply ((lx.cleans d h g alt).d (ve.add_wt h)).trans
    refine im_zero d laws.typed ve g ?_
    rw [spoke_wt, show E - w.H • w.axis = A - b • w.axis by
      unfold gap at eqn
      rw [eq_sub_of_add_eq eqn]; abel, hz]
  rw [← mono.len_map ((laws.typed.on ve h).src.symm ▸ hz')]
  apply len_mono
  refine le_inf hv' ?_
  rw [WallRep.im, WallRep.into, ← e']
  exact map_le_im ..

end OAI.NumberTheory.BSD.RADCOM.C05.Post.Cult.Wheel
