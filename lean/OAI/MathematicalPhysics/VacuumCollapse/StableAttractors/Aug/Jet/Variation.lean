module

public import Mathlib.Analysis.ODE.Gronwall
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondRobustDelay
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Aug.Jet.Bounds
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Scale.SobRNegl
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SobRCK
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Gauge.Dom.CalcOrdinaryUniform
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Scale.CalcScaleCLM

/-!
# Slice recovery and uniqueness in the linearization

Part of implementation of Seam and TangencyAPI. Follow the same
route as Match, now to prove ordinary Cauchy data are negligible given
a negligible snapshot in linear theory with moderate data. Also use
this with constant families for the matching criterion at linear seams.

We then use wave uniqueness through the delayed channels to propagate
smallness of the metric. The moderate slot variation is also negligible
by Gronwall: velocity coefficients at the ray are ordinary-bounded.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Aug.Jet

set_option autoImplicit false
@[expose] public section
noncomputable section

open scoped Source.Config

open Set Filter Topology Cyl ER
open Source (Config Slots)
open scoped Accelerate FastAdditive

variable {c : Config} {K : Scale} {s : Stage} {p : ℋ (Play c)}
  {x : ℋ (Run c ℝ)} {t : ℋ ℝ} {z : ℋ (X 4)} {k n : ℕ}

/-! ## Domain interpolation -/

variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]

lemma interp {d : ℕ} {S : ℋ (Set (X d))} {δ : ℝ}
    (hd : 0 < δ) (hs : Ev (CommonCones {S} δ)) {f : ℋ (X d → F)}
    (h : ∀ y : ℋ (X d), Ev (y ∈ S) → JM K k f y)
    (h0 : ∀ y : ℋ (X d), Ev (y ∈ S) → K.Negl (f y)) (hn : n < k)
    {y : ℋ (X d)} (hy : Ev (y ∈ S)) : JN K n f y := by
  have hc : Ev (COn k f S) := Ev.forall_iff.mpr (fun y => Ev.imp_iff.mpr fun hm => (h y hm).reg)
  have hi := K.negl_interp hd hs hc (fun a hm => (h a hm).mod) h0 y hy
  exact J.of_neg ((h y hy).lower hn.le).reg (Scale.Negl.of_pi fun w => hi _ (w.2.trans_lt hn))

lemma domain {I : ℋ (Set ℝ)} (hz : Ev (z ∈ p.lab I)) : Ev (z ∈ p.domain) :=
  hz.mono fun h => ((Play.Charts.lab _).mp h).1

lemma time_aligned (hz : Ev (z ∈ p.slab {t})) : Ev (z 0 = t) := hz.mono fun h => h.2

namespace Back

variable (b : Back K s p) {f : ℋ (X 4 → F)}
include b

lemma slice_interp
    (h : ∀ y : ℋ (X 4), Ev (y ∈ p.slab {t}) → JM K k f y)
    (h0 : ∀ y : ℋ (X 4), Ev (y ∈ p.slab {t}) → K.Negl (f y))
    (hn : n < k) (hz : Ev (z ∈ p.slab {t})) :
    JN K n (f ∘ X.cons t) z.tail := by
  obtain ⟨δ, hd, hc⟩ := b.valid.cones
  have hy (a : ℋ (X 3)) (ha : Ev (a ∈ p.slice t)) :=
    ha.mono fun h => slab_in p (I := {t}) h rfl
  refine interp (S := p.slice t) hd ?_ (fun a ha =>
    (dcons (D.const t) D.id).chain (h _ (hy a ha))) (fun a ha => h0 _ (hy a ha)) hn ?_
  · evt [b.stage] with he
    rw [he]
    intro x
    obtain ⟨v, hv, hi⟩ := hc.common_slice x
    exact ⟨v, hv, by rintro _ rfl; exact hi _ (mem_range_self _)⟩
  · evt [hz, time_aligned hz] with hz he
    change X.cons t z.tail ∈ p.D
    rw [← he, X.cons_tail]
    exact hz.1

variable [c.Ready]

lemma psi {I : ℋ (Set ℝ)} (hz : Ev (z ∈ p.lab I)) :
    Ev (p.psi z ∈ p.slab I) :=
  (hz.and (b.base I)).mono fun h => h.2.psi_mem h.1

omit [c.Ready] in
lemma undo : Ev (∀ y, p.phi (p.psi y) = y) :=
  b.candidate.mono fun h => h.solves.charts.phi_psi

lemma slice_lab
    (h : ∀ y : ℋ (X 4), Ev (y ∈ p.lab {t}) → JM K k f y)
    (h0 : ∀ y : ℋ (X 4), Ev (y ∈ p.lab {t}) → K.Negl (f y))
    (hk : k ≤ c.W) (hn : n < k) (hz : Ev (z ∈ p.lab {t})) :
    JN K n (f ∘ X.cons t) z.tail := by
  have hh := b.slice_interp
    (fun y hy => ((b.chart y).lower hk).chain (h _ (hy.mono fun a => lab_in p a)))
    (fun y hy => h0 _ (hy.mono fun a => lab_in p a)) hn (b.psi hz)
  have hi := ((dcons (D.const t) (D.id (x := z.tail))).comp
    ((b.inverse _).lower (hn.le.trans hk))).comp (dtail _)
  refine (hi.chain (hh.move ?_)).congr ?_
  · evt [hz] with hz
    rw [← lab_time hz, X.cons_tail]
  · evt [b.undo] with he
    refine Eventually.of_forall fun a => ?_
    have ht : X.cons t (X.tail (p.psi (X.cons t a))) = p.psi (X.cons t a) := by
      simpa using X.cons_tail (p.psi (X.cons t a))
    simp only [Function.comp_apply, ht, he]

lemma slab_lab {a e : ℋ ℝ} {l : ℝ} (hl : 0 < l) (he : Ev (e - a = l))
    (h : ∀ y : ℋ (X 4), Ev (y ∈ p.lab (Icc a e)) → JM K k f y)
    (h0 : ∀ y : ℋ (X 4), Ev (y ∈ p.lab (Icc a e)) → K.Negl (f y))
    (hk : k ≤ c.W) (hn : n < k) (hz : Ev (z ∈ p.lab (Icc a e))) :
    JN K n f z := by
  obtain ⟨δ, hd, hc⟩ := b.valid.cones
  let d := min δ 1
  have hd' : 0 < d := lt_min hd one_pos
  have hc' : Ev (CommonCones {p.slab (Icc a e)} (min (min d (l/8)) (d/4))) := by
    evt [b.stage, he] with hs he
    rw [hs, ← he]
    have hlt : a < e := sub_pos.mp (he.symm ▸ hl)
    exact ((hc.mono (min_le_left _ _)).ck_slab hd' (min_le_right _ _)
      ordConnected_Icc (left_mem_Icc.mpr hlt.le) (right_mem_Icc.mpr hlt.le) hlt).commonCones
  have hh := interp (by positivity) hc'
    (fun y hy => ((b.chart y).lower hk).chain (h _ (hy.mono fun a => lab_in p a)))
    (fun y hy => h0 _ (hy.mono fun a => lab_in p a)) hn (b.psi hz)
  refine (((b.inverse z).lower (hn.le.trans hk)).chain hh).congr ?_
  exact b.undo.mono fun hu => Eventually.of_forall fun w => (congrArg f (hu w)).symm

end Back

/-! ## A slice problem with small errors -/

/-- A moderate variation satisfying the slot equation exactly. -/
structure Var (K : Scale) (s : Stage) (p : ℋ (Play c))
    (I : ℋ (Set ℝ)) (x : ℋ (Run c ℝ)) : Prop where
  back : Back K s p
  field (y : ℋ (X 4)) : Ev (y ∈ p.lab I) → JM K c.W x.g y
  slots (a : ℋ ℝ) : Ev (a ∈ I) → JM K c.W x.slots a
  ode : Ev (∀ a ∈ I, HasDerivAt x.slots (p.linVelocity 0 x a) a)

structure Small (K : Scale) (p : ℋ (Play c)) (t : ℋ ℝ) (x : ℋ (Run c ℝ)) : Prop where
  slot : K.Negl (x.slots t)
  pair (a : ℋ (X 3)) : Ev (a ∈ p.slice t) → K.Negl ((p.linSnap 0 x t).pair a)

/-- A moderate variation on a slice satisfying the slot equation
exactly, having negligible snapshot data, and negligible jet of the PDE
residual on the central ray. We follow the steps of Match:
pose-before-velocity permits Cauchy recovery of metric jets on the ray
(using cusp flatness), then matching the entire slot velocity permits
metric recovery off the ray as well.

`LT` here is the explicit linearized tail. A useful auxiliary `R` is the
lab metric variation minus the linearized cusp in lab (see
`QuietSlice.identity`); it is determined by `LT` and pose variation alone.
So in the first step we get negligible Cauchy data everywhere for `R`,
which suffice to apply Cauchy recovery on the ray. -/
structure QuietSlice (K : Scale) (s : Stage) (p : ℋ (Play c)) (t : ℋ ℝ)
    (x : ℋ (Run c ℝ)) : Prop extends Var K s p {t} x, Small K p t x where
  ray : K.Negl (tape c.arity (op p x.g) (p.ray t))

namespace Var

variable {I : ℋ (Set ℝ)} (v : Var K s p I x)
include v

lemma reg : Ev (p.Reg I c.W x) := by
  have hg : Ev (COn c.W x.g (p.lab I)) :=
    Ev.forall_iff.mpr fun y => Ev.imp_iff.mpr fun h => (v.field y h).reg
  have hs : Ev (COn c.W x.slots I) :=
    Ev.forall_iff.mpr fun y => Ev.imp_iff.mpr fun h => (v.slots y h).reg
  exact (hg.and hs).mono fun h => ⟨h.2, h.1⟩

lemma mono {J : ℋ (Set ℝ)} (hi : Ev (J ⊆ I)) : Var K s p J x :=
  ⟨v.back, fun y hy => v.field y ((hi.and hy).mono fun h => Play.lab_restrict h.1 h.2),
    fun a ha => v.slots a ((hi.and ha).mono fun h => h.1 h.2),
    (hi.and v.ode).mono fun h => fun _ ht => h.2 _ (h.1 ht)⟩

lemma motion [c.Ready] :
    Ev (∀ a ∈ I, HasDerivAt x.slots (LV p 0 x a) a) := by
  evt [v.back.base I, v.back.settings, v.reg, v.ode] with b hs hr h
  exact fun _ ht => b.LE (smoothBase hs) _ hr ht ▸ h _ ht

end Var

namespace QuietSlice

variable (h : QuietSlice K s p t x) [c.Ready]
include h

omit [c.Ready] in
lemma slotJ : JM K c.W x.slots t := h.slots _ (.all rfl)

lemma focus : Ev (X.cons t Cyl.focus ∈ p.slab {t}) :=
  (h.back.base {t}).mono fun b => b.focus_mem rfl

lemma point : Ev (p.ray t ∈ p.lab {t}) :=
  h.focus.mono fun hz => lab_in _ hz

lemma tail (hz : Ev (z ∈ p.slab {t})) : JM K c.W (LT p 0 x) z :=
  h.back.lt le_rfl (hz.mono fun a => a.1)
    (h.field _ (hz.mono fun a => lab_in _ a))
    (h.field _ ((hz.and (h.back.base {t})).mono fun a => a.2.ray_mem a.1.2))
    (h.slotJ.move (time_aligned hz))

lemma snap (hz : Ev (z ∈ p.slab {t})) :
    K.Negl (LT p 0 x z) ∧ K.Negl (pd 0 (LT p 0 x) z) := by
  have hw : Ev (z.tail ∈ p.slice t) := by
    evt [hz, time_aligned hz] with hz ht
    change X.cons t z.tail ∈ p.D
    rw [← ht, X.cons_tail]
    exact hz.1
  have hp : K.Negl (LT p 0 x z, pd 0 (LT p 0 x) z) := by
    refine (h.pair _ hw).congr ?_
    evt [hz, h.back.base {t}, h.toVar.reg, time_aligned hz] with hz b hr ht
    have he := b.LT_eq (u := 0) .zero hr hz
    change (_, _) = _
    rw [show X.cons t z.tail = z from ht ▸ X.cons_tail z,
      he.self_of_nhds, pd_congr 0 he]
  exact ⟨hp.fst, hp.snd⟩

lemma tiny_tail (hz : Ev (z ∈ p.slab {t})) : JN K 1 (LT p 0 x) z := by
  have hn : 1 < c.W := by budget c []
  have hj := h.back.slice_interp (fun _ => h.tail) (fun _ a => (h.snap a).1) hn hz
  have hr := ((h.tail hz).lower hn.le).reg
  refine J.nfirst (by simpa) (h.snap hz).1 (Fin.cases (h.snap hz).2 fun i => ?_)
  refine (hj.small [i] (by simp)).congr ?_
  evt [hr, time_aligned hz] with hr ht
  have he : X.cons t z.tail = z := by rw [← ht, X.cons_tail]
  change pd i (Wave.slice _ _) _ = _
  rw [Wave.pd_slice _ (by rw [he]; exact hr.diff (by simp)), he]

lemma flat : JN K c.W (LC p 0 x) (X.cons t Cyl.focus) := by
  apply J.flat
  evt [h.focus, h.back.base {t}, h.toVar.reg] with hz b hr
  exact b.LC_flat .zero hr (by budget c []) hz.2 (by simp)

lemma center : JN K 1 (LG p x) (X.cons t Cyl.focus) :=
  ((h.tiny_tail h.focus).add (h.flat.lower (by budget c []))).congr
    (.all (Eventually.of_forall fun _ => (sub_add_cancel _ _).symm))

end QuietSlice

/-- Variation in lab frame with the linearized cusp variation removed. -/
def R (p : Play c) (x : Run c ℝ) := (LT p 0 x - transport p x) ∘ p.psi

namespace QuietSlice
open StableAttractors.Extensions

variable (h : QuietSlice K s p t x) [c.Ready]
include h

lemma rr (hz : Ev (z ∈ p.lab {t})) : JM K c.W (R p x) z :=
  have hw := h.back.psi hz
  (h.back.inverse z).chain ((h.tail hw).sub (h.back.carry le_rfl
    (hw.mono fun a => a.1) ((h.slotJ.move (time_aligned hw)).clm (poseL c))))

omit [c.Ready] in
lemma identity : Ev (∀ y, R p x y + LC p 0 x (p.psi y) = x.g y) := by
  evt [h.back.undo] with he
  intro y
  change x.g (p.phi (p.psi y)) + transport p x (p.psi y) - LC p 0 x (p.psi y)
    - transport p x (p.psi y) + _ = _
  rw [he]
  abel

lemma tiny_R (hn : n ≤ 1) (hp : JN K n (part x) t) (hz : Ev (z ∈ p.lab {t})) :
    JN K n (R p x) z :=
  have hl : n ≤ c.W := by budget c [hn]
  have hw := h.back.psi hz
  ((h.back.inverse z).lower hl).chain (((h.tiny_tail hw).lower hn).sub
    (h.back.carry hl (hw.mono fun a => a.1) (hp.move (time_aligned hw))))

lemma tiny_g (hn : n ≤ 1) (hs : JN K n x.slots t) (hz : Ev (z ∈ p.lab {t})) :
    JN K n x.g z :=
  have hl : n ≤ c.W := by budget c [hn]
  have ht := time_aligned (h.back.psi hz)
  ((h.tiny_R hn (hs.clm (poseL c)) hz).add
    (((h.back.inverse z).lower hl).chain (h.back.lc hl
      ((h.center.lower hn).move (ht.mono fun e => congrArg (X.cons · Cyl.focus) e))
      (hs.move ht)))).congr (h.identity.mono fun he => Eventually.of_forall fun _ => (he _).symm)

lemma value (hz : Ev (z ∈ p.lab {t})) : K.Negl (x.g z) :=
  (h.tiny_g (Nat.zero_le _) (J.tiny (by simpa using (h.slotJ.lower (Nat.zero_le _)).reg)
    h.slot) hz).val

lemma space : JN K (c.arity+2) (x.g ∘ X.cons t) (p.ray t).tail :=
  h.back.slice_lab h.field (fun _ => h.value) le_rfl
    (by budget c []) h.point

lemma pose : JN K 1 (part x) t := by
  have hp : JM K c.W (part x) t := h.slotJ.clm (poseL c)
  have ht := (h.space.lower (show c.arity ≤ _ by omega)).held.ntape
  refine J.nfirst (by simpa using (hp.lower (show 1 ≤ c.W by budget c [])).reg)
    (h.slot.fixL (poseL c)) fun i => ?_
  have hd := (boost (K := K) (h.back.dh t)).at_negl
    (.prodMk .zero (ht.prodMk (.prodMk .zero (.prodMk .zero h.slot))))
  refine (hd.fixL (poseL c)).congr ?_
  evt [h.back.base {t}, h.back.settings, h.toVar.reg, h.ode] with b hs hr he
  rw [scalar_pd]
  exact (b.linHold (smoothBase hs) (t := t) rfl hr 0).symm.trans
    (he _ rfl).fst_val.fst_val.deriv.symm

lemma velocity_R : JN K (c.arity+1) (pd 0 (R p x) ∘ X.cons t) (p.ray t).tail :=
  have hl := c.arity_room
  h.back.slice_lab (k := c.arity+2)
    (fun _ hz => (h.rr hz).pd' 0 (by omega))
    (fun _ hz => (h.tiny_R le_rfl h.pose hz).small [0] (by simp))
    (by omega) (by omega) h.point

lemma velocity_g : JN K (c.arity+1) (pd 0 x.g ∘ X.cons (p.ray t 0)) (p.ray t).tail := by
  have hl := c.arity_room
  have hf : JN K c.W (LC p 0 x ∘ p.psi) (p.ray t) :=
    (h.back.inverse _).chain (h.flat.move (h.back.candidate.mono
      fun hc => hc.solves.charts.psi_phi _))
  have hd := (hf.pd' 0 (show (c.arity+1)+1 ≤ c.W by omega)).slice
  have hh : JN K (c.arity+1) (pd 0 (R p x) ∘ X.cons (p.ray t 0)) (p.ray t).tail :=
    h.velocity_R.congr (.all (by intro; rw [Play.ray_time]))
  refine (hh.add hd).congr ?_
  have hl' : 1 ≤ (c.W : ℕ∞) := by budget c []
  evt [hf.reg, (h.rr h.point).reg, h.identity] with hf hr he
  suffices ∀ᶠ y in 𝓝 (X.cons (p.ray t 0) (p.ray t).tail),
      pd 0 x.g y = pd 0 (R p x) y + pd 0 (LC p 0 x ∘ p.psi) y from
    (cons_reg 1 _ _).continuousAt.eventually this
  rw [X.cons_tail]
  filter_upwards [(hr.lower hl').eventually (by simp), (hf.lower hl').eventually (by simp)]
    with y hr hf
  exact (pd_congr 0 (.of_forall he)).symm.trans (pd_add _ (CAt.diff1 hr) (CAt.diff1 hf))

lemma recovered : K.Negl (tape c.arity x.g (p.ray t)) := by
  have hn : c.arity+2 ≤ c.W := by budget c []
  have r := h.back.recover hn (h.back.ray_in t) ((h.field _ h.point).lower hn)
    (h.space.congr (.all (by intro; rw [Play.ray_time]))) h.velocity_g h.ray
  exact (r.lower (Nat.le_add_right ..)).ntape

lemma slots1 : JN K 1 x.slots t := by
  refine J.nfirst (by simpa using (h.slotJ.lower (show 1 ≤ c.W by budget c [])).reg)
    h.slot fun i => ?_
  refine ((boost (h.back.dv t)).at_negl
    (.prodMk .zero (h.recovered.prodMk (.prodMk .zero (.prodMk .zero h.slot))))).congr ?_
  evt [h.toVar.motion] with he
  rw [scalar_pd]
  exact (he _ rfl).deriv.symm

lemma cauchy (hz : Ev (z ∈ p.lab {t})) : JN K 1 x.g z :=
  h.tiny_g le_rfl h.slots1 hz

end QuietSlice

/-! ## Application to fixed objects -/

def growth : Scale where
  val := (Cur.n : ℝ) + 2
  one_lt := by intro; linarith [Nat.cast_nonneg (α := ℝ) Cur.n]
  large a := by
    obtain ⟨n, hn⟩ := exists_nat_gt a
    exact (Ev.le_n n).mono fun h => by linarith [Nat.cast_le (α := ℝ) |>.mpr h]

omit [NormedSpace ℝ F] in
lemma exact_zero {a : F} (ha : K.Negl a) : a = 0 :=
  by_contra fun he => (K.const_mag he).lo.not_negl ha

lemma fixed_jets {E ι : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [Axes E ι]
    {f : E → F} {D : Set E} (hf : COn n f D) (hc : IsCompact D)
    {y : ℋ E} (hy : Ev (y ∈ D)) : JM K n f y := by
  obtain ⟨a, ha, h⟩ := exists_cv_mem hc hy
  exact J.of_mod (hy.mono fun hy => hf _ hy) fun w hw =>
    Scale.Modt.of_cv (h.post (((hf a ha).pds w (l := 0) (by simpa)).continuousAt))

lemma fixed_var [c.Ready] {q : Play c} (hq : q.Host) {r : Run c ℝ}
    {I : Set ℝ} (hi : IsCompact I) (hr : q.Reg I c.W r)
    (he : ∀ t ∈ I, HasDerivAt r.slots (q.linVelocity 0 r t) t) :
    Var K q.toStage q I r :=
  have hc := (hq.stage.compact_slab hi).image_of_continuousOn
    (f := q.phi) (fun _ _ => (hq.solves.charts.phi_reg _).continuousAt.continuousWithinAt)
  ⟨PolyBase.of_const hq K, fun _ => fixed_jets hr.g hc, fun _ => fixed_jets hr.slots hi, .all he⟩

lemma fixed_small {q : Play c} {r : Run c ℝ} {a : ℝ}
    (h : Snap.Agree (q.slice a) (q.linSnap 0 r a) 0) : Small K q a r :=
  ⟨Scale.Negl.zero.congr (.all h.1.symm),
    fun _ hy => Scale.Negl.zero.congr (hy.mono fun e => (h.2 e).symm)⟩

lemma fixed_initial [c.Ready] {q : Play c} (hq : q.Host) : initial q := by
  intro a r hr
  have h : QuietSlice growth q.toStage q a r :=
    ⟨fixed_var hq isCompact_singleton hr.reg (by rintro _ rfl; exact hr.slot),
      fixed_small hr.snap, Scale.Negl.zero.congr (.all hr.ray.symm)⟩
  exact ⟨fun z hz => exact_zero (h.cauchy (z := z) (.all hz)).val,
    fun z hz => exact_zero ((h.cauchy (z := z) (.all hz)).small [0] (by simp))⟩

/-! ## Uniqueness on short slabs -/

variable [c.Ready]

/-- A test for linear uniqueness at a polynomial host: moderate, negligible
initial snapshot, negligible residual throughout. First, delay gives a quiet
neighborhood of the initial slice; interpolation there puts us in the setting
of the slice problem. -/
structure TestSlab (K : Scale) (s : Stage) (p : ℋ (Play c)) (free : Bool)
    (a e : ℋ ℝ) (x : ℋ (Run c ℝ)) : Prop
    extends Var K s p (Icc a e) x, Small K p a x where
  host : PolyHost K s p
  length : ∃ l : ℝ, 0 < l ∧ Ev (e - a = l)
  window : Ev (p.Window free a e)
  residual (y : ℋ (X 4)) : Ev (y ∈ p.lab (Icc a e)) →
    K.Negl (LRes p free p.g x.g y)

namespace TestSlab

variable {free : Bool} {a e : ℋ ℝ} (h : TestSlab K s p free a e x)
include h

omit [c.Ready] in
lemma le : Ev (a ≤ e) := by
  obtain ⟨l, hl, he⟩ := h.length
  exact he.mono fun hx => by linarith

lemma initial : QuietSlice K s p a x := by
  refine ⟨h.toVar.mono (J := {a}) (h.le.mono fun he =>
    singleton_subset_iff.mpr (left_mem_Icc.mpr he)), h.toSmall, ?_⟩
  obtain ⟨l, hl, he⟩ := h.length
  obtain ⟨d, hd, W, hc⟩ : ∃ d > 0, ∃ W, s.par.Seamed ⊤ W d 0 s.L := by
    apply Ev.const_iff.mp
    evt [h.back.stage, h.back.front, h.back.settings] with hs hv hp
    obtain ⟨_, hd, hc⟩ := hp.seamed hv
    rw [← hs]
    exact ⟨_, hd, _, hc⟩
  have hm := lt_min hd hl
  let t : ℋ ℝ := a + min d l
  have sub : Ev (p.lab (Icc a t) ⊆ p.lab (Icc a e)) := by
    evt [he] with he
    exact Play.lab_restrict (Icc_subset_Icc_right (by dsimp [t]; linarith only [he, min_le_right d l]))
  have hk := c.arity_room
  refine (h.back.slab_lab (e := t) (a := a) (f := op p x.g) (k := c.arity+1)
    hm (.all (by intro; dsimp [t]; ring)) ?_ ?_ (by omega) (by omega) ?_).ntape
  · intro z hz
    exact h.back.oper (by omega) (domain hz)
      ((h.field _ ((sub.and hz).mono fun h => h.1 h.2)).lower (by omega))
  · intro z hz
    refine (h.residual _ ((sub.and hz).mono fun h => h.1 h.2)).congr ?_
    evt [hz, h.back.stage, h.window] with hz hs hw
    have hq : free = false → Quiet p z := by
      intro hf
      refine quiet_start hd (W := W) (by rwa [hs]) ?_
      obtain ⟨h1, h2⟩ := ((lab_full p _).mp hz).2
      dsimp [t] at h2
      constructor
      · linarith only [h1, hw.start hf]
      · linarith only [h2, hw.start hf, min_le_left d l]
    exact (op_near hq _).self_of_nhds.symm
  · evt [h.back.base (Icc a t)] with b
    exact b.ray_mem (left_mem_Icc.mpr (le_add_of_nonneg_right hm.le))

lemma metric (hz : Ev (z ∈ p.lab (Icc a e))) : K.Negl (x.g z) := by
  have hi (y : ℋ (X 4)) (hy : Ev (y ∈ p.lab {a})) : K.Negl (Robust.first x.g y) := by
    have hj := h.initial.cauchy hy
    apply Scale.Negl.of_pi
    rintro (_|i)
    · exact hj.val
    · refine (hj.small [i] (by simp)).congr (.all ?_)
      cases i using Fin.cases <;> intros <;> rfl
  have hh := h.host.negl_lin (u := x.g) h.le h.window
    (h.toVar.reg.mono fun hr => hr.g.lower (c.two_W))
    (fun _ hy w hw => (h.field _ hy).mod w (by budget c [hw])) h.residual hi _ hz
  exact hh.mono_left (.all (norm_le_pi_norm (Robust.first x.g z) none))

def input (p : Play c) (x : Run c ℝ) (t) := tape c.arity x.g (p.ray t)

lemma force (ht : Ev (t ∈ Icc a e)) : K.Negl (input p x t) := by
  obtain ⟨_, hl, he⟩ := h.length
  exact (h.back.slab_lab hl he h.field (fun _ => h.metric) le_rfl
    (by budget c [])
    (((h.back.base _).and ht).mono fun a => a.1.ray_mem a.2)).ntape

omit h [c.Ready] in
lemma estimate {q : Play c} {r : Run c ℝ} {a e C t m : ℝ}
    (he : ∀ t ∈ Icc a e, HasDerivAt r.slots (LV q 0 r t) t)
    (hC : 0 < C) (hd : ∀ t ∈ Icc a e, ‖dV q t‖ ≤ C)
    (hm : ∀ t ∈ Icc a e, ‖input q r t‖ ≤ m) (ht : t ∈ Icc a e) :
    ‖r.slots t‖ ≤ (‖r.slots a‖ + m) * Real.exp (C * (e - a)) := by
  have hm0 := (norm_nonneg _).trans (hm _ ht)
  calc
    _ ≤ gronwallBound ‖r.slots a‖ C (C*m) (t-a) := by
      refine norm_le_gronwallBound_of_norm_deriv_right_le
        (fun _ hx => (he _ hx).continuousAt.continuousWithinAt)
        (fun _ hx => (he _ (Ico_subset_Icc_self hx)).hasDerivWithinAt) le_rfl ?_ _ ht
      intro x hx
      rw [← mul_add]
      refine ((dV q x).le_of_opNorm_le (hd x (Ico_subset_Icc_self hx))
        (0, input q r x, 0, 0, r.slots x)).trans ?_
      apply mul_le_mul_of_nonneg_left _ hC.le
      rw [Prod.norm_def, Prod.norm_def, Prod.norm_def, Prod.norm_def]
      have ha := (hm _ (Ico_subset_Icc_self hx)).trans
        (le_add_of_nonneg_left (norm_nonneg (r.slots x)))
      have hb : ‖r.slots x‖ ≤ _ := le_add_of_nonneg_right hm0
      simp [ha, hb]
    _ ≤ _ := by
      apply (gronwallBound_mono (δ := ‖r.slots a‖) (ε := C*m) (by positivity) (by positivity) hC.le
        (sub_le_sub_right ht.2 a)).trans
      rw [gronwallBound_of_K_ne_0 hC.ne', mul_div_cancel_left₀ _ hC.ne']
      linarith

lemma motion_negl (ht : Ev (t ∈ Icc a e)) : K.Negl (x.slots t) := by
  obtain ⟨l, _, hl⟩ := h.length
  obtain ⟨C, hC, hd⟩ := Gauge.Dom.uniform_ordinary_one
    (p := fun y => y ∈ Icc a e) (x := dV p) (fun t _ => h.back.dv t)
  intro b
  have hm := Scale.Bd.uniform (p := fun y => y ∈ Icc a e) (x := input p x)
    (fun _ hy => h.force hy (b-1)) b (sub_one_lt _)
  have hn := ((h.slot.norm b).add (K.pow_mag b).bd).mul (K.const_bd (Real.exp (C*l)))
  rw [add_zero] at hn
  refine hn.mono_left ?_
  evt [hl, h.toVar.motion, hd, hm, ht] with hl he hd hm ht
  rw [← hl]
  exact (estimate he hC hd hm ht).trans (le_abs_self _)

lemma aligned (hz : Ev (z ∈ p.slab (Icc a e))) : K.Negl (p.linG x z) := by
  have hm := hz.mono fun h => lab_in p h
  have ht := hz.mono fun h => h.2
  have hf := J.tiny (by simpa using ((h.field _ hm).lower (Nat.zero_le _)).reg) (h.metric hm)
  have hs := J.tiny (by simpa using ((h.slots _ ht).lower (Nat.zero_le _)).reg)
    (h.motion_negl ht)
  refine (h.back.lg (Nat.zero_le _) (hz.mono fun a => a.1) hf hs).val.congr ?_
  evt [hz, h.back.base (Icc a e), h.toVar.reg] with hz b hr
  exact (b.LG_eq hr hz).self_of_nhds.symm

end TestSlab

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Aug.Jet
