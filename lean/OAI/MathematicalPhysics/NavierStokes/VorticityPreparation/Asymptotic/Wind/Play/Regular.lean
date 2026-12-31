module

import OAI.Analysis.NormEstimates.ProductBound.FiniteProduct
public import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.PlayDefinition
public import OAI.Analysis.AsymptoticField.AnalyticDisc.RigBall
public import OAI.Analysis.AsymptoticField.Hyperfinite.Timeline
public import OAI.Analysis.AsymptoticField.NI
public import OAI.Analysis.AsymptoticField.Matrix
import OAI.Analysis.AsymptoticField.AnalyticDisc.DiscMap

/-!
# Playback calculus

For `Good` plays (on the whole time axis): regularity and jet bounds
derived from disc tests, replay after a prefix, collar locality and
temporal splicing. See `Conjugate` for the operations that change the
command (and hence use more harmonic polynomial theory).
-/

open OAI.Analysis.AsymptoticField AnalyticDisc
open Hyperfinite OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section
namespace VorticityPreparation.Asymptotic.Wind.Play

open Set Metric Filter
open scoped Topology FastCol

variable [Scale] {P Q : Play} {W ε T L : ℝ}

/-! ## Width budgets -/

lemma Maps.shrink_both {f t x} (h : Maps T L f t x) {r l} (hr : r ≤ T) (hl : l ≤ L) :
    Maps r l f t x :=
  fun _ hd hd' _ _ hp hq => h hd hd'
    (hp.mono (mul_le_mul_of_nonneg_right hr hd.le)) (hq.mono (mul_le_mul_of_nonneg_right hl hd.le))

lemma Good.widths (h : P.Good W ε T L univ) {r l} (hp : 0 < r) (hr : r ≤ T)
    (hq : 0 < l) (hl : l ≤ L) : P.Good W ε r l univ :=
  { h with
    space_pos := hq
    space_le := hl.trans h.space_le
    time_pos := hp
    time_le := hr.trans h.time_le
    at' := fun t _ =>
      let a := h.atAll t
      { a with
        on_cmd := fun _ g => (a.on_cmd (g.mono hr)).weaken (inv_anti₀ hp hr)
        on_f := fun hx => (a.on_f hx).shrink_both hr hl
        on_b := fun hx => (a.on_b hx).shrink_both
          (mul_le_mul hr hl hq.le h.time_pos.le) hl
        out_f := fun hx => (a.out_f hx).shrink_both hr hr
        out_b := fun hx => (a.out_b hx).shrink_both hr hr } }

lemma Good.space (h : P.Good W ε T L univ) {l} (hp : 0 < l) (hl : l ≤ L) :
    P.Good W ε T l univ :=
  h.widths h.time_pos le_rfl hp hl

lemma Good.time (h : P.Good W ε T L univ) {r} (hp : 0 < r) (hr : r ≤ T) :
    P.Good W ε r L univ :=
  h.widths hp hr h.space_pos le_rfl

lemma Good.relax (h : P.Good W ε T L univ) {w e} (hp : 1 ≤ w) (hw : w ≤ W) (he : ε ≤ e) :
    P.Good w e T L univ :=
  { h with
    workspace := hp
    error := h.error.trans he
    at' := fun t _ =>
      let a := h.atAll t
      { a with
        ode := fun hx => a.ode (hx.trans hw)
        twist := a.twist.imp fun _ ⟨hk, hk'⟩ =>
          ⟨hk, fun x hx h' => (hk' x hx (h'.trans hw)).trans he⟩ } }

section Splicing

/-! ## Family plumbing -/

variable {I J : Type} {I₀ J₀ : ℕ → Type} [Model I I₀] [Model J J₀]

/-- All data at a point, for near-internality manipulations. -/
def signal (P : Play) (t : 𝓡) (x : AsymptoticVector3) :=
  (P.f t x, P.b t x, P.cmd t)

lemma Same.signal_eq {t} (h : P.Same Q t) (x) : P.signal t x = Q.signal t x := by
  rw [signal, signal, h.f, h.b, h.cmd]

lemma Family.signal_eval {P : I → Play} {S} (h : Family P (S ×ˢ univ))
    {A : Set J} {i : J → I} {t : J → 𝓡} {x : J → AsymptoticVector3}
    (hi : NearlyInternalOn i A) (ht : NearlyInternalOn t A)
      (hx : NearlyInternalOn x A) (m : MapsTo i A S) :
    NearlyInternalOn (fun j => (P (i j)).signal (t j) (x j)) A := by
  have a := hi.prod ht
  have ma : MapsTo (fun j => (i j, t j)) A (S ×ˢ univ) := fun _ hj => ⟨m hj, trivial⟩
  refine (h.f.comp (a.prod hx) (fun _ hj => ⟨ma hj, trivial⟩)).prod ?_
  exact (h.b.comp (a.prod hx) (fun _ hj => ⟨ma hj, trivial⟩)).prod (h.cmd.comp a ma)

lemma family_signal {P : I → Play} {S}
    (h : NearlyInternalOn (fun q : (I × 𝓡) × AsymptoticVector3 => (P q.1.1).signal q.1.2 q.2)
      ((S ×ˢ univ) ×ˢ univ)) :
    Family P (S ×ˢ univ) := by
  exact ⟨h.fst, h.snd.fst, h.snd.snd.comp
    (NearlyInternalOn.id.prod (.const 0)) fun _ h => ⟨h, trivial⟩⟩

lemma good_from_family (h : P.Good W ε T L univ)
    (g : Family (fun _ : 𝓡 => Q) (univ ×ˢ univ))
    (ha : ∀ t, Q.At W ε T L t) : Q.Good W ε T L univ :=
  { h with
    ni_f := g.f.comp
      (((NearlyInternalOn.const 0).prod NearlyInternalOn.id.fst).prod NearlyInternalOn.id.snd)
      fun _ a => ⟨⟨trivial, a.1⟩, a.2⟩
    ni_b := g.b.comp
      (((NearlyInternalOn.const 0).prod NearlyInternalOn.id.fst).prod NearlyInternalOn.id.snd)
      fun _ a => ⟨⟨trivial, a.1⟩, a.2⟩
    ni_cmd := g.cmd.comp ((NearlyInternalOn.const 0).prod NearlyInternalOn.id) fun _ a => ⟨trivial, a⟩
    at' := fun t _ => ha t }

lemma family_inTime {P : I → Play} {S} (h : Family P (S ×ˢ univ))
    {a b} (ha : NearlyInternalOn a S) (hb : NearlyInternalOn b S) :
    Family (fun i => (P i).inTime (a i) (b i)) (S ×ˢ univ) := by
  apply family_signal
  have u : NearlyInternalOn id
    ((S ×ˢ (univ : Set 𝓡)) ×ˢ (univ : Set AsymptoticVector3)) := NearlyInternalOn.id
  have ha' := ha.comp u.fst.fst fun _ h => h.1.1
  have hb' := hb.comp u.fst.fst fun _ h => h.1.1
  have v := h.signal_eval u.fst.fst (ha'.add (hb'.mul u.fst.snd)) u.snd fun _ h => h.1.1
  exact v.fst.prod (v.snd.fst.prod (hb'.smul v.snd.snd))

/-! ## Splicing -/

lemma Maps.transfer_time {f g} {t : 𝓡} {x : AsymptoticVector3} (h : Maps T L f t x)
    {R} (hp : 0 < R) (hT : T ≤ R) (e : ∀ s, ‖s - t‖ < R → f s = g s) :
    Maps T L g t x := by
  intro d hd hd' p q h₁ h₂
  rw [← e t (by simpa)]
  have h₃ := h₁.mono ((mul_le_mul_of_nonneg_right hT hd.le).trans
    (mul_le_of_le_one_right hp.le hd'))
  exact (h hd hd' h₁ h₂).congr fun _ hz => congrFun (e _ (h₃.lt hp hz)) _

lemma local_at {t : 𝓡} (h : P.Good W ε T L univ)
    (e : ∀ s, ‖s - t‖ < T → P.Same Q s) :
    Q.At W ε T L t := by
  have hp := h.time_pos
  have a := h.atAll t
  have e₀ := e t (by simpa)
  have ef := fun s hs => (e s hs).f
  have eb := fun s hs => (e s hs).b
  refine {
    left := by rw [← e₀.f, ← e₀.b]; exact a.left
    right := by rw [← e₀.f, ← e₀.b]; exact a.right
    norm := by rw [← e₀.f]; exact a.norm
    det := by rw [← e₀.f]; exact a.det
    twist := by rw [← e₀.f]; exact a.twist
    on_cmd := fun _ g => (a.on_cmd g).congr fun _ hz => (e _ (g.lt hp hz)).cmd
    on_f := fun hx => (a.on_f hx).transfer_time hp le_rfl ef
    on_b := fun hx => (a.on_b hx).transfer_time hp
      (mul_le_of_le_one_right hp.le h.space_le) eb
    out_f := fun hx => (a.out_f hx).transfer_time hp le_rfl ef
    out_b := fun hx => (a.out_b hx).transfer_time hp le_rfl eb
    ode := ?_
  }
  intro x hx
  rw [← e₀.f, ← e₀.cmd]
  refine (a.ode hx).congr_of_eventuallyEq ?_
  filter_upwards [ball_mem_nhds t hp] with s hs
  exact congrFun (ef s (by simpa [dist_eq_norm] using hs)).symm _

lemma cut_left_full (P Q : Play) {t a : 𝓡} (h : t ≤ a) :
    (cut a P Q).Same P t := by simp [Same, cut, h]

lemma cut_right_strict (P Q : Play) {t a : 𝓡} (h : a < t) :
    (cut a P Q).Same Q t := by simp [Same, cut, h.not_ge]

lemma family_cut {P Q : I → Play} {S} (h : Family P (S ×ˢ univ))
    (g : Family Q (S ×ˢ univ)) {a : 𝓡}
    (m : ∀ i ∈ S, (P i).Same (Q i) a) :
    Family (fun i => cut a (P i) (Q i)) (S ×ˢ univ) := by
  apply family_signal
  let A : Set ((I × 𝓡) × AsymptoticVector3) := (S ×ˢ univ) ×ˢ univ
  have u := show NearlyInternalOn id A from NearlyInternalOn.id
  have hu : MapsTo (fun p => p.1.1) A S := fun _ hp => hp.1.1
  have v := show NearlyInternalOn _ A from NearlyInternalOn.const a
  have l := h.signal_eval u.fst.fst (u.fst.snd.min v) u.snd hu
  have e := h.signal_eval u.fst.fst v u.snd hu
  have r := g.signal_eval u.fst.fst (v.max u.fst.snd) u.snd hu
  refine ((l.sub e).add r).congr ?_
  rintro ⟨⟨i, t⟩, x⟩ hp
  dsimp only [id_eq]
  rcases le_or_gt t a with ht | ht
  · rw [min_eq_left ht, max_eq_left ht, (cut_left_full _ _ ht).signal_eq,
      (m i hp.1.1).signal_eq, sub_add_cancel]
  · rw [min_eq_right ht.le, max_eq_right ht.le, (cut_right_strict _ _ ht).signal_eq,
      sub_self, zero_add]

lemma cut_left_near {a} (e : ∀ s, ‖s - a‖ < T → P.Same Q s) {t}
    (ht : t ∈ thicken T (Iic a)) : (cut a P Q).Same P t := by
  rcases le_or_gt t a with h | h
  · exact cut_left_full _ _ h
  exact (cut_right_strict _ _ h).trans (e t (thicken_close_Iic ht h.le)).symm

lemma cut_right_near {a} (e : ∀ s, ‖s - a‖ < T → P.Same Q s) {t}
    (ht : t ∈ thicken T (Ici a)) : (cut a P Q).Same Q t := by
  rcases lt_or_ge a t with h | h
  · exact cut_right_strict _ _ h
  exact (cut_left_full _ _ h).trans (e t (thicken_close_Ici ht h))

/-- Two-piece splice: the seam collar between the plays costs **no width**. -/
lemma Good.cut (h : P.Good W ε T L univ) (g : Q.Good W ε T L univ)
    {a} (e : ∀ s, ‖s - a‖ < T → P.Same Q s) :
    (cut a P Q).Good W ε T L univ := by
  refine good_from_family h (family_cut (h.family_const _)
    (g.family_const _) (fun _ _ => e _ (by simpa using h.time_pos))) ?_
  intro t
  rcases le_total t a with ht | ht
  · exact local_at h fun _ hs => (cut_left_near e ⟨t, ht, hs⟩).symm
  · exact local_at g fun _ hs => (cut_right_near e ⟨t, ht, hs⟩).symm

variable {A : Timeline}

lemma splice_same {P : Hyper ℕ → Play} (fit : A.Fits T) (e : Matches A P T)
    {j t} (hj : j < A.n) (hj' : t ∈ thicken T (A.row j)) :
    (splice A P).Same (P j) t := by
  change (P (A.idx t)).Same (P j) t
  have seam i hi ht := e i hi t ht
  exact (fit.idx_eq_row (fun i => (P i).Same (P j) t)
    (fun i h d => propext ⟨(seam i h d).symm.trans, (seam i h d).trans⟩)
    hj hj').mpr (.refl ..)

lemma family_splice (A : Timeline) {P : I → Hyper ℕ → Play} {S : Set I}
    (h : Family (Function.uncurry P) ((S ×ˢ Iio A.n) ×ˢ univ))
    (e : ∀ i ∈ S, ∀ j, j + 1 < A.n → (P i j).Same (P i (j + 1)) (A.t (j + 1))) :
    Family (fun i => splice A (P i)) (S ×ˢ univ) := by
  refine family_signal (A.niOn_idx_row
    (f := fun j q => (P q.1.1 j).signal q.1.2 q.2)
    NearlyInternalOn.id.fst.snd ?_ ?_)
  · exact h.signal_eval
      (NearlyInternalOn.id.snd.fst.fst.prod NearlyInternalOn.id.fst) NearlyInternalOn.id.snd.fst.snd
      NearlyInternalOn.id.snd.snd fun _ h => ⟨h.2.1.1.1, h.1⟩
  · intro j hj q hq he
    change q.1.2 = _ at he
    rw [he]
    exact (e _ hq.1.1 j hj).signal_eq _

/-- Splice along the whole timeline, likewise without width loss. -/
lemma good_splice {P : Hyper ℕ → Play} (fit : A.Fits T)
    (h : ∀ j, j < A.n → (P j).Good W ε T L univ)
    (g : Family P (Iio A.n ×ˢ univ)) (e : Matches A P T) :
    (splice A P).Good W ε T L univ := by
  refine good_from_family (h 0 A.pos) (family_splice A (P := fun _ => P)
    (g.reindex NearlyInternalOn.id.snd fun _ h => h.2)
    (fun _ _ j hj => e j hj _ (by simpa using fit.pos))) ?_
  exact fun t => local_at (h _ (A.idx_lt t)) fun _ hs =>
    (splice_same fit e (A.idx_lt t) ⟨_, A.row_idx t, hs⟩).symm

end Splicing

/-! ## Disc tests imply regularity -/

open Function (uncurry)

/-- Both forward and inverse plays satisfy these width axioms; the
inverse play is charged a deduction in interior time width. -/
structure Controlled (T τ L : ℝ) (f : 𝓡 → AsymptoticVector3 → AsymptoticVector3) : Prop where
  pos : 0 < τ
  le : τ ≤ T
  pos_space : 0 < L
  space : L ≤ 1
  time : T ≤ 1
  norm (t x) : max 1 ‖f t x‖ = max 1 ‖x‖
  ni : NearlyInternal (uncurry f)
  core (t) {x} : ‖x‖ ≤ 1 → Maps τ L f t x
  outer (t) {x} : 1 < ‖x‖ → Maps T T f t x

lemma Good.control_f (h : P.Good W ε T L univ) : Controlled T T L P.f :=
  ⟨h.time_pos, le_rfl, h.space_pos, h.space_le, h.time_le, fun t => (h.atAll t).norm,
    h.ni_f.mono (fun _ _ => ⟨trivial, trivial⟩), fun t => (h.atAll t).on_f,
    fun t => (h.atAll t).out_f⟩

lemma Good.control_b (h : P.Good W ε T L univ) : Controlled T (T * L) L P.b :=
  ⟨mul_pos h.time_pos h.space_pos,
    mul_le_of_le_one_right h.time_pos.le h.space_le, h.space_pos, h.space_le, h.time_le,
    fun t => (h.atAll t).b_norm, h.ni_b.mono (fun _ _ => ⟨trivial, trivial⟩),
    fun t => (h.atAll t).on_b, fun t => (h.atAll t).out_b⟩

private lemma Maps.line {f} {p : 𝓡 × AsymptoticVector3}
    (h : Maps T L f p.1 p.2) {v : 𝓡 × AsymptoticVector3}
    (hv : ‖v.1‖ ≤ T) (hw : ‖v.2‖ ≤ L) :
    WDisc (uncurry f p) 1 (fun z => uncurry f (p + z • v)) :=
  h zero_lt_one le_rfl (.line _ (by simpa)) (.line _ (by simpa))

namespace Controlled

variable {τ : ℝ} {f} (h : Controlled T τ L f)
include h

lemma pos_time : 0 < T := h.pos.trans_le h.le

lemma norm_le {r} (t) {x} (hx : ‖x‖ ≤ r) (hr : 1 ≤ r) : ‖f t x‖ ≤ r :=
  shell_le (h.norm ..) hr hx

lemma reg : Regular (uncurry f) := by
  -- Use a single scale over both core and exterior.
  refine regular_of_line_disc (lt_min h.pos h.pos_space) h.ni fun p v hv => ?_
  have hf := (norm_fst_le v).trans (le_of_le_min_left hv)
  rcases le_or_gt ‖p.2‖ 1 with l | l
  · exact ((h.core _ l).line hf ((norm_snd_le v).trans (le_of_le_min_right hv))).disc
  · exact ((h.outer _ l).line (hf.trans h.le)
      ((norm_snd_le v).trans ((le_of_le_min_left hv).trans h.le))).disc

lemma jet (t) {x} (hx : ‖x‖ ≤ 1) :
    JetBound (closedBall 0 τ ×ˢ closedBall 0 L) (uncurry f) (t, x) 1 := by
  have c : DiscRegion 𝓡 {x : AsymptoticVector3 | ‖x‖ ≤ 1} (closedBall 0 L) :=
    ⟨closedBall_mem_nhds _ h.pos_space, fun _ _ hx hv _ hz =>
      um_add hx (um_smul_left hz.le ((mem_closedBall_zero_iff.mp hv).trans h.space))⟩
  refine DiscMap.cjet (U := univ ×ˢ {x | ‖x‖ ≤ 1}) ?_
    (.prod (.univ_closedBall h.pos) c)
    (h.ni.mono (subset_univ _)) ⟨trivial, hx⟩
  intro p hp v hv
  exact ((h.core _ hp.2).line (mem_closedBall_zero_iff.mp hv.1)
    (mem_closedBall_zero_iff.mp hv.2)).bdisc (h.norm_le _ hp.2 le_rfl)

lemma jet_out (t) {x} (hx : 1 < ‖x‖) :
    JetBound (closedBall 0 T ×ˢ closedBall 0 T)
      (fun p => uncurry f p - f t x) (t, x) 1 := by
  rw [closedBall_prod_same]
  change JetBound _ (fun p => uncurry f p - uncurry f (t, x)) _ _
  refine cjet_offset_of_line h.pos_time (h.ni.mono (subset_univ _)) fun y hy v hv => ?_
  have e : ‖y.2‖ = ‖x‖ := um_eq_of_near ((norm_snd_le _).trans_lt
    ((mem_ball_iff_norm.mp hy).trans (h.time.trans_lt hx)))
  exact (h.outer _ (e.symm ▸ hx)).line ((norm_fst_le _).trans hv) ((norm_snd_le _).trans hv)

end Controlled

namespace Good
variable (h : P.Good W ε T L univ)
include h

lemma regular_f : Regular (uncurry P.f) := h.control_f.reg
lemma regular_b : Regular (uncurry P.b) := h.control_b.reg

lemma cmd_map : DiscMap 𝓡 univ (closedBall 0 T) P.cmd T⁻¹ :=
  fun t _ _ hv => (h.atAll t).on_cmd (.line _ (mem_closedBall_zero_iff.mp hv))

lemma regular_cmd : Regular P.cmd := h.cmd_map.regOn (.univ_closedBall h.time_pos) h.ni_cmd

lemma jet_cmd (t) : JetBound (closedBall 0 T) P.cmd t T⁻¹ :=
  h.cmd_map.cjet (.univ_closedBall h.time_pos) h.ni_cmd (mem_univ _)

end Good

/-! ## Prefix replay -/

/-- Restricting to narrower discs also restricts the output width. -/
lemma scale_plot {X Y : Type} [NormedAddCommGroup X] [NormedSpace 𝓡 X]
    [IsUltrametricDist X] [CompleteSpace X]
    [NormedAddCommGroup Y] [NormedSpace 𝓡 Y] [IsUltrametricDist Y] [CompleteSpace Y]
    {x : X} {f : X → Y} {A : ℝ} (hl : 0 < L)
    (h : ∀ p, WDisc x L p → WDisc (f x) A (fun z => f (p z)))
    {d} (hd : d ≤ 1) {p} (hp : WDisc x (L * d) p) :
    WDisc (f x) (d * A) (fun z => f (p z)) := by
  have hb := hp.mono (mul_le_of_le_one_right hl.le hd)
  have g := h p hb
  refine ⟨g.center, g.disc, fun z hz => ?_⟩
  refine (WDisc.norm_sub_of_line (fun _ hv => h _ (.line _ hv)) (hb.lt hl hz)).trans
    (mul_le_mul_of_nonneg_right ?_ g.nonneg)
  exact (div_le_iff₀ hl).mpr (by rw [mul_comm]; exact hp.width hz)

variable {H : ℝ} {e v : AsymptoticVector3 → AsymptoticVector3}

lemma MapsSpatial.maps (h : MapsSpatial L e) (hp : 0 < L) (hl : L ≤ 1)
    {d} (hd : d ≤ 1) {x q} (hx : ‖x‖ ≤ 1) (hq : WDisc x (L * d) q) :
    WDisc (e x) d (fun z => e (q z)) := by
  have s : ball x L ⊆ {y | ‖y‖ ≤ 1} :=
    fun _ hy => um_transfer hx (mem_ball_iff_norm.mp hy).le hl
  have u (y) (hy : y ∈ ball x L) : JetBound (closedBall 0 L) (fun z => e z - e y) y 1 :=
    (h.jet (s hy)).mono_set fun _ m => mem_closedBall_zero_iff.mp m
  simpa using scale_plot hp (fun _ g => g.of_cjet_offset hp (h.reg.mono s) u) hd hq

lemma norm_foot (inj : Function.Injective e) (out : ∀ {x}, 1 < ‖x‖ → e x = x) (x) :
    max 1 ‖e x‖ = max 1 ‖x‖ := by
  rcases le_or_gt ‖x‖ 1 with h | h
  · rw [max_eq_left h]
    exact max_eq_left (le_of_not_gt fun g => g.not_ge (by rwa [inj (out g)]))
  · rw [out h]

lemma Good.reg_slice (h : P.Good W ε T L univ) (t x) : RegularAt (P.f t) x :=
  (h.regular_f.regAt univ_mem).comp ((RegularAt.const t).prod .id)

namespace Prefix
variable (g : Prefix H e v)
include g

lemma radial (x) : max 1 ‖e x‖ = max 1 ‖x‖ :=
  norm_foot g.left.injective g.outside x

lemma outside_inv_map {x} (hx : 1 < ‖x‖) : v x = x := by
  calc v x = v (e x) := by rw [g.outside hx]
       _ = x := g.left x

lemma pre_det (h : P.Good W ε T L univ) (t) (x) :
    (jacobianWithin univ (P.f t ∘ e) x).det = 1 := by
  rcases le_or_gt ‖x‖ 1 with l | l
  · exact det_jacobianWithin_comp_one ((h.atAll t).det _) (g.det l)
  · have e' : P.f t ∘ e =ᶠ[𝓝 x] P.f t :=
      (continuous_norm.continuousAt.eventually (lt_mem_nhds l)).mono fun _ hy =>
        congrArg _ (g.outside hy)
    rw [jacobianWithin_congr e']; exact (h.atAll t).det x

lemma pre_core_f (h : P.Good W ε T L univ) (t) {x} (hx : ‖x‖ ≤ 1) :
    Maps T (L * H) (fun s => P.f s ∘ e) t x := by
  intro d hd hd' p q hp hq
  rw [mul_comm L, mul_assoc] at hq
  exact (h.atAll t).on_f (shell_le (g.radial _) le_rfl hx) hd hd' hp
    (g.maps.maps g.pos g.le (ProductBound.le_one h.space_le hd.le hd') hx hq)

lemma pre_core_b (h : P.Good W ε T L univ) (t) {x} (hx : ‖x‖ ≤ 1) :
    Maps (T * (L * H)) (L * H) (fun s => v ∘ P.b s) t x := by
  intro d hd hd' p q hp hq
  rw [← mul_assoc T, mul_assoc (T * L)] at hp
  rw [mul_assoc] at hq
  exact g.maps_inv.maps g.pos g.le hd' (h.control_b.norm_le t hx le_rfl)
    ((h.atAll t).on_b hx (mul_pos g.pos hd) (ProductBound.le_one g.le hd.le hd') hp hq)

end Prefix

/-- A plot of width at most one based in the exterior stays in the exterior. -/
lemma outside_plot {x : AsymptoticVector3} {r q} (h : WDisc x r q) (hx : 1 < ‖x‖) (hr : r ≤ 1) {z}
    (hz : ‖z‖ < 1) : 1 < ‖q z‖ :=
  (um_eq_of_near (((h.width hz).trans hr).trans_lt hx)).symm ▸ hx

lemma Prefix.pre_at (g : Prefix H e v) (h : P.Good W ε T L univ) (t) :
    (P.pre e v).At W ε T (L * H) t := by
  have a := h.atAll t
  refine {
    left := a.left.comp g.left
    right := a.right.comp g.right
    norm := fun x => (a.norm _).trans (g.radial x)
    det := g.pre_det h t
    ode := fun hx => a.ode (shell_le (g.radial _) h.workspace hx)
    on_cmd := a.on_cmd
    on_f := fun hx => g.pre_core_f h t hx
    on_b := fun hx => g.pre_core_b h t hx
    twist := ?_
    out_f := ?_
    out_b := ?_
  }
  · obtain ⟨k, hk, hk'⟩ := a.twist
    refine ⟨k, hk, fun x hx hx' => ?_⟩
    simpa [pre, g.outside hx] using hk' x hx hx'
  · intro x hx d hd hd' p q hp hq
    have l := ProductBound.le_one h.time_le hd.le hd'
    dsimp only [pre, Function.comp_apply]
    rw [g.outside hx]
    exact (a.out_f hx hd hd' hp hq).congr fun _ hz =>
      congrArg _ (g.outside (outside_plot hq hx l hz)).symm
  · intro x hx d hd hd' p q hp hq
    have w := a.out_b hx hd hd' hp hq
    have ey := shell_outer (a.b_norm x) hx
    have hy : 1 < ‖P.b t x‖ := ey.symm ▸ hx
    dsimp only [pre, Function.comp_apply]
    rw [g.outside_inv_map hy]
    exact w.congr fun _ hz => (g.outside_inv_map (outside_plot w hy hd' hz)).symm

lemma family_pre {I : Type} {I₀ : ℕ → Type} [Model I I₀] {P : I → Play} {S}
    (h : Family P (S ×ˢ univ)) {e v}
    (he : NearlyInternalOn (uncurry e) (S ×ˢ univ)) (hv : NearlyInternalOn (uncurry v) (S ×ˢ univ)) :
    Family (fun i => (P i).pre (e i) (v i)) (S ×ˢ univ) where
  cmd := h.cmd
  f := h.f.comp (NearlyInternalOn.id.fst.prod
    (he.comp (NearlyInternalOn.id.fst.fst.prod NearlyInternalOn.id.snd)
    (fun _ h => ⟨h.1.1, h.2⟩))) fun _ h => ⟨h.1, trivial⟩
  b := hv.comp (NearlyInternalOn.id.fst.fst.prod h.b) fun _ h => ⟨h.1.1, trivial⟩

/-- Replay after a core prefix: only the inner spatial width pays for the prefix. -/
lemma Good.pre (h : P.Good W ε T L univ) (g : Prefix H e v) :
    (P.pre e v).Good W ε T (L * H) univ :=
  good_from_family
    (h.space (mul_pos h.space_pos g.pos) (mul_le_of_le_one_right h.space_pos.le g.le))
    (family_pre (e := fun _ => e) (v := fun _ => v) (h.family_const _)
      (g.ni.after NearlyInternalOn.id.snd) (g.ni_inv.after NearlyInternalOn.id.snd))
    (g.pre_at h)

end VorticityPreparation.Asymptotic.Wind.Play

end

end OAI.MathematicalPhysics.NavierStokes
