module
public import OAI.NumberTheory.HeckeWeil.EN.RankFusion

/-!
# One-sided map limits

For epis and monos the ceiling (resp. floor) stabilizes on one-sided
bounded inputs. Hence the adjoint test has a representing emitter also
for unbounded inputs.
-/

@[expose] public section
set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.HeckeWeil.Ent.ENProof

open Filter Topology AR

variable {s : Scale} {G : Geo s} {A B : Reg s}

section
variable {X Y : Type*} [BT X] [BT Y]

lemma tendsto_lip_lim {I : Type*} (l : Filter I) [l.NeBot] (f : I → X → Y)
    (lip : ∀ i x z, dist (f i x) (f i z) ≤ dist x z)
    (stab : ∀ z, Capped z → ∃ y, ∀ᶠ i in l, f i z = y) (x : X) :
    letI : Nonempty Y := ⟨0⟩
    Tendsto (fun i => f i x) l (𝓝 (limUnder l fun i => f i x)) := by
  have : Cauchy (map (fun i => f i x) l) := by
    refine Metric.cauchy_iff.mpr ⟨inferInstance, fun ε hε => ?_⟩
    obtain ⟨z, hz, d⟩ := Metric.mem_closure_iff.mp (BT.tight x) _ (half_pos hε)
    obtain ⟨y, k⟩ := stab z hz
    refine ⟨Metric.ball y (ε / 2), k.mono ?_, fun a ha b hb => ?_⟩
    · intro i hi
      change dist (f i x) y < _
      exact hi ▸ (lip i x z).trans_lt d
    · rw [Metric.mem_ball] at ha hb
      linarith [dist_triangle a y b, dist_comm b y]
  exact this.le_nhds_lim

lemma tendsto_cup (x : X) : Tendsto (fun a => x ⊔ anchor a) atBot (𝓝 x) := by
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  obtain ⟨z, ⟨a, _, h, _⟩, d⟩ := Metric.mem_closure_iff.mp (BT.tight x) _ (half_pos hε)
  filter_upwards [eventually_le_atBot a] with b hb
  have e := dist_sup_right_le x z (anchor b)
  rw [sup_of_le_left ((anchor_mono hb).trans h)] at e
  linarith [dist_triangle (x ⊔ anchor b) z x, dist_comm z x]

lemma tendsto_cap (x : X) : Tendsto (fun b => x ⊓ anchor b) atTop (𝓝 x) := by
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  obtain ⟨z, ⟨_, a, _, h⟩, d⟩ := Metric.mem_closure_iff.mp (BT.tight x) _ (half_pos hε)
  filter_upwards [eventually_ge_atTop a] with b hb
  have e := dist_inf_right_le x z (anchor b)
  rw [inf_of_le_left (h.trans (anchor_mono hb))] at e
  linarith [dist_triangle (x ⊓ anchor b) z x, dist_comm z x]

end

variable [EA G] [EmAPI] [ProjLaw G] {p i : Value A B}

lemma onto_bound (hp : Onto p) {b} {x : Em G A} {y : Em G B}
    (hx : x ≤ anchor b) (e : Emit x.val p y.val) : y ≤ anchor b := by
  obtain ⟨r, h⟩ := hp.section_exists
  rw [← Em.emit_iff, ← emit_congr (emBot _) (emTop _) h]
  exact eqcomp hp.quasi (by rw [Em.val_anchor]; exact ((Em.upper_iff ..).mpr hx).emit _) e

lemma mono_bound (hi : MonoMap i) {a} {x : Em G A} {y : Em G B}
    (hy : anchor a ≤ y) (e : Emit x.val i y.val) : anchor a ≤ x := by
  obtain ⟨r, h⟩ := hi.decoder_exists
  rw [← Em.emit_iff, ← emit_congr (emBot _) (emTop _) h, Em.val_anchor]
  exact (e.trans ((Em.lower_iff ..).mpr hy).arrow).map_val r

lemma tendsto_push (hp : Onto p) (x : Em G A) :
    Tendsto (fun b => push b p x) atTop (𝓝 (project p x)) := by
  refine tendsto_lip_lim _ _ (dist_push hp.quasi) ?_ x
  rintro z ⟨_, b, _, h⟩
  use push b p z
  filter_upwards [eventually_ge_atTop b] with t ht
  rw [← push_lowering hp.quasi ht, inf_eq_left.mpr (onto_bound hp h (emit_push hp.quasi ..))]

lemma tendsto_pull (hi : MonoMap i) (y : Em G B) :
    Tendsto (fun a => pull a i y) atBot (𝓝 (restrict i y)) := by
  refine tendsto_lip_lim _ _ (dist_pull hi.quasi) ?_ y
  rintro z ⟨a, _, h, _⟩
  use pull a i z
  filter_upwards [eventually_le_atBot a] with t ht
  rw [← pull_raise hi.quasi ht, sup_eq_left.mpr (mono_bound hi h (pull_emit hi.quasi ..))]

lemma emit_project (hp : Onto p) (x : Em G A) :
    Emit x.val p (project p x).val :=
  (isClosed_emit p).mem_of_tendsto
    (tendsto_const_nhds.prodMk_nhds
      ((Em.isometry_val.continuous.tendsto _).comp (tendsto_push hp x)))
    (.of_forall fun _ => emit_push hp.quasi ..)

lemma restrict_emit (hi : MonoMap i) (y : Em G B) :
    Emit (restrict i y).val i y.val :=
  (isClosed_emit i).mem_of_tendsto
    (((Em.isometry_val.continuous.tendsto _).comp (tendsto_pull hi y)).prodMk_nhds
      tendsto_const_nhds)
    (.of_forall fun _ => pull_emit hi.quasi ..)

lemma project_iff (hp : Onto p) (x : Em G A) (y : Em G B) :
    y ≤ project p x ↔ Emit x.val p y.val := by
  refine ⟨fun h => (emit_project hp x).trans ((Em.emit_iff ..).mpr h), fun e => ?_⟩
  refine le_of_tendsto_of_tendsto (tendsto_cap y) (tendsto_push hp x)
    (.of_forall fun b => (le_push_iff hp.quasi inf_le_right _).mpr ?_)
  exact e.trans ((Em.emit_iff ..).mpr inf_le_left)

lemma restrict_iff (hi : MonoMap i) (x : Em G A) (y : Em G B) :
    restrict i y ≤ x ↔ Emit x.val i y.val := by
  refine ⟨fun h => eqcomp hi.quasi ((Em.emit_iff ..).mpr h) (restrict_emit hi y), fun e => ?_⟩
  refine le_of_tendsto_of_tendsto (tendsto_pull hi y) (tendsto_cup x)
    (.of_forall fun a => (pull_le_iff hi.quasi le_sup_right _).mpr ?_)
  exact eqcomp hi.quasi ((Em.emit_iff ..).mpr le_sup_left) e

end OAI.NumberTheory.HeckeWeil.Ent.ENProof
