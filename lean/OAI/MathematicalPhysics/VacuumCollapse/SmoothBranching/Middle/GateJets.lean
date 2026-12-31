module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Middle.Gate
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManTendsCompact
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.LorBilinearSmooth
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManJNormOps
import OAI.MathematicalPhysics.VacuumCollapse.Extensions.Matrix

/-!
# Stability of the gate jets and completion through FAR

* Use `Pair` to track differences smaller than the reciprocal weight.
  Uses only convergence at points, not through the whole gate.
* Get `Pair` through the local eikonal construction by introducing a
  parameter for interpolation. At the limit there is **no** dependence
  on the parameter. Evaluating at zero and the reciprocal weight now
  gives the difference estimate.
* `Pair` is also stable through local inversion (by composing).
* To compare two far-coordinate metrics fitted at the gate, work
  on uniformly open neighborhoods throughout, using these two
  observations. Each fitted output only needs to agree locally with
  the construction; this last step can be on arbitrarily thin collars.

The result controls full spacetime jets, compared *on* the gate.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Middle

open scoped VacuumCollapse.Extensions.Matrix

set_option autoImplicit false
sb_fix_matrix

@[expose] public section
noncomputable section

open SmoothBranching.Extensions

open _root_.Filter _root_.Set
open scoped Topology _root_.ContDiff _root_.Matrix Matrix.Norms.Elementwise
  FastInstances FastInstances.Normed FastInstances.Elementwise

variable {ι : Type} {l : Filter ι} {w : ι → ℝ} {k : ℕ∞ω}

section
variable {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
  {a b : ι → E → F} {a₀ : E → F} {x : E}

lemma Tracks.symm (h : Tracks k l w a b x) : Tracks k l w b a x :=
  (TendsCAt.neg h).congr (.of_forall fun _ => by rw [← smul_neg, neg_sub])
    (.of_forall fun _ => neg_zero)

lemma Tracks.trans {c : ι → E → F} (h : Tracks k l w a b x) (h' : Tracks k l w b c x) :
    Tracks k l w a c x :=
  (TendsCAt.add h' h).congr (.of_forall fun _ => by rw [← smul_add, sub_add_sub_cancel])
    (.of_forall fun _ => add_zero _)

namespace Pair

lemma congr (h : Pair k l w a b a₀ x) {a' b' : ι → E → F} {a₀' : E → F}
    (ha : ∀ᶠ j in l ×ˢ 𝓝 x, a j.1 j.2 = a' j.1 j.2)
    (hb : ∀ᶠ j in l ×ˢ 𝓝 x, b j.1 j.2 = b' j.1 j.2)
    (he : a₀ =ᶠ[𝓝 x] a₀') : Pair k l w a' b' a₀' x :=
  ⟨h.left.congr ha he, h.right.congr hb he, h.track.congr ha hb⟩

lemma one (ha : TendsCAt k l a a₀ x) (hb : TendsCAt k l b a₀ x) :
    Pair k l (fun _ => 1) a b a₀ x := ⟨ha, hb, tracks_one ha hb⟩

lemma pre {c : ι → G → E} {c₀ : G → E} {y : G}
    (h : Pair k l w a b a₀ (c₀ y)) (hc : TendsCAt k l c c₀ y) :
    Pair k l w (fun i => a i ∘ c i) (fun i => b i ∘ c i) (a₀ ∘ c₀) y :=
  ⟨hc.andThen h.left, hc.andThen h.right, hc.andThen h.track⟩

lemma after [CompleteSpace G] (h : Pair k l w a b a₀ x)
    {c : ι → F → G} {c₀ : F → G} (hc : TendsCAt (k+1) l c c₀ (a₀ x)) (hk : k ≤ ∞) :
    Pair k l w (fun i => c i ∘ a i) (fun i => c i ∘ b i) (c₀ ∘ a₀) x := by
  refine ⟨h.left.andThen (hc.of_le le_self_add), h.right.andThen (hc.of_le le_self_add), ?_⟩
  exact (h.left.smul_sub_post h.right h.track hc le_rfl
    (hk.trans_lt (by decide)).ne).congr (.of_forall fun _ => rfl) (.of_forall fun _ => map_zero _)

lemma andThen [CompleteSpace G] (h : Pair k l w a b a₀ x)
    {c d : ι → F → G} {c₀ : F → G} (hc : Pair (k+1) l w c d c₀ (a₀ x)) (hk : k ≤ ∞) :
    Pair k l w (fun i => c i ∘ a i) (fun i => d i ∘ b i) (c₀ ∘ a₀) x :=
  have h₁ := h.after hc.left hk
  have h₂ := (hc.of_le le_self_add).pre h.right
  ⟨h₁.left, h₂.right, h₁.track.trans h₂.track⟩

/-- Inverting a pair locally; lose one derivative. -/
lemma inverse [CompleteSpace E] [CompleteSpace F] (h : Pair (k+1) l w a b a₀ x)
    (hd : (fderiv ℝ a₀ x).IsInvertible) (hk : k ≤ ∞) :
    ∃ A B : ι → F → E, ∃ A₀ : F → E,
      Pair k l w A B A₀ (a₀ x) ∧ A₀ (a₀ x) = x ∧
      (∀ᶠ j in l ×ˢ 𝓝 x, A j.1 (a j.1 j.2) = j.2) ∧
      (∀ᶠ j in l ×ˢ 𝓝 x, B j.1 (b j.1 j.2) = j.2) := by
  obtain ⟨A, A₀, ta, ea, e₀, _⟩ := h.left.exists_inverse le_add_self hd
  obtain ⟨B, _, _, eb, _, rb, _⟩ := h.right.exists_inverse le_add_self hd
  have tb := h.right.inverse le_add_self hd eb e₀
  have hx := e₀.self_of_nhds
  refine ⟨A, B, A₀, ⟨ta.of_le le_self_add, tb.of_le le_self_add, ?_⟩, hx, ea, eb⟩
  have p := (h.of_le le_self_add).after ta hk
  have q := Pair.pre (by rw [hx]; exact p) (tb.of_le le_self_add)
  have t := tb.tendsto
  rw [hx] at t
  exact (q.track.congr ((tendsto_fst.prodMk t).eventually ea)
    (rb.mono fun j hj => congrArg (A j.1) hj)).symm

lemma eval [CompleteSpace F] (hw : Weight l w) (hk : k ≤ ∞) {A : ι → ℝ → E → F}
    (h : ∀ r, TendsCAt (k+1) l (fun i p => A i p.1 p.2) (fun p => a₀ p.2) (r, x)) :
    Pair k l w (fun i => A i 0) (fun i => A i (w i)⁻¹) a₀ x := by
  obtain ⟨hn, r, t⟩ := hw
  have i : TendsCAt k l (fun _ => id) id x := contDiffAt_id.tendsCAt
  have s := (tendsCAt_const (tendsto_const_nhds (x := (0:ℝ)))).prodMk i
  have u := (tendsCAt_const t).prodMk i
  have ta := s.andThen ((h 0).of_le le_self_add)
  have tb := u.andThen ((h r).of_le le_self_add)
  refine ⟨ta, tb, ?_⟩
  by_cases hr : r ≠ 0
  · have tw : Tendsto w l (𝓝 r⁻¹) := by simpa using t.inv₀ hr
    simpa [Tracks] using! ((tendsCAt_const tw).smul (tb.sub ta))
  have := not_not.mp hr; subst r
  have d : TendsCAt k l
      (fun i (y : E) => w i • (((w i)⁻¹, y) - (0, y))) (fun _ => (1, 0)) x := by
    refine (tendsCAt_fixed (n := k) (c := (1, 0))).congr ?_ .rfl
    filter_upwards [tendsto_fst.eventually hn] with j hj
    simp [Prod.smul_mk, Prod.mk_sub_mk, hj]
  refine (s.smul_sub_post u d (h 0) le_rfl (hk.trans_lt (by decide)).ne).congr
    (.of_forall fun _ => rfl) ?_
  filter_upwards [(continuousAt_const.prodMk continuousAt_id).eventually
    ((h 0).eventually_differentiableAt₀ le_add_self)] with y hy
  have d := hy.hasFDerivAt.comp_hasDerivAt 0
    ((hasDerivAt_id' (0:ℝ)).prodMk (hasDerivAt_const _ y))
  exact d.unique (hasDerivAt_const (0:ℝ) (a₀ y))

end Pair

def interp (w : ι → ℝ) (a b : ι → E → F) (i : ι) (r : ℝ) (y : E) : F :=
  a i y + r • w i • (b i y - a i y)

lemma Pair.interp (h : Pair k l w a b a₀ x) (r : ℝ) :
    TendsCAt k l (fun i p => Middle.interp w a b i p.1 p.2) (fun p => a₀ p.2) (r, x) :=
  (h.left.snd'.add (tendsCAt_fst.smul (TendsCAt.snd' h.track))).congr (.of_forall fun _ => rfl)
    (.of_forall fun _ => by simp)

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
lemma interp_left (w : ι → ℝ) (a b : ι → E → F) (i : ι) : interp w a b i 0 = a i :=
  funext fun _ => by simp [interp]

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
lemma interp_right (a b : ι → E → F) {i : ι} (hw : w i ≠ 0) :
    interp w a b i (w i)⁻¹ = b i :=
  funext fun _ => by rw [interp, inv_smul_smul₀ hw, add_sub_cancel]

end
variable {g g' : ι → Met} {g₀ : Met}
  {p : V 4} {z : V 3} {b G : ℝ}

lemma Pair.localFoot [Eikonal.API]
    {A A' : ι → V 3 → ℝ} {A₀ : V 3 → ℝ}
    (hg : Pair (k+1+1) l w g g' g₀ (tx b z))
    (hs : ∀ᶠ p in 𝓝 (tx b z), Sliced (g₀ p))
    (he : ∀ᶠ j in l ×ˢ 𝓝 (tx b z), Sliced (g j.1 j.2) ∧ Sliced (g' j.1 j.2))
    (ha : Pair (k+1+1) l w A A' A₀ z)
    (hn : SmoothBranching.grad A₀ z ≠ 0)
    (hw : Weight l w) (hk : k ≤ ∞) :
    Pair k l w (fun i => Eikonal.localFoot (g i) b (A i))
      (fun i => Eikonal.localFoot (g' i) b (A' i))
      (Eikonal.localFoot g₀ b A₀) (tx b z) := by
  let foot := fun i r => Eikonal.localFoot (Middle.interp w g g' i r) b
    (Middle.interp w A A' i r)
  refine (Pair.eval (A := foot) hw hk (fun r => ?_)).congr
    (.of_forall fun _ => by simp only [foot, interp_left])
    ((tendsto_fst.eventually hw.1).mono fun j hj => by
      simp only [foot, interp_right _ _ hj]) .rfl
  refine (Eikonal.API.localFoot_param (gi := Middle.interp w g g') (g := fun _ => g₀)
    (Ai := Middle.interp w A A') (A := fun _ => A₀)
    le_add_self (add_le_add_left hk 1) hn (ha.interp r) (hg.interp r)
    ((continuous_snd.tendsto (r, tx b z)).eventually hs) ?_).1
  apply (hg.interp r).tendsto.eventually_sliced hs.self_of_nhds
  filter_upwards [(tendsto_fst.prodMk ((continuous_snd.tendsto (r, tx b z)).comp
    tendsto_snd)).eventually he] with j hj
  exact hj.1.isSymm.add (((hj.2.isSymm.sub hj.1.isSymm).smul _).smul _)

namespace Gate
variable {Z Z' : ι → V 3 → V 3} {Z₀ : V 3 → V 3}

/-- Paired seeds, converging and with differences small relative to the reciprocal weight. -/
structure Close (k : ℕ∞ω) (l : Filter ι) (w : ι → ℝ) (b G : ℝ)
    (g g' : ι → Met) (g₀ : Met) (Z Z' : ι → V 3 → V 3) (Z₀ : V 3 → V 3) (z : V 3) : Prop where
  seed : Seed k b G g₀ Z₀ z
  metric : Pair k l w g g' g₀ (tx b z)
  marks : Pair k l w Z Z' Z₀ z
  good : ∀ᶠ j in l ×ˢ 𝓝 (tx b z), Sliced (g j.1 j.2) ∧ Sliced (g' j.1 j.2)

lemma Close.map [Eikonal.API] (c : Close (k+1+1) l w b G g g' g₀ Z Z' Z₀ z)
    (hw : Weight l w) (hk : k ≤ ∞) :
    Pair k l w (fun i => aim b G (g i) (Z i)) (fun i => aim b G (g' i) (Z' i))
      (aim b G g₀ Z₀) (tx b z) := by
  have hk₁ : k+1 ≤ ∞ := add_le_add_left hk _
  have hk₂ : k+1+1 ≤ ∞ := add_le_add_left hk₁ _
  have o : Pair _ _ _ (out ∘ Z) (out ∘ Z') (out Z₀) _ :=
    c.marks.post (L_cd c.seed.ne) hk₂
  have y : Pair _ _ _ (inc G ∘ Z) (inc G ∘ Z') (inc G Z₀) _ :=
    o.post ((contDiffAt_id.exp.mul contDiffAt_const).neg) hk₂
  obtain ⟨ot, yt⟩ := c.seed.nonzero (ne_of_gt (lt_of_lt_of_le zero_lt_one le_add_self))
  have s := c.seed.reg.ev
  have fo := c.metric.localFoot s c.good o ot hw hk
  have fy := c.metric.localFoot s c.good y yt hw hk
  have eo := (Eikonal.API.localFoot_germ le_add_self hk₁ c.seed.out_cd ot c.seed.reg.cd s).1
  have ey := (Eikonal.API.localFoot_germ le_add_self hk₁ c.seed.inc_cd yt c.seed.reg.cd s).1
  have op := o.of_le le_self_add
  have wp := c.marks.of_le le_self_add
  have yp := y.of_le le_self_add
  rw [← eo] at op wp
  rw [← ey] at yp
  exact (((fy.andThen yp hk).prod (fo.andThen op hk)).prod (fo.andThen wp hk)).post
    (φ := fun p => tx (-p.1.1 / Real.exp p.1.2) p.2)
    (((contDiffAt_fst.fst.neg).div contDiffAt_fst.snd.exp (Real.exp_ne_zero _)).tx contDiffAt_snd)
    hk

lemma ev_seed (s : Seed k b G g₀ Z₀ z)
    (hg : TendsCAt k l g g₀ (tx b z))
    (hz : TendsCAt k l Z Z₀ z)
    (he : ∀ᶠ j in l ×ˢ 𝓝 (tx b z), Sliced (g j.1 j.2))
    (hk : 3 ≤ k) :
    ∀ᶠ j in l ×ˢ 𝓝 z, Seed 3 b G (g j.1) (Z j.1) j.2 := by
  have d : TendsCAt 2 l (fun i => jacmat (Z i)) (jacmat Z₀) z := hz.JM hk
  have t : Tendsto (fun j : ι × V 3 => (j.1, tx b j.2)) (l ×ˢ 𝓝 z) (l ×ˢ 𝓝 (tx b z)) :=
    tendsto_fst.prodMk ((continuousAt_const.tx continuousAt_id).tendsto.comp tendsto_snd)
  filter_upwards [t.eventually (hg.eventually_contDiffAt hk (by decide)),
    t.eventually he.eventually_snd,
    hz.eventually_contDiffAt hk (by decide), hz.tendsto.eventually (eventually_ne_nhds s.ne),
    d.tendsto.matrix_det.eventually (eventually_ne_nhds s.jac)] with j hj hs hc hn hd
  exact ⟨s.gate, ⟨hj, hs⟩, hc, hn, hd⟩

def LocEq (l : Filter ι) (G : ℝ) (h h' : ι → Met) (p : V 4) : Prop :=
  ∀ᶠ j in l ×ˢ 𝓝 p, j.2 0 = G → h j.1 =ᶠ[𝓝 j.2] h' j.1

lemma locEq_push [Eikonal.API] {H : ι → V 4 → V 4} {h : ι → Met}
    (s : Seed k b G g₀ Z₀ z)
    (hg : TendsCAt k l g g₀ (tx b z))
    (hz : TendsCAt k l Z Z₀ z)
    (he : ∀ᶠ j in l ×ˢ 𝓝 (tx b z), Sliced (g j.1 j.2))
    (hk : 3 ≤ k)
    (hf : ∀ᶠ j in l ×ˢ 𝓝 z, Fits b G (g j.1) (Z j.1) (h j.1) j.2)
    (hi : ∀ᶠ j in l ×ˢ 𝓝 (tx b z), H j.1 (aim b G (g j.1) (Z j.1) j.2) = j.2) :
    LocEq l G (fun i => push (g i) (H i)) h (tx G (Z₀ z)) := by
  have t : Tendsto (fun j : ι × V 3 => (j.1, tx b j.2)) (l ×ˢ 𝓝 z) (l ×ˢ 𝓝 (tx b z)) :=
    tendsto_fst.prodMk ((continuousAt_const.tx continuousAt_id).tendsto.comp tendsto_snd)
  have ev : ∀ᶠ j in l ×ˢ 𝓝 (Z₀ z), push (g j.1) (H j.1) =ᶠ[𝓝 (tx G j.2)] h j.1 := by
    rw [← hz.map_eq (le_trans (by decide) hk) (invertible s.jac), eventually_map]
    filter_upwards [ev_seed s hg hz he hk, hf, t.eventually hi.eventually_snd] with j hj fj ij
    exact fj.recover hj ij
  filter_upwards [(tendsto_fst.prodMk ((continuous_sp.tendsto _).comp tendsto_snd)).eventually ev]
    with j hj e
  rw [← tx_sp j.2, e]; exact hj

end Gate

section
variable {F F' : ι → V 4 → V 4} {f : V 4 → V 4}

lemma Pair.jm (hf : Pair (k+1) l w F F' f p) (hk : k ≤ ∞) :
    Pair k l w (fun i => jacmat (F i)) (fun i => jacmat (F' i)) (jacmat f) p := by
  let L : (Fin 4 → V 4) →ₗ[ℝ] Mat 4 4 :=
    { toFun := fun v => Matrix.of (fun i j => v j i)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  exact hf.grad.post L.toContinuousLinearMap.contDiff.contDiffAt hk

lemma Pair.pullMetric (hf : Pair (k+1) l w F F' f p)
    (hg : Pair (k+1) l w g g' g₀ (f p)) (hk : k ≤ ∞) :
    Pair k l w (fun i => Coord.pullback (F i) (g i)) (fun i => Coord.pullback (F' i) (g' i))
      (Coord.pullback f g₀) p :=
  (((hf.of_le le_self_add).andThen hg hk).prod (hf.jm hk)).post
    (contDiffAt_fst.pull contDiffAt_snd) hk

lemma Pair.push (hf : Pair (k+1) l w F F' f p)
    (hg : Pair (k+1) l w g g' g₀ (f p)) (hp : sp p ≠ 0) (hk : k ≤ ∞) :
    Pair k l w (fun i => Gate.push (g i) (F i)) (fun i => Gate.push (g' i) (F' i))
      (Gate.push g₀ f) p :=
  ((Pair.refl ((Far.contDiffAt_y hp).pow 2).tendsCAt).prod (hf.pullMetric hg hk)).post
    (contDiffAt_fst.smul contDiffAt_snd) hk

end
namespace Gate
variable {Z Z' : ι → V 3 → V 3} {Z₀ : V 3 → V 3} {h h' : ι → Met}

lemma Close.rep [Eikonal.API]
    (c : Close (k+1+1+1+1) l w b G g g' g₀ Z Z' Z₀ z)
    (hw : Weight l w) (hk : k ≤ ∞)
    (hf : ∀ᶠ j in l ×ˢ 𝓝 z, Fits b G (g j.1) (Z j.1) (h j.1) j.2)
    (hf' : ∀ᶠ j in l ×ˢ 𝓝 z, Fits b G (g' j.1) (Z' j.1) (h' j.1) j.2) :
    ∃ a a' : ι → Met, ∃ a₀ : Met,
      Pair k l w a a' a₀ (tx G (Z₀ z)) ∧
      LocEq l G a h (tx G (Z₀ z)) ∧ LocEq l G a' h' (tx G (Z₀ z)) := by
  have k3 : 3 ≤ k+1+1+1+1 := by
    rw [add_assoc, add_assoc]
    exact le_trans (by decide : (3 : ℕ∞ω) ≤ 1+(1+1)) le_add_self
  have h₁ : k+1 ≤ ∞ := add_le_add_left hk 1
  have s := c.seed.lower k3
  obtain ⟨H, H', f, r, v, i, i'⟩ := (c.map hw (add_le_add_left h₁ 1)).inverse
    (invertible s.facts.1) h₁
  rw [s.base] at r v
  have m : Pair (k+1) l w g g' g₀ (f (tx G (Z₀ z))) := by
    rw [v]; exact c.metric.of_le (le_self_add.trans (le_self_add.trans le_self_add))
  exact ⟨_, _, _, r.push m s.ne hk,
    locEq_push c.seed c.metric.left c.marks.left (c.good.mono fun _ hj => hj.1) k3 hf i,
    locEq_push c.seed c.metric.right c.marks.right (c.good.mono fun _ hj => hj.2) k3 hf' i'⟩

lemma LocEq.stereo {a : ι → Met} {d : Bool} (e : LocEq l G a h (Far.stereo d p)) :
    LocEq l G (fun i => Far.localMetric d (a i)) (fun i => Far.localMetric d (h i)) p := by
  have s := (Far.contDiff_stereo (k := 1) d).continuous
  filter_upwards [(tendsto_fst.prodMk ((s.tendsto p).comp tendsto_snd)).eventually e] with j hj ht
  filter_upwards [(s.tendsto j.2).eventually (hj ht)] with x hx
  rw [Far.localMetric, Far.localMetric, Coord.pullback, Coord.pullback, hx]

variable {n : ℕ} {δ : V 4 → ℝ}

lemma _root_.OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Middle.Pair.jet
    (hg : Pair n l w g g' g₀ p) (hδ : ContinuousAt δ p) (hp : 0 < δ p) :
    ∀ᶠ j in l ×ˢ 𝓝 p, |w j.1| * jnorm n (g' j.1 - g j.1) j.2 ≤ δ j.2 := by
  let f := fun i => w i • (g' i - g i)
  have ev : ∀ᶠ j in l ×ˢ 𝓝 p, ∀ r : Fin (n+1),
      ‖iteratedFDeriv ℝ r (f j.1) j.2‖ < δ j.2 := by
    refine eventually_all.mpr fun r => ?_
    have t := TendsCAt.tendsto_jet hg.track r (by exact_mod_cast Nat.le_of_lt_succ r.isLt)
    rw [iteratedFDeriv_zero, Pi.zero_apply] at t
    exact t.norm.eventually_lt (hδ.tendsto.comp tendsto_snd) (by rwa [norm_zero])
  filter_upwards [ev, (hg.right.sub hg.left).eventually_contDiffAt le_rfl (by simp)]
    with j hj hd
  rw [← Real.norm_eq_abs, ← jnorm_const_smul (f := _ - _) _ hd]
  exact jnorm_le_iff.mpr fun i hi => (hj ⟨i, Nat.lt_succ_of_le hi⟩).le

lemma Close.lower (c : Close k l w b G g g' g₀ Z Z' Z₀ z) {k' : ℕ∞ω} (hk : k' ≤ k) :
    Close k' l w b G g g' g₀ Z Z' Z₀ z :=
  ⟨c.seed.lower hk, c.metric.of_le hk, c.marks.of_le hk, c.good⟩

theorem Close.jet [Eikonal.API] {N : ℕ}
    (c : Close N l w b G g g' g₀ Z Z' Z₀ z)
    (hw : Weight l w) (hk : n+5 ≤ N)
    (hf : ∀ᶠ j in l ×ˢ 𝓝 z, Fits b G (g j.1) (Z j.1) (h j.1) j.2)
    (hf' : ∀ᶠ j in l ×ˢ 𝓝 z, Fits b G (g' j.1) (Z' j.1) (h' j.1) j.2)
    {d : Bool} (hp : Far.stereo d p = tx G (Z₀ z)) (hδ : ContinuousAt δ p) (hpos : 0 < δ p) :
    ∀ᶠ j in l ×ˢ 𝓝 p, j.2 0 = G →
      |w j.1| * jnorm n (Far.localMetric d (h' j.1) - Far.localMetric d (h j.1)) j.2 ≤ δ j.2 := by
  have hn : (n:ℕ∞ω) ≤ ∞ := WithTop.coe_le_coe.mpr le_top
  obtain ⟨a, a', a₀, r, e, e'⟩ := (c.lower (by exact_mod_cast hk)).rep hw
    (add_le_add_left hn 1) hf hf'
  rw [← hp] at r e e'
  have m := (Pair.refl (Far.contDiff_stereo d).contDiffAt.tendsCAt).pullMetric r hn
  filter_upwards [m.jet hδ hpos, e.stereo, e'.stereo] with j hj ej ej' ht
  rw [← jnorm_congr ((ej' ht).sub (ej ht))]
  exact hj

end Gate

/-! ## Passage to the far strip

Divide out the far length unit. The inputs at the gate reduce to the
`Through` conditions at some finite order. We make a collar in DN gauge
as above. The jet result gives uniform estimates on compact pieces;
applied after scaling, it also gives the weighted estimate through the
whole tail.
-/

open Gate

variable {B : Base} {s : Bool} {c : ℕ → ℝ} {u v h : ℕ → Met}
  {Z : ℕ → V 3 → V 3} {N j m : ℕ}

def normalize (c : ℕ → ℝ) (u : ℕ → Met) (n : ℕ) : Met :=
  ((c n)^2)⁻¹ • u n

structure Through (B : Base) (b : ℝ) (N : ℕ) (s : Bool) (v : ℕ → Met) : Prop where
  tends : ∀ z ∈ B.region B.mid, TendsCAt N atTop v B.gm (tx b z)
  vac : ∃ ε > 0, ∀ᶠ n in atTop, ∀ p ∈ B.slab b B.mid ε, VacAt N (v n) p
  track : ∀ z : V 3, z ≠ 0 →
    Tracks N both (weight s) (distant (fun _ => B.gm)) (distant v) (tx b z)

lemma scale_smul (R a : ℝ) (g : Met) : scale R (a • g) = a • scale R g := by
  ext1 p; rw [scale_apply, Pi.smul_apply, smul_pull, smul_comm, Pi.smul_apply, scale_apply]

lemma unit_ne (hc : Tendsto c atTop (𝓝 1)) : ∀ᶠ n in atTop, c n ≠ 0 :=
  hc.eventually (eventually_ne_nhds one_ne_zero)

lemma VacAt.smul {g : Met} (hg : VacAt N g p) {a : ℝ} (ha : 0 < a) :
    VacAt N (a • g) p :=
  ⟨hg.cd.const_smul a, hg.sliced.smul ha, by rw [Coord.ricci_smul ha.ne', hg.ricci]⟩

lemma through (hb : 0 ≤ b) (hu : Runs B b N u) (hc : Tendsto c atTop (𝓝 1))
    (ht : GateTrack B b N s c u) :
    Through B b N s (normalize c u) := by
  obtain ⟨ε, _, he, _, t, hv⟩ := hu
  have w : Tendsto (fun n => ((c n)^2)⁻¹) atTop (𝓝 1) := by
    simpa using (hc.pow 2).inv₀ (by norm_num)
  refine ⟨fun z hz => ?_, ⟨ε, he, ?_⟩, fun z hz => ?_⟩
  · have a := (tendsCAt_const w).smul (t (tx b z) ⟨period_subset he ⟨hb, le_rfl⟩, hz⟩)
    exact a.congr (.of_forall fun _ => rfl) (.of_forall fun _ => one_smul _ _)
  · filter_upwards [hv, unit_ne hc] with n hn hne
    exact fun p hp => (hn p hp).1.smul (inv_pos.mpr (sq_pos_of_ne_zero hne))
  · obtain ⟨_, he, ht⟩ := ht
    refine ((tendsCAt_const (w.comp tendsto_fst)).smul
      (ht (tx b z) ⟨by simpa using he, hz⟩)).congr ?_ (.of_forall fun _ => one_smul _ _)
    filter_upwards [(tendsto_fst.comp tendsto_fst).eventually (unit_ne hc)] with i hi
    simp only [Function.comp_apply, distant, normalize, multiple, scale_smul, Pi.smul_apply]
    change c i.1.1 ≠ 0 at hi
    rw [smul_comm, smul_sub, inv_smul_smul₀ (pow_ne_zero _ hi)]

def SeriesFit (B : Base) (b : ℝ) (v : ℕ → Met) (Z : ℕ → V 3 → V 3) (h : ℕ → Met) : Prop :=
  ∀ᶠ n in atTop, ∀ z ∈ B.region B.mid, Fits b B.G (v n) (Z n) (h n) z

lemma Base.Ok.seriesFit (hB : B.Ok b N) (hn : 2 ≤ N) :
    SeriesFit B b (fun _ => B.gm) (fun _ => B.Z) (fun _ => B.h) := by
  refine .of_forall fun _ z hz => ?_
  have ha := hz.trans hB.mid_hi
  obtain ⟨F, hf⟩ := hB.bridge ha
  exact ⟨⟨F, hf.of_le hn⟩, hB.dn (hB.mark.bij.mapsTo ha)⟩

lemma SeriesFit.core (hB : B.Ok b N) (hf : SeriesFit B b v Z h) (hz : B.A z < B.mid) :
    ∀ᶠ i in atTop ×ˢ 𝓝 z, Fits b B.G (v i.1) (Z i.1) (h i.1) i.2 := by
  filter_upwards [tendsto_fst.eventually hf,
    tendsto_snd.eventually ((hB.region_open _).eventually_mem hz)] with i hi ha
  exact hi _ ha

def resized (Z : ℕ → V 3 → V 3) (i : ℕ × ℝ) := relabel i.2 (Z i.1)
def cloths (h : ℕ → Met) (i : ℕ × ℝ) := cloth i.2 (h i.1)
lemma radius_tail (hz : z ≠ 0) : Tendsto (fun i : (ℕ × ℝ) × V 3 => rad (i.1.2 • i.2))
    (both ×ˢ 𝓝 z) atTop :=
  rad_scaled (tendsto_snd.comp tendsto_fst) tendsto_snd hz

lemma SeriesFit.tail (hB : B.Ok b N) (hf : SeriesFit B b v Z h) (hz : z ≠ 0) :
    ∀ᶠ i in both ×ˢ 𝓝 z, Fits b B.G (distant v i.1) (resized Z i.1) (cloths h i.1) i.2 := by
  filter_upwards [(tendsto_fst.comp tendsto_fst).eventually hf, tendsto_fst.eventually both_pos,
    hB.tail_lt (radius_tail hz) B.mid] with i hi hr ha
  exact (hi _ ha).scale hr

lemma LabelsFor.resized (he : B.End b N g₀) (hl : LabelsFor B N Z) (hz : z ≠ 0) :
    ∀ᶠ i in both ×ˢ 𝓝 z, Middle.resized Z i.1 i.2 = i.2 := by
  obtain ⟨a, ha⟩ := he.mark
  obtain ⟨r, ht⟩ := hl.tail
  filter_upwards [(radius_tail hz).eventually (eventually_gt_atTop a),
    (radius_tail hz).eventually (eventually_gt_atTop r),
    (tendsto_fst.comp tendsto_fst).eventually ht, tendsto_fst.eventually both_pos]
    with i hi hr h hp
  dsimp only [Function.comp_apply] at h
  rw [Middle.resized, relabel, h _ hr, ha _ hi, inv_smul_smul₀ hp.ne']

namespace Through
variable (tv : Through B b N s v) (hB : B.Ok b N) (hl : LabelsFor B N Z)
include tv hB hl

lemma core (hz : z ∈ B.region B.mid) :
    Close N atTop (fun _ => 1) b B.G (fun _ => B.gm) v B.gm (fun _ => B.Z) Z B.Z z := by
  have hr := hB.vac (p := tx b z) ⟨⟨hB.time, le_rfl⟩, hz.trans hB.mid_hi⟩
  have m := hB.mark_mid
  have t := tv.tends z hz
  refine ⟨⟨hB.pos, ⟨t.contDiffAt, hr.mono fun _ hi => hi.sliced⟩,
    m.cd hz, (m.bij.mapsTo hz).1, m.jac hz⟩,
    Pair.one t.contDiffAt.tendsCAt t, Pair.one (m.cd hz).tendsCAt (hl.tends z hz), ?_⟩
  obtain ⟨ε, he, hv⟩ := tv.vac
  have hp : tx b z ∈ B.slab b B.mid ε := ⟨period_subset he ⟨hB.time, le_rfl⟩, hz⟩
  filter_upwards [tendsto_snd.eventually hr, tendsto_fst.eventually hv,
    tendsto_snd.eventually ((hB.slab_open _ _).eventually_mem hp)] with i hi hv hp
  exact ⟨hi.sliced, (hv _ hp).sliced⟩

lemma tail (he : B.End b N g₀) (hz : z ≠ 0) :
    Close N both (weight s) b B.G (distant (fun _ => B.gm)) (distant v) g₀
      (resized (fun _ => B.Z)) (resized Z) id z := by
  have hp {ε : ℝ} (he : 0 < ε) : tx b z ∈ coneSlab b ε :=
    ⟨period_subset he ⟨hB.time, le_rfl⟩, hz⟩
  obtain ⟨ε, hε, t₀, s₀⟩ := he.limit
  have t : TendsCAt N both (distant (fun _ => B.gm)) g₀ (tx b z) :=
    (t₀ _ (hp hε)).reindex tendsto_snd
  have tr := tv.track z hz
  refine ⟨⟨hB.pos, ⟨t.contDiffAt, eventually_of_mem ((coneSlab_open _ _).mem_nhds (hp hε))
    (fun x => s₀ x)⟩, contDiffAt_id, hz, by rw [jacmat_id, Matrix.det_one]; exact one_ne_zero⟩,
    ⟨t, tr.tends (weight_ok s) t, tr⟩, ?_, ?_⟩
  · exact (Pair.refl contDiffAt_id.tendsCAt).congr
      (((hB.fixed le_rfl).resized he hz).mono fun _ hi => hi.symm)
      ((hl.resized he hz).mono fun _ hi => hi.symm) .rfl
  obtain ⟨a, ha, hv⟩ := tv.vac
  obtain ⟨r, hr, vr⟩ := he.vac
  filter_upwards [tendsto_fst.eventually both_pos, (tendsto_fst.comp tendsto_fst).eventually hv,
    hB.ev_slab tendsto_snd (hp ha) B.mid, hB.ev_slab tendsto_snd (hp hr) B.high]
    with i hi hv hp hpr
  exact ⟨sliced_scale hi (vr _ hpr).sliced, sliced_scale hi (hv _ hp).sliced⟩

end Through

def shift (R : ℝ) (p : V 4) := p + Pi.single 1 (-Real.log R)

lemma shift_zero (R : ℝ) (p : V 4) : shift R p 0 = p 0 := by simp [shift]
lemma shift_one (R : ℝ) (p : V 4) : shift R p 1 = p 1 - Real.log R := by
  simp [shift, sub_eq_add_neg]

lemma shift_ang (R : ℝ) (p : V 4) : sp (sp (shift R p)) = sp (sp p) := by
  ext i; fin_cases i <;> simp [shift, sp]

lemma jac_shift (R : ℝ) (p : V 4) : jacmat (shift R) p = 1 := by
  apply (matCL 4 4).injective
  rw [← show jacmat id p = _ from jacmat_id, matCL_jacmat, matCL_jacmat]
  exact fderiv_add_const _

lemma local_cloth {R : ℝ} (hR : 0 < R) (d : Bool) (h : Met) :
    Far.localMetric d (cloth R h) = Far.localMetric d h ∘ shift R := by
  have eqn : Static.dil R ∘ Far.stereo d = Far.stereo d ∘ shift R := by
    funext p
    simp only [Function.comp_apply, Far.stereo, Static.dil_tx, shift_zero, shift_one, shift_ang]
    rw [neg_sub, sub_eq_add_neg, Real.exp_add, Real.exp_log hR, mul_smul]
  have hf := (Far.contDiff_stereo (k := 1) d).differentiable one_ne_zero
  funext p
  have ds : DifferentiableAt ℝ (shift R) p := differentiableAt_id.add_const _
  rw [Far.localMetric, cloth, ← Coord.pullback_comp (dil_diff _ _) (hf p), eqn,
    Coord.pullback_comp (hf _) ds, Coord.pullback, jac_shift, pull_one]; rfl

lemma massWeight_exp {R : ℝ} (hR : 0 < R) :
    massWeight s R = Real.exp (Far.rate s * Real.log R / 2) := by
  have t : √R = Real.exp (Real.log R / 2) := by
    rw [← Real.exp_log (Real.sqrt_pos.2 hR), Real.log_sqrt hR.le]
  cases s
  · simpa [massWeight, Far.rate] using t
  · change R * √R = Real.exp (3 * Real.log R / 2)
    rw [show 3 * Real.log R / 2 = Real.log R + Real.log R / 2 by ring, Real.exp_add,
      Real.exp_log hR, t]

lemma shift_wt {R : ℝ} (hR : 0 < R) :
    Far.wt s (shift R p 1) = Far.wt s (p 1) / massWeight s R := by
  rw [shift_one, Far.wt, mul_sub, sub_div, Real.exp_sub, ← massWeight_exp hR, Far.wt]

def Bound (B : Base) (j : ℕ) (s : Bool) (δ : ℝ) (d : Bool) (h : Met) (p : V 4) : Prop :=
  p 0 = B.G →
    jnorm j (Far.localMetric d h - Far.localMetric d B.h) p ≤ δ * Far.wt s (p 1)

def band (G a t : ℝ) : Set (V 4) :=
  {p | p 0 = G ∧ p 1 ∈ Icc a t ∧ ‖sp (sp p)‖ ≤ 8}

lemma band_compact (G a t : ℝ) : IsCompact (band G a t) := by
  apply compact_tx (u := {G}) (S := {z | z 0 ∈ Icc a t ∧ ‖sp z‖ ≤ 8}) isCompact_singleton
  have hc := (isCompact_Icc (a := a) (b := t)).prod (isCompact_closedBall (0:V 2) 8)
  convert hc.image (continuous_fst.tx continuous_snd) using 1
  ext z; constructor
  · rintro ⟨hz, hn⟩; exact ⟨(z 0, sp z), ⟨hz, by simpa using hn⟩, tx_sp z⟩
  · rintro ⟨⟨t, x⟩, ⟨ht, hx⟩, rfl⟩; exact ⟨ht, by rw [sp_tx]; simpa using hx⟩

lemma err_cont (δ : ℝ) (s : Bool) : Continuous (fun p : V 4 => δ * Far.wt s (p 1)) :=
  continuous_const.mul (((continuous_const.mul (continuous_apply _)).div_const _).rexp)

lemma far_eq (d : Bool) (hp : p 0 = B.G) :
    Far.stereo d p = tx B.G (sp (Far.stereo d p)) := by
  rw [← hp]; exact (tx_sp _).symm

namespace Through
variable [Eikonal.API] {δ T : ℝ}
variable (tv : Through B b N s v) (hB : B.Ok b N) (he : B.End b N g₀)
  (hl : LabelsFor B N Z) (hf : SeriesFit B b v Z h)
  (hk : j + 5 ≤ N) (hd : 0 < δ)
include tv hB hl hf hk hd

lemma core_jet (d : Bool) (hp : p 0 = B.G) (ht : p 1 < B.mid) :
    ∀ᶠ i in atTop ×ˢ 𝓝 p, Bound B j s δ d (h i.1) i.2 := by
  obtain ⟨z, hz, eqn⟩ := hB.mark_mid.bij.surjOn
    ⟨Far.sp_stereo_ne_zero d p, by rwa [← t_eq_L, Far.t_stereo]⟩
  have ev := (tv.core hB hl hz).jet (h := fun _ => B.h) weight_one hk
    ((hB.seriesFit (by omega)).core hB hz) (hf.core hB hz)
    (show Far.stereo d p = _ by rw [eqn]; exact far_eq d hp)
    (err_cont δ s).continuousAt (mul_pos hd (Real.exp_pos _))
  simpa only [Bound, abs_one, one_mul] using ev

include he

lemma tail_jet (d : Bool) (hp : p 0 = B.G) :
    ∀ᶠ i in both ×ˢ 𝓝 p, Bound B j s δ d (h i.1.1) (shift i.1.2 i.2) := by
  have hz := Far.sp_stereo_ne_zero d p
  have ev := (tv.tail hB hl he hz).jet (weight_ok _) hk
    ((hB.seriesFit (by omega)).tail hB hz) (hf.tail hB hz)
    (far_eq d hp)
    (err_cont δ s).continuousAt (mul_pos hd (Real.exp_pos _))
  filter_upwards [tendsto_fst.eventually both_pos, ev] with i hr hi
  intro ht
  rw [shift_zero] at ht
  specialize hi ht
  have pos : 0 < massWeight s i.1.2 := by rw [massWeight_exp hr]; exact Real.exp_pos _
  rw [weight, abs_of_pos pos, cloths, cloths, local_cloth hr, local_cloth hr] at hi
  rw [shift_wt hr, ← mul_div_assoc, le_div_iff₀ pos, mul_comm, shift, ← jnorm_comp_add_right]
  exact hi

lemma jets (hT : T < B.mid) :
    ∀ᶠ n in atTop, ∀ d p, p 1 < T → ‖sp (sp p)‖ < 8 → Bound B j s δ d (h n) p := by
  refine eventually_all.mpr fun d => ?_
  have tail : ∀ᶠ i in both, ∀ p ∈ band B.G 0 0, Bound B j s δ d (h i.1) (shift i.2 p) :=
    (band_compact ..).eventually_all fun p hp => tail_jet tv hB he hl hf hk hd d hp.1
  obtain ⟨_, ev, _, hr, go⟩ := eventually_prod_iff.mp tail
  obtain ⟨L, hL⟩ := eventually_atTop.1 (Real.tendsto_exp_atTop.eventually hr)
  have core : ∀ᶠ n in atTop, ∀ p ∈ band B.G (-L) T, Bound B j s δ d (h n) p :=
    (band_compact ..).eventually_all fun p hp =>
      core_jet tv hB hl hf hk hd d hp.1 (hp.2.1.2.trans_lt hT)
  filter_upwards [ev, core] with n hn hc p ht ang hp
  rcases le_total (-L) (p 1) with ha|ha
  · exact hc p ⟨hp, ⟨ha, ht.le⟩, ang.le⟩ hp
  let q := shift (Real.exp (p 1)) p
  have hq : q ∈ band B.G 0 0 := by
    simp only [q, band, mem_ofPred, shift_zero, shift_one, shift_ang, Real.log_exp, sub_self]
    exact ⟨hp, ⟨le_rfl, le_rfl⟩, ang.le⟩
  have t := go hn (hL (-(p 1)) (by simpa using neg_le_neg ha)) q hq
  have e : shift (Real.exp (-(p 1))) q = p := by
    simp [shift, q, add_assoc, ← Pi.single_add]
  rw [e] at t; exact t hp

end Through

abbrev Transition := OpenPartialHomeomorph (V 4) (V 4)

lemma strip_mono {h : Met} (hp : Far.StripVac m h p) (hj : j ≤ m) :
    Far.StripVac j h p :=
  ⟨hp.cd.of_le (by exact_mod_cast hj), hp.dn, hp.vacuum⟩
private lemma ev_choice {α : Type} [Nonempty α] {P : ι → α → Prop}
    (h : ∀ᶠ i in l, ∃ x, P i x) :
    ∃ x : ι → α, ∀ᶠ i in l, P i (x i) :=
  ⟨fun i => Classical.epsilon (P i), h.mono fun _ hi => Classical.epsilon_spec hi⟩

structure FitsGate (B : Base) (b : ℝ) (m : ℕ) (v : Met) (Z : V 3 → V 3)
    (h : Met) (F : Transition) : Prop where
  bij : BijOn Z (B.region B.mid) (outside B.mid)
  works : ∀ z ∈ B.region B.mid,
    tx b z ∈ F.source ∧ BridgeAt m b B.G Z v (Far.phys h) F z ∧
    Far.StripVac m h (tx B.G (Z z))

lemma Through.collar [Eikonal.API] [CurvatureAPI]
    (tv : Through B b N s v) (hB : B.Ok b N) (hl : LabelsFor B N Z)
    (hm : 2 ≤ m) (hn : m+2 ≤ N) :
    ∃ h : ℕ → Met, ∃ F : ℕ → Transition,
      ∀ᶠ n in atTop, FitsGate B b m (v n) (Z n) (h n) (F n) := by
  let : Nonempty Transition := ⟨OpenPartialHomeomorph.refl _⟩
  suffices ∀ᶠ n in atTop, ∃ p : Met × Transition, FitsGate B b m (v n) (Z n) p.1 p.2 by
    obtain ⟨p, e⟩ := ev_choice this
    exact ⟨_, _, e⟩
  have hmn : (m:ℕ∞ω)+1+1 ≤ N := by exact_mod_cast hn
  obtain ⟨ε, he, hv⟩ := tv.vac
  filter_upwards [hv, hl.mark] with n hn hl
  have a z (hz : z ∈ B.region B.mid) : ∀ᶠ p in 𝓝 (tx b z), VacAt N (v n) p :=
    eventually_of_mem ((hB.slab_open _ _).mem_nhds ⟨period_subset he ⟨hB.time, le_rfl⟩, hz⟩)
      (fun p => hn p)
  have seed z (hz : z ∈ B.region B.mid) : Seed N b B.G (v n) (Z n) z :=
    ⟨hB.pos, ⟨(a z hz).self_of_nhds.cd, (a z hz).mono fun _ hx => hx.sliced⟩,
      hl.cd hz, (hl.bij.mapsTo hz).1, hl.jac hz⟩
  obtain ⟨h, F, o⟩ := Gate.collar (hB.region_open _) hl.bij.injOn hm
    (fun z hz => (seed z hz).lower hmn) (fun z hz => (a z hz).mono fun _ hx => hx.ricci)
  exact ⟨(h, F), hl.bij, o⟩

lemma Through.gate [Eikonal.API] {T δ : ℝ} {F : ℕ → Transition}
    (tv : Through B b N s v) (hB : B.Ok b N) (he : B.End b N g₀) (hl : LabelsFor B N Z)
    (hf : ∀ᶠ n in atTop, FitsGate B b m (v n) (Z n) (h n) (F n))
    (hm : 2 ≤ m) (hj : j ≤ m) (hk : j+5 ≤ N) (hd : 0 < δ) (hT : T < B.mid) :
    ∀ᶠ n in atTop, Far.GateInput j s B.h (h n) B.G T δ := by
  have sf : SeriesFit B b v Z h :=
    hf.mono fun n hn z hz => ⟨⟨F n, (hn.works z hz).2.1.of_le hm⟩, (hn.works z hz).2.2.dn⟩
  filter_upwards [hf, tv.jets hB he hl sf hk hd hT] with n hn hjt
  refine ⟨fun p hp ht hlt => ?_, fun d p ht hlt a => hjt d p hlt a ht⟩
  obtain ⟨z, hz, eqn⟩ := hn.bij.surjOn ⟨hp, hlt.trans hT⟩
  rw [← tx_sp p, ht, ← eqn]
  exact strip_mono (hn.works z hz).2.2 hj

private lemma shrink {P : ℕ → ℝ → Prop}
    (h : ∀ δ : ℝ, 0 < δ → ∀ᶠ n in atTop, P n δ) :
    ∃ ε, Tendsto ε atTop (𝓝 0) ∧ ∀ᶠ n in atTop, 0 < ε n ∧ P n (ε n) := by
  let S := fun n => {x : ℝ | 0 < x ∧ P n x}
  have ev : ∀ᶠ n in atTop, ∃ x ∈ S n, x < sInf (S n) + 1/(n+1 : ℝ) :=
    (h 1 zero_lt_one).mono fun n hn =>
      exists_lt_of_csInf_lt (s := S n) ⟨1, zero_lt_one, hn⟩ (lt_add_of_pos_right _ (by positivity))
  obtain ⟨ε, he⟩ := ev_choice ev
  refine ⟨ε, tendsto_order.2 ⟨fun _ ha => he.mono fun _ hn => ha.trans hn.1.1, fun a ha => ?_⟩,
    he.mono fun _ hn => hn.1⟩
  filter_upwards [he, h _ (half_pos ha), tendsto_one_div_add_atTop_nhds_zero_nat.eventually
    (gt_mem_nhds (half_pos ha))] with n en pn bn
  have hj : sInf (S n) ≤ a/2 := csInf_le ⟨0, fun _ hx => hx.1.le⟩ ⟨half_pos ha, pn⟩
  exact en.2.trans ((add_lt_add_of_le_of_lt hj bn).trans_eq (add_halves _))

variable {o : ℕ}

lemma FitsGate.joins {v u h h' : Met} {Z : V 3 → V 3} {F : Transition} {ε C c : ℝ}
    (f : FitsGate B b m v Z h F) (ho : o ≤ m)
    (r : Far.FarOutput o s B.h h h' B.G B.low ε C)
    (e : u = c^2 • v) :
    Joins B b o B.low u Z F (c^2 • Far.phys h') := by
  intro z hz hl
  obtain ⟨hp, b, _⟩ := f.works z hz
  have a := r.agree (tx B.G (Z z)) (f.bij.mapsTo hz).1 rfl hl
  rw [← b.gate.self_of_nhds] at a
  refine ⟨hp, { b.of_le ho with metric := ?_ }⟩
  filter_upwards [b.cd.continuousAt.eventually a, b.metric] with p eqn g
  rw [e, Pi.smul_apply, g, Coord.pullback, Coord.pullback, Pi.smul_apply,
    Far.phys, Far.phys, eqn, ← smul_pull]

private lemma reset_gate {h h' : Met} {ε C : ℝ}
    (r : Far.FarOutput o s B.h h h' B.G B.low ε C) :
    Far.FarOutput o s B.h h' h' B.G B.low ε C :=
  { r with agree := fun _ _ _ _ => .rfl }

open Far in
theorem reach_gate [Eikonal.API] [CurvatureAPI]
    (ho : 2 ≤ o) (hn : max j o + 5 ≤ N)
    (hB : B.Ok b N) (he : B.End b N g₀) (hf : B.Accepts j o)
    (hu : Runs B b N u) (hc : Tendsto c atTop (𝓝 1))
    (ht : GateTrack B b N s c u) (hl : LabelsFor B N Z) :
    ∃ h : ℕ → Met, ∃ F : ℕ → Transition,
      (∀ δ : ℝ, 0 < δ → ∀ᶠ n in atTop, GateInput o s B.h (h n) B.G B.low δ) ∧
      Reaches B o s h ∧ ∀ᶠ n in atTop,
        Joins B b o B.low (u n) (Z n) (F n) (c n ^ 2 • Far.phys (h n)) := by
  have tv := through hB.time hu hc ht
  have hm : 2 ≤ max j o := by omega
  obtain ⟨a, F, ev⟩ := tv.collar hB hl hm (by omega)
  obtain ⟨T, T₁, T₂⟩ := exists_between hB.low_mid
  obtain ⟨_, ht, f⟩ := hf
  obtain ⟨C, hC, solve⟩ := f.solve s ((T₂.trans hB.mid_hi).le.trans ht) T₁
  let P := fun n ε h => Far.FarOutput o s B.h (a n) h B.G B.low ε C
  have make ε (hp : 0 < ε) : ∀ᶠ n in atTop, ∃ h, P n ε h := by
    obtain ⟨δ, hd, go⟩ := solve ε hp
    exact (tv.gate hB he hl ev hm (le_max_left ..) (by omega) hd T₂).mono fun _ => go _
  obtain ⟨ε, te, ee⟩ := shrink make
  obtain ⟨h, eh⟩ := ev_choice (ee.mono fun _ hx => hx.2)
  refine ⟨h, F, ?_, ⟨C, hC, ε, te, (ee.and eh).mono fun _ hx => ⟨hx.1.1, reset_gate hx.2⟩⟩, ?_⟩
  · intro δ hd
    filter_upwards [eh, tv.gate hB he hl ev hm (le_max_right ..) (by omega) hd hB.low_mid]
      with n out gate
    refine ⟨fun p hp ht hl =>
      strip_mono (out.vac p hp (ht.symm ▸ show B.G ∈ Ioc 0 B.G from ⟨hB.pos, le_rfl⟩) hl)
        (by omega), ?_⟩
    intro d p ht hl ha
    have ag := out.agree _ (sp_stereo_ne_zero d p) ht ((t_stereo ..).trans_lt hl)
    have loc : localMetric d (h n) =ᶠ[𝓝 p] localMetric d (a n) := by
      filter_upwards [(contDiff_stereo (k := 1) d).continuous.continuousAt.eventually ag]
        with q h
      rw [localMetric, localMetric, Coord.pullback, Coord.pullback, h]
    rw [jnorm_congr (loc.sub (EventuallyEq.refl ..))]
    exact gate.error d p ht hl ha
  filter_upwards [ev, eh, unit_ne hc] with n en hn cn
  exact en.joins (le_max_right ..) hn (smul_inv_smul₀ (pow_ne_zero _ cn) _).symm

theorem reach [Eikonal.API] [CurvatureAPI]
    (ho : 2 ≤ o) (hn : max j o + 5 ≤ N)
    (hB : B.Ok b N) (he : B.End b N g₀) (hf : B.Accepts j o)
    (hu : Runs B b N u) (hc : Tendsto c atTop (𝓝 1))
    (ht : GateTrack B b N s c u) (hl : LabelsFor B N Z) :
    ∃ h : ℕ → Met, ∃ F : ℕ → Transition,
      Reaches B o s h ∧ ∀ᶠ n in atTop,
        Joins B b o B.low (u n) (Z n) (F n) (c n ^ 2 • Far.phys (h n)) := by
  obtain ⟨_, _, _, a⟩ := reach_gate ho hn hB he hf hu hc ht hl
  exact ⟨_, _, a⟩

/-! ## Wide data -/

open PDE PDE.Ein

theorem wideAPI [Eikonal.API] [Ein.Evolution] [CauchyAPI] [Reduction] [CurvatureAPI] [SecondAPI] :
    WideAPI where
  solve {B b j k g₀ d} hk hB he hf hd ht := by
    let N := max j k + 5
    have hn : N ≤ j + k + 500 := by unfold N; omega
    have h := hB.of_le hn (by unfold N; omega)
    have cmp := wide_comparison (by omega) hB he ht
    obtain ⟨u, r, tr, t⟩ := cmp.solve (k := N) (by unfold N; omega)
      (by unfold N; omega) hB he hd
    obtain ⟨g, F, a, e⟩ := reach (by omega) le_rfl h (he.of_le hn) hf r
      tendsto_const_nhds t (h.fixed le_rfl)
    exact ⟨u, g, F, r.of_le (by unfold N; omega), tr, a, by simpa using e⟩

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.Middle.wideAPI

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Middle
