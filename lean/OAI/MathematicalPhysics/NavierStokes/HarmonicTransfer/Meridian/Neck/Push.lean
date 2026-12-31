module

public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Meridian.Neck.Patch
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Meridian.Avg.Realize
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Meridian.Neck.VariationsAlongEffectiveFlow

/-!
# Installing the driver; push and pull

Given our polynomial target (with its slack) and a successful averaging,
the cut-off effective field is a driver as in `Orbit`: we have room for
averaging errors in the static tests. We account for the averaging change
of coordinates in transferring our flow estimates to physical endpoints.

Main estimates: `Launch.push_jet` (higher variations), `push_up` (variation
from a circle tangent when landing at a tiny radius), and `jet_pull`,
`stable` (stability around a regular endpoint: the radius isn't tiny).
-/

open OAI.Analysis.AsymptoticField.StandardScale OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section
namespace HarmonicTransfer.Meridian.Neck
open Analysis.AsymptoticField Set Dynamics
open scoped FastNormed FastCol FastAv

variable [Scale]

open Function Filter
open scoped Topology

variable {b : ℕ}

/-- Effective field tested and ready for use. -/
structure Launch (p : Avg.Program b) (N : 𝓡) (m : PolyB b 𝓡) (r : 𝓡) (K : State → 𝓡) :
    Prop extends Avg.Works p N 1 (fun _ => m), Driver r K where
  fast : N⁻¹ ≺ₐ 1
  drift {x} : Zone x → ∀ t, p.drift t x = wind K (t, x)

namespace Install

variable {p : Avg.Program b} {q : State} {x : Plane}

variable {N r : 𝓡} {m : PolyB b 𝓡} (h : Avg.Works p N 1 (fun _ => m))
include h

lemma error (hx : Zone x) (t) :
    Limited (N ^ 2 * (stream p (t, x) - m.eval x)) ∧
    ∀ v, Limited v →
      Limited (N ^ 2 * (dirDerivWithin univ (0, v) (stream p)
        (t, x) - dirDerivWithin univ v m.eval x)) := by
  have hk : VJet .arch {d | Limited d} (fun y => N ^ 2 * (stream p (t, y) - m.eval y)) x 1 := by
    have he := (h.error_eff (t, x) hx.lim).comp_map (AvMapAt.prod (.const t) .id)
    refine he.vjet.congr ?_
    filter_upwards [near_fold hx.bound] with y hy
    rw [stream, hy]
    rfl
  refine ⟨hk.eval, fun v hv => ?_⟩
  have hr := (fuel h).reg.regAt (x := (t, x)) univ_mem
  rw [← hr.dirDerivWithin_right]
  have ha : RegularAt (fun y => stream p (t, y)) x := hr.comp (.prod (.const t) .id)
  have hb : RegularAt m.eval x := by unfold PolyB.eval Bin.eval; fun_prop
  have hd := (hk.cd hv).eval
  rw [(ha.sub hb).cdr.dirDerivWithin_const_mul, ha.cdr.dirDerivWithin_sub hb.cdr] at hd
  exact hd

omit h in
private lemma improve {x : Plane} {u v w : 𝓡} {n : ℕ} (hr : Radius r)
    (hn : clogN ^ 5 ≼ₐ N ^ 6)
    (h₁ : Limited (N ^ 2 * (u - v))) (h₂ : |v - w| ≤ r / 2 * tol n x) :
    |u - w| ≤ r * tol n x := by
  have hv : u - v ≺ₐ χ ^ 9 := by unfold χ; actrop [h₁, hn]
  have ht : χ ^ 9 ≤ tol n x :=
    le_add_of_nonneg_left (mul_nonneg (pow_nonneg (ρ_nn x) _) (cmag_nonneg _))
  have he : |u - v| ≤ r / 2 * tol n x := by
    ctrop [hv, hr.fat, mul_pos (half_pos hr.pos) (tol_pos n x), ht, pow_pos χpos 9]
  refine (abs_sub_le ..).trans ((add_le_add he h₂).trans ?_)
  rw [← add_mul, add_halves]

lemma close (hr : Radius r) (hn : clogN ^ 5 ≼ₐ N ^ 6)
    (hx : Zone x) (hs : Patch.Slack r m.eval x) (t) :
    Close r x (sample (stream p) (t, x)) := by
  obtain ⟨e, d⟩ := error h hx t
  exact ⟨improve hr hn e hs.1, improve hr hn (d _ (by actrop)) hs.2.1,
    improve hr hn (d _ (by actrop)) hs.2.2⟩

lemma dt_sub :
    dt (fun q => stream p q - stream p (0, q.2)) = dt (stream p) := by
  funext w
  have ha := (fuel h).reg.regAt (x := w) univ_mem
  have hb := (fuel h).reg.regAt (x := (0, w.2)) univ_mem
  have hi : HasRegularDerivAlongAt w (1, 0) (fun q => stream p (0, q.2)) 0 := by
    have hd : HasRegularDerivAlongAt w (1, 0) (fun q => ((0 : 𝓡), q.2)) 0 :=
      HasRegularDerivAlongAt.prod (HasRegularDerivAlongAt.const _) HasRegularDerivAlongAt.id.snd
    exact (hd.after (stream p) hb).of_eq (dirDerivWithin_zero_dir ..)
  unfold dt
  chain_cd [ha]
  simp

lemma tiny_all (hx : Zone q.2) (ds) (hs : ∀ d ∈ ds, Limited d) :
    cds univ ds (dt (stream p)) q ≺ₚ 1 := by
  have he : (fun z => stream p z - stream p (0, z.2)) =ᶠ[𝓝 q]
      fun z => p.eff z.1 z.2 - p.eff 0 z.2 := by
    filter_upwards [continuous_snd.continuousAt.eventually (near_fold hx.bound)] with z hz
    simp [stream, hz]
  have hm := h.autonomous (fun _ => rfl) q hx.lim (ds ++ [(1, 0)]) (by
    intro d hd
    rcases List.mem_append.mp hd with hd | hd
    · exact hs d hd
    · rw [List.mem_singleton.mp hd]; actrop)
  rw [← cds_congr_nhds he, cds_append, cds_singleton] at hm
  rwa [← dt_sub h]

lemma launch
    (hr : Radius r) (hn : clogN ^ 5 ≼ₐ N ^ 6)
    (hs : ∀ x, Zone x → Patch.Slack r m.eval x) :
    Launch p N m r (stream p) where
  toWorks := h
  toEngine := (fuel h).engine
  radius := hr
  fast := by ctrop [hn]
  drift hx := Dynamics.drift h hx.bound
  close t hx := close h hr hn hx.1 (hs _ hx.1) t
  tiny hx :=
    ⟨tiny_all h hx.1 [] (by simp),
     tiny_all h hx.1 [(0, 1, 0)] (List.forall_mem_singleton.mpr (by actrop)),
     tiny_all h hx.1 [(0, 0, 1)] (List.forall_mem_singleton.mpr (by actrop))⟩

end Install

/-!
## Push and pull

Forward and inverse of the whole effective-to-physical map from time
zero. Stability of pull, even on tangent data, near a regular endpoint.
-/

open Long (clock run)
open Long.Transit (clock₀)

local notation "ballP" => VScale.poly.ball

def push (p : Avg.Program b) (K : State → 𝓡) (t : 𝓡) (x : Plane) :=
  p.F t (move K 0 t x)
def pull (p : Avg.Program b) (K : State → 𝓡) (t : 𝓡) (y : Plane) :=
  move K t 0 (p.G t y)

/-- Combined action on position and tangent. -/
def prolong (f : Plane → Plane) (w : Plane × Plane) : Plane × Plane :=
  (f w.1, cdir f w)

private lemma reg_prolong {s} {f : Plane → Plane} (hs : IsOpen s) (hf : RegularOn f s) :
    RegularOn (prolong f) (s ×ˢ univ) :=
  (hf.comp RegularOn.id.fst (fun _ h => h.1)).prod (hf.cdir hs)

private lemma jet_prolong {f : Plane → Plane} {w : Plane × Plane}
    (hf : VJet .poly (ballP 1) f w.1 1) (hw : cmag w.2 ≼ₚ 1) :
    VJet .poly (ballP 1) (prolong f) w 1 := by
  have h := hf.offset.tangent hw
  have g := hf.comp (P := ballP 1 ×ˢ ballP 1) (x := w)
    (positiveOrderJetBound_fst (VScale.poly.czero _) (fun _ h => h.1))
  exact (g.prod h).mono_set fun z hi =>
    (VScale.pair (v := .poly) (p := z) (A := 1)).mp hi

section

variable {X X₀ : Type} [NormedAddCommGroup X] [NormedSpace 𝓡 X]
  [Model X (fun _ => X₀)] [NormedAddCommGroup X₀] [NormedSpace ℝ X₀]
  [ModelNorm X (fun _ => X₀)]

lemma derivative_bound {f : X → X} {x : X}
    (hf : VJet .poly (ballP 1) f x 1) (v : X) :
    cmag (dirDerivWithin univ v f x) ≼ₚ cmag v := by
  have hs : VSpan .poly (ballP 1) (cmag v) v :=
    VSpan.of_unit (VScale.poly.refl _) fun _ h => VScale.poly.of_le (cmag_nonneg _) h
  have he : cmag (dirDerivWithin univ v f x) ≼ₚ cmag v * 1 := (hf.offset.dirDerivWithin_span hs).eval
  rwa [mul_one] at he

/-- Poly control, conditional on infinitesimal change, bootstraps. -/
private lemma propagate [FiniteDimensional ℝ X₀] {f : X → X} {x v : X} {S : Set X}
    (hf : NearlyInternalOn f S)
    (h : ∀ z, cmag z ≺ₚ 1 →
      x + z ∈ S ∧ (f (x + z) ≈ₛ f x → VJet .poly (ballP 1) f (x + z) 1))
    (hv : cmag v ≺ₚ 1) : cmag (f (x + v) - f x) ≼ₚ cmag v := by
  -- On the segment, can't even hit size χ, since by MVT we're tiny until a hit.
  let l (t : 𝓡) := x + t • v
  have e : l 0 = x := by simp [l]
  have sm t (ht : t ∈ Icc (0 : 𝓡) 1) : cmag (t • v) ≺ₚ 1 := by
    actrop [hv, ht.1, ht.2]
  have dl t : HasDerivAt l v t := by
    simpa only [one_smul] using! ((hasDerivAt_id t).smul_const v).const_add x
  have ni : NearlyInternalOn (fun t => f (l t)) (Icc 0 1) :=
    hf.comp (by unfold l; fun_prop) fun t ht => (h _ (sm t ht)).1
  have tiny {t} (ht : t ∈ Icc (0 : 𝓡) 1)
      (cap : ∀ u ∈ Icc 0 t, cmag (f (l u) - f x) ≤ χ) :
      cmag (f (l t) - f x) ≼ₚ cmag v := by
    have sub : uIcc 0 t ⊆ Icc 0 1 :=
      ordConnected_Icc.uIcc_subset (left_mem_Icc.mpr zero_le_one) ht
    rw [← uIcc_of_le ht.1] at cap
    have hj {u} (hu : u ∈ uIcc 0 t) : VJet .poly (ballP 1) f (l u) 1 :=
      (h _ (sm u (sub hu))).2 (show f (l u) ≈ₛ f x by actrop [χinf, cap u hu])
    obtain ⟨u, hu, hm⟩ := NearlyInternalOn.exists_cmag_sub_le (ni.mono sub)
      fun u hu => (hasDerivAt_dirDerivWithin_comp (hj hu).reg.diff (dl u)).hasDerivWithinAt
    rw [e, sub_zero] at hm
    actrop [hm, derivative_bound (hj hu) v, ht.1, ht.2]
  rw [← show l 1 = x + v by simp [l]]
  apply tiny (right_mem_Icc.mpr zero_le_one)
  intro t ht
  by_contra! bad
  obtain ⟨u, hu, eq, cap⟩ := hit_up ht.1
    ((ni_cmag.after (ni.sub (.const (f x)))).mono (Icc_subset_Icc le_rfl ht.2))
    (by rw [e, sub_self, cmag_zero]; exact χpos.le) bad.le
  ctrop (mode := polylog) [tiny ⟨hu.1, hu.2.trans ht.2⟩ cap, eq, hv, χpoly]
end

variable {r N t s : 𝓡} {x y u : Plane}

lemma round_of_near (hr : Radius r) (h : x ≈ₛ roundShort r s) :
    Round r x (circ (-s)) := by
  unfold roundShort at h
  exact ⟨rsq_circ _, by actrop [h, hr.fat]⟩

namespace Launch
variable {p : Avg.Program b} {m : PolyB b 𝓡} {K : State → 𝓡}
variable (L : Launch p N m r K)
include L

lemma reg_push :
    RegularOn (Function.uncurry (push p K)) (clock ×ˢ {x | Limited x}) :=
  L.reg_F.comp (RegularOn.id.fst.prod
    ((L.reg_move_joint clock₀).mono (prod_mono Subset.rfl (subset_univ _))))
    fun _ h => L.lim_move clock₀ h.1 h.2

lemma reg_pull (ht : t ∈ clock) : RegularOn (pull p K t) {x | Limited x} :=
  (L.regular_move ht clock₀).after
    (L.reg_G.comp (f := fun x => (t, x)) (by fun_prop) fun _ h => h)

lemma lim_push (ht : t ∈ clock) (hx : Limited x) : Limited (push p K t x) :=
  L.limited_F _ _ (L.lim_move clock₀ ht hx)

lemma pull_push (ht : t ∈ clock) (hx : Limited x) :
    pull p K t (push p K t x) = x := by
  rw [pull, push, L.left_inv _ _ (L.lim_move clock₀ ht hx), L.back_move clock₀ ht]

lemma push_pull (ht : t ∈ clock) (hy : Limited y) :
    push p K t (pull p K t y) = y := by
  rw [push, pull, L.back_move ht clock₀, L.right_inv _ _ hy]

/-- Pull a regular endpoint back to its start. If this lies near the circle, then
all derivatives of pull at the endpoint are at most poly. -/
lemma jet_pull (ht : t ∈ run) (hy : Limited y) (hp : 1 ≼ₚ y.1)
    (hx : Round r (pull p K t y) u) :
    VJet .poly (ballP 1) (pull p K t) y 1 := by
  have e : move K 0 t (pull p K t y) = p.G t y := L.back_move ht.1 clock₀ _
  have ha : 1 ≼ₚ (p.G t y).1 := by
    have h := L.F_hi L.fast t (L.limited_G t y hy)
    rw [L.right_inv _ _ hy] at h
    ctrop [hp, h]
  have j := (L.voyage hx).move_inverse ht (by rw [e]; exact ha)
  rw [e] at j
  have g := (L.av_G L.fast t hy).jetNorm_ball .poly
  exact (CJetMap.vjet j (show cmag (pull p K t y) ≼ₚ 1 by actrop [hx.limited L.radius])).comp g.map

lemma reg_pull_tan (ht : t ∈ clock) :
    RegularOn (prolong (pull p K t)) ({x | Limited x} ×ˢ univ) :=
  reg_prolong aopen_limited.isOpen (L.reg_pull ht)

/-- Stability near the chosen regular endpoint. -/
lemma stable (ht : t ∈ run) {v w : Plane × Plane}
    (hv : Limited v.1) (hp : 1 ≼ₚ v.1.1) (hd : cmag v.2 ≼ₚ 1)
    (hx : pull p K t v.1 ≈ₛ roundShort r s)
    (htiny : cmag w ≺ₚ 1) :
    cmag (prolong (pull p K t) (v + w) - prolong (pull p K t) v) ≼ₚ cmag w := by
  refine propagate (L.reg_pull_tan ht.1).ni ?_ htiny
  intro z hz
  have hl : Limited (v + z).1 := by rw [Prod.fst_add]; actrop [hv, hz]
  have hp' : 1 ≼ₚ (v + z).1.1 := by
    have hs : cmag z.1.1 ≺ₚ 1 := by actrop [hz]
    simp only [Prod.fst_add]; actrop [hp, hs]
  refine ⟨⟨hl, trivial⟩, fun hy => jet_prolong
    (L.jet_pull ht hl hp' (round_of_near L.radius ((anear_prod.mp hy).1.trans hx)))
    (by rw [Prod.snd_add]; actrop [hd, hz])⟩

lemma stable_pull (ht : t ∈ run) (hx : Limited x) (hp : 1 ≼ₚ x.1)
    (h : pull p K t x ≈ₛ roundShort r s) (htiny : cmag (y - x) ≺ₚ 1) :
    cmag (pull p K t y - pull p K t x) ≼ₚ cmag (y - x) := by
  have hh := L.stable ht (v := (x, 0)) (w := (y - x, 0)) hx hp (by simp; actrop) h
    (by actrop [htiny])
  rw [Prod.mk_add_mk, add_sub_cancel, add_zero] at hh
  show cmag (prolong (pull p K t) (y, 0) - prolong (pull p K t) (x, 0)).1 ≼ₚ cmag (y - x)
  actrop [hh]

/-! ## Forward geometry -/

lemma pushAt (ht : t ∈ clock) (hx : Limited x) : RegularAt (push p K t) x :=
  (L.av_F L.fast t (L.lim_move clock₀ ht hx)).reg.comp
    ((L.regular_move clock₀ ht).regAt univ_mem)

lemma pullAt (ht : t ∈ clock) (hx : Limited x) : RegularAt (pull p K t) x :=
  (L.reg_pull ht).regAt (aopen_limited.isOpen.mem_nhds hx)

lemma lo (ht : t ∈ clock) (hx : Limited x) : (move K 0 t x).1 ≼ₐ (push p K t x).1 :=
  L.F_lo L.fast t (L.lim_move clock₀ ht hx)

lemma hi (ht : t ∈ clock) (hx : Limited x) : (push p K t x).1 ≼ₐ (move K 0 t x).1 :=
  L.F_hi L.fast t (L.lim_move clock₀ ht hx)

lemma push_pos (ht : t ∈ clock) (hx : Round r x u) : 0 < (push p K t x).1 :=
  L.F_pos L.fast t ((L.voyage hx).lim ht) ((L.voyage hx).pos ht)

private lemma move_end (ht : t ∈ run) (hx : Round r x u) :
    let A := (push p K t x).1
    PositiveOrderJetBound (ballP A) (move K 0 t) x (frame (move K 0 t x) A) := by
  simpa only [move_same] using Passage.move_frame ((L.voyage hx).passage ht)
    (L.push_pos ht.1 hx) (by ctrop [L.hi ht.1 (hx.limited L.radius)]) right_mem_uIcc

/-- Estimates on the physical endpoint. First coordinate gains the factor `A`. -/
lemma push_jet (ht : t ∈ run) (hx : Round r x u) :
    let A := (push p K t x).1
    VJet .poly (ballP A) (push p K t) x 1 ∧
    VJet .poly (ballP A) (fun y => (push p K t y).1) x A := by
  intro A
  have hl := hx.limited L.radius
  have hm := L.lim_move clock₀ ht.1 hl
  have j := L.move_end ht hx
  have j1 := j.mono (frame_one hm (by ctrop [L.hi ht.1 hl]))
  have ja : VJet .poly (ballP A) (fun y => (move K 0 t y).1) x A :=
    CJetMap.vjet (j.fst_set (Q := ballP A) (fun _ h => h.1))
      (show cmag (move K 0 t x).1 ≼ₚ A by actrop [L.lo ht.1 hl])
  refine ⟨((L.av_F L.fast t hm).jetNorm_ball .poly).comp j1, ?_⟩
  have h := ja.mul (((L.av_scale L.fast t hm).jetNorm_ball .poly).comp j1)
  rw [mul_one] at h
  exact h.congr ((aopen_limited.isOpen.eventually_mem hl).mono fun _ he =>
    L.scale_F _ _ (L.lim_move clock₀ ht.1 he))

private lemma transfer (hy : Limited y) {w : Plane}
    (hs : w.1 ≺ₐ w.2) (hp : 0 < w.2) :
    0 < (dirDerivWithin univ w (p.F t) y).2 ∧ w.2 ≼ₐ (dirDerivWithin univ w (p.F t) y).2 := by
  have hh := L.error_dirDerivWithin_F L.fast t hy w
  rw [cmag_prod, cmag_prod w, Prod.snd_sub] at hh
  have he : (dirDerivWithin univ w (p.F t) y).2 - p.d t * w.2 ≺ₐ w.2 := by
    actrop [hs, hh, L.fast]
  have lt : |(dirDerivWithin univ w (p.F t) y).2 - p.d t * w.2| < p.d t * w.2 := by
    ctrop [he, L.d_lo t, mul_pos (L.d_pos t) hp]
  exact ⟨by simpa using lt_sub_iff_add_lt.mp (abs_lt.mp lt).1, by ctrop [he, L.d_lo t]⟩

lemma push_up (ht : t ∈ run) {v}
    (hr : Round r x u) (hv : Limited v) (hs : Slope r u v)
    (ha : (push p K t x).1 ≺ₚ 1) :
    0 < (dirDerivWithin univ v (push p K t) x).2 ∧
    1 ≼ₐ (push p K t x).1 * (dirDerivWithin univ v (push p K t) x).2 := by
  let w := dirDerivWithin univ v (move K 0 t) x
  have M := L.voyage hr
  have lo := L.lo ht.1 (hr.limited L.radius)
  have he : (move K 0 t x).1 ≺ₚ 1 := by ctrop [ha, lo]
  have hw : w.1 ≼ₚ 1 ∧ 0 < (move K 0 t x).1 * w.2 ∧ 1 ≼ₐ (move K 0 t x).1 * w.2 := by
    simpa only [move_same] using M.tangent_up ht (by rw [move_same]; exact hr) hv hs he
  obtain ⟨radial, hw⟩ := hw
  have hdom : w.1 ≺ₚ w.2 := by ctrop [hw.2, he, radial]
  have ht' := L.transfer (t := t) (w := w) (M.lim ht.1) (by ctrop [hdom])
    (pos_of_mul_pos_right hw.1 (M.pos ht.1).le)
  have eq : dirDerivWithin univ v (push p K t) x = dirDerivWithin univ w (p.F t) (move K 0 t x) :=
    (L.av_F L.fast t (M.lim ht.1)).reg.cdr.dirDerivWithin_after
      ((L.regular_move clock₀ ht.1).regAt univ_mem).cdr _
  rw [eq]
  exact ⟨ht'.1, by ctrop [ht'.2, hw.2, lo]⟩

end Launch

end HarmonicTransfer.Meridian.Neck

end

end OAI.MathematicalPhysics.NavierStokes
