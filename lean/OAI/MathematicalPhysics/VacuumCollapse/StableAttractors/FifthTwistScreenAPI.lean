module
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fifth.TwistScreen
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FifthBeamRow
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.EpochLadder
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FifthTwistAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FifthScatterScreenAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FifthTwistBlend -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSymAlgebra -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcEstPi -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FifthFarRegAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoTensorBd -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ladder.EpochPrice -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Price

-- internal

/-!
# Screen shift kinematics

Checking compatibility (`Glide` etc.). In particular see `SingleScreen.shift`,
the frequency-transfer construction.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors

set_option autoImplicit false
set_option linter.unusedSectionVars false -- uniform Epoch argument in screen API

public section
noncomputable section

section
namespace Scale

variable {x : ℝ}

theorem Bd.mvFine {K' : Scale} {m n : ℕ} {A : ℋ (Mat m n)} {v : ℋ (X n)}
    (h : K'.Bd 0 A) (hv : K'.Fine x v) : K'.Fine x (A.mv v) := /-impl-/ by
  obtain ⟨e, he, hv'⟩ := hv.exists_bd
  exact fine_iff.mpr ⟨e, he, h.mv₀ hv'⟩

theorem StableFreq.congr {K' : Scale} {V : Type} [NormedAddCommGroup V]
    {ω ω' : ℋ (V → ℝ)} (h : K'.StableFreq ω) (he : Ev (ω = ω')) : K'.StableFreq ω' := /-impl-/ by
  refine ⟨fun x hx => (h.modt x hx).congr ?_,
    fun x y hx hy => (h.fine x y hx hy).congr ?_⟩ <;> evt [he] <;> rw [he]

theorem StableFreq.mv {K' : Scale} {m n : ℕ} {A : ℋ (Mat m n)}
    {ω : ℋ (X m → ℝ)} (h : K'.StableFreq ω) (ha : K'.Bd 0 A) :
    K'.StableFreq (fun x => ω (A.mv x)) := /-impl-/ by
  refine ⟨fun _ hx => h.modt _ (ha.mv₀ hx),
    fun _ _ hx hy => h.fine _ _ (ha.mv₀ hx) ?_⟩
  simp only [← Mat.mv_sub]
  exact ha.mvFine hy

end Scale
end

namespace Fifth
open scoped Price

open Ep (K χ)
variable [Epoch] {g : ℋ Gate} {k a : ℋ Addr} {x y : ℝ} {τ d : ℋ (X 4)}

open Scale

/-- Minkowski time screen. -/
theorem GateValid.screenOK (h : GateValid g) :
    ScreenOK g (X.cons 1 0) := /-impl-/ by
  have e (l : Label) : (X.cons 1 0) ⬝ᵥ l.ray = l.freq := by
    rw [X.dot_tail, X.cons_zero, X.tail_cons, Label.ray_zero, zero_dotProduct, one_mul, add_zero]
  refine ⟨const_bd _ _, ?_, ?_⟩
  · intro a ha
    simp only [e]
    exact (h.clear.freq a ha).lo
  · intro a ha
    evt [(h.clear.label ha).ok] with ho
    rw [e]
    exact ho.freq_pos

theorem SlowPhase.mono (h : SlowPhase x g k) (hxy : x ≤ y) : SlowPhase y g k := /-impl-/
  fun d hd => h d (hd.mono hxy)

theorem SingleScreen.mono (h : SingleScreen x g k τ) (hxy : x ≤ y) :
    SingleScreen y g k τ := /-impl-/ by
  obtain ⟨c, b, hb, e⟩ := h.mismatch
  exact ⟨h.toScreenOK, c, b, hb.mono hxy, e⟩

theorem GlideRow.mono (h : GlideRow x g k τ) (hxy : x ≤ y) : GlideRow y g k τ := /-impl-/
  ⟨h.toScreenOK, fun d hd => h.twist d (hd.mono hxy)⟩

theorem Glide.mono (h : Glide x g τ) (hxy : x ≤ y) : Glide y g τ := /-impl-/
  ⟨h.toScreenOK, fun hk => (h.row hk).mono hxy⟩

-- begin internal

private theorem twist0
    (h : ∀ u : ℋ (X 4), K.Bd 0 u → ∀ t : ℋ ℝ, K.Bd 0 t →
      K.Fine 0 (g.mismatch k (u + t • d) - g.mismatch k u)) :
    K.TwistRow (g.recipe.row k) g.label g.chirp d 0 := by
  intro u hu t ht
  simp only [Pi.zero_apply, smul_zero, Finset.sum_const_zero, sub_self, mul_zero, add_zero]
  exact h u hu t ht

private theorem slow_of_drift (hx : 0 ≤ x)
    (hf : ∀ {z}, K.Bd 0 z → K.g.Drift ⊤ (g.mismatch k) z
      (fun _ => K.val ^ (0 : ℝ)) (K.val ^ x)) :
    SlowPhase x g k := by
  refine fun d hd => twist0 (fun u hu t ht => ?_)
  have hv : K.Fine x ((u + t • d) - u) := by
    simpa only [add_sub_cancel_left, sub_zero] using ht.smul_fine hd
  obtain ⟨b, hb, hb'⟩ := hv.exists_bd
  exact (width_lip hf hu (by price [hb, hx]) hb').fine (by price [hb])

-- end internal

theorem FlatPhase.slow (h : FlatPhase g k) : SlowPhase x g k := /-impl-/ by
  refine fun d _ => twist0 (fun u _ t _ => Fine.zero.congr ?_)
  evt [h]
  rw [h]
  simp only [Pi.zero_apply, sub_self]

theorem SlowPhase.of_quad (hx : 0 ≤ x) {p : ℋ Quad4}
    (he : Ev (g.mismatch k = p.eval)) (hb : K.Bd x p.b) (ha : K.Bd x p.a) :
    SlowPhase x g k := /-impl-/ by
  apply slow_of_drift hx
  intro z hz
  refine ((Gauge.Drift.const p.c).add (quadratic_sym (sym_variable hz) hb ha).drift).congr ?_
  evt [he]
  rw [he]
  apply Filter.Eventually.of_forall
  intro
  rw [Quad4.eval, add_assoc]

theorem SlowPhase.of_chirp (hx : 0 ≤ x) (hg : GateValid g) (hk : Ev (k ∈ g.recipe.keys))
    (h : ∀ a : ℋ Addr, Ev (a ∈ g.ports) → ChirpBound x (g.chirp a)) :
    SlowPhase x g k := /-impl-/ by
  apply slow_of_drift hx
  intro z hz
  exact (hg.mismatch_sym (hk.mono fun hk => ⟨k, hk, rfl⟩) h hz).drift

theorem SlowPhase.glideRow (h : SlowPhase x g k) (hs : ScreenOK g τ) :
    GlideRow x g k τ := /-impl-/
  ⟨hs, fun d hd _ => h d hd⟩

theorem SingleScreen.glideRow (h : SingleScreen x g k τ) : GlideRow x g k τ := /-impl-/ by
  obtain ⟨c, b, hb, he⟩ := h.mismatch
  refine ⟨h.toScreenOK, fun d hd ht => twist0 (fun u _ t hst => ?_)⟩
  have hv : K.Fine x (t • d) := by simpa only [sub_zero] using hst.smul_fine hd
  obtain ⟨e, he', hv'⟩ := hv.exists_bd
  refine ((hb.dot hv').fine (by linarith only [he'])).congr ?_
  evt [he, ht]
  rw [he, Quad4.screen_eval, Quad4.screen_eval, dotProduct_add, dotProduct_add,
    dotProduct_smul _ τ, ht, smul_zero, add_zero]
  abel

theorem GateValid.glide_bank (h : GateValid g) (hb : Ev (g.zone = .bank)) :
    Glide 0 g (X.cons 1 0) := /-impl-/ by
  refine ⟨h.screenOK, fun hk => ?_⟩
  exact (SlowPhase.of_chirp le_rfl h hk (h.slow hb)).glideRow h.screenOK

section
variable [Ladder]

/-- All possible mismatches are slow at the chirp scale. -/
theorem GateValid.glide (h : GateValid g) : Glide χ g (X.cons 1 0) := /-impl-/ by
  exact ⟨h.screenOK, fun hk =>
    (SlowPhase.of_chirp (by price) h hk h.chirp).glideRow h.screenOK⟩

end

theorem GlideRow.shift (h : GlideRow x g k τ) (hd : K.Fine x d)
    (ht : Ev (dotProduct τ d = 0)) : ShiftRow g k d 0 := /-impl-/
  ⟨h.twist d hd ht, fun _ => StableFreq.zero⟩

theorem Glide.shift (h : Glide x g τ) (hd : K.Fine x d)
    (ht : Ev (dotProduct τ d = 0)) : ShiftGate g d 0 := /-impl-/
  ⟨fun hk => (h.row hk).twist d hd ht, fun _ => StableFreq.zero⟩

/-- Lift a port velocity to a screen-tangential event velocity. -/
theorem ScreenOK.lift (h : ScreenOK g τ) (hg : GateValid g)
    (ha : Ev (a ∈ g.ports)) {v : ℋ (X 3)} (hv : K.Fine x v) :
    ∃ d : ℋ (X 4), K.Fine x d ∧ Ev (dotProduct τ d = 0) ∧ Ev ((g.label a).proj.mv d = v) := /-impl-/ by
  have r := hg.clear.label ha
  refine ⟨_, (r.screen_bd h.bd (h.lo ha)).mvFine hv, ?_, ?_⟩
  · evt [h.pos ha] with hp
    exact Label.dot_screen hp.ne' _
  · evt [r.ok] with hr
    exact hr.proj_screen ..

/-! ## Frequency transfer

The last theorem constructs compatible shifts, for output frequency affine and
one input frequency obtained from it by transport between label spaces via the
screen. The row defect is then a multiple of the screen covector (`defect`).
Use this multiple in solving for an event velocity along output ray
(`velocity`) which offsets the defect, by how the quadratic phase changes
when translated (`compat`).
-/

open Far
variable [Ladder]

-- begin internal

omit [Epoch] [Ladder] in
private theorem stable_if (i j : ℋ Addr) {f g : ℋ (X 3 → ℝ)}
    (hf : K.StableFreq f) (hg : K.StableFreq g) :
    K.StableFreq (if i = j then f else g) := by
  by_cases h : Ev (i = j)
  · exact hf.congr (by evt [h]; rw [ite_eq_left h])
  · exact hg.congr (by evt [Ev.not_iff.mpr h] with e; rw [ite_eq_right e])

omit [Epoch] [Ladder] in
private theorem defect {r : Row} {ins outs : Finset Addr} {a : Addr}
    (hr : r.WF ins outs) (hio : Disjoint ins outs) (ha : a ∈ r.inputs)
    {L : Addr → Label} (haL : (L a).Ok) {τ : X 4} (ht : τ ⬝ᵥ (L a).ray ≠ 0)
    {b : X 3} {c : ℝ} {ω : Addr → X 3 → ℝ}
    (ho : ∀ y, ω r.out y = b ⬝ᵥ y + c)
    (hi : ∀ y, ω a y =
      r.tone 1 a * ω r.out ((L r.out).proj.mv (((L a).screen τ).mv y)))
    (hz : ∀ a', a' ≠ a → a' ≠ r.out → ω a' = 0)
    (u : X 4) :
    (∑ i, sign i • ω (r.leaf i) ((L (r.leaf i)).proj.mv u))
        - ω r.out ((L r.out).proj.mv u) =
      -(b ⬝ᵥ (L r.out).proj.mv (L a).ray / (τ ⬝ᵥ (L a).ray)) * (τ ⬝ᵥ u) := by
  obtain ⟨j, rfl⟩ := (r.mem_inputs _).mp ha
  rw [Finset.sum_eq_single_of_mem j (Finset.mem_univ _)]
  · rw [hi, ho, ho, haL.screen_proj ht, Mat.mv_sub, Mat.mv_smul, dotProduct_sub,
      dotProduct_smul, smul_eq_mul, hr.tone_leaf, mul_one, zsmul_eq_mul]
    unfold sign
    split <;> push_cast <;> ring
  · intro i _ hij
    rw [hz _ (hr.inj.ne hij) (Finset.disjoint_iff_ne.mp hio _ (hr.in_mem i) _ hr.out_mem),
      Pi.zero_apply, smul_zero]

private theorem compat (h : SingleScreen (χ / 4) g k τ) (hd : K.Bd (-(3*χ/4)) d)
    {ω : ℋ (Addr → X 3 → ℝ)}
    (he : Ev (∀ u, let r := g.recipe.row k
      (∑ i, sign i • ω (r.leaf i) ((g.label (r.leaf i)).proj.mv u))
          - ω r.out ((g.label r.out).proj.mv u)
        = -(2 * (Real.pi * K.val ^ χ) * (τ ⬝ᵥ d)) * (τ ⬝ᵥ u))) :
    K.TwistRow (g.recipe.row k) g.label g.chirp d ω := by
  obtain ⟨c, b, hb, hm⟩ := h.mismatch
  intro u _ t ht
  have hv := ht.smul hd
  have hlin : K.Fine 0 (b ⬝ᵥ (t • d)) := (hb.dot hv).fine (by price)
  have hpi := (const_bd K Real.pi).mul (K.pow_mag χ).bd
  refine (hlin.add ((hpi.mul ((h.bd.dot hv).pow 2)).fine (by price))).congr ?_
  evt [hm, he]
  rw [he u]
  unfold Gate.mismatch at hm
  rw [hm, Quad4.screen_eval, Quad4.screen_eval, dotProduct_add, dotProduct_add,
    dotProduct_smul t τ, smul_eq_mul]
  ring

/-- Along-ray velocity, prescribed normal component. -/
private theorem velocity (h : ScreenOK g τ)
    (hg : GateValid g) (ha : Ev (a ∈ g.ports)) {q : ℋ ℝ} (hq : K.Bd (χ/4) q) :
    ∃ d : ℋ (X 4), K.Bd (-(3*χ/4)) d ∧ Ev ((g.label a).proj.mv d = 0) ∧
      Ev (2 * (Real.pi * K.val ^ χ) * (τ ⬝ᵥ d) = q) := by
  have l := hg.clear.label ha
  refine ⟨(q / (2 * (Real.pi * K.val ^ χ)) / (τ ⬝ᵥ (g.label a).ray)) • (g.label a).ray,
    ?_, ?_, ?_⟩
  · have hs := (K.const_mag (by norm_num : (2 : ℝ) ≠ 0)).mul
      ((K.const_mag Real.pi_ne_zero).mul (K.pow_mag χ))
    exact (((hq.div hs.lo).div (h.lo ha)).smul l.ray.bd).mono (by price)
  · evt [l.ok] with hl
    rw [Mat.mv_smul, hl.proj_ray, smul_zero]
  · evt [h.pos ha] with hp
    have hh := K.pos
    rw [dotProduct_smul, smul_eq_mul, div_mul_cancel₀ _ hp.ne',
      mul_div_cancel₀ _ (by positivity)]

-- end internal

/-- Transfer a label frequency between an input leaf and the output. The
event translation cancels the mismatch defect and keeps output label fixed.
All other slots have zero prescribed frequency. -/
theorem SingleScreen.shift (h : SingleScreen (χ / 4) g k τ)
    (hg : GateValid g) (hk : Ev (k ∈ g.recipe.keys))
    (ha : Ev (a ∈ (g.recipe.row k).inputs))
    {b : ℋ (X 3)} (hb : K.Bd (χ / 4) b) {c : ℋ ℝ} (hc : K.Modt c) :
    let r := (g.recipe.row k : ℋ Far.Row)
    ∃ (d : ℋ (X 4)) (ω : ℋ (Addr → X 3 → ℝ)),
      ShiftRow g k d ω ∧
      K.Bd (-(3 * χ / 4)) d ∧
      Ev ((g.label r.out).proj.mv d = 0) ∧
      Ev (∀ y, ω r.out y = dotProduct b y + c) ∧
      Ev (∀ y, ω a y = r.tone 1 a *
        ω r.out ((g.label r.out).proj.mv (((g.label a).screen τ).mv y))) ∧
      Ev (∀ a', a' ≠ a → a' ≠ r.out → ω a' = 0) := /-impl-/ by
  intro r
  have hw : Ev (r.WF g.ins g.outs) := by
    evt [hg.clear.wf, hk] with hw hk
    exact hw.row _ hk
  have hio : Ev (Disjoint g.ins g.outs) := hg.clear.wf.mono fun h => h.disjoint
  obtain ⟨hne, hip, hn⟩ :
      Ev (a ≠ r.out) ∧ Ev (a ∈ g.ports) ∧ Ev (‖(r.tone 1 a : ℝ)‖ ≤ ‖(1 : ℝ)‖) := by
    simp only [← Ev.and_iff]
    evt [hw, ha, hio]
    have hin := hw.inputs_subset ha
    refine ⟨Finset.disjoint_iff_ne.mp hio _ hin _ hw.out_mem, Finset.mem_union_left _ hin, ?_⟩
    rcases hw.tone_cases ha 1 with e | e <;> rw [e] <;> norm_num
  have hop : Ev (r.out ∈ g.ports) := hw.mono fun hw => Finset.mem_union_right _ hw.out_mem
  have li := hg.clear.label hip
  have lo := hg.clear.label hop
  -- Solve normal velocity, for defect `-q • τ`.
  let q : ℋ ℝ :=
    b ⬝ᵥ (g.label r.out).proj.mv (g.label a).ray / (τ ⬝ᵥ (g.label a).ray)
  have hq : K.Bd (χ/4) q :=
    ((hb.dot (lo.proj.mv₀ li.ray.bd)).div (h.lo hip)).mono (by price)
  obtain ⟨d, hd, still, ed⟩ := velocity h.toScreenOK hg hop hq
  -- Assign frequencies.
  let ωo : ℋ (X 3 → ℝ) := fun y => b ⬝ᵥ y + c
  let ωi : ℋ (X 3 → ℝ) := fun y =>
    r.tone 1 a * ωo ((g.label r.out).proj.mv (((g.label a).screen τ).mv y))
  let ω : ℋ (Addr → X 3 → ℝ) :=
    fun k => if k = a then ωi else if k = r.out then ωo else 0
  have eo : Ev (∀ y, ω r.out y = b ⬝ᵥ y + c) := by
    evt [hne]
    simp only [ω, ite_eq_right hne.symm, ↓reduceIte, ωo, implies_true]
  have ei : Ev (∀ y, ω a y =
      r.tone 1 a * ω r.out ((g.label r.out).proj.mv (((g.label a).screen τ).mv y))) := by
    evt [eo]
    intro y
    rw [eo]
    simp only [ω, ↓reduceIte, ωi, ωo]
  have ez : Ev (∀ a', a' ≠ a → a' ≠ r.out → ω a' = 0) := by
    evt []
    intro _ h₁ h₂
    simp only [ω, ite_eq_right h₁, ite_eq_right h₂]
  refine ⟨d, ω, ⟨compat h hd ?_, ?_⟩, hd, still, eo, ei, ez⟩
  · evt [ed, hw, hio, ha, eo, ei, ez, li.ok, h.pos hip] with ed hw hio ha eo ei ez hl hp
    intro u
    rw [ed]
    exact defect hw hio ha hl hp.ne' eo ei ez u
  · intro a' _
    have ho : K.StableFreq ωo :=
      (StableFreq.dot (hb.mono (by price))).add (.const hc)
    have hi : K.StableFreq ωi :=
      ((ho.mv lo.proj).mv (li.screen_bd h.bd (h.lo hip))).smul ((const_bd K (1 : ℝ)).mono_left hn)
    exact stable_if _ _ hi (stable_if _ _ ho .zero)

end Fifth

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors
