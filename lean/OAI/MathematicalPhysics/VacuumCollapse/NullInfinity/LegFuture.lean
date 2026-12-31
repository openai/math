module

public import OAI.MathematicalPhysics.VacuumCollapse.NullInfinity.Reference.Cut
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.LorConeSpeed
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Eikonal.Solve
import all OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Quiet.Shape -- optical (switching signs for Eikonal)
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.RealArith

/-!
# Future bent cap

Get the quiet future cap with zero aperture: cut, upgrade, then
construct the optical function.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.NullInfinity

set_option autoImplicit false

noncomputable section

open SmoothBranching
open Filter Set
open scoped ContDiff Topology Matrix Matrix.Norms.Elementwise

/-!
## From a single null face to an optical solution

This applies **after** vacuum extension and recutting. On the outgoing
face solve the eikonal equation, extending through the corners. Use the
corner version of the SB null surface propagation argument (see
`Lor.Eikonal.Solve`). Thus just like there we get a single solution
including around both ends.
-/

section
open SmoothBranching.Quiet SmoothBranching.Cartan SmoothBranching.Coord

/-- Like `Quiet.Future` with one sheet (a = 0), except `f` is an arbitrary
defining function rather than an optical function around the sheet. -/
structure Single (k : ℕ∞ω) (m R : ℝ) (d : Data) (α : V 3 → ℝ)
    (c : Cap) (K : Set (V 4)) (f : V 4 → ℝ) : Prop extends Leg k m R d c K,
      Upgrade.Quadrant c K f where
  cd {p} : p ∈ K → ContDiffAt ℝ k f p
  transverse {p} : p ∈ K → f p = 0 → c.Ω p = 0 →
    0 < p 0 ∧ bil (c.g p) (gradUp c.g c.Ω p) (gradUp c.g f p) < 0
  bottom {x} : tx 0 x ∈ K ↔ rad x ≤ 10 * R ∧ 0 ≤ α x
  trace {x} : α x = 0 → f ∘ tx 0 =ᶠ[𝓝 x] α
  off {x} : tx 0 x ∈ K → 0 < α x → 0 < f (tx 0 x)
  outer_α {x} : R ≤ rad x → 0 < α x

namespace Single
open SmoothBranching.Extensions

variable {c : Cap} {f : V 4 → ℝ} {p : V 4}

open SmoothBranching.Quiet.Buffer (grad_neg optical)

lemma enters {g : ℝ → ℝ} {t d : ℝ} (h : HasDerivAt g d t) (ht : 0 ≤ g t)
    (hd : g t = 0 → d < 0) : ∀ᶠ s in 𝓝 t, s ≤ t → 0 ≤ g s := by
  rcases ht.eq_or_lt with e | e
  · have he := eventually_nhdsWithin_iff.mp
      (h.tendsto_slope.eventually (gt_mem_nhds (hd e.symm)))
    filter_upwards [he] with s hs st
    rcases st.eq_or_lt with rfl | st
    · exact e.le
    have n : slope g t s < 0 := hs st.ne
    rw [slope_def_field, ← e, sub_zero, div_lt_iff_of_neg (sub_neg.mpr st), zero_mul] at n
    exact n.le
  · exact (h.continuousAt.eventually (lt_mem_nhds e)).mono fun _ hs _ => hs.le

def face (K : Set (V 4)) (f : V 4 → ℝ) := K ∩ f ⁻¹' {0}
def wedge (c : Cap) := {p : V 4 | 0 ≤ p 0 ∧ 0 ≤ c.Ω p}

variable {k : ℕ∞ω} {m R : ℝ} {d : Data} {α : V 3 → ℝ} {K : Set (V 4)}
    (L : Single (k + 2) m R d α c K f)
include L

lemma signs (hp : p ∈ K) : p ∈ wedge c ∧ 0 ≤ f p := by
  obtain ⟨t, o, h⟩ := (L.shape hp).self_of_nhds.mp hp
  exact ⟨⟨t, o⟩, h⟩

lemma compactFace : IsCompact (face K f) :=
  L.compact.of_isClosed_subset ((show ContinuousOn f K from
    fun _ hp => (L.cd hp).continuousAt.continuousWithinAt).preimage_isClosed_of_isClosed
      L.compact.isClosed isClosed_singleton) inter_subset_left

lemma vac (hp : p ∈ K) : c.Vacuum (k + 2) p := (L.vacuum hp).self_of_nhds

lemma sliced (hp : p ∈ K) : Sliced (c.g p) := (L.vac hp).sliced.self_of_nhds

lemma corner (hp : p ∈ face K f) : Division.Corner (k + 1) (-f) (wedge c) p := by
  let v := gradUp c.g f p
  have s := L.side hp.1 hp.2
  have dv : fderiv ℝ (-f) p v = 0 := by
    rw [fderiv_neg, _root_.neg_apply, df (L.sliced hp.1), s.2, neg_zero]
  rcases (L.signs hp.1).1.2.eq_or_lt with e | e
  · obtain ⟨t, b⟩ := L.transverse hp.1 hp.2 e.symm
    refine .inr ⟨c.Ω, (L.vac hp.1).cd_Ω.of_le (add_le_add_right (by decide) k),
      ⟨v, dv, by rw [df (L.sliced hp.1), bil_comm (L.sliced hp.1).isSymm]; exact b.ne⟩, ?_⟩
    exact ((continuous_apply _).continuousAt.eventually (lt_mem_nhds t)).mono fun _ h =>
      and_iff_right h.le
  · refine .inr ⟨fun p => p 0, contDiffAt_apply .., ⟨v, dv, ?_⟩, ?_⟩
    · rw [(hasFDerivAt_apply (𝕜 := ℝ) 0 p).fderiv]
      exact s.1.ne'
    exact ((L.vac hp.1).cd_Ω.continuousAt.eventually (lt_mem_nhds e)).mono fun _ h =>
      and_iff_left h.le

lemma loc (hp : p ∈ face K f) : ∀ᶠ q in 𝓝 p,
    q ∈ wedge c → (-f) q = 0 → q ∈ face K f :=
  (L.shape hp.1).mono fun _ h w e =>
    ⟨h.mpr ⟨w.1, w.2, (neg_eq_zero.mp e).ge⟩, neg_eq_zero.mp e⟩

lemma stay (hp : p ∈ face K f) (γ : ℝ → V 4) (he : γ (p 0) = p)
    (hd : HasDerivAt γ (Eikonal.direction c.g (-f) p) (p 0)) :
    ∀ᶠ t in 𝓝 (p 0), t ∈ uIcc 0 (p 0) → γ t 0 = t →
      γ t ∈ wedge c ∧ ((-f) (γ t) = 0 → γ t ∈ face K f) := by
  have w := (L.signs hp.1).1
  have cd : ContDiffAt ℝ (k + 2) c.Ω (γ (p 0)) := by rw [he]; exact (L.vac hp.1).cd_Ω
  have d := (cd.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt _ hd
  rw [he, Buffer.dir, ray, map_smul, smul_eq_mul, df (L.sliced hp.1),
    bil_comm (L.sliced hp.1).isSymm] at d
  have h := enters d (by rw [Function.comp_apply, he]; exact w.2) (by
    rw [Function.comp_apply, he]
    exact fun z => mul_neg_of_pos_of_neg (inv_pos.mpr (L.side hp.1 hp.2).1)
      (L.transverse hp.1 hp.2 z).2)
  have t := hd.continuousAt.tendsto; rw [he] at t
  rw [uIcc_of_le w.1]
  filter_upwards [h, t.eventually (L.loc hp)] with u hu loc ui e
  have : γ u ∈ wedge c := ⟨by rw [e]; exact ui.1, hu ui.2⟩
  exact ⟨this, loc this⟩

lemma sp_ne {x : V 3} (hx : tx 0 x ∈ face K f) : grad (-f ∘ tx 0) x ≠ 0 := by
  have s := L.sliced hx.1
  have o := (optical s).mpr (L.side hx.1 hx.2)
  have e : grad (-f ∘ tx 0) x = sp (grad (-f) (tx 0 x)) :=
    funext fun i => pd_tx_right ((L.cd hx.1).neg.differentiableAt (by simp)) i
  rw [e]
  exact s.sp_ne_zero_of_null o.1 (fun e => by simpa [e] using o.2)

lemma solve (hk : 1 ≤ k) (hf : k < ∞) :
    ∃ v : V 4 → ℝ, (∀ p ∈ face K f,
      (∃ r : ℝ, 0 < r ∧ gradUp c.g v p = r • gradUp c.g f p) ∧
      ∀ᶠ q in 𝓝 p, ContDiffAt ℝ k v q ∧ Outflow c v q ∧
        (q ∈ wedge c → ∃ r : ℝ, 0 < r ∧ v q = r * f q)) ∧
      ∀ x, tx 0 x ∈ face K f → v ∘ tx 0 =ᶠ[𝓝 x] f ∘ tx 0 := by
  obtain ⟨u, μ, sol, tr⟩ := Eikonal.surface_corner (F := -f) (a := 0) (A := -f ∘ tx 0)
    hk hf.le L.compactFace (fun _ hp => neg_eq_zero.mpr hp.2)
    (fun _ hp => (L.vac hp.1).cd_g) (fun _ hp => (L.vac hp.1).sliced)
    (fun _ hp => (L.cd hp.1).neg)
    (fun _ hp => (L.signs hp.1).1) (fun _ => L.corner)
    (.inr fun _ => L.loc)
    (fun _ hp => (L.loc hp).mono fun _ h w e =>
      (optical (L.sliced (h w e).1)).mpr (L.side (h w e).1 (h w e).2))
    (fun _ hp _ => L.stay hp)
    (fun _ hx => ⟨(L.cd hx.1).neg.comp _ (contDiffAt_const.tx contDiffAt_id), L.sp_ne hx,
      .of_forall fun _ => ⟨1, one_pos, (one_mul _).symm⟩⟩)
  refine ⟨-u, fun p hp => ?_, fun x hx => ?_⟩
  · obtain ⟨opt, cd, cdμ, ⟨hpos, g⟩, e⟩ := sol p hp
    refine ⟨⟨μ p, hpos, ?_⟩, ?_⟩
    · change _ *ᵥ grad (-u) p = _
      rw [grad_neg, g, grad_neg, smul_neg, neg_neg, Matrix.mulVec_smul]
      rfl
    filter_upwards [opt.optical_near, (cd.of_le le_self_add).eventually hf.ne,
      (L.vac hp.1).sliced, eventually_nhdsWithin_iff.mp
        ((cdμ.continuousWithinAt.eventually (lt_mem_nhds hpos)).and e)]
      with q o cd s e
    refine ⟨cd.neg, (optical s).mp (by rwa [neg_neg]), fun w => ⟨μ q, (e w).1, ?_⟩⟩
    rw [Pi.neg_apply, (e w).2, Pi.mul_apply, Pi.neg_apply, mul_neg, neg_neg]
  · exact (tr _ hx).mono fun y e => neg_eq_iff_eq_neg.mpr e

theorem fill (hk : 1 ≤ k) (hf : k < ∞) :
    ∃ h, Future k m R d α 0 c K h ∧ ∀ p ∈ K, f p = 0 ↔ h p = 0 := by
  classical
  obtain ⟨v, hv, tr⟩ := L.solve hk hf
  let G := {q | ContDiffAt ℝ k v q ∧ Outflow c v q ∧
    (q ∈ wedge c → ∃ r : ℝ, 0 < r ∧ v q = r * f q)}
  obtain ⟨U, ho, hfU, hU⟩ := normal_exists_closure_subset L.compactFace.isClosed
    (isOpen_interior (s := G)) (fun p hp => mem_interior_iff_mem_nhds.mpr (hv p hp).2)
  let h q := if q ∈ closure U then v q else f q
  have good := hU.trans interior_subset
  have signs q (w : q ∈ wedge c) : (0 ≤ h q ↔ 0 ≤ f q) ∧ (0 < h q ↔ 0 < f q) := by
    by_cases u : q ∈ closure U
    · obtain ⟨r, hr, e⟩ := (good u).2.2 w
      simp only [h, ite_eq_left u, e]
      exact ⟨mul_nonneg_iff_of_pos_left hr, mul_pos_iff_of_pos_left hr⟩
    · simp [h, u]
  have onFace p (hp : p ∈ K) (a : h p ≤ 0) : p ∈ face K f :=
    ⟨hp, le_antisymm
      (not_lt.mp (mt (signs _ (L.signs hp).1).2.mpr a.not_gt))
      (L.signs hp).2⟩
  have eq p (hp : p ∈ face K f) : h =ᶠ[𝓝 p] v :=
    (ho.eventually_mem (hfU hp)).mono fun _ u => ite_eq_left (subset_closure u)
  have eq_grad {q} (e : h =ᶠ[𝓝 q] v) : gradUp c.g h q = gradUp c.g v q := by
    change _ *ᵥ grad h q = _
    rw [SmoothBranching.grad_congr e]
    rfl
  have label p (hp : p ∈ K) : f p = 0 ↔ h p = 0 := by
    obtain ⟨a, b⟩ := signs p (L.signs hp).1
    rw [le_antisymm_iff, le_antisymm_iff, a]
    exact and_congr (not_lt.symm.trans ((not_congr b.symm).trans not_lt)) Iff.rfl
  refine ⟨h, {
    toLeg := L.toLeg.of_le le_self_add
    compact := L.compact
    local_iff := fun hp => (L.shape hp).mono fun q e =>
      e.trans (and_congr_right fun t => and_congr_right fun o => (signs q ⟨t, o⟩).1.symm)
    scri := L.scri
    nonneg := le_rfl
    outside := ?_
    optical := ?_
    transverse := ?_
    bottom := L.bottom
    band := ?_
    off_band := fun hp a => (signs _ (L.signs hp).1).2.mpr (L.off hp a)
    outer_α := L.outer_α }, label⟩
  · intro p hp a
    have pf := (L.cd hp).continuousAt.eventually (lt_mem_nhds ((signs _ (L.signs hp).1).2.mp a))
    by_cases u : p ∈ closure U
    · have pv := (good u).1.continuousAt.eventually (lt_mem_nhds
        (show 0 < v p by simpa [h, u] using a))
      exact (pf.and pv).mono fun q pq => by unfold h; split; exact pq.2; exact pq.1
    · exact (pf.and (isClosed_closure.isOpen_compl.eventually_mem u)).mono fun q pq => by
        unfold h; rw [ite_eq_right pq.2]; exact pq.1
  · intro p hp a
    have i := onFace p hp a
    filter_upwards [(hv p i).2, (eq p i).eventuallyEq_nhds] with q g e
    refine ⟨g.1.congr_of_eventuallyEq e, ?_⟩
    rw [Outflow, eq_grad e]
    exact g.2.1
  · intro p hp a z
    have i := onFace p hp a
    obtain ⟨t, b⟩ := L.transverse hp i.2 z
    obtain ⟨r, hr, g⟩ := (hv p i).1
    rw [eq_grad (eq p i), g, bil_smul_right]
    exact ⟨t, mul_neg_of_pos_of_neg hr b⟩
  · intro x l u
    have rad' : rad x < R := not_le.mp fun h => (L.outer_α h).not_ge u
    have e := L.trace (le_antisymm u l)
    have i : tx 0 x ∈ face K f :=
      ⟨L.bottom.mpr ⟨by linarith only [rad', L.toLeg.radius_pos], l⟩,
        e.eq_of_nhds.trans (le_antisymm u l)⟩
    have e' := (tr _ i).trans e
    exact ((eq _ i).comp_tendsto (continuous_const.tx continuous_id).continuousAt).trans e'

end Single
end

/-! ## Upgrade and fill -/

namespace Reference
open scoped SmoothBranching.RealArith

variable {L : Reference} {k : ℕ∞ω} {d : Data} {f : V 4 → ℝ} {P : V 4 ≃ₜ V 4}
  (h : L.Future (k + 1) d f) (c : L.Cut k exterior d P)
include h

lemma outer_α {x} (hx : L.R ≤ rad x) : 0 < α x := by
  have hh := h.size.trans_le hx
  unfold α
  rarith [hh, hh * hh]

lemma diff_side {p} (hp : p ∈ L.K) : DifferentiableAt ℝ f p :=
  (h.regular hp).self_of_nhds.differentiableAt (by simp)

include c

lemma trace {x} (hx : rad x ≤ L.R) : (f ∘ P.symm) (tx 0 x) = α x := by
  rw [Function.comp_apply, c.shelf_map, ← c.inner_b hx, h.trace]

lemma no_triple (p) (hp : p ∈ L.piece P) (ht : p 0 = 0)
    (hf : f (P.symm p) = 0) (hu : L.c.Ω (P.symm p) = 0) : False := by
  obtain ⟨_, hx⟩ := hp
  obtain ⟨x, rfl⟩ : ∃ x, tx 0 x = p := ⟨sp p, by rw [← ht, tx_sp]⟩
  rw [c.shelf_map] at hx hu hf
  rcases le_total (rad x) L.R with hr | hr
  · rw [(h.inner ((h.inner_bottom hr).mp hx) hr).self_of_nhds] at hu
    exact one_ne_zero hu
  · exact (h.far_off hx (by simpa)).ne' hf

lemma cd_side {q} (hq : q ∈ L.piece P) : ContDiffAt ℝ (k + 1) (f ∘ P.symm) q :=
  (h.regular hq.2).self_of_nhds.comp _ c.cd_inv.contDiffAt

variable [Static.API]

lemma quadrant : Upgrade.Quadrant (L.cap P) (L.piece P) (f ∘ P.symm) where
  compact := c.compact_piece
  shape hq := by
    filter_upwards [P.symm.continuous.continuousAt.eventually (h.shape hq.2)] with q he
    exact and_congr_right fun ht => he.trans (and_iff_right (c.over_base ht))
  scri hq hu := c.outflow hq.2 (c.diff_Ω hq.2) (h.outflow ⟨hq.2, hu⟩)
  regular hq := (cd_side h c hq).of_le (le_trans (by decide) c.hk3)
  side hq hf := c.outflow hq.2 (diff_side h hq.2) (h.side hq.2 hf)

lemma single [SecondAPI] {a : Cartan.Cap} {n : ℕ∞ω} (hn : n ≤ k)
    (u : Upgrade.Upgraded n (L.cap P) a (L.piece P) L.R d)
    (t : ∀ q ∈ L.piece P, Upgrade.Trace (L.cap P) a q)
    (s : Upgrade.Quadrant a (L.piece P) (f ∘ P.symm)) :
    Single n L.m L.R d α a (L.piece P) (f ∘ P.symm) where
  toLeg := c.leg u
  toQuadrant := s
  cd hq := (cd_side h c hq).of_le (hn.trans le_self_add)
  transverse {q} hq hf hu := by
    have tq := t q hq
    rw [tq.scale] at hu
    constructor
    · exact hq.1.lt_of_ne fun hz => no_triple h c q hq hz.symm hf hu
    · rw [tq.normal]
      unfold Coord.gradUp
      rw [tq.metric]
      exact (c.pair (c.diff_Ω hq.2) (diff_side h hq.2)).trans_lt
        (h.transverse ⟨hq.2, hu⟩ hf)
  bottom := c.bottom_piece _
  trace {x} hx := by
    have hr : rad x < L.R := lt_of_not_ge fun hn => (outer_α h hn).ne' hx
    exact (continuous_rad.continuousAt.eventually (gt_mem_nhds hr)).mono
      fun _ hy => trace h c hy.le
  off {x} hx ha := by
    rcases le_total (rad x) L.R with hr | hr
    · rwa [trace h c hr]
    · exact h.far_off hx.2 (by simpa [c.shelf_map])
  outer_α := outer_α h

omit h c

public theorem Future.capped [CurvatureAPI] [SecondAPI] [Quiet.EdgeAPI] [Upgrade.API]
    (h : L.Future 3900 d f) (margin : ∀ x ∈ exterior, ∀ᶠ y in 𝓝 x, d.VacAt y) :
    ∃ Q, L.Cut 3899 exterior d Q ∧ ∃ a g,
      Quiet.Future (3000 : ℕ) L.m L.R d α 0 a (L.piece Q) g ∧ Quiet.Aligned L.m L.R a ∧
      ∀ p ∈ L.piece Q, a.g p = (L.cap Q).g p ∧ a.Ω p = (L.cap Q).Ω p ∧
        (f (Q.symm p) = 0 ↔ g p = 0) := by
  obtain ⟨Q, c⟩ := h.clock (k := 3899) (by decide) (by decide)
  have i := c.input (by decide) margin
  obtain ⟨a, u, s⟩ := Upgrade.API.future (k := 3885) (by decide) (by decide)
    i (quadrant h c) (no_triple h c)
  have hs := single h c (by decide) u (fun _ => u.trace (by decide) i.toFields) s
  obtain ⟨g, hg, label⟩ := Single.fill (k := 3883) hs (by decide) (by decide)
  refine ⟨Q, c, a, g, hg.of_le (by decide), c.aligned u, fun p hp => ?_⟩
  have t := u.trace (by decide) i.toFields hp
  exact ⟨t.metric, t.scale, label p hp⟩

end Reference

end

end OAI.MathematicalPhysics.VacuumCollapse.NullInfinity
