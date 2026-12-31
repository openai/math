module

public import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
public import OAI.MathematicalPhysics.NewtonianGravity.Directional
public import OAI.MathematicalPhysics.NewtonianGravity.FastBox
public import OAI.MathematicalPhysics.NewtonianGravity.KeplerDefs
public import OAI.MathematicalPhysics.NewtonianGravity.Symp.Basic
public import OAI.MathematicalPhysics.NewtonianGravity.Two.Loss.Mel.Spec
import OAI.MathematicalPhysics.NewtonianGravity.Superpose

@[expose] public section
noncomputable section

open Set Filter
open scoped Topology ContDiff OAI.MathematicalPhysics.NewtonianGravity.FastNormed
    OAI.MathematicalPhysics.NewtonianGravity.FastBox

/-!
## Charts with weighted scaling: setup

We will normalize a Hamiltonian depending on a time variable μ, small positive.
All the constructions are local at an "edge" μ=0 in rescaled variables. The
relevant dilation on coordinates is `δ` (see Spec). Maps on the rescaled
variables can also depend on μ log μ; this lets us solve resonant equations.
Here we set up notation and a little calculus convenient for this construction.

* `Event`: a time μ and coordinates (including spin).
* `edge`: filter where μ → 0+ and δ(μ) times the coordinates tend to zero.
* `Res` (from Spec): rescaled variables.
* `graph`: map from events to rescaled variables.
* `IsChange`: regularity of coordinate changes in rescaled variables.
* `NormalSpec`: normalization lemma we will use for the loss calculation.
-/

namespace OAI.MathematicalPhysics.NewtonianGravity.Two.Loss.Mel

open Symp

/-! ### Notation -/

/-- Time μ, spin, coordinates. -/
abbrev Event := ℝ × Coords

namespace Event

abbrev μ (p : Event) := p.1
abbrev j (p : Event) := p.2.1
abbrev z (p : Event) := p.2.2

/-- Change coordinates at fixed time and spin. -/
abbrev put (p : Event) (y : Z) : Event := (p.μ, p.j, y)

/-- Tangent inclusion, varying the coordinates only. -/
def vert : Z →L[ℝ] Event := ContinuousLinearMap.prod 0 (.inr ℝ _ _)

lemma vert_apply (y : Z) : vert y = (0, 0, y) := rfl

end Event

namespace Res

abbrev μ (p : Res) := p.1
abbrev v (p : Res) := p.2.1
abbrev j (p : Res) := p.2.2.1
abbrev z (p : Res) := p.2.2.2

abbrev put (p : Res) (y : Z) : Res := (p.μ, p.v, p.j, y)

def vert : Z →L[ℝ] Res := ContinuousLinearMap.prod 0 Event.vert

lemma vert_apply (y : Z) : vert y = (0, 0, 0, y) := rfl

end Res

/-- Reflection on events. -/
def flipE : Event →L[ℝ] Event := ContinuousLinearMap.prodMap (.id ℝ _) reflectAll

/-- Reflection on rescaled variables. -/
def flipR : Res →L[ℝ] Res := ContinuousLinearMap.prodMap (.id ℝ _) flipE

lemma flipE_apply (p : Event) : flipE p = (p.μ, -p.j, reflect p.z) := rfl

lemma flipR_apply (p : Res) : flipR p = (p.μ, p.v, -p.j, reflect p.z) := rfl

@[simp] lemma flipE_invol (p : Event) : flipE (flipE p) = p := by
  simp only [flipE_apply, Event.j, Event.z, Event.μ, neg_neg, reflect_reflect]

@[simp] lemma flipR_invol (p : Res) : flipR (flipR p) = p := by
  simp only [flipR_apply, Res.j, Res.z, Res.v, Res.μ, neg_neg, reflect_reflect]

lemma tendsto_flipR : Tendsto flipR (𝓝 0) (𝓝 0) := by
  simpa only [map_zero] using flipR.continuous.tendsto 0

/-- Equivariance of a coordinate germ under reflection. -/
def Equivariant (g : Res → Z) : Prop :=
  ∀ᶠ p in 𝓝 0, g (flipR p) = reflect (g p)

/-- Evenness of a scalar germ under reflection. -/
def Invariant (h : Res → ℝ) : Prop :=
  ∀ᶠ p in 𝓝 0, h (flipR p) = h p

/-! ### The edge filter -/

/-- Graph of the scaling substitutions. -/
def graph (p : Event) : Res :=
  (p.μ, p.μ * Real.log p.μ, δ p.μ p.2)

/-- The limit μ → 0+, δ(μ) times coordinates → 0. -/
def edge : Filter Event :=
  comap (fun p => (p.μ, δ p.μ p.2)) (𝓝[{q : Event | 0 < q.μ}] 0)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {k : ℕ∞ω}

lemma contDiffAt_δZ {t : E → ℝ} {z : E → Z} {x : E}
    (ht : ContDiffAt ℝ k t x) (hz : ContDiffAt ℝ k z x) (h : t x ≠ 0) :
    ContDiffAt ℝ k (fun y => δZ (t y) (z y)) x := by
  simp only [δZ_apply]
  exact (hz.fst.fst.prodMk (ht.mul hz.fst.snd)).prodMk
    (((ht.pow 3).mul hz.snd.fst).prodMk (((ht.pow 2).inv (pow_ne_zero _ h)).mul hz.snd.snd))

lemma contDiffAt_δ {t : E → ℝ} {z : E → Coords} {x : E}
    (ht : ContDiffAt ℝ k t x) (hz : ContDiffAt ℝ k z x) (h : t x ≠ 0) :
    ContDiffAt ℝ k (fun y => δ (t y) (z y)) x := by
  simp only [δ_apply]
  exact ((ht.pow 3).mul hz.fst).prodMk (contDiffAt_δZ ht hz.snd h)

lemma contDiffAt_graph {p : Event} (hp : p.μ ≠ 0) :
    ContDiffAt ℝ k graph p :=
  contDiffAt_fst.prodMk ((contDiffAt_fst.mul (contDiffAt_fst.log hp)).prodMk
    (contDiffAt_δ contDiffAt_fst contDiffAt_snd hp))

lemma graph_put (p : Event) (y : Z) :
    graph (p.put y) = (graph p).put (δZ p.μ y) := by
  simp only [graph, δ_apply]

lemma graph_flip (p : Event) :
    graph (flipE p) = flipR (graph p) := by
  have : (flipE p).2 = reflectAll p.2 := rfl
  rw [graph, graph, this, δ_reflectAll]
  rfl

private lemma pre_good (p : Event) (r : ℝ) :
    (p.μ, δ p.μ p.2) ∈ Metric.ball 0 r ∩ {q : Event | 0 < q.μ}
      ↔ Good r p.μ p.2 := by
  rw [mem_inter_iff, mem_ofPred_eq, and_comm, Metric.mem_ball, dist_zero_right,
    Prod.norm_def, max_lt_iff]
  change 0 < p.μ ∧ ‖p.μ‖ < r ∧ _ ↔ 0 < p.μ ∧ _
  refine and_congr_right fun hp => ?_
  rw [Real.norm_of_nonneg hp.le]

lemma eventually_edge {P : Event → Prop} :
    (∀ᶠ p in edge, P p) ↔ ∃ r > 0, ∀ p, Good r p.μ p.2 → P p := by
  rw [edge, eventually_comap, Filter.eventually_iff, Metric.mem_nhdsWithin_iff]
  refine exists_congr fun r => and_congr_right fun _ => ?_
  constructor
  · exact fun h p hp => h ((pre_good p r).mpr hp) p rfl
  · rintro h _ hp p rfl
    exact h _ ((pre_good p r).mp hp)

lemma eventually_positive : ∀ᶠ p in edge, 0 < p.μ :=
  eventually_edge.mpr ⟨_, one_pos, fun _ hp => hp.1⟩

lemma eventually_edge_nhds {P : Event → Prop}
    (h : ∀ᶠ p in edge, P p) : ∀ᶠ p in edge, ∀ᶠ q in 𝓝 p, P q := by
  obtain ⟨r, hr, h⟩ := eventually_edge.mp h
  refine eventually_edge.mpr ⟨r, hr, fun p hp => ?_⟩
  have hd := (contDiffAt_δ (k := 0) contDiffAt_fst contDiffAt_snd hp.1.ne').continuousAt
  filter_upwards [continuousAt_fst.eventually (Ioo_mem_nhds hp.1 hp.2.1),
    hd.norm.eventually (gt_mem_nhds hp.2.2)] with q hq hq'
  exact h q ⟨hq.1, hq.2, hq'⟩

lemma tendsto_graph : Tendsto graph edge (𝓝 0) := by
  have h : Tendsto (fun p => (p.μ, δ p.μ p.2)) edge (𝓝 0) :=
    tendsto_comap.mono_right nhdsWithin_le_nhds
  have hv := (Real.continuous_mul_log.tendsto 0).comp h.fst_nhds
  rw [zero_mul] at hv
  exact h.fst_nhds.prodMk_nhds (hv.prodMk_nhds h.snd_nhds)

lemma tendsto_edge {ι : Type*} {l : Filter ι} {u : ι → Event}
    (hp : ∀ᶠ i in l, 0 < (u i).μ)
    (h : Tendsto (fun i => graph (u i)) l (𝓝 0)) :
    Tendsto u l edge :=
  tendsto_comap_iff.mpr (tendsto_nhdsWithin_iff.mpr ⟨h.fst_nhds.prodMk_nhds h.snd_nhds.snd_nhds, hp⟩)

/-! ### Germ estimates and coordinate changes -/

/-- Belongs to the ideal μⁿ(μ, v) in Cᵏ germs (or vector-valued module version). -/
def Small (k : ℕ∞ω) (n : ℕ) (f : Res → E) : Prop :=
  ∃ A B : Res → E, ContDiffAt ℝ k A 0 ∧ ContDiffAt ℝ k B 0 ∧
    ∀ᶠ p in 𝓝 0, f p = p.μ ^ n • (p.μ • A p + p.v • B p)

namespace Small

variable {n : ℕ} {f g : Res → E}

lemma congr (hf : Small k n f) (h : g =ᶠ[𝓝 0] f) : Small k n g := by
  obtain ⟨A, B, hA, hB, hf⟩ := hf
  exact ⟨A, B, hA, hB, (h.and hf).mono fun _ hp => hp.1.trans hp.2⟩

lemma of_le {j : ℕ∞ω} (hf : Small k n f) (h : j ≤ k) : Small j n f := by
  obtain ⟨A, B, hA, hB, hf⟩ := hf
  exact ⟨A, B, hA.of_le h, hB.of_le h, hf⟩

lemma smooth (hf : Small k n f) : ContDiffAt ℝ k f 0 := by
  obtain ⟨A, B, hA, hB, hf⟩ := hf
  have hm : ContDiffAt ℝ k Res.μ 0 := contDiffAt_fst
  have hv : ContDiffAt ℝ k Res.v 0 := contDiffAt_snd.fst
  exact ((hm.pow n).smul ((hm.smul hA).add (hv.smul hB))).congr_of_eventuallyEq hf

lemma at_zero (hf : Small k n f) : f 0 = 0 := by
  obtain ⟨_, _, _, _, hf⟩ := hf
  simp [hf.self_of_nhds, Res.μ, Res.v]

lemma zero : Small k n (fun _ => (0 : E)) :=
  ⟨_, _, contDiffAt_const (c := 0), contDiffAt_const (c := 0),
    .of_forall fun _ => by rw [smul_zero, smul_zero, add_zero, smul_zero]⟩

lemma add (hf : Small k n f) (hg : Small k n g) : Small k n (fun p => f p + g p) := by
  obtain ⟨_, _, hA, hB, hf⟩ := hf
  obtain ⟨_, _, hC, hD, hg⟩ := hg
  refine ⟨_, _, hA.add hC, hB.add hD, ?_⟩
  filter_upwards [hf, hg] with p hp hq
  rw [hp, hq, ← smul_add, add_add_add_comm, ← smul_add, ← smul_add]

lemma const_smul (hf : Small k n f) (c : ℝ) : Small k n (fun p => c • f p) := by
  obtain ⟨A, B, hA, hB, hf⟩ := hf
  refine ⟨fun p => c • A p, fun p => c • B p,
    contDiffAt_const.smul hA, contDiffAt_const.smul hB, ?_⟩
  filter_upwards [hf] with p hp
  rw [hp, smul_comm c, smul_add c, smul_comm c, smul_comm c]

lemma neg (hf : Small k n f) : Small k n (fun p => -f p) :=
  (hf.const_smul (-1)).congr (.of_forall fun _ => (neg_one_smul ℝ _).symm)

end Small

section

variable {F G : Type*}
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]
  {x : E} {y : F} {f : E → F} {g : F → G}

lemma cdcomp (hg : ContDiffAt ℝ k g y) (hf : ContDiffAt ℝ k f x) (h : f x = y) :
    ContDiffAt ℝ k (fun u => g (f u)) x := by subst y; exact hg.comp _ hf

lemma cdtendsto (hf : ContDiffAt ℝ k f x) (h : f x = y) :
    Tendsto f (𝓝 x) (𝓝 y) := by subst y; exact hf.continuousAt

end

lemma Small.comp {n : ℕ} {f : Res → E} {g : Res → Res}
    (hf : Small k n f) (hg : ContDiffAt ℝ k g 0) (h0 : g 0 = 0)
    (hμ : ∀ p, (g p).μ = p.μ) (hv : ∀ p, (g p).v = p.v) :
    Small k n (fun p => f (g p)) := by
  obtain ⟨A, B, hA, hB, hf⟩ := hf
  refine ⟨_, _, cdcomp hA hg h0, cdcomp hB hg h0, ?_⟩
  filter_upwards [(cdtendsto hg h0).eventually hf] with p hp
  rw [hp, hμ, hv]

/-- Coordinate change germ in rescaled variables. -/
structure IsChange (k : ℕ∞ω) (g : Res → Z) : Prop where
  small : Small k 2 (fun p => g p - p.z)
  equiv : Equivariant g

/-- Lift a coordinate map to all the variables. -/
def onRes (g : Res → Z) (p : Res) : Res := p.put (g p)

/-- Likewise in unscaled variables. -/
def onEvent (g : Event → Z) (p : Event) : Event := p.put (g p)

lemma onRes_cd {g : Res → Z} {p : Res} (hg : ContDiffAt ℝ k g p) :
    ContDiffAt ℝ k (onRes g) p :=
  contDiffAt_fst.prodMk (contDiffAt_snd.fst.prodMk (contDiffAt_snd.snd.fst.prodMk hg))

lemma Equivariant.lift {g : Res → Z} (hg : Equivariant g) :
    ∀ᶠ p in 𝓝 0, onRes g (flipR p) = flipR (onRes g p) := by
  filter_upwards [hg] with p hp
  rw [flipR_apply (onRes g p), onRes, hp]
  rfl

namespace IsChange

variable {f g : Res → Z}

lemma of_le (hf : IsChange k f) {m : ℕ∞ω} (hm : m ≤ k) : IsChange m f :=
  ⟨hf.small.of_le hm, hf.equiv⟩

lemma smooth (hf : IsChange k f) : ContDiffAt ℝ k f 0 :=
  let hz : ContDiffAt ℝ k Res.z 0 := contDiffAt_snd.snd.snd
  (hf.small.smooth.add hz).congr_of_eventuallyEq (.of_forall fun _ => (sub_add_cancel _ _).symm)

lemma zero (hf : IsChange k f) : f 0 = 0 :=
  sub_eq_zero.mp hf.small.at_zero

lemma lift_cd (hf : IsChange k f) : ContDiffAt ℝ k (onRes f) 0 := onRes_cd hf.smooth

lemma lift_zero (hf : IsChange k f) : onRes f 0 = 0 := by rw [onRes, hf.zero]; rfl

lemma tendsto (hf : IsChange k f) : Tendsto (onRes f) (𝓝 0) (𝓝 0) :=
  cdtendsto hf.lift_cd hf.lift_zero

lemma comp (hf : IsChange k f) (hg : IsChange k g) :
    IsChange k (fun p => f (onRes g p)) := by
  constructor
  · have h := hf.small.comp hg.lift_cd hg.lift_zero (fun _ => rfl) (fun _ => rfl)
    exact (h.add hg.small).congr (.of_forall fun _ => (sub_add_sub_cancel _ _ _).symm)
  · filter_upwards [hg.equiv.lift, hg.tendsto.eventually hf.equiv] with p hp hp'
    rw [hp, hp']

lemma face (hf : IsChange k f) : ∀ᶠ p in 𝓝 0, p.μ = 0 → f p = p.z := by
  obtain ⟨_, _, _, _, h⟩ := hf.small
  filter_upwards [h] with p hp h0
  rw [h0, zero_pow (by decide), zero_smul, sub_eq_zero] at hp
  exact hp

lemma exists_inverse (hf : IsChange k f) (hk : k ≠ 0) :
    ∃ g, IsChange k g ∧ ∀ᶠ p in 𝓝 0, f (onRes g p) = p.z := by
  let F (q : Res × Z) := f (q.1.put q.2) - q.1.z
  have hF : ContDiffAt ℝ k F (0, 0) :=
    (cdcomp (f := fun q : Res × Z => q.1.put q.2) hf.smooth
      (contDiffAt_fst.fst.prodMk (contDiffAt_fst.snd.fst.prodMk
        (contDiffAt_fst.snd.snd.fst.prodMk contDiffAt_snd))) rfl).sub contDiffAt_fst.snd.snd.snd
  have hEq : (fun z => F (0, z)) =ᶠ[𝓝 0] fun z => z := by
    have ht : Tendsto (Res.put 0) (𝓝 0) (𝓝 0) := by
      exact Res.vert.continuous.tendsto 0
    filter_upwards [ht.eventually hf.face] with z hz
    change f (Res.put 0 z) - 0 = _
    rw [hz rfl, sub_zero]
  have hd : (fderiv ℝ (fun z => F (0, z)) 0).IsInvertible := by
    rw [hEq.fderiv_eq, fderiv_fun_id]
    exact ⟨ContinuousLinearEquiv.refl ℝ _, rfl⟩
  obtain ⟨g, hg0, hg, hr, hu⟩ := exists_implicit hF hk hEq.self_of_nhds hd
  have he : ∀ᶠ p in 𝓝 0, f (onRes g p) = p.z := hr.mono fun _ hp => sub_eq_zero.mp hp
  have hg' := onRes_cd hg
  have h0 : onRes g 0 = 0 := by rw [onRes, hg0]; rfl
  refine ⟨g, ⟨?_, ?_⟩, he⟩
  · refine (hf.small.neg.comp hg' h0 (fun _ => rfl) (fun _ => rfl)).congr ?_
    filter_upwards [he] with p hp
    rw [neg_sub, hp]; rfl
  have ht : Tendsto (fun p => reflect (g p)) (𝓝 0) (𝓝 0) :=
    (by simpa only [map_zero] using reflect.continuous.tendsto 0 :
      Tendsto reflect (𝓝 0) (𝓝 0)).comp (cdtendsto hg hg0)
  filter_upwards [(tendsto_flipR.prodMk_nhds ht).eventually hu,
    (cdtendsto hg' h0).eventually hf.equiv, he] with p hp h1 h2
  apply hp.mp
  change f (flipR (onRes g p)) - reflect p.z = 0
  rw [h1, h2, sub_self]

end IsChange

/-- Transport from rescaled coordinates to unscaled ones. -/
def unscale (g : Res → Z) (p : Event) : Z :=
  δZ p.μ⁻¹ (g (graph p))

lemma graph_unscale (g : Res → Z) {p : Event} (hp : p.μ ≠ 0) :
    graph (onEvent (unscale g) p) = onRes g (graph p) := by
  rw [onEvent, graph_put, unscale, δZ_inv_cancel' hp]
  rfl

lemma unscale_comp (f g : Res → Z) {p : Event} (hp : p.μ ≠ 0) :
    unscale (fun q => f (onRes g q)) p = unscale f (onEvent (unscale g) p) := by
  rw [unscale, unscale, graph_unscale g hp]
  rfl

lemma unscale_cd {g : Res → Z} {p : Event} (hp : p.μ ≠ 0)
    (hg : ContDiffAt ℝ k g (graph p)) :
    ContDiffAt ℝ k (unscale g) p :=
  contDiffAt_δZ (contDiffAt_fst.inv hp) (hg.comp p (contDiffAt_graph hp)) (inv_ne_zero hp)

namespace IsChange

variable {g : Res → Z}

lemma edge (hg : IsChange k g) : Tendsto (onEvent (unscale g)) edge edge :=
  tendsto_edge eventually_positive <|
    (hg.tendsto.comp tendsto_graph).congr' <|
      eventually_positive.mono fun _ hp => (graph_unscale g hp.ne').symm

lemma unscale_equiv (hg : IsChange k g) :
    ∀ᶠ p in Mel.edge, unscale g (flipE p) = reflect (unscale g p) := by
  filter_upwards [tendsto_graph.eventually hg.equiv] with p hp
  rw [unscale, unscale, graph_flip, hp, δZ_reflect]
  rfl

lemma unscale_smooth (hg : IsChange k g) (hk : k ≠ ∞) :
    ∀ᶠ p in Mel.edge, ContDiffAt ℝ k (unscale g) p := by
  filter_upwards [eventually_positive, tendsto_graph.eventually (hg.smooth.eventually hk)]
    with p hp hp'
  exact unscale_cd hp.ne' hp'

end IsChange

/-! ### Hamiltonian intertwining -/

open ContinuousLinearMap

lemma symp : IsSymp Ω :=
  (isSymp_canon ℝ).prodForm ((isSymp_canon ℝ).smul
    (neg_ne_zero.mpr (inv_ne_zero (by norm_num))))

/-- Hamiltonian vector (in Z) from a function depending on ancillary parameters.
ν includes vertical vectors, the vectors tangent to Z. -/
@[no_expose] def vx (ν : Z →L[ℝ] E) (H : E → ℝ) (x : E) : Z :=
  Ω.inverse ((fderiv ℝ H x).comp ν)

section

variable (ν : Z →L[ℝ] E) {H : E → ℝ} {x : E}

lemma Ω_vx (H : E → ℝ) (x : E) (v : Z) :
    Ω (vx ν H x) v = fderiv ℝ H x (ν v) := by
  rw [vx, symp.apply_inverse, comp_apply]

lemma contDiffAt_vx (h : ContDiffAt ℝ k H x) {n : ℕ∞ω} (hn : n + 1 ≤ k) :
    ContDiffAt ℝ n (vx ν H) x :=
  (Ω.inverse.comp ((compL ℝ Z E ℝ).flip ν)).contDiff.comp_contDiffAt x (h.fderiv_right hn)

lemma vx_congr {G : E → ℝ} (h : H =ᶠ[𝓝 x] G) :
    vx ν H x = vx ν G x :=
  symp.ext_right fun v => by rw [Ω_vx, Ω_vx, h.fderiv_eq]

lemma vx_zero (x : E) : vx ν (fun _ => 0) x = 0 :=
  symp.eq_zero fun v => by rw [Ω_vx, fderiv_fun_const, Pi.zero_apply, zero_apply]

end

/-- Coordinate change conjugates Hamiltonian K to H at an event. -/
structure Intertwines (K H : Event → ℝ) (g : Event → Z) (p : Event) : Prop where
  canonical : ∀ u v, Ω (fderiv ℝ g p (Event.vert u)) (fderiv ℝ g p (Event.vert v)) = Ω u v
  deriv : Dx p (1, 0, vx Event.vert K p) g (vx Event.vert H (onEvent g p))

lemma dx_onEvent {g : Event → Z} {p v : Event} {y : Z}
    (h : Dx p v g y) : Dx p v (onEvent g) (v.put y) :=
  (Dx.id p v).fst.prodMk ((Dx.id p v).snd.fst.prodMk h)

lemma dx_fderiv {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {f : E → F} {x : E}
    (hf : ContDiffAt ℝ k f x) (hk : k ≠ 0) (u : E) :
    Dx x u f (fderiv ℝ f x u) := Dx.fderiv (hf.differentiableAt hk) u

namespace Intertwines

variable {K H L : Event → ℝ} {f g : Event → Z} {p : Event}

lemma comp (hf : Intertwines L H f (onEvent g p)) (hg : Intertwines K L g p) :
    Intertwines K H (fun q => f (onEvent g q)) p := by
  constructor
  · intro u v
    have hd (u : Z) := ((Dx.fderiv hf.deriv.diff _).comp
      (dx_onEvent (Dx.fderiv hg.deriv.diff (Event.vert u)))).eq
    rw [hd, hd]
    exact (hf.canonical (fderiv ℝ g p (Event.vert u)) (fderiv ℝ g p (Event.vert v))).trans
      (hg.canonical u v)
  · exact hf.deriv.comp (dx_onEvent hg.deriv)

lemma congr (hg : Intertwines K H g p) (h : f =ᶠ[𝓝 p] g) :
    Intertwines K H f p := by
  constructor
  · intro u v
    rw [h.fderiv_eq]; exact hg.canonical u v
  · have eq : onEvent f p = onEvent g p := congrArg p.put h.self_of_nhds
    rw [eq]; exact hg.deriv.congr_of_eventuallyEq h

lemma congr_source (hg : Intertwines K H g p) (h : L =ᶠ[𝓝 p] K) :
    Intertwines L H g p := by
  refine ⟨hg.canonical, ?_⟩
  rw [vx_congr _ h]
  exact hg.deriv

end Intertwines

/-- A normalization step. -/
def Reduces (K H : Event → ℝ) : Prop :=
  ∃ g, IsChange 15 g ∧ ∀ᶠ p in edge, Intertwines K H (unscale g) p

lemma Reduces.trans {K L H : Event → ℝ} (hg : Reduces K L) (hf : Reduces L H) :
    Reduces K H := by
  obtain ⟨f, hf, hf'⟩ := hf
  obtain ⟨g, hg, hg'⟩ := hg
  refine ⟨_, hf.comp hg, ?_⟩
  filter_upwards [hg', hg.edge.eventually hf', eventually_edge_nhds eventually_positive]
    with p h1 h2 hp
  exact (h2.comp h1).congr (hp.mono fun _ h => unscale_comp f g h.ne')

lemma Reduces.congr_source {K L H : Event → ℝ} (hg : Reduces K H) (h : L =ᶠ[edge] K) :
    Reduces L H := by
  obtain ⟨g, hg, hg'⟩ := hg
  refine ⟨g, hg, ?_⟩
  filter_upwards [hg', eventually_edge_nhds h] with p hp hp'
  exact hp.congr_source hp'

/-- Normalization: we can conjugate μ times an analytic scaled Hamiltonian
to zero by an actual canonical change smooth to high finite order at the edge,
with size control in the scaled variables. -/
def NormalSpec : Prop :=
  ∀ h : Res → ℝ, ContDiffAt ℝ ω h 0 → Invariant h →
    Reduces (fun _ => 0) (fun p => p.μ * h (graph p))

end OAI.MathematicalPhysics.NewtonianGravity.Two.Loss.Mel

/-!
## Osculating elements, and the cut between early and late dynamics

We use units such that the inner Kepler parameter is 1 (`Model`). A launch is
a state determined by:

* outer velocity direction φ (angle),
* outer speed u,
* inner anomaly w (the universal Kepler anomaly),
* inner Kepler elements, in coordinates x consisting of
  (total angular momentum j, (relative angle θ, inner angular momentum l),
    (delay τ, twice binding f)).

These are osculating elements: they pertain to the gravitational field with
the exterior potential omitted, not the real trajectory.

The launch is also parametrized by a scale e. Physical values corresponding
to (w, j, θ, l, τ, f) are (w/e, j/e³, θ, l/e, τ/e³, e²f), so this is redundancy.
We will change scales as we go.

This file also gives the two main intermediate statements: an early chart
propagating to launch data; and a result on bound tails from such data.
-/

namespace OAI.MathematicalPhysics.NewtonianGravity.Two.Loss.Mel

open Triple

structure Model where
  s : Split
  m : M
  pos : m.Pos
  unit : s.k m = 1

def Model.Feasible (m : Model) (p : Pt 2) : Prop :=
  p ∈ m.s.dom m.m ∧ m.s.H m.m p = 1 / 2

abbrev Pair := V 2 × V 2

def dir (φ : ℝ) : V 2 := azimuth 2 φ (axis 2 0)
def tans (φ : ℝ) : V 2 := azimuth 2 φ (axis 2 1)

/-- Inner elements: ((absolute angle, angular momentum), twice binding). -/
abbrev Elem := (ℝ × ℝ) × ℝ

namespace Elem

def axis (b : Elem) : V 2 := dir b.1.1
def twist (b : Elem) : V 2 := b.1.2 • tans b.1.1
def energy (b : Elem) : ℝ := - b.2 / 2

def time (b : Elem) (w : ℝ) : ℝ := Kepler.time 1 b.energy b.twist w
def rad (b : Elem) (w : ℝ) : ℝ := Kepler.rad 1 b.energy b.twist w
def pos (b : Elem) (w : ℝ) : V 2 := Kepler.pos 1 b.energy b.axis b.twist w
def pair (b : Elem) (w : ℝ) : Pair :=
  (b.pos w, Kepler.vel 1 b.energy b.axis b.twist w)

def Valid (b : Elem) : Prop := 0 < 1 - b.2 * b.1.2 ^ 2

end Elem

/-- Outer free elements: angle, speed, clock, angular momentum. -/
def free (φ u t L : ℝ) : Pair :=
  ((t * u) • dir φ - (L / u) • tans φ, u • dir φ)

def state (e : ℝ) (X Y : Pair) : Pt 2 :=
  (((e ^ 3)⁻¹ • X.1, (e ^ 2)⁻¹ • Y.1), X.2, e • Y.2)

namespace Coords

abbrev z (x : Coords) := x.2
abbrev j (x : Coords) := x.1
abbrev θ (x : Coords) := x.z.1.1
abbrev l (x : Coords) := x.z.1.2
abbrev τ (x : Coords) := x.z.2.1
abbrev f (x : Coords) := x.z.2.2

def elem (x : Coords) (φ : ℝ) : Elem := ((φ + x.θ, x.l), x.f)
def clock (x : Coords) (w : ℝ) : ℝ := (x.elem 0).time w - x.τ
def impact (x : Coords) (e : ℝ) : ℝ := x.j - e ^ 2 * x.l

end Coords

def launch (e φ u w : ℝ) (x : Coords) : Pt 2 :=
  state e (free φ u (x.clock w) (x.impact e)) ((x.elem φ).pair w)

def LaunchScale : Prop :=
  ∀ {a : ℝ}, 0 < a → ∀ e φ u w x,
    launch (a * e) φ u (a * w) (δ a x) = launch e φ u w x

def packet (p : FP.Param) : Coords :=
  (p.2.2, p.1, p.2.1, 1)

def Model.Reaches (m : Model) (p q : Pt 2) : Prop :=
  ∃ t φ, 0 ≤ t ∧ m.s.Pass m.m t p (mapPt (azimuth 2 φ) q)

/-- Launch parameters from the early chart; `X` gives osculating coordinates and
`u` the speed, `d` an energy correction. -/
structure Splice (X : Res → Coords) (u d : Res → ℝ) : Prop where
  small : Small 15 2 (fun p => X p - p.2.2)
  speed : ContDiffAt ℝ 15 u 0
  correction : ContDiffAt ℝ 15 d 0
  eqn : ∀ᶠ p in 𝓝 0, 0 < u p ∧
    u p ^ 2 = 1 + p.μ ^ 2 * ((X p).f + p.μ * d p)

def cut (a : ℝ × Coords) : Res :=
  (a.1, a.1 * Real.log a.1, a.2)

lemma continuous_cut : Continuous cut :=
  continuous_fst.prodMk ((Real.continuous_mul_log.comp continuous_fst).prodMk continuous_snd)

@[simp] lemma cut_at (z : Coords) : cut (0, z) = (0, 0, z) := by simp [cut]

lemma tendsto_cut : Tendsto cut (𝓝 0) (𝓝 0) := by
  have e : cut 0 = 0 := cut_at 0
  simpa only [e] using continuous_cut.tendsto 0

def Early (m : Model) : Prop :=
  ∃ (r : ℝ) (P : ℝ → Coords → Pt 2), 0 < r ∧
    (∀ c x, Good r c x → IsSectionAt m.s m.m (P c) x) ∧ Covers m.s m.m P ∧
    ∃ X u d, Splice X u d ∧
      ∀ᶠ a in 𝓝 (0 : ℝ × Coords), 0 < a.1 →
        let q := launch a.1 0 (u (cut a)) 1 (X (cut a))
        m.Feasible q ∧ Earlier r a.1 a.2 (fun c x => m.Reaches (P c x) q)

abbrev TailData := ℝ × ℝ × ℝ × FP.Param

def send (a : TailData) : Pt 2 :=
  launch a.1 0 a.2.1 a.2.2.1 (packet a.2.2.2)

def Tail (m : Model) : Prop :=
  ∃ B : ℝ, B ≠ 0 ∧
    ∀ t : ℝ, 0 < t → t < 1 →
      ∃ F : TailData → ℝ, ContDiffAt ℝ 15 F (0, 1, t, 0) ∧
        (∀ i : FP.Test, i.diff (fun p => F (0, 1, t, p)) = B * i.cutoff t) ∧
        ∀ᶠ a in 𝓝 ((0, 1, t, 0) : TailData), 0 < a.1 → m.Feasible (send a) →
          Detect m.s m.m (send a) (a.1 ^ 2 * (1 + a.1 ^ 3 * F a))

end OAI.MathematicalPhysics.NewtonianGravity.Two.Loss.Mel
