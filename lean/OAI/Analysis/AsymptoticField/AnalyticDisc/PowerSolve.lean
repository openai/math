module

public import OAI.Analysis.AsymptoticField.AnalyticDisc.Solve
public import OAI.Analysis.AsymptoticField.AnalyticDisc.DiscMap
import OAI.Analysis.AsymptoticField.AnalyticDisc.RestrictedRegularity
import OAI.Analysis.AsymptoticField.AnalyticDisc.DCoeffBasic

/-!
# Power solve

A quantitative implicit function theorem for boxes. For a regular
iteration with known fixed point we solve for the fixed point as we
vary a parameter near the reference parameter. Hypothesis on the
linearized step at reference: a power estimate in the box, allowing an
initial loss but with spectral radius less than one. We don't need to
quantify *how far* the spectral radius is from one for the size of the
parameter domain — a feature of the ultrametric context.

We only require the power estimate for the derivative in the unknown
directions. Both inputs and unknowns can be constrained to subspaces;
we ask the box be solid (a neighborhood of zero in a subspace)
for the unknowns but not the inputs. Ambient powers of `lineDeriv`
suffice because this agrees with a continuous linear operator on this
subspace.

Main theorem: `PowerSolve.solve`. Application: wake step in Paper II A10.
-/

open scoped OAI.Analysis.NormEstimates

namespace OAI.Analysis.AsymptoticField

public section
namespace AnalyticDisc
open Set Filter Topology
open scoped Pointwise

variable [Scale]
variable {X Y : Type*} [NormedAddCommGroup X] [NormedSpace 𝓡 X]
  [NormedAddCommGroup Y] [NormedSpace 𝓡 Y]
  {a : Set X} {b : Set Y} {V : Submodule 𝓡 Y}

namespace PowerSolve

/-- A box that's a neighborhood of zero in the subspace. -/
structure Solid (V : Submodule 𝓡 Y) (b : Set Y) : Prop extends IsBox b where
  sub : b ⊆ V
  thick : {y : V | y.val ∈ b} ∈ 𝓝 0

theorem Solid.absorb (hb : Solid V b) {y} (hy : y ∈ V) :
    ∃ c : 𝓡, ∃ z ∈ b, y = c • z := by
  obtain ⟨c, hc⟩ := (absorbent_nhds_zero (𝕜 := 𝓡) hb.thick ⟨y, hy⟩).exists
  obtain ⟨z, hz, he⟩ := hc (mem_singleton _)
  exact ⟨c, z, hz, congrArg Subtype.val he.symm⟩

/-! ## Invariant box

Modify the box so the step L maps it into τ times itself.
-/

section

/-- A homogeneous map, continuous linear on the given subspace. This lets
us talk directly about powers of the ambient line derivative. -/
structure LinearOn (V : Submodule 𝓡 Y) (L : Y → Y) : Prop where
  maps : MapsTo L V V
  cont : ContinuousOn L V
  add {x y} (hx : x ∈ V) (hy : y ∈ V) : L (x + y) = L x + L y
  smul (a : 𝓡) (x : Y) : L (a • x) = a • L x

variable {L : Y → Y}

theorem LinearOn.zero (h : LinearOn V L) : L 0 = 0 := by
  simpa using h.smul 0 0

theorem LinearOn.iterate (h : LinearOn V L) (n) : LinearOn V (L^[n]) := by
  induction n with
  | zero => exact ⟨fun _ => id, continuousOn_id, fun _ _ => rfl, fun _ _ => rfl⟩
  | succ n ih =>
    rw [Function.iterate_succ]
    exact ⟨ih.maps.comp h.maps, ih.cont.comp h.cont h.maps,
      fun hx hy => by simp only [Function.comp_apply, h.add hx hy, ih.add (h.maps hx) (h.maps hy)],
      fun _ _ => by simp only [Function.comp_apply, h.smul, ih.smul]⟩

private theorem invariant (hb : Solid V b) (hL : LinearOn V L)
    {τ d : 𝓡} (ht : τ ≠ 0) (h : ∀ n, MapsTo (L^[n]) (d • b) (τ ^ n • b)) :
    ∃ k, IsBox k ∧ k ⊆ b ∧ d • b ⊆ k ∧ MapsTo L k (τ • k) := by
  let k : Set Y := {y | ∀ n, L^[n] y ∈ τ ^ n • b}
  have sub : k ⊆ b := fun _ hx => by simpa using hx 0
  have vk : k ⊆ V := sub.trans hb.sub
  have disk : IsDisk k := {
    zero := fun n => by rw [(hL.iterate n).zero]; exact (hb.scale _).zero
    add := fun _ _ hx hy n => by
      rw [(hL.iterate n).add (vk hx) (vk hy)]
      exact (hb.scale _).add (hx n) (hy n)
    smul := fun _ _ ha hx n => by
      rw [(hL.iterate n).smul]
      exact (hb.scale _).smul ha (hx n) }
  have closed : IsClosed k := by
    apply isSeqClosed_iff_isClosed.mp
    intro u x hu e n
    have ev := Eventually.of_forall (f := atTop) (fun i => vk (hu i))
    have hx := hb.isClosed.mem_of_tendsto e (.of_forall fun i => sub (hu i))
    have m := (hL.iterate n).cont x (hb.sub hx)
    exact (hb.scale _).isClosed.mem_of_tendsto
      (m.tendsto.comp (tendsto_nhdsWithin_iff.mpr ⟨e, ev⟩))
      (.of_forall fun i => hu i n)
  refine ⟨k, ⟨disk, closed, hb.isBounded.subset sub⟩, sub,
    fun _ hx n => h n hx, fun x hx => ?_⟩
  rw [mem_smul_set_iff_inv_smul_mem₀ ht]
  intro n
  rw [(hL.iterate n).smul, ← mem_smul_set_iff_inv_smul_mem₀ ht, smul_smul, ← pow_succ']
  exact hx (n + 1)

end

variable [IsUltrametricDist Y] [CompleteSpace Y]

/-! ## Quadratic Schwarz estimate -/

omit [IsUltrametricDist Y] [CompleteSpace Y] in
private theorem bdisk (hb : IsBox b) :
    ∃ c, ∀ {f : 𝓡 → Y}, Disc f → (∀ z, ‖z‖ < 1 → f z ∈ b) → BDisc f c := by
  obtain ⟨c, h⟩ := (Metric.isBounded_iff_subset_closedBall 0).mp hb.isBounded
  exact ⟨c, fun hf hm => ⟨fun hr => hf _ hr, fun hz => by simpa using h (hm _ hz)⟩⟩

private theorem divide {f : 𝓡 → Y} (hf : Disc f) (hb : IsBox b)
    (hm : ∀ z, ‖z‖ < 1 → f z ∈ b)
    {p : 𝓡} (hp : 1 < ‖p‖) :
    Disc (dslope f 0) ∧ ∀ z, ‖z‖ < 1 → dslope f 0 z ∈ p • b := by
  obtain ⟨_, h⟩ := bdisk hb
  have hg := (h hf hm).dslope_zero
  have aux {z : 𝓡} (hz : ‖z‖ < 1) (ne : z ≠ 0) : dslope f 0 z ∈ p • b := by
    rw [← inv_smul_smul₀ ne (dslope f 0 z), smul_dslope_zero,
      ← mem_smul_set_iff_inv_smul_mem₀ ne, smul_smul]
    apply hf.schwarz hb.toIsDisk hb.isClosed hm hz
    rw [norm_mul]
    exact lt_mul_of_one_lt_right (norm_pos_iff.mpr ne) hp
  refine ⟨fun _ hr => hg.tate hr, fun z hz => ?_⟩
  by_cases ne : z = 0
  · subst z
    have e : Tendsto (dslope f 0) (𝓝[≠] 0) _ :=
      hg.continuousAt_zero.tendsto.mono_left nhdsWithin_le_nhds
    apply (hb.scale p).isClosed.mem_of_tendsto e
    filter_upwards [eventually_nhdsWithin_of_eventually_nhds
      (continuous_norm.continuousAt.eventually (gt_mem_nhds hz)),
      self_mem_nhdsWithin] with z hz ne
    exact aux hz ne
  · exact aux hz ne

/-- Quadratic Schwarz estimate in a box; like the first-order one, with
strict slack to avoid any saturation hypothesis. -/
theorem schwarz2 {f : 𝓡 → Y} (hf : Disc f) (hb : IsBox b)
    (hm : ∀ z, ‖z‖ < 1 → f z ∈ b)
    {z q : 𝓡} (hz : ‖z‖ < 1) (hq : ‖z‖ < ‖q‖) :
    f z - f 0 - z • deriv f 0 ∈ (z * q) • b := by
  obtain ⟨r, hr, hr'⟩ := exists_between hq
  obtain ⟨x, rfl⟩ := NormSurj.exists_eq (K := 𝓡) ((norm_nonneg _).trans_lt hr)
  have xp := (norm_nonneg _).trans_lt hr
  obtain ⟨d, m⟩ := divide hf hb hm (p := q / x) (by rwa [norm_div, one_lt_div xp])
  have B := hb.scale (q / x)
  have h := d.schwarz B.toIsDisk B.isClosed m hz hr
  rw [dslope_same, smul_smul, mul_div_cancel₀ _ (norm_pos_iff.mp xp)] at h
  rw [← smul_dslope_zero, ← smul_sub, mul_smul]
  exact smul_mem_smul_set h

/-! ## Linearity -/

/-- Line derivative as a continuous linear operator on the subspace. -/
theorem linear {f : Y → Y} {c : 𝓡} (hb : Solid V b) (hf : RigOn f b)
    (hm : MapsTo f b (c • b)) : LinearOn V (lineDeriv 𝓡 f 0) := by
  let D := lineDeriv 𝓡 f 0
  let g : V → Y := fun x => f x
  let P : Set V := {x | x.val ∈ b}
  have B := hb.scale c
  have disc {x y} (hx : x ∈ b) (hy : y ∈ b) : Disc (fun t => f (x + t • y)) :=
    hf (by fun_prop) fun _ ht => hb.add hx (hb.smul ht.le hy)
  have diff : DifferentiableAt 𝓡 g 0 := by
    have R : DiscRegion 𝓡 P P := ⟨hb.thick,
      fun _ _ hx hy _ ht => hb.add hx (hb.smul ht.le hy)⟩
    obtain ⟨C, hc⟩ := bdisk B
    have H : DiscMap 𝓡 P P g C := fun _ hx _ hy =>
      hc (disc hx hy) (fun _ ht => hm (R.add_smul hx hy ht))
    exact H.differentiableAt R hb.zero
  have e (x : V) : D x = fderiv 𝓡 g 0 x :=
    show lineDeriv 𝓡 g 0 x = _ from diff.lineDeriv_eq_fderiv
  change LinearOn V D
  refine ⟨?_, ?_, ?_, fun a x => lineDeriv_smul⟩
  · intro x hx
    obtain ⟨a, y, hy, rfl⟩ := hb.absorb hx
    obtain ⟨p, hp⟩ := NormedField.exists_lt_norm 𝓡 1
    have h := (divide (disc hb.zero hy) B
      (fun _ ht => hm (hb.add hb.zero (hb.smul ht.le hy))) hp).2 0 (by simp)
    rw [dslope_same, smul_smul] at h
    obtain ⟨z, hz, he⟩ := h
    change _ = lineDeriv 𝓡 f 0 y at he
    change lineDeriv 𝓡 f 0 _ ∈ V
    rw [lineDeriv_smul, ← he]
    exact V.smul_mem _ (V.smul_mem _ (hb.sub hz))
  · apply continuousOn_iff_continuous_domRestrict.mpr
    change Continuous (fun x : V => D x)
    rw [funext e]
    exact (fderiv 𝓡 g 0).continuous
  · intro x y hx hy
    let u : V := ⟨x, hx⟩
    let v : V := ⟨y, hy⟩
    change D (u + v : V) = D u + D v
    rw [e, e, e, map_add]

/-! ## Implicit solution -/

/-- Normalized problem. No smallness or contraction assumed yet. -/
structure Problem (F : X → Y → Y) (a : Set X) (b : Set Y) (V : Submodule 𝓡 Y) (c : 𝓡) :
    Prop where
  disk : IsDisk a
  solid : Solid V b
  rig : RigOn (Function.uncurry F) (a ×ˢ b)
  maps : MapsTo (Function.uncurry F) (a ×ˢ b) (c • b)
  zero : F 0 0 = 0

variable {F : X → Y → Y} {c : 𝓡}

theorem Problem.linear (H : Problem F a b V c) :
    LinearOn V (lineDeriv 𝓡 (F 0) 0) := by
  have m : MapsTo (fun y => ((0 : X), y)) b (a ×ˢ b) := fun _ hy => ⟨H.disk.zero, hy⟩
  exact PowerSolve.linear H.solid (H.rig.comp ((RigOn.const 0).prodMk RigOn.id) m)
    (H.maps.comp m)

/-- Expand in parameters on a parabolically small domain. -/
theorem Problem.taylor (H : Problem F a b V c) {ε q : 𝓡}
    (he : ε ≠ 0) (hs : ‖ε‖ < 1) (hq : ‖ε‖ < ‖q‖)
    {x : X} (hx : x ∈ ε ^ 2 • a) {y : Y} (hy : y ∈ b) :
    F x (ε • y) - ε • lineDeriv 𝓡 (F 0) 0 y ∈ (ε * q) • (c • b) := by
  have B := H.solid.scale c
  have h1 : F 0 (ε • y) - ε • lineDeriv 𝓡 (F 0) 0 y ∈ (ε * q) • (c • b) := by
    let g (t : 𝓡) := ((0 : X), t • y)
    have m t (ht : ‖t‖ < 1) : g t ∈ a ×ˢ b := ⟨H.disk.zero, H.solid.smul ht.le hy⟩
    have disc : Disc (fun t => F 0 (t • y)) :=
      H.rig (p := g) (by unfold g; fun_prop) m
    simpa only [zero_smul, H.zero, sub_zero, lineDeriv, zero_add] using
      schwarz2 disc B (fun t ht => H.maps (m t ht)) hs hq
  have h2 : F x (ε • y) - F 0 (ε • y) ∈ (ε * q) • (c • b) := by
    apply H.rig.schwarz (x := (x, ε • y)) (y := (0, ε • y)) (δ := ε ^ 2)
      (H.disk.prod H.solid.toIsDisk) B.toIsDisk B.isClosed H.maps
    · rw [norm_pow]
      exact pow_lt_one₀ (norm_nonneg _) hs (by decide)
    · rw [norm_pow, sq, norm_mul]
      exact mul_lt_mul_of_pos_left hq (norm_pos_iff.mpr he)
    · exact ⟨H.disk.zero, H.solid.smul hs.le hy⟩
    · obtain ⟨z, hz, rfl⟩ := hx
      exact ⟨(z, 0), ⟨hz, H.solid.zero⟩, Prod.ext (sub_zero _).symm
        ((smul_zero _).trans (sub_self _).symm)⟩
  simpa only [sub_add_sub_cancel] using (B.scale _).add h2 h1

/-- Solve on a parameter ball with only quadratic radius loss. If `F` maps
the unknown box `b` into `c • b` and the n-th power of its linearization maps
`d • b` into `τ ^ n • b`, take unknown radius ε satisfying
`‖ε‖ < min 1 ‖τ * d / c‖`. -/
theorem solve (H : Problem F a b V c) (hc : c ≠ 0) {τ d : 𝓡} (ht : ‖τ‖ < 1)
    (hpow : ∀ n, MapsTo ((lineDeriv 𝓡 (F 0) 0)^[n]) (d • b) (τ ^ n • b))
    {ε : 𝓡} (he : ε ≠ 0) (hs : ‖ε‖ < 1) (hq : ‖ε‖ < ‖τ * d / c‖) :
    ∃ G, RigOn G (ε ^ 2 • a) ∧ ∀ x ∈ ε ^ 2 • a, G x ∈ ε • b ∧ F x (G x) = G x := by
  have ne : τ ≠ 0 := by
    rintro rfl
    simp at hq
    exact not_lt_of_ge (norm_nonneg _) hq
  obtain ⟨k, K, sub, inner, lin⟩ := invariant H.solid H.linear ne hpow
  have incl : ε • k ⊆ ε • b := image_mono sub
  have hr : RigOn (Function.uncurry F) ((ε ^ 2 • a) ×ˢ (ε • k)) := by
    apply H.rig.mono (prod_mono _ (incl.trans (H.solid.smul_subset hs.le)))
    apply H.disk.smul_subset
    rw [norm_pow]
    exact pow_le_one₀ (norm_nonneg _) hs.le
  have hm : ∀ x ∈ ε ^ 2 • a, ∀ y ∈ ε • k, F x y ∈ τ • ε • k := by
    rintro x hx _ ⟨y, hy, rfl⟩
    have r := H.taylor he hs hq hx (sub hy)
    rw [smul_smul, mul_assoc, div_mul_cancel₀ _ hc, mul_smul, mul_smul] at r
    have lift : ε • τ • d • b ⊆ ε • τ • k := image_mono (image_mono inner)
    rw [smul_comm]
    simpa using ((K.scale _).scale _).add (lift r) (smul_mem_smul_set (lin hy))
  obtain ⟨G, hG, map, hg⟩ := (K.scale ε).solve F hr ht hm
  exact ⟨G, hG, fun x hx => ⟨incl (map hx), hg x hx⟩⟩

end PowerSolve
end AnalyticDisc

end

end OAI.Analysis.AsymptoticField
