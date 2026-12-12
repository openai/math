import OAI.Geometry.Skein.TorusSlopes.SlopeLinks

/-!
Axial ribbons in a product are isotopic when their base point and transverse vector vary within the
allowed region.
-/

/-! ## Moving axial circles across a connected surface -/

namespace OAI.Geometry.Skein.FramedCurve.Ribbon

noncomputable section

set_option backward.isDefEq.respectTransparency false

open Manifold.Gluing Manifold.Cutting Manifold.TorusGluing Manifold.Surface
open Set Function Filter _root_.Topology FramedFamily ExoticSphere.Decomposition FramedCurve

variable {m n : ℕ} {P : OpenManifold m} {Y : OpenManifold n} [T2Space Y.X]

private local instance : T2Space (smoothCircle.prod Y).X :=
  inferInstanceAs (T2Space (Circle × Y.X))

lemma axial_smoothFamily [T2Space P.X] {u : Set P.X} (cu : IsCompact u) {p : P.X → Y.X} {v}
    (sp : ∀ x ∈ u, SmoothAt P Y p x)
    (av : ∀ x ∈ u, VelocityAlong P Y p v u x)
    (ne : ∀ x ∈ u, v x ≠ 0) :
    ∃ a, SmoothFamily P u a ∧ ∀ x (hx : x ∈ u), a x = axial Y (p x) (v x) (ne x hx) := by
  have cp : IsCompact (total u (fun _ => (univ : Set Circle))) :=
    cu.prod isCompact_univ
  have fl : RibbonFamily P (smoothCircle.prod Y) u (fun x => {z | z.2 = p x}) (fun z => (0,v z.1)) := by
    refine RibbonFamily.image (M := smoothCircle) cp ?_ (f := fun z => (z.2, p z.1)) ?_ ?_ ?_ ?_ ?_
      ?_
    · intro z _
      let : T2Space smoothCircle.X := inferInstanceAs (T2Space Circle)
      have c : EmbeddedArc smoothCircle .loop id :=
        ⟨fun _ _ => localDiffeoAt_id.immersionAt, injOn_id _⟩
      have m := c.interiorPoint (x := z.2) trivial not_false
      rw [image_id] at m
      exact LocalFamilyParametrization.const m
    · exact fun _ hz => smoothAt_snd.pair (smoothAt_fst.comp_smoothMap (sp _ hz.1))
    · exact fun z _ => immersionAt_level (B := Y) smoothCircle (p z.1) z.2
    · exact fun _ _ _ _ _ _ e => congrArg Prod.fst e
    · intro x _
      ext ⟨z, y⟩
      exact ⟨by rintro ⟨_,_,e⟩; exact congrArg Prod.snd e.symm,
        fun h => ⟨z, trivial, Prod.ext rfl (Eq.symm h)⟩⟩
    · exact fun z hz => (VelocityAlong.zero smoothAt_snd.smoothGermWithin).pair
        ((av _ hz.1).pre smoothAt_fst.smoothGermWithin hz (eventually_mem_nhdsWithin.mono (fun _ h => h.1)))
    · intro z hz w _
      change derivAt smoothCircle (smoothCircle.prod Y) (fun t => (id t, p z.1)) z.2 w ≠ (0, v z.1)
      rw [smoothAt_id.d_pair (smoothAt_const _), d_const]
      exact fun e => ne _ hz.1 (congrArg Prod.snd e.symm)
  obtain ⟨a, r, h⟩ := fl.exists_smoothFamily
  refine ⟨a, r, fun x hx => ?_⟩
  apply Ribbon.ext
  · rw [axial_s, (h x hx).1]
  · intro z hz
    rw [(h x hx).1] at hz
    rw [axial_v (by rw [axial_s]; exact hz)]
    exact (h x hx).2 z hz

private def holdsOver (u : Set Y.X) (a : Ribbon (smoothCircle.prod Y)) : Prop :=
  a.s ⊆ Prod.snd ⁻¹' u

lemma axial_path {u : Set Y.X} {p : ℝ → Y.X} {v : ℝ → ModelSpace Y}
    (sp : ∀ t ∈ seg, SmoothAt R Y p t)
    (av : ∀ t ∈ seg, VelocityAlong R Y p v seg t)
    (ne : ∀ t ∈ seg, v t ≠ 0)
    (sub : MapsTo p seg u) :
    IsotopicIn (fun a => a.s ⊆ Prod.snd ⁻¹' u)
      (axial Y (p 0) (v 0) (ne 0 seg_zero)) (axial Y (p 1) (v 1) (ne 1 seg_one)) := by
  obtain ⟨a, r, e⟩ := axial_smoothFamily (P := R) compact_seg sp av ne
  refine ⟨a, e _ seg_zero, e _ seg_one, r, fun t ht => ?_⟩
  dsimp only
  rw [e t ht, axial_s]
  exact fun z (h : z.2 = _) => show z.2 ∈ u from h.symm ▸ sub ht

lemma axial_congr {p q : Y.X} {v w hv hw} (hp : p = q) (hw' : v = w) :
    axial Y p v hv = axial Y q w hw := by subst q w; rfl

open Skein TangleCategory

lemma axial_isotopic_frame (hn : 2 ≤ n) {u : Set Y.X} {p : Y.X} (hp : p ∈ u)
    {v w hv hw} :
    IsotopicIn (fun a => a.s ⊆ Prod.snd ⁻¹' u)
      (axial Y p v hv) (axial Y p w hw) := by
  have rk : 1 < Module.rank ℝ (ModelSpace Y) := by
    rw [← Module.finrank_eq_rank, Y.atlas.dim]
    exact_mod_cast (show 1 < n from hn)
  have conn := (isConnected_compl_singleton_of_one_lt_rank rk (0 : ModelSpace Y)).isPreconnected
  refine conn.induction₂ (fun x y => ∀ hx hy, IsotopicIn (holdsOver u)
    (axial Y p x hx) (axial Y p y hy)) ?_ ?_ ?_ hv hw hv hw
  · intro x hx
    obtain ⟨r, pos, sub⟩ := Metric.mem_nhds_iff.mp
      (isClosed_singleton.isOpen_compl.mem_nhds hx)
    filter_upwards [mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds x pos)]
      with y hy
    intro nx ny
    let z : ℝ → ModelSpace Y := fun t => (1-t) • x + t • y
    have nz : ∀ t ∈ seg, z t ≠ 0 := fun t ht => sub
      (convex_ball x r (Metric.mem_ball_self pos) hy (sub_nonneg.mpr ht.2) ht.1 (sub_add_cancel 1 t))

    have az : ∀ t ∈ seg, VelocityAlong R Y (fun _ => p) z seg t := fun t ht =>
      ((velocityAlong_level x ht).smul
        ((smoothAt_const (1 : ℝ)).sub smoothAt_id).smoothGermWithin ht).add
        ((velocityAlong_level y ht).smul smoothAt_id.smoothGermWithin ht) ht
    have h := axial_path (fun _ _ => smoothAt_const p) az nz (fun _ _ => hp)
    rw [axial_congr (hw := nx) rfl (by simp [z]), axial_congr (v := z 1) (hw := ny) rfl
        (by simp [z])] at h
    exact h
  · exact fun _ _ _ _ hy _ a b nx nz => (a nx hy).trans (b hy nz)
  · exact fun _ _ _ _ a ny nx => (a nx ny).symm

lemma axial_isotopicIn (hn : 2 ≤ n) {u : Set Y.X}
    (hou : IsOpen u) (hcu : IsPreconnected u)
    {p q : Y.X} (hp : p ∈ u) (hq : q ∈ u)
    {v w hv hw} :
    IsotopicIn (fun a => a.s ⊆ Prod.snd ⁻¹' u)
      (axial Y p v hv) (axial Y q w hw) := by
  refine IsotopicIn.trans ?_ (axial_isotopic_frame hn hq (hv := hv))
  refine hcu.induction₂ (fun x y => IsotopicIn (holdsOver u)
    (axial Y x v hv) (axial Y y v hv)) ?_
    (fun _ _ _ _ _ _ => IsotopicIn.trans) (fun _ _ _ _ => IsotopicIn.symm) hp hq
  intro x hx
  obtain ⟨c, hc⟩ : ∃ c : PartialDiffeo Y (TangleCategory.Euclidean n), x ∈ c.source :=
    Y.atlas.exists_euclidean_chart _
  let a : Skein.Euclidean n := c x
  have ha : a ∈ c.target := c.map_source hc
  have xu : c.symm a ∈ u := by rwa [show c.symm a = x from c.left_inv hc]
  obtain ⟨r, pos, sub⟩ := Metric.mem_nhds_iff.mp
    (show c.target ∩ c.symm ⁻¹' u ∈ 𝓝 a from inter_mem (c.open_target.mem_nhds ha)
      ((localDiffeoAt_partialDiffeo c.symm ha).continuous.preimage_mem_nhds (hou.mem_nhds xu)))

  filter_upwards [eventually_mem_nhdsWithin,
    mem_nhdsWithin_of_mem_nhds (c.open_source.mem_nhds hc),
    mem_nhdsWithin_of_mem_nhds
      ((localDiffeoAt_partialDiffeo c hc).continuous.preimage_mem_nhds (Metric.ball_mem_nhds a pos))]
    with y hy yc hb
  let b : Skein.Euclidean n := c y
  let z : ℝ → Skein.Euclidean n := fun t => (1-t) • a + t • b
  have inz (t) (ht : t ∈ seg) := sub
    (convex_ball a r (Metric.mem_ball_self pos) (show b ∈ _ from hb)
      (sub_nonneg.mpr ht.2) ht.1 (sub_add_cancel 1 t))
  have sz (t) : SmoothAt R (TangleCategory.Euclidean n) z t :=
    (((smoothAt_const (1 : ℝ)).sub smoothAt_id).smul (smoothAt_const a)).add (smoothAt_id.smul (smoothAt_const b))
  let e := derivAt Y (TangleCategory.Euclidean n) c x v
  have en : e ≠ 0 :=
    fun h => hv ((localDiffeoAt_partialDiffeo c hc).bij.1 (h.trans (map_zero _).symm))
  let g : ℝ → ModelSpace Y := fun t => derivAt (TangleCategory.Euclidean n) Y c.symm (z t) e
  have hc' : ∀ t ∈ seg, LocalDiffeoAt (TangleCategory.Euclidean n) Y c.symm (z t) :=
    fun t ht => localDiffeoAt_partialDiffeo c.symm (inz t ht).1
  have gn : ∀ t ∈ seg, g t ≠ 0 :=
    fun t ht h => en ((hc' t ht).bij.1 (h.trans (map_zero _).symm))

  have move := axial_path (fun t ht => (sz t).comp_smoothMap (hc' t ht).smoothAt)
    (fun t ht => (velocityAlong_vec (sz t).smoothGermWithin (smoothAt_const e).smoothGermWithin).post ht (hc' t ht).smoothAt)
    gn (u := u) (fun t ht => (inz t ht).2)
  have z0 : (c.symm ∘ z) 0 = x := by
    rw [comp_apply, show z 0 = c x by simp [z, a]]
    exact c.left_inv hc
  have z1 : (c.symm ∘ z) 1 = y := by
    rw [comp_apply, show z 1 = c y by simp [z, b]]
    exact c.left_inv yc
  rw [z0, z1] at move
  exact (axial_isotopic_frame hn hx).trans (move.trans (axial_isotopic_frame hn hy))

end

end OAI.Geometry.Skein.FramedCurve.Ribbon
