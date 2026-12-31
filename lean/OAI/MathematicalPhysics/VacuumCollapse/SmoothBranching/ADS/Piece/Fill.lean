module

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.FastInstances.FastInstances
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManForward
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Piece.WallBoundaryBuilderFillAPI
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WallBoundarySection
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wall.BoundaryFlowAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WallDirectRayAPI

/-!
# Filling below the null sheet

Proof of the upper fill lemma. On a compact piece reached from a spacelike
piece of a disk, project an immersed null sheet back to disk labels. This
is locally diffeomorphic (transverse threading). Since the center label
is omitted by this piece, the projection covers precisely a closed
annulus, simply. Consequently that sheet yields both a null top graph
and the whole filled development up to the graph.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Piece.Fill

set_option autoImplicit false
noncomputable section

section

open Set Filter
open scoped Topology ContDiff Matrix FastInstances

attribute [local irreducible] CdWithinAt HasJacWithinAt

/-! ## Radial continuation -/

section

variable {X Y : Type*} [TopologicalSpace X] [T2Space X] [TopologicalSpace Y] [T2Space Y]
    {K : Set X} {f : X → Y}

/-- The set of values covered multiply. -/
def multiple (f : X → Y) (K : Set X) : Set Y :=
  {y | ∃ a ∈ K, f a = y ∧ ∃ b ∈ K, f b = y ∧ a ≠ b}

omit [T2Space X] in
lemma closed_multiple (hK : IsCompact K) (hc : ContinuousOn f K)
    (hi : ∀ x ∈ K, ∃ U ∈ 𝓝 x, InjOn f U) :
    IsClosed (multiple f K) := by
  refine isOpen_compl_iff.mp <| isOpen_iff_mem_nhds.mpr fun y hy => ?_
  obtain ⟨U, ho, hu, hyU⟩ : ∃ U, IsOpen U ∧ InjOn f U ∧ y ∉ f '' (K \ U) := by
    by_cases h : y ∈ f '' K
    · obtain ⟨a, ha, hfa⟩ := h
      obtain ⟨U, hn, hu⟩ := hi a ha
      refine ⟨interior U, isOpen_interior, hu.mono interior_subset, ?_⟩
      rintro ⟨b, ⟨hb, hbU⟩, hfb⟩
      exact hy ⟨a, ha, hfa, b, hb, hfb, fun e => hbU (e ▸ mem_interior_iff_mem_nhds.mpr hn)⟩
    exact ⟨∅, isOpen_empty, injOn_empty _, fun h' => h (image_mono sdiff_subset h')⟩
  refine mem_of_superset
    (((hK.diff ho).image_of_continuousOn (hc.mono sdiff_subset)).isClosed.compl_mem_nhds hyU) ?_
  rintro z hz ⟨a, ha, hfa, b, hb, hfb, hab⟩
  have ha' : a ∈ U := by_contra fun h => hz ⟨a, ⟨ha, h⟩, hfa⟩
  have hb' : b ∈ U := by_contra fun h => hz ⟨b, ⟨hb, h⟩, hfb⟩
  exact hab (hu ha' hb' (hfa.trans hfb.symm))

/-- Continue preimages back along one path. There is one permitted
exception to relative openness, at radius `s`. -/
lemma trace (hK : IsCompact K) (hc : ContinuousOn f K)
    (hi : ∀ x ∈ K, ∃ U ∈ 𝓝 x, InjOn f U)
    (p : ℝ → Y) (hp : Continuous p) (x₀ : X) (s : ℝ)
    (h0 : p 0 ∉ f '' K) (h1 : p 1 ∈ f '' K)
    (step : ∀ t ∈ Ioc 0 1, ∀ x ∈ K, f x = p t → ¬(t = s ∧ x = x₀) →
      ∀ U ∈ 𝓝 x, ∀ᶠ z in 𝓝[<] t, p z ∈ f '' (K ∩ U)) :
    ∀ t ∈ Icc 0 1, (p t ∈ f '' K ↔ s ≤ t) ∧ p t ∉ multiple f K := by
  -- At an attained radius r, any preimage off the exception
  -- lets us move slightly to smaller attained radii.
  have halt {l r : ℝ} (hl : 0 ≤ l)
      (hr : IsLeast (Icc l 1 ∩ p ⁻¹' (f '' K)) r) (hlt : l < r)
      {x} (hx : x ∈ K) (hfx : f x = p r) : r = s ∧ x = x₀ := by
    by_contra hn
    have hev := step r ⟨hl.trans_lt hlt, hr.1.1.2⟩ x hx hfx hn _ univ_mem
    obtain ⟨z, hz, hm⟩ := ((eventually_mem_set.mpr (Ioo_mem_nhdsLT hlt)).and hev).exists
    exact hz.2.not_ge (hr.2 ⟨⟨hz.1.le, hz.2.le.trans hr.1.1.2⟩,
      image_mono inter_subset_left hm⟩)
  have least {l : ℝ} (hl : l ≤ 1) : ∃ r, IsLeast (Icc l 1 ∩ p ⁻¹' (f '' K)) r :=
    (isCompact_Icc.inter_right ((hK.image_of_continuousOn hc).isClosed.preimage hp)).exists_isLeast
      ⟨1, ⟨hl, le_rfl⟩, h1⟩
  obtain ⟨r, hr⟩ := least zero_le_one
  have rr : 0 < r := lt_of_le_of_ne hr.1.1.1 fun e => h0 (e ▸ hr.1.2)
  obtain ⟨x, hx, hfx⟩ := hr.1.2
  obtain rfl : r = s := (halt le_rfl hr rr hx hfx).1
  intro t ht
  refine ⟨⟨fun h => hr.2 ⟨ht, h⟩, fun h => ?_⟩, fun h => ?_⟩
  · obtain ⟨u, hu⟩ := least ht.2
    rcases hu.1.1.1.eq_or_lt with rfl | hlt
    · exact hu.1.2
    · obtain ⟨a, ha, hfa⟩ := hu.1.2
      exact ((h.trans_lt hlt).ne' (halt ht.1 hu hlt ha hfa).1).elim
  -- Multiplicity cannot start.
  obtain ⟨u, hu⟩ := (isCompact_Icc.inter_right
    ((closed_multiple hK hc hi).preimage hp)).exists_isLeast ⟨t, ht, h⟩
  obtain ⟨a, ha, hfa, b, hb, hfb, hab⟩ := hu.1.2
  have hru := hr.2 ⟨hu.1.1, ⟨a, ha, hfa⟩⟩
  have hne : u ≠ r := by
    rintro rfl
    exact hab ((halt le_rfl hr rr ha hfa).2.trans (halt le_rfl hr rr hb hfb).2.symm)
  obtain ⟨U, V, ou, ov, au, bv, hd⟩ := t2_separation hab
  have pu := rr.trans_le hru
  have hu' : u ∈ Ioc (0 : ℝ) 1 := ⟨pu, hu.1.1.2⟩
  have la := step u hu' a ha hfa (fun h => hne h.1) U (ou.mem_nhds au)
  have lb := step u hu' b hb hfb (fun h => hne h.1) V (ov.mem_nhds bv)
  obtain ⟨z, hz, ⟨A, ⟨Ak, Au⟩, Az⟩, ⟨B, ⟨Bk, Bv⟩, Bz⟩⟩ :=
    ((eventually_mem_set.mpr (Ioo_mem_nhdsLT pu)).and (la.and lb)).exists
  have hz' : p z ∈ multiple f K :=
    ⟨A, Ak, Az, B, Bk, Bz, ne_of_mem_of_not_mem Au
      (fun Bu => disjoint_left.mp hd Bu Bv)⟩
  exact hz.2.not_ge (hu.2 ⟨⟨hz.1.le, hz.2.le.trans hu'.2⟩, hz'⟩)

end

def band : Set cyl := {z | z.1 ∈ Icc 0 1}

lemma band_compact : IsCompact band := by
  convert isCompact_Icc (a := (0 : ℝ)) (b := 1) |>.prod (isCompact_univ (X := sph 2)) using 1
  ext x
  exact (and_iff_left (mem_univ x.2)).symm

def polar (θ : sph 2) (r : ℝ) : V 3 := r • θ.val

lemma polar_rad (θ : sph 2) {r : ℝ} (hr : 0 ≤ r) : rad (polar θ r) = r := by
  rw [polar, rad_smul, abs_of_nonneg hr, rad_eq_one.mpr θ.2, mul_one]

lemma polar_dir (θ : sph 2) {r : ℝ} (hr : 0 < r) : dir (polar θ r) = θ.val := by
  rw [polar, dir_smul hr, dir_eq (rad_eq_one.mpr θ.2)]

lemma polar_inj {θ θ' : sph 2} {r r' : ℝ} (hr : 0 < r) (hr' : 0 < r')
    (e : polar θ r = polar θ' r') : r = r' ∧ θ = θ' :=
  ⟨by rw [← polar_rad θ hr.le, e, polar_rad θ' hr'.le],
    Subtype.ext (by rw [← polar_dir θ hr, e, polar_dir θ' hr'])⟩

lemma bij_shell {f : cyl → V 3} {sec : V 3 → ℝ}
    (bounds : ∀ x, sec x ∈ Ioo 0 1)
    (homog : ∀ x, sec (dir x) = sec x)
    (hc : ContinuousOn f band)
    (maps : MapsTo f band disk) (miss : 0 ∉ f '' band)
    (sphere : ∀ θ : sph 2, θ.val ∈ f '' band)
    (start : ∀ θ : sph 2, f (0, θ) = polar θ (sec θ.val))
    (hi : ∀ x ∈ band, ∃ U ∈ 𝓝 x, InjOn f U)
    (op : ∀ x ∈ band, 0 < x.1 → ∀ U ∈ 𝓝 x, f '' (band ∩ U) ∈ 𝓝[interior disk] (f x)) :
    BijOn f band {z ∈ disk | sec z ≤ rad z} := by
  have key (z : V 3) (hz : z ∈ disk) :
      (z ∈ f '' band ↔ sec z ≤ rad z) ∧ z ∉ multiple f band := by
    by_cases hz0 : z = 0
    · subst z
      exact ⟨iff_of_false miss (by rw [rad_zero]; exact (bounds 0).1.not_ge), by
        rintro ⟨a, ha, h, -⟩; exact miss ⟨a, ha, h⟩⟩
    let θ : sph 2 := ⟨dir z, rad_eq_one.mp (rad_dir hz0)⟩
    have cp : Continuous (polar θ) := continuous_id'.smul continuous_const
    suffices (polar θ (rad z) ∈ f '' band ↔ sec z ≤ rad z) ∧
        polar θ (rad z) ∉ multiple f band by
      rwa [show polar θ (rad z) = z from rad_smul_dir z] at this
    refine trace band_compact hc hi _ cp (0, θ) _ ?_ ?_ ?_ _ ⟨rad_nonneg z, mem_disk.mp hz⟩
    · rw [polar, zero_smul]; exact miss
    · rw [polar, one_smul]; exact sphere θ
    intro t ht x hx e hn U hU
    have pos : 0 < x.1 := by
      rcases x with ⟨t', θ'⟩
      rcases (show (0 : ℝ) ≤ t' from hx.1).eq_or_lt with rfl | h
      · rw [start] at e
        obtain ⟨er, rfl⟩ := polar_inj ht.1 (bounds _).1 e.symm
        exact (hn ⟨er.trans (homog z), rfl⟩).elim
      · exact h
    have m := op x hx pos U hU
    rw [e] at m
    have hm : Tendsto (polar θ) (𝓝[<] t) (𝓝[interior disk] (polar θ t)) := by
      refine tendsto_nhdsWithin_iff.mpr ⟨(cp.tendsto t).mono_left nhdsWithin_le_nhds, ?_⟩
      filter_upwards [Ioo_mem_nhdsLT ht.1] with r hr
      rw [mem_interior_disk, polar_rad θ hr.1.le]
      exact hr.2.trans_le ht.2
    exact hm m
  exact ⟨fun a ha => ⟨maps ha, (key _ (maps ha)).1.mp ⟨a, ha, rfl⟩⟩,
    fun a ha b hb e => by_contra fun hn =>
      (key _ (maps ha)).2 ⟨a, ha, rfl, b, hb, e.symm, hn⟩,
    fun z hz => (key _ hz.1).1.mpr hz.2⟩

lemma face_iff {Q : Wall (flat 4)} {U : Set (V 4)} {k : ℕ∞ω}
    (h : Q.Good k U) (ho : RelOpen U tube) {p : V 4} (hp : p ∈ U) :
    Q.Ω p = 0 ↔ rad (sp p) = 1 := by
  refine (and_iff_right hp).symm.trans ?_
  change p ∈ Q.face U ↔ _
  rw [h.face_eq, ho.interior_eq, Set.mem_sdiff, mem_inter_iff,
    and_iff_right hp, and_iff_right hp, mem_interior_tube, mem_interior_disk, not_lt]
  exact ⟨le_antisymm (mem_disk.mp (ho.subset hp)), Eq.ge⟩

lemma base_ring {f : Shoe} (h : f.Valid) (θ : sph 2) :
    (f.ring θ).1 = f.base (f.ring θ).2 :=
  h.ring_eq.subset (mem_range_self θ)

lemma angle_injective {f : Shoe} (h : f.Valid) {θ ψ : sph 2}
    (he : (f.ring θ).2 = (f.ring ψ).2) : θ = ψ := by
  have on (p : sph 2) : tx 0 p.val ∈ f.W.face f.U :=
    let sub := h.sub (mem_image_of_mem _ (sphere_mem_disk p))
    ⟨sub, (face_iff h.good h.relOpen sub).mpr (by rw [sp_tx]; exact rad_eq_one.mpr p.2)⟩
  have hr : f.ring θ = f.ring ψ := Prod.ext (by rw [base_ring h, base_ring h, he]) he
  apply Subtype.ext
  rw [← sp_tx 0 θ.val, h.good.injOn (on θ) (on ψ) hr, sp_tx]

lemma relative_open (e : OpenPartialHomeomorph cyl (V 3)) {x : cyl} (hx : x ∈ e.source)
    (hx' : x.1 ∈ Ioc 0 1)
    (edge : ∀ y ∈ band, e y ∈ interior disk ↔ y.1 < 1)
    (U : Set cyl) (hU : U ∈ 𝓝 x) :
    e '' (band ∩ U) ∈ 𝓝[interior disk] (e x) := by
  obtain ⟨r, hr, hs⟩ := Metric.mem_nhds_iff.mp (e.open_target.mem_nhds (e.map_source hx))
  have approx : ∃ a ∈ interior disk ∩ Metric.ball (e x) r, (e.symm a).1 < 1 := by
    have t : Tendsto (fun s => (s, x.2)) (𝓝[<] x.1) (𝓝 x) :=
      (tendsto_id.mono_left nhdsWithin_le_nhds).prodMk_nhds tendsto_const_nhds
    obtain ⟨s, hs', hdom, hin⟩ :=
      ((eventually_mem_set.mpr (Ioo_mem_nhdsLT hx'.1)).and
        ((t.eventually (eventually_mem_set.mpr (e.open_source.mem_nhds hx))).and
          (((e.continuousAt hx).tendsto.comp t).eventually
            (eventually_mem_set.mpr (Metric.ball_mem_nhds _ hr))))).exists
    have hl := hs'.2.trans_le hx'.2
    exact ⟨e (s, x.2), ⟨(edge _ ⟨hs'.1.le, hl.le⟩).mpr hl, hin⟩, by rw [e.left_inv hdom]; exact hl⟩
  obtain ⟨a, ha, ha'⟩ := approx
  have t : Tendsto e.symm (𝓝[interior disk] (e x)) (𝓝 x) := by
    have tc := e.continuousAt_symm (e.map_source hx)
    unfold ContinuousAt at tc
    rw [e.left_inv hx] at tc
    exact tc.mono_left nhdsWithin_le_nhds
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds _ hr),
    t.eventually (eventually_mem_set.mpr hU),
    t.eventually (continuous_fst.continuousAt.eventually
      (eventually_mem_set.mpr (Ioi_mem_nhds hx'.1)))] with z hint hb hu hp
  refine ⟨_, ⟨⟨le_of_lt hp, ?_⟩, hu⟩, e.right_inv (hs hb)⟩
  refine le_of_not_gt fun hz => ?_
  obtain ⟨w, hw, he⟩ :=
    (convex_disk.interior.inter (convex_ball _ _)).isPreconnected.intermediate_value
      ha ⟨hint, hb⟩ (e.continuousOn_symm.fst.mono (inter_subset_right.trans hs)) ⟨ha'.le, hz.le⟩
  change (e.symm w).1 = 1 at he
  exact (he.not_lt ((edge _ ⟨by rw [he]; exact zero_le_one, he.le⟩).mp
    (by rw [e.right_inv (hs hw.2)]; exact hw.1)))

lemma polar_edge {sec : V 3 → ℝ} (bounds : ∀ x, sec x ∈ Ioo 0 1)
    (homog : ∀ x, sec (dir x) = sec x) (θ : sph 2) :
    sec (polar θ (sec θ.val)) = rad (polar θ (sec θ.val)) := by
  rw [← homog (polar _ _), polar_dir θ (bounds _).1, polar_rad θ (bounds _).1.le]

lemma shell_rim {sec : V 3 → ℝ} (bounds : ∀ x, sec x ∈ Ioo 0 1) (θ : sph 2) :
    θ.val ∈ Roof.shell sec :=
  ⟨sphere_mem_disk θ, (bounds _).2.le.trans (rad_eq_one.mpr θ.2).ge⟩

/-! ## Data after threading -/

variable {Q : Wall (flat 4)} {U K : Set (V 4)} {B : Set (V 3)} {r : ℕ}
  {f : Shoe} {d : Data} {sec : V 3 → ℝ} {δ : sph 2 → ℝ}
  {F : cyl → V 4} {x : cyl} {z : V 3}

structure Screen (Q : Wall (flat 4)) (U K : Set (V 4)) (B : Set (V 3)) (r : ℕ)
    (f : Shoe) (d : Data) (sec : V 3 → ℝ) (δ : sph 2 → ℝ) (F : cyl → V 4) :
    Prop extends Q.Weave r U K B where
  miss : 0 ∉ B
  sheet : Ray.Sheet Q K r F
  start : ∀ θ : sph 2, F (0, θ) = tx 0 (polar θ (sec θ.val))
  dock : Ray.Dock Q F id δ
  shoe : f.Valid
  mark : ∀ θ : sph 2, Q.mark (tx 0 θ.val) = f.ring θ
  data : ∀ z ∈ interior disk, sec z ≤ rad z →
    Q.g.data (tx 0) =ᶠ[𝓝 z] d
  bounds : ∀ x, sec x ∈ Ioo 0 1
  homog : ∀ x, sec (dir x) = sec x

def proj (F : cyl → V 4) := sp ∘ F

namespace Screen
open SmoothBranching.Extensions

variable (s : Screen Q U K B r f d sec δ F)
include s

lemma mem (hx : x ∈ band) : F x ∈ U :=
  s.sub (s.sheet.maps x hx)

lemma edge (hx : x ∈ band) :
    Q.Ω (F x) = 0 ↔ x.1 = 1 :=
  ⟨fun h => hx.2.eq_or_lt.resolve_right fun lt => (s.sheet.phys x ⟨hx.1, lt⟩).ne' h,
    fun h => by rw [← Prod.eta x, h, s.dock.face]⟩

lemma dot_ne (hx : x ∈ band) : @Ray.dot (flat 4) F x ≠ 0 := by
  intro h
  have e := s.sheet.immersion x hx (show _ = _ *ᵥ 0 from h.trans (Matrix.mulVec_zero _).symm)
  simpa using congrFun e 0

lemma pairing (hx : x ∈ band) :
    bil (Q.h.mat (F x)) (@Ray.dot (flat 4) F x) (tx 1 0) < 0 :=
  (s.good.good (s.mem hx)).bil_causal_time
    (s.sheet.ruled x hx).1 (s.time _ (s.mem hx)) (s.dot_ne hx)

lemma cdproj (hx : x ∈ band) : CdAt cyl (flat 3) r (proj F) x :=
  (s.sheet.cd x hx).andThen (cd_sp _)

lemma jproj (hx : x ∈ band) (v : V 3) :
    jac cyl (flat 3) (proj F) x *ᵥ v = sp (jac cyl (flat 4) F x *ᵥ v) := by
  rw [proj, ((s.sheet.cd x hx).of_le s.good.one_le).jac_andThen (cd_sp _),
    ← Matrix.mulVec_mulVec, jac_sp]

omit s in
lemma vertical {w : V 4} (h : sp w = 0) : ∃ a : ℝ, w = a • tx 1 0 :=
  ⟨w 0, by rw [← tx_smul, mul_one, smul_zero, ← h, tx_sp]⟩

lemma jac_det (hx : x ∈ band) : (jac cyl (flat 3) (proj F) x).det ≠ 0 := by
  intro h
  obtain ⟨v, hn, hv⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr h
  rw [s.jproj hx] at hv
  obtain ⟨a, ha⟩ := vertical hv
  have e := (s.sheet.ruled x hx).2 v
  rw [ha, bil_smul_right] at e
  exact hn (s.sheet.immersion x hx (by
    dsimp only
    rw [ha, (mul_eq_zero.mp e).resolve_right (s.pairing hx).ne, zero_smul, Matrix.mulVec_zero]))

lemma locally (hx : x ∈ band) : ∃ e : OpenPartialHomeomorph cyl (V 3),
    x ∈ e.source ∧ proj F = e := by
  obtain ⟨e, he, hf, -⟩ := (s.cdproj hx).local_inverse' s.good.one_le (s.jac_det hx)
  exact ⟨_, he, hf⟩

lemma loc_inj (hx : x ∈ band) : ∃ U ∈ 𝓝 x, InjOn (proj F) U := by
  obtain ⟨e, he, hf⟩ := s.locally hx
  rw [hf]
  exact ⟨_, e.open_source.mem_nhds he, e.injOn⟩

lemma proj_disk (hx : x ∈ band) : proj F x ∈ disk :=
  s.relOpen.subset (s.mem hx)

lemma rim_proj (hx : x ∈ band) :
    rad (proj F x) = 1 ↔ x.1 = 1 :=
  (face_iff s.good s.relOpen (s.mem hx)).symm.trans (s.edge hx)

/-- Every sphere point is covered, by reading the angle of the marking. -/
lemma rim_covered (θ : sph 2) : θ.val ∈ proj F '' band := by
  obtain ⟨ψ, hψ⟩ := s.dock.cut.symm.subset (mem_range_self (f.ring θ).2)
  have hx : ((1, ψ) : cyl) ∈ band := ⟨zero_le_one, le_rfl⟩
  let θ' : sph 2 := ⟨proj F (1, ψ), rad_eq_one.mp ((s.rim_proj hx).mpr rfl)⟩
  have ha := s.angle (F (1, ψ)) ⟨s.sheet.maps _ hx, s.dock.face ψ⟩
  have he : θ' = θ := angle_injective s.shoe (by
    rw [← s.mark θ']
    exact ha.symm.trans (by have := congrArg Prod.snd hψ; exact this))
  exact ⟨_, hx, congrArg Subtype.val he⟩

lemma proj_start (θ : sph 2) : proj F (0, θ) = polar θ (sec θ.val) := by
  rw [proj, Function.comp_apply, s.start, sp_tx]

lemma bij : BijOn (proj F) band (Roof.shell sec) := by
  refine bij_shell s.bounds s.homog
    (fun x hx => (s.cdproj hx).continuousAt.continuousWithinAt)
    (fun _ => s.proj_disk) ?_ s.rim_covered s.proj_start (fun _ => s.loc_inj) ?_
  · rintro ⟨x, hx, he⟩
    apply s.miss
    rw [← he]
    exact (s.column _ (s.sheet.maps _ hx)).2.1
  intro x hx pos
  obtain ⟨e, he, hf⟩ := s.locally hx
  rw [hf]
  refine relative_open e he ⟨pos, hx.2⟩ fun y hy => ?_
  rw [← hf, mem_interior_disk,
    lt_iff_le_and_ne, and_iff_right (mem_disk.mp (s.proj_disk hy)),
    ne_eq, s.rim_proj hy, ← ne_eq, lt_iff_le_and_ne, and_iff_right hy.2]

omit s in
lemma vel (θ : sph 2) (t : ℝ) : HasVelAt cyl (fun z => (z, θ)) (Pi.single 0 1) t := by
  rw [show (Pi.single 0 1 : V 3) = vprod 1 2 (1, 0) by
        rw [vprod_eq_append]; ext i; fin_cases i <;> rfl]
  exact (show HasVelAt line id 1 t from hasVelAt_line_iff.mpr (hasDerivAt_id t)).prodMk
    hasVelAt_const

lemma mono {g : cyl → V 4} (θ : sph 2) {S : Set ℝ} (h : Convex ℝ S)
    (good : ∀ t ∈ S, g (t,θ) ∈ U ∧ CdAt cyl (flat 4) r g (t,θ) ∧
      Q.h.causal (g (t,θ)) (@Ray.dot (flat 4) g (t,θ)) ∧ @Ray.dot (flat 4) g (t,θ) ≠ 0) :
    StrictMonoOn (fun t => g (t, θ) 0) S := by
  have diff (t : ℝ) (ht : t ∈ S) : ∃ d > 0, HasDerivAt (fun t => g (t, θ) 0) d t := by
    obtain ⟨hu, cd, hc, hn⟩ := good t ht
    exact ⟨_, (s.temporal _ hu).pos _ hc hn,
      hasVelAt_line_iff.mp (((vel θ t).andThen (cd.hasJacAt s.good.one_le)).andThen
        ((cd_eval 0 _).hasJacAt le_rfl))⟩
  refine strictMonoOn_of_deriv_pos h (fun t ht => ?_) fun t ht => ?_
  · obtain ⟨_, _, hd⟩ := diff t ht
    exact hd.continuousAt.continuousWithinAt
  obtain ⟨_, hp, hd⟩ := diff t (interior_subset ht)
  exact hd.deriv.symm ▸ hp

lemma stamp (hx : x ∈ band) (he : Q.Ω (F x) = 0) :
    (Q.mark (F x)).1 = δ (Q.mark (F x)).2 := by
  obtain ⟨t, θ⟩ := x
  obtain rfl : t = 1 := (s.edge hx).mp he
  obtain ⟨ψ, h⟩ := s.dock.cut.subset (mem_range_self θ)
  change ((δ ψ, ψ) : cyl) = Q.mark _ at h
  rw [← h]

/-- Along a column reaching the top wall cut, the mark covers
exactly the interval indicated by the bottom and top. -/
lemma interval (hx : x ∈ band) (he : Q.Ω (F x) = 0) (q : cyl) :
    (∃ t ∈ Icc 0 (F x 0), Q.mark (tx t (proj F x)) = q) ↔
      q.2 = (Q.mark (F x)).2 ∧ q.1 ∈ Icc (f.base q.2) (δ q.2) := by
  let p := F x
  let θ : sph 2 := ⟨proj F x, rad_eq_one.mp
    ((face_iff s.good s.relOpen (s.mem hx)).mp he)⟩
  let ψ := (Q.mark p).2
  let a (t : ℝ) := tx t (proj F x)
  let m t := (Q.mark (a t)).1
  let I := Icc 0 (p 0)
  have mem := s.sheet.maps _ hx
  have n := (s.column _ mem).1
  have left : 0 ∈ I := ⟨le_rfl, n⟩
  have right : p 0 ∈ I := ⟨n, le_rfl⟩
  have face {t} (ht : t ∈ I) : a t ∈ Q.face K := by
    have hk := (s.column _ mem).2.2 t ht
    refine ⟨hk, (face_iff s.good s.relOpen (s.sub hk)).mpr ?_⟩
    rw [sp_tx]; exact rad_eq_one.mpr θ.2
  have fu : MapsTo a I (Q.face U) := fun _ ht => ⟨s.sub (face ht).1, (face ht).2⟩
  have ang {t} (ht : t ∈ I) : (Q.mark (a t)).2 = ψ := by
    rw [s.angle _ (face ht), show sp (a t) = sp (F x) from sp_tx ..]
    exact (s.angle _ ⟨mem, he⟩).symm
  have cont : ContinuousOn m I :=
    (s.good.cd_mark.continuousOn.comp
      (continuous_id'.tx continuous_const).continuousOn fu).fst
  let g t := Q.param U (t, ψ) 0
  have strict : StrictMonoOn g (m '' I) := by
    refine s.mono _ (isPreconnected_Icc.image _ cont).convex ?_
    rintro _ ⟨t, ht, rfl⟩
    have hd : (m t, ψ) ∈ Q.dom U :=
      ⟨_, fu ht, Prod.ext rfl (ang ht)⟩
    have chart := s.good.isParam
    have hu := (chart.maps hd).1
    have c := s.good.good hu
    exact ⟨hu, chart.cdAt hd, c.causal_of_time (chart.time _ hd), c.ne_zero (chart.time _ hd)⟩
  have read {t} (ht : t ∈ I) : g (m t) = t := by
    unfold g
    rw [← show Q.mark (a t) = (m t, ψ) from Prod.ext rfl (ang ht), s.good.param_mark (fu ht)]
    exact tx_zero ..
  have mono : MonotoneOn m I := by
    intro t ht u hu h
    rwa [← strict.le_iff_le (mem_image_of_mem _ ht) (mem_image_of_mem _ hu), read ht, read hu]
  have h0 : m 0 = f.base ψ := by
    unfold m
    rw [← ang left, show Q.mark (a 0) = f.ring θ from s.mark θ]
    exact base_ring s.shoe θ
  have h1 : m (p 0) = δ ψ := by
    unfold m
    rw [show a (p 0) = p from tx_sp p]
    exact s.stamp hx he
  change (∃ t ∈ I, Q.mark (a t) = q) ↔ _ = ψ ∧ _
  constructor
  · rintro ⟨t, ht, rfl⟩
    refine ⟨ang ht, ?_⟩
    rw [ang ht, ← h0, ← h1]
    exact ⟨mono left ht ht.1, mono ht right ht.2⟩
  · rintro ⟨e, hq⟩
    rw [e, ← h0, ← h1] at hq
    obtain ⟨t, ht, hm⟩ := intermediate_value_Icc n cont hq
    exact ⟨t, ht, Prod.ext hm ((ang ht).trans e.symm)⟩

lemma time_pos (hx : x ∈ band) (h : sec (proj F x) < rad (proj F x)) :
    0 < F x 0 := by
  obtain ⟨t, θ⟩ := x
  have pos : 0 < t := by
    refine lt_of_le_of_ne hx.1 ?_
    rintro rfl
    rw [s.proj_start, polar_edge s.bounds s.homog] at h
    exact (lt_irrefl _ h)
  have hs : StrictMonoOn (fun t => F (t,θ) 0) (Icc 0 1) :=
    s.mono θ (convex_Icc ..) fun t ht =>
      ⟨s.mem ht, s.sheet.cd _ ht, (s.sheet.ruled _ ht).1, s.dot_ne ht⟩
  exact lt_of_eq_of_lt (by rw [s.start, tx_zero]) (show F (0,θ) 0 < _ from
    hs ⟨le_rfl, zero_le_one⟩ hx pos)

lemma height : ∃ T : V 3 → ℝ, ∀ x ∈ band,
    CdAt (flat 3) line r T (proj F x) ∧
    ∀ᶠ y in 𝓝 x, T (proj F y) = F y 0 := by
  obtain ⟨O, ho, sub, hi⟩ := exists_open_injOn (A := univ) band_compact s.bij.injOn
    (fun _ hx => (s.cdproj hx).continuousAt.continuousWithinAt)
    (fun _ hx => by rw [nhdsWithin_univ]; exact s.loc_inj hx)
  rw [inter_univ] at hi
  let i := Function.invFunOn (proj F) O
  refine ⟨fun z => F (i z) 0, fun x hx => ?_⟩
  have he : ∀ᶠ y in 𝓝 x, i (proj F y) = y :=
    mem_of_superset (ho.mem_nhds (sub hx)) hi.leftInvOn_invFunOn
  have cd := (s.cdproj hx).cdAt_left_inverse s.good.one_le (s.jac_det hx) he
  have cdF : CdAt cyl (flat 4) r F (i (proj F x)) := by
    rw [he.self_of_nhds]
    exact s.sheet.cd _ hx
  exact ⟨(cd.andThen cdF).andThen (cd_eval 0 _), he.mono fun y hy => by dsimp only; rw [hy]⟩

lemma span (hx : x ∈ band) (v : V 4) :
    ∃ u : V 3, ∃ b : ℝ, v = b • tx 1 0 + jac cyl (flat 4) F x *ᵥ u := by
  let u := (jac cyl (flat 3) (proj F) x)⁻¹ *ᵥ sp v
  have h : sp (v - jac cyl (flat 4) F x *ᵥ u) = 0 := by
    unfold u
    rw [sp_sub, ← s.jproj hx, Matrix.mulVec_mulVec,
      Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr (s.jac_det hx)),
      Matrix.one_mulVec, sub_self]
  obtain ⟨b, hb⟩ := vertical h
  exact ⟨_, _, sub_eq_iff_eq_add.mp hb⟩

lemma align {T : V 3 → ℝ} (hx : x ∈ band) (hc : CdAt (flat 3) line r T (proj F x))
    (ht : ∀ᶠ y in 𝓝 x, T (proj F y) = F y 0) :
    ∃ a : ℝ, 0 < a ∧
      (Roof.mk Q U T δ).ray (F x) = a • @Ray.dot (flat 4) F x := by
  let g := Q.h.mat (F x)
  have hg : Lorentz g := (s.good.good (s.mem hx)).toLorentz
  let w := @Ray.dot (flat 4) F x
  let d := bil g w (tx 1 0)
  have hd : d < 0 := s.pairing hx
  let e (p : V 4) := p 0 - (T ∘ sp) p
  let J := jac (flat 4) line e (F x)
  have jt := ((cd_eval 0 (F x)).hasJacAt le_rfl).sub
    (((cd_sp (F x)).hasJacAt le_rfl).andThen (hc.hasJacAt s.good.one_le))
  have j1 : (J *ᵥ tx 1 0) 0 = 1 := by
    unfold J e
    rw [jt.jac, Matrix.sub_mulVec, ← Matrix.mulVec_mulVec, jac_sp, sp_tx,
      Matrix.mulVec_zero, sub_zero, jac_eval, tx_zero]
  have germ : e ∘ F =ᶠ[𝓝 x] fun _ => 0 :=
    ht.mono fun _ h => sub_eq_zero.mpr h.symm
  have j0 : J * jac cyl (flat 4) F x = 0 := by
    unfold J e
    rw [jt.jac, ← (((s.sheet.cd _ hx).hasJacAt s.good.one_le).andThen jt).jac,
      jac_congr germ, jac_const]
  have eq (v : V 4) : (J *ᵥ v) 0 = d⁻¹ * (g *ᵥ w) ⬝ᵥ v := by
    rw [dotProduct_comm, ← bil, hg.bil_comm]
    obtain ⟨u, b, rfl⟩ := s.span hx v
    have h : bil g w (jac cyl (flat 4) F x *ᵥ u) = 0 := (s.sheet.ruled _ hx).2 u
    rw [Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_mulVec, j0,
      Matrix.zero_mulVec, add_zero, Pi.smul_apply, j1, bil_add_right, h, add_zero, bil_smul_right]
    change b * 1 = d⁻¹ * (b * d)
    rw [mul_left_comm d⁻¹, inv_mul_cancel₀ hd.ne]
  have j : J 0 = d⁻¹ • (g *ᵥ w) := by
    ext i
    have h := eq (Pi.single i 1)
    change J 0 ⬝ᵥ Pi.single i 1 = _ at h
    rwa [dotProduct_single, dotProduct_single, mul_one, mul_one] at h
  refine ⟨-d⁻¹, neg_pos.mpr (inv_neg''.mpr hd), ?_⟩
  change -(g⁻¹ *ᵥ (J 0)) = _
  rw [j, Matrix.mulVec_smul, Matrix.mulVec_mulVec,
    Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hg.det_ne), Matrix.one_mulVec, neg_smul]

lemma roof (hδ : Cd (sph 2) line r δ) :
    ∃ T, (Roof.mk Q U T δ).Valid r f sec d := by
  obtain ⟨T, h⟩ := s.height
  let R := Roof.mk Q U T δ
  have hT {x} (hx : x ∈ band) := (h x hx).2.self_of_nhds
  have sub : R.K sec ⊆ U := by
    rintro p ⟨hz, ht⟩
    obtain ⟨x, hx, he⟩ := s.bij.surjOn hz
    change p 0 ∈ Icc 0 (T (sp p)) at ht
    rw [← he, hT hx] at ht
    rw [← tx_sp p, ← he]
    exact s.sub ((s.column _ (s.sheet.maps x hx)).2.2 _ ht)
  have cover : SurjOn F band (R.top sec) := by
    rintro p ⟨hz, ht⟩
    obtain ⟨x, hx, he⟩ := s.bij.surjOn hz
    refine ⟨_, hx, ?_⟩
    symm
    change p 0 = T _ at ht
    rw [← tx_sp p, ht, ← he, hT hx]
    exact tx_sp _
  refine ⟨T, ⟨sub, s.relOpen, s.good, fun _ hp => s.temporal _ (sub hp),
    fun _ hp => s.time _ (sub hp), ?_, ?_, ?_, ?_, ?_, s.data, s.mark, ?_, ?_, hδ⟩⟩
  · intro z hz
    obtain ⟨x, hx, rfl⟩ := s.bij.surjOn hz
    exact (cdAt_iff_contDiffAt (flat 3) line).mp (h x hx).1
  · intro z hz he
    have pos := (s.bounds z).1.trans_eq he
    have hn : z ≠ 0 := by rintro rfl; rw [rad_zero] at pos; exact lt_irrefl _ pos
    let θ : sph 2 := ⟨dir z, rad_eq_one.mp (rad_dir hn)⟩
    have e : proj F (0, θ) = z := by
      rw [s.proj_start]
      change sec (dir z) • dir z = _
      rw [s.homog, he, rad_smul_dir]
    change T z = _
    have hx : (0, θ) ∈ band := ⟨le_rfl, zero_le_one⟩
    rw [← e, hT hx, s.start, tx_zero]
  · intro z hz lt
    obtain ⟨x, hx, rfl⟩ := s.bij.surjOn ⟨hz, lt.le⟩
    change 0 < T _
    rw [hT hx]
    exact s.time_pos hx lt
  · intro p hp
    obtain ⟨x, hx, rfl⟩ := cover hp
    obtain ⟨a, ha, e⟩ := s.align hx (h x hx).1 (h x hx).2
    rw [e, bil_smul_left, bil_smul_right]
    exact mul_eq_zero_of_right _ (mul_eq_zero_of_right _ ((s.sheet.ruled _ hx).2 _))
  · intro p hp
    obtain ⟨⟨t,θ⟩, hx, rfl⟩ := cover hp.1
    obtain rfl : t = 1 := (s.edge hx).mp hp.2
    obtain ⟨a, ha, e⟩ := s.align hx (h _ hx).1 (h _ hx).2
    rw [e, Matrix.mulVec_smul, Pi.smul_apply]
    exact mul_neg_of_pos_of_neg ha (s.dock.sign θ)
  · apply Subset.antisymm
    · rintro _ ⟨p, ⟨⟨hz, ht⟩, he⟩, rfl⟩
      have hp := sub ⟨hz, ht⟩
      obtain ⟨x, hx, px⟩ := s.bij.surjOn hz
      have hw : Q.Ω (F x) = 0 := by
        refine (face_iff s.good s.relOpen (s.mem hx)).mpr ?_
        change rad (proj F x) = _
        rw [px]
        exact (face_iff s.good s.relOpen hp).mp he
      change p 0 ∈ Icc 0 (T _) at ht
      rw [← px, hT hx] at ht
      exact ((s.interval hx hw (Q.mark p)).mp ⟨p 0, ht, by rw [px, tx_sp]⟩).2
    · intro q hq
      obtain ⟨θ, e⟩ := s.dock.cut.symm.subset (mem_range_self q.2)
      have e' : (Q.mark (F (1, θ))).2 = q.2 := by have := congrArg Prod.snd e; exact this
      have hx : (1, θ) ∈ band := ⟨zero_le_one, le_rfl⟩
      obtain ⟨t, ht, hm⟩ := (s.interval hx (s.dock.face θ) q).mpr ⟨e'.symm, hq⟩
      have hp : tx t (proj F (1, θ)) ∈ R.K sec := by
        show sp _ ∈ Roof.shell sec ∧ _ ∈ Icc 0 (T _)
        rw [sp_tx, tx_zero, hT hx]
        exact ⟨s.bij.mapsTo hx, ht⟩
      exact ⟨_, ⟨hp, (face_iff s.good s.relOpen (sub hp)).mpr
        (by rw [sp_tx]; exact (s.rim_proj hx).mpr rfl)⟩, hm⟩
  · apply Subset.antisymm
    · rintro _ ⟨p, ⟨hp, he⟩, rfl⟩
      obtain ⟨x, hx, rfl⟩ := cover hp
      exact s.stamp hx he
    · rintro ⟨t, θ⟩ (hq : t = δ θ)
      subst t
      obtain ⟨ψ, e⟩ := s.dock.cut.symm.subset (mem_range_self θ)
      have hx : (1, ψ) ∈ band := ⟨zero_le_one, le_rfl⟩
      exact ⟨F (1, ψ), ⟨⟨s.bij.mapsTo hx, (hT hx).symm⟩, s.dock.face ψ⟩, e⟩

end Screen

public theorem provider [SurfaceAPI] [Ray.API] [Wall.FlowAPI] : FillAPI where
  fill {P r B σ f d sec δ} low shoe ok foot sub miss width face mark data bounds homog land cd := by
    have ang : Function.Injective (fun θ : sph 2 => (P.W.mark (σ θ.val)).2) := by
      intro θ ψ h
      dsimp only at h
      rw [mark, mark] at h
      exact angle_injective shoe h
    have lo : 30 ≤ (r : ℕ∞ω) := by exact_mod_cast low
    have hi : (r : ℕ∞ω) + 10 ≤ ↑(r+20 : ℕ) := by exact_mod_cast show r + 10 ≤ r + 20 by omega
    obtain ⟨Q, U, g, weave, copy, eq⟩ :=
      Wall.FlowAPI.weave lo hi ok foot sub (fun θ => width _ (shell_rim bounds θ)) face ang
    have hr : (r : ℕ∞ω) ≤ ↑(r+20 : ℕ) := by exact_mod_cast Nat.le_add_right r 20
    have onto : MapsTo g P.K (g '' P.K) := fun _ => mem_image_of_mem g
    obtain ⟨F, sheet, cut, dock⟩ := (land.of_le hr).copy copy onto
    suffices s : Screen Q U (g '' P.K) B r f d sec δ F by
      obtain ⟨T, ht⟩ := s.roof cd
      exact ⟨_, ht, rfl, g, copy, onto.mono_right weave.sub⟩
    have inB {z} (hz : z ∈ Roof.shell sec) : z ∈ B :=
      mem_of_mem_nhdsWithin hz.1 (width _ hz)
    have into : MapsTo σ B P.K := mapsTo_iff_image_subset.mpr (foot.entry ▸ ok.entry)
    refine ⟨weave, miss, sheet, ?_, dock, shoe, ?_, ?_, bounds, homog⟩
    · intro θ
      have hb : polar θ (sec θ.val) ∈ B :=
        inB ⟨mem_disk.mpr (by rw [← polar_edge bounds homog θ]; exact (bounds _).2.le),
          (polar_edge bounds homog θ).le⟩
      rw [cut.eqn]
      change (g ∘ σ) (polar θ (- -sec θ.val)) = _
      rw [neg_neg]
      exact eq hb
    · intro θ
      have hb := inB (shell_rim bounds θ)
      have edge : θ.val ∉ interior disk := by
        rw [mem_interior_disk, rad_eq_one.mpr θ.2]
        exact lt_irrefl _
      rw [← eq hb, ← mark]
      exact copy.mark ⟨into hb, (face _ hb).mpr edge⟩
    intro z hz h
    refine EventuallyEq.trans ?_ (data z hz h)
    have hw := width z ⟨interior_subset hz, h⟩
    rw [nhdsWithin_eq_nhds.mpr (mem_interior_iff_mem_nhds.mp hz)] at hw
    obtain ⟨_, _, u, v, sk, i⟩ := copy
    have s := foot.toSection
    have inward := s.maps_interior u.toDirichlet (into.mono_right sk)
    filter_upwards [interior_mem_nhds.mpr hw] with x hx
    have hg : tx 0 =ᶠ[𝓝 x] g ∘ σ := mem_of_superset (mem_interior_iff_mem_nhds.mp hx) eq.symm
    have hσ := inward hx
    have hb := interior_subset hx
    apply Prod.ext
    · exact (Lor.first_congr .rfl hg).trans (i.phys.first_comp (s.cdAt_one hb) hσ)
    · exact (Lor.dataK_congr .rfl hg).trans
        ((i.phys.of_le u.one_le).dataK_comp (v.phys.of_le v.one_le)
          ((s.cd.cdAt hb).of_le ok.around.low) hσ (s.phys hb))

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Piece.Fill.provider

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Piece.Fill
