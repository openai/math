module

public import OAI.Geometry.PlaneColoring.Cover.CarrierBuild.TubePre
public import OAI.Geometry.PlaneColoring.BeamFilter

/-! Directional limits of the first palettes at a vertex. -/

public section
open Set Filter _root_.Topology NormedSpace
namespace OAI.Geometry.PlaneColoring.Cover.CarrierBuild.Params

local notation "N" => NormedSpace.normalize

private lemma normalize_limit {ι : Type*} {l : Filter ι} {f : ι → ℂ} {u : ℂ}
    (hf : Tendsto f l (𝓝 u)) (hu : ‖u‖ = 1) :
    Tendsto (fun i => N (f i)) l (𝓝 u) := by
  have := (hf.norm.inv₀ (by rw [hu]; exact one_ne_zero)).smul hf
  rw [hu,inv_one,one_smul] at this
  exact this

variable {H : Cover} [H.Shapes] {P : Post} (p : Params H) (G : H.Surgery P)
  {v : ℂ} {t : ℝ}

lemma pre_beam (hv : v ∈ corners H) (t) : Tendsto p.preProj (beam v t) (beam v t) := by
  apply tendsto_beam_iff.mpr
  constructor
  · have := (p.continuous_pre.tendsto v).mono_left (beam_le_nhds v t)
    rwa [p.ground_eq hv.1] at this
  have hd : Tendsto (fun x => ‖x-v‖) (beam v t) (𝓝 0) :=
    tendsto_iff_norm_sub_tendsto_zero.mp (tendsto_id'.mpr (beam_le_nhds v t))
  have hp : ∀ᶠ x in beam v t, 0 < ‖x-v‖ :=
    (show ∀ᶠ x in beam v t, x ≠ v from beam_le_nhdsNE v t self_mem_nhdsWithin).mono
      fun _ hx => norm_pos_iff.mpr (sub_ne_zero.mpr hx)
  have herr : Tendsto (fun x => ‖x-v‖⁻¹ • (p.preProj x - x)) (beam v t) (𝓝 0) := by
    refine squeeze_zero_norm' ?_ hd
    filter_upwards [hp] with x hx
    rw [norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr hx.le), inv_mul_le_iff₀ hx,
      ← dist_eq_norm,dist_comm,← dist_eq_norm,← sq]
    exact p.pre_taper hv.2 x
  have hg := herr.add (tendsto_normalize_beam v t)
  rw [zero_add] at hg
  refine (normalize_limit hg (norm_ray t)).congr' ?_
  filter_upwards [hp] with x hx
  change N (_ + ‖x-v‖⁻¹ • (x-v)) = _
  rw [← smul_add,sub_add_sub_cancel,normalize_smul_of_pos (inv_pos.mpr hx)]

/-- Limits of pre-palettes along a beam are among the corner entries of
colors whose hulls contain that direction. -/
lemma rim_limit {ι : Type*} {l : Filter ι}
    {x : ι → ℂ} {u : ι → P.Token} {s}
    (hv : v ∈ corners H) (hx : Tendsto x l (beam v t)) (hu : Tendsto u l (𝓝 s))
    (hp : ∃ᶠ n in l, p.Pre G (x n) (u n)) :
    ∃ a ∈ H.M v, H.Hull v a t ∧ s = G.corner v a := by
  have hx' := hx.mono_right (beam_le_nhds _ _)
  rcases frequently_or_distrib.mp (hp.mono fun _ => p.fill_or_occ G) with hf | ho
  · -- a single core frequently
    obtain ⟨U,hU,hfin⟩ := Shapes.locallyFinite H v
    obtain ⟨S,_,hS⟩ : ∃ S ∈ {S : Shape H | (S.K ∩ U).Nonempty},
        ∃ᶠ n in l, S.Kept ∧ x n ∈ S.K ∧ u n = G.fill S := by
      apply hfin.frequently_exists.mp
      refine (hf.and_eventually (eventually_mem_set.mpr (hx' hU))).mono ?_
      rintro n ⟨⟨S,hk,hc,he⟩,hm⟩
      exact ⟨S,⟨_,hc.1,hm⟩,hk,hc.1,he⟩
    have hm : ∃ᶠ n in l, x n ∈ S.K := hS.mono fun _ h => h.2.1
    have hvk := S.closed.mem_of_frequently_of_tendsto hm hx'
    have hs : s ∈ ({G.fill S} : Set _) :=
      isClosed_singleton.mem_of_frequently_of_tendsto (hS.mono fun _ h => h.2.2) hu
    refine ⟨S.center, ground_center hv.1 hvk, ?_, ?_⟩
    · obtain ⟨k,hk,rfl⟩ := vertex_of_corner hv hvk
      exact Shapes.tangent _ hk (hx.frequently hm)
    · rw [G.corner_fill hv.2 hv.1 (kept_of_ground hv.1 hvk) hvk]
      exact hs
  · -- exterior at projection
    have hy := (p.pre_beam hv t).comp hx
    have hocc : P.Occ s v := P.isClosed_occ.mem_of_frequently_of_tendsto ho
      (hu.prodMk_nhds (hy.mono_right (beam_le_nhds _ _)))
    have hcol : ∀ᶠ n in l, P.color (u n) = P.color s :=
      hu ((P.lc_color {P.color s}).mem_nhds rfl)
    have ht : H.Tangent v (P.color s) t := by
      unfold Tangent
      refine hy.frequently ((ho.and_eventually hcol).mono ?_)
      rintro n ⟨hn,he⟩
      rw [← he]
      exact H.mem_M.mp (G.exterior hn).mem
    exact ⟨_,(G.exterior hocc).mem,⟨t,t,ht,ht,le_rfl,le_rfl,by linarith⟩,
      (G.corner_occ hv.2 hocc).symm⟩

end OAI.Geometry.PlaneColoring.Cover.CarrierBuild.Params
