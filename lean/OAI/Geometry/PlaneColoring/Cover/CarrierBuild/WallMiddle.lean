module

public import OAI.Geometry.PlaneColoring.Cover.CarrierBuild.Palette
public import OAI.Geometry.PlaneColoring.Cover.CarrierBuild.TubeTangent
public import OAI.Geometry.PlaneColoring.Cover.CarrierBuild.WallApply

/-! Palettes after inserting walls. -/

@[expose] public section
noncomputable section
open Set Filter _root_.Topology
namespace OAI.Geometry.PlaneColoring.Cover.CarrierBuild
namespace Params.Fix

variable {H : Cover} {P : Post} {p : Params H} {G : H.Surgery P}
  (F : p.Fix G) {x y : ℂ} {t : P.Token}

def palette (x : ℂ) : Set P.Token :=
  {t | p.Pre G (F.proj x) t ∧ F.Keep x (P.color t)}

lemma fixed (hx : x ∈ p.cores) : F.proj x = x :=
  (F.fixed_nh hx).self_of_nhds

lemma kept (hs : F.proj x ∉ Sing H) (hp : p.Pre G (F.proj x) t) :
    t ∈ F.palette x :=
  ⟨hp, by_contra fun h => hs (F.drop ⟨t,hp,rfl⟩ h).1⟩

variable [H.Shapes]

def project (x : ℂ) := p.preProj (F.proj x)

lemma position (ht : t ∈ F.palette x) : P.Pos t (F.project x) :=
  p.pos_pre G ht.1

lemma nonempty [H.HasParity] (x) : (F.palette x).Nonempty := by
  by_cases hs : F.proj x ∈ Sing H
  · obtain ⟨t,hocc,hgood⟩ := survivor G hs
    have hp : p.Pre G (F.proj x) t := Or.inr (Or.inr hocc)
    exact ⟨t,hp,by_contra fun h => hgood (F.drop ⟨t,hp,rfl⟩ h).2⟩
  · obtain ⟨t,hp⟩ := p.pre_some G (F.proj x)
    exact ⟨t,F.kept hs hp⟩

lemma closed_palette : IsClosed {q : ℂ × P.Token | q.2 ∈ F.palette q.1} := by
  have hk : IsClosed {q : ℂ × P.Token | F.Keep q.1 (P.color q.2)} := by
    apply isClosed_iff_frequently.mpr
    intro q h
    apply (F.closed (P.color q.2)).mem_of_frequently_of_tendsto _ (continuous_fst.tendsto q)
    exact (h.and_eventually
      ((continuous_snd.tendsto q).eventually (P.lc_color.eventually_eq q.2))).mono
      fun z hz => show F.Keep z.1 (P.color q.2) from hz.2 ▸ hz.1
  exact ((p.closed_pre G).preimage
    ((F.continuous.comp continuous_fst).prodMk continuous_snd)).inter hk

lemma project_plain (hx : F.proj x ∈ H.ground) : F.project x = F.proj x :=
  p.ground_eq hx

lemma thin (hx : F.proj x ∉ H.ground) :
    ThinSite G (F.project x) (F.palette x) := by
  obtain ⟨S,hS,hx⟩ := inside_of_not_ground hx
  obtain ⟨i,hi⟩ := p.interior_pre G hS hx
  have hsub : F.palette x ⊆ {G.fill S,G.side i} := by
    intro t ht
    rcases hi t ht.1 with h|h
    · exact Or.inl h.1
    · exact Or.inr h
  refine ⟨(encard_le_encard hsub).trans (pair_le ..),?_,
    shape_not_full G (p.proj_shape hS (interior_subset hx))⟩
  intro t u ht hu hne
  have ht' : t = G.fill S ∨ t = G.side i := hsub ht
  have hu' : u = G.fill S ∨ u = G.side i := hsub hu
  rcases ht' with rfl|rfl <;> rcases hu' with rfl|rfl
  · exact (hne rfl).elim
  · exact G.side_special hS i.prop hne
  · exact G.special_symm (G.side_special hS i.prop hne.symm)
  · exact (hne rfl).elim

variable [H.Knots]

lemma not_corner (hx : F.proj x ∈ H.ground) (hn : x ∉ corners H) :
    ¬H.Crown (F.proj x) := by
  intro hc
  have hc' : F.proj x ∈ corners H := ⟨hx,hc⟩
  apply hn
  exact F.fixed_back (p.corners_subset hc') ▸ hc'

lemma corner_fixed (hx : x ∈ corners H) : F.project x = x := by
  rw [project, F.fixed (p.corners_subset hx), p.ground_eq hx.1]

lemma fresh (hx : F.proj x ∈ H.ground) (hn : x ∉ corners H) :
    ∀ᶠ y in 𝓝 x, InjOn P.color (F.palette y) := by
  have := p.closed_cores.isOpen_compl.eventually_mem
    (p.not_cores hx (F.not_corner hx hn))
  filter_upwards [(F.continuous.tendsto x).eventually this] with y hy
  exact fun _ ht _ hu => p.fresh_pre G hy ht.1 hu.1

lemma boss_iff (W : Wheel H) :
    G.boss W ∈ F.palette x ↔ x ∈ p.core (.wheel W) := by
  have h : p.core (.wheel W) ⊆ p.cores :=
    fun _ hx => ⟨_,Shape.kept_wheel W,hx⟩
  constructor
  · intro ht
    have hx := (p.pre_boss G W).mp ht.1
    rwa [F.fixed_back (h hx)] at hx
  · intro hx
    have hy : F.proj x ∈ p.core (.wheel W) := by rwa [F.fixed (h hx)]
    exact F.kept (fun hs => p.not_cores hs.1 hs.2.1 (h hy))
      ((p.pre_boss G W).mpr hy)

lemma boss_connected (W : Wheel H) :
    IsConnected {x | G.boss W ∈ F.palette x} := by
  simpa only [F.boss_iff,ofPred_mem_eq] using p.connected_core (.wheel W)

lemma boss_image (W : Wheel H) :
    F.project '' {x | G.boss W ∈ F.palette x} = W.K := by
  simp only [F.boss_iff,ofPred_mem_eq]
  refine (image_congr ?_).trans (p.proj_core (Shape.kept_wheel W))
  intro x hx
  rw [project,F.fixed ⟨_,Shape.kept_wheel W,hx⟩]

lemma boss_corner (W : Wheel H) (hx : x ∈ corners H) :
    G.boss W ∈ F.palette x ↔ x ∈ W.K := by
  rw [F.boss_iff]
  exact ⟨fun hh => hh.1,fun hh => p.core_of_crown hh hx.2⟩

variable [H.HasParity]

omit [H.Knots] in
lemma unique {a b : Color} {z}
    (hx : F.proj x ∈ H.ground) (hy : F.proj y ∈ H.ground)
    (e : F.project x = F.project y)
    (he : G.Exceptional a b (F.project x) z)
    (hc : P.HasColors (F.palette x) {a,b}) (hd : P.HasColors (F.palette y) {a,b}) :
    x = y := by
  rw [F.project_plain hx,F.project_plain hy] at e
  rw [F.project_plain hx] at he
  by_cases hs : F.proj x ∈ Sing H
  · obtain ⟨q,h⟩ := HasParity.four_exists _ _ hs.2.2
    obtain ⟨i,hiq,hi⟩ : ∃ i ∈ q, i ∈ ({a,b} : Palette) := by
      rcases G.exceptional_hits he h with h | h <;> exact ⟨_,h,by simp⟩
    apply F.unique_kept e hs (a := i) ⟨q,h,hiq⟩
    · obtain ⟨_,ht,rfl⟩ := hc i hi
      exact ht.2
    · obtain ⟨_,ht,rfl⟩ := hd i hi
      exact ht.2
  · exact F.unique_regular e hs

variable [H.Good]

omit [H.Shapes] in
lemma live_card {I} (hl : H.Live x I) : I.card ≤ 3 := by
  by_contra! h
  have h4 : (H.M x).card ≤ 4 := SignatureRules.card_le_four x
  have e := Finset.eq_of_subset_of_card_le hl.1 (by omega)
  rw [e] at hl h
  obtain ⟨q,hq⟩ := HasParity.four_exists H x (by omega)
  exact hq.not_live (hl.mono hq.subset)

lemma ordinary (hx : F.proj x ∈ H.ground) (hn : x ∉ corners H) :
    PlainSite H P (F.project x) (F.palette x) := by
  rw [F.project_plain hx]
  have ho {u} (h : u ∈ F.palette x) : P.Occ u (F.proj x) :=
    (p.ground_pre G hx (F.not_corner hx hn)).mp h.1
  have hl : H.Live (F.proj x) (colors P (F.palette x)) := by
    have hsub : colors P (F.palette x) ⊆ H.M (F.proj x) := by
      intro i hi
      obtain ⟨_,ht,rfl⟩ := mem_colors.mp hi
      exact (G.exterior (ho ht)).mem
    apply (H.live_iff hsub).mpr
    intro q h hs
    have hxS := sing_of_blocker hx (F.not_corner hx hn) h
    obtain ⟨a,b,hab,hq⟩ := Finset.card_eq_two.mp h.card
    have ha : a ∈ q := by simp [hq]
    have hb : b ∈ q := by simp [hq]
    obtain ⟨_,ht,rfl⟩ := mem_colors.mp (hs ha)
    obtain ⟨_,hu,rfl⟩ := mem_colors.mp (hs hb)
    exact hab (F.separate hxS ⟨q,h,ha⟩ ⟨q,h,hb⟩ ht.2 hu.2)
  refine ⟨hx,@ho,?_,fun _ hc => hl.mono (hasColors_iff.mp hc)⟩
  rw [encard_of_inj (F.fresh hx hn).self_of_nhds]
  exact_mod_cast live_card hl

def middle {ε : ℝ} (he : p.ε + p.ε ≤ ε) : Middle G ε where
  proj := F.project
  continuous := p.continuous_pre.comp F.continuous
  close x := (dist_triangle x (F.proj x) _).trans_lt
    ((add_lt_add (F.close x) (p.pre_close _)).trans_le he)
  corner_fixed := fun _ => F.corner_fixed
  pal := F.palette
  closed := F.closed_palette
  nonempty := F.nonempty
  position := fun _ _ => F.position
  plain := F.proj ⁻¹' H.ground
  closed_plain := (isClosed_ground H).preimage F.continuous
  ordinary := fun _ => F.ordinary
  thin := fun _ hx _ => F.thin hx
  fresh := fun _ => F.fresh
  unique := fun _ _ _ _ _ => F.unique
  boss_connected := F.boss_connected
  boss_image := F.boss_image
  boss_corner := fun W _ => F.boss_corner W
  rim_limit := by
    intro v t l x u s hv hx hu hp
    apply p.rim_limit G hv hx hu
    have he := (hx.mono_right (beam_le_nhds _ _)).eventually
      (F.fixed_nh (p.corners_subset hv))
    exact (hp.and_eventually he).mono fun _ h =>
      show p.Pre G _ _ from h.2 ▸ h.1.1

end Params.Fix

theorem exists_middle {H : Cover} [H.Good] [H.HasParity] [H.Knots] [H.Shapes]
    {P : Post} (G : H.Surgery P) {ε : ℝ} (hε : 0 < ε) :
    Nonempty (Middle G ε) := by
  have hc : IsClosed {x | H.Crown x} := by
    apply isClosed_iff_frequently.mpr
    intro x h
    obtain ⟨K,hK,hx⟩ := exists_compact_mem_nhds x
    exact (isClosed_iff_frequently.mp (Crown.finite H hK).isClosed x
      (h.and_eventually (eventually_mem_set.mpr hx))).1
  let p : Params H := ⟨ε/2, half_pos hε, hc⟩
  obtain ⟨F⟩ := p.exists_fix G
  exact ⟨F.middle (add_halves ε).le⟩

end OAI.Geometry.PlaneColoring.Cover.CarrierBuild
