module
public import OAI.NumberTheory.BSD.RADCOM.C14.Terrain.Shale
public import OAI.NumberTheory.BSD.RADCOM.C14.Drum.Primitive
import OAI.NumberTheory.BSD.RADCOM.C14.Drum.Split
import OAI.NumberTheory.BSD.RADCOM.C14.Terrain.Mosaic
import OAI.NumberTheory.BSD.RADCOM.C14.Packets.Zones
import OAI.NumberTheory.BSD.RADCOM.C14.DFan.Sheet
import OAI.NumberTheory.BSD.RADCOM.C14.Back.Sector
import OAI.NumberTheory.BSD.RADCOM.C03.Loc.Reduction

/-!
# Building a ridge

Sector tiers from a finite vertical depth mesh. Generic and specialized
length by Mosaic distributivity. Specializes and restricts to sub-boxes
exactly. Crossing by zone splitting.
-/

noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.C14.Terrain

open Sheet Coh Arr Ob OAI.NumberTheory.ShaFiniteness OAI.NumberTheory.HeckeWeil.AR Filter

namespace Build

variable {W : Coh} {p : Param} {E : Curve}

abbrev Tags (E : Curve) (p : Param) := p.Labels (E.grid p.D)

def vol (p : Param) (w : ℝ) (x : Depth p) : ℝ := ∏ i, x i / w

def ridge (P : Packets W p.d E) (w : ℝ) (m : ℕ) : Ridge W (Tags E p) where
  M := height p w
  tier r s := (tiles p w m s).sup fun j => P.rect (E.stageSites p r) (face p w j)
  frac _ s := Mosaic.mass (vol p w) (tiles p w m s) (face p w)

theorem tier_eq (P : Packets W p.d E) (w : ℝ) (m : ℕ) (r s B u) :
    (ridge P w m).tier r s B u =
      (tiles p w m s).sup fun j => P.rect (E.stageSites p r) (face p w j) B u := by
  simp [ridge, Finset.sup_apply]

variable [W.Zonal] {P : Packets W p.d E} {w : ℝ} {m : ℕ} (h : P.Good w)
include h

theorem sector_eq (hm : 0 < m) (r) :
    (ridge P w m).sector r = P.rect (E.stageSites p r) (capD p w) := by
  unfold Ridge.sector
  dsimp only [ridge]
  rw [tiles_floor h.pos le_rfl]
  obtain ⟨j,hj⟩ := face_cap (p := p) (w := w) hm
  refine le_antisymm (Finset.sup_le fun k _ => h.mono_rect _ (face_le h.pos k))
    (Finset.le_sup_of_le (Finset.mem_univ j) ?_)
  rw [hj]

theorem constant (δ : ℝ) (hd : δ ∈ Set.Icc 0 w) (g B u) :
    len (P.rect g (fun _ => δ) B u) = W.r (P.D.S B u) * (δ / w)^p.d := by
  rw [h.len_rect g _ (fun _ => hd), Finset.prod_const, Finset.card_univ, Fintype.card_fin]

theorem len_tier (m r s B u) :
    len ((ridge P w m).tier r s B u) = W.r (P.D.S B u) * (ridge P w m).frac r s := by
  rw [tier_eq]
  exact Mosaic.join_mass (g := E.stageSites p r) (h.fam B u) len (by simp)
    (fun U _ V _ => len_val U V) _ (vol p w)
    (fun x hx => h.len_rect _ x hx ..) _ (face p w) (fun _ _ => face_bounds h.pos _)

theorem frac_sector (hm : 0 < m) (r) :
    (ridge P w m).frac r (-(ridge P w m).M) = 1 / Fintype.card (Tags E p) := by
  have hw := h.pos
  have hz : grain p w ∈ Set.Icc 0 w :=
    ⟨(grain_pos p hw).le, (grain_small p hw).trans (by linarith)⟩
  have pos : 0 < W.r (P.D.S (active p 1) 0) := by
    rw [h.drum.rank_S, active_mass p zero_le_one]
    exact mul_pos h.drum.pos (div_pos (by norm_num) p.P_pos)
  apply mul_left_cancel₀ pos.ne'
  rw [← len_tier h, ← Ridge.sector, sector_eq h hm]
  unfold capD
  rw [constant h _ hz]
  congr 1
  rw [grain, div_right_comm, div_self hw.ne', div_pow, one_pow]
  simp [Tags, Param.Labels, E.card_grid]

omit [W.Zonal] h in
theorem grid {C : Sheet} {X : C.Ob} {w : ℝ}
    {F : Ax p → E.dyadic → ℝ → C.Cut}
    (hf : IsDFanFam X.full Set.univ (fun _ => w) F) :
    Direct X (fun r : Tags E p =>
      fmeet X.full Finset.univ (fun i => F i (E.stageSites p r i) (capD p w i))) := by
  have d := hf.direct_uniform (E.stageLabel p) (E.stageLabel_injective p)
  rw [E.card_grid, Nat.cast_pow] at d
  exact d

variable [BackAPI] [DrumAPI]

theorem calm (m r s) : P.D.Calm ((ridge P w m).tier r s) :=
  Finset.sup_induction h.drum.calm_bot
    (fun _ hx _ hy => hx.sup h.drum hy)
    (fun _ _ => ⟨(h.stitched_rect ..).stable, h.low_rect _ _⟩)

theorem stitched (m r s) :
    P.D.Stitched ((ridge P w m).tier r s) ((ridge P w m).frac r s) where
  stable := (calm h m r s).stable
  up hab u := by
    rw [tier_eq, tier_eq, Arr.map_finset_sup]
    exact Finset.sup_mono_fun fun _ _ => (h.stitched_rect ..).up hab u
  len := len_tier h m r s

omit [DrumAPI] in
theorem clear {A B : Box} (hab : A ≤ B) (u g) :
    Mosaic.Clear (W.H (P.D.S B u)).full (P.pkt B u) g w (P.D.up A B u).im := by
  have hok : (P.D.up A B u).im ≤ (W.H (P.D.S B u)).full := by
    rw [← h.drum.tgt_up A B u]; exact im_le_full _
  refine ⟨hok, ?_⟩
  intro i a hne t ht
  have ca := ((h.fam A u).fan (Set.mem_univ i)).compl (Mosaic.test_pair hne ht)
  have cb := ((h.fam B u).fan (Set.mem_univ i)).compl (Mosaic.test_pair hne ht)
  refine cb.splits ⟨bot_le, hok⟩ ?_
  have eq (g t) :
      (P.D.up A B u).im ⊓ P.pkt B u i g t =
        (P.D.up A B u).map (P.pkt A u i g t) := by
    rw [← Arr.map_comap]
    exact congrArg _ (h.tight i g t hab u)
  rw [eq, eq, ← Arr.map_sup, ca.sup, ← h.drum.src_up A B u]
  exact le_rfl

theorem tight (m r s) : P.D.Tight ((ridge P w m).tier r s) := by
  intro A B hab u
  apply ((h.drum.mono_up hab u).map_inj (comap_le_full ..)
    (by rw [h.drum.src_up]; exact (((calm h m r s).stable A).regular u).le)).mp
  rw [Arr.map_comap, tier_eq, tier_eq, Arr.map_finset_sup]
  refine (Mosaic.cut_join (h.fam B u) (clear h hab u (E.stageSites p r)) _ (face p w)).trans ?_
  refine Finset.sup_congr rfl fun j _ => ?_
  rw [← Arr.map_comap]
  exact congrArg _ (h.tight_rect _ _ hab u)

variable [BackLocal] {pr : Nat.Primes} {d : ℝ}

theorem bar_tier (hp : pr ∈ P.D.primes) (hd : 0 ≤ d) (m r s B u) :
    P.D.bar pr d B u ((ridge P w m).tier r s B u) =
      (tiles p w m s).sup fun j =>
        P.D.bar pr d B u (P.rect (E.stageSites p r) (face p w j) B u) := by
  have hx := (((calm h m r s).stable B).regular u).le
  symm
  refine ((W.place pr).strict_bred hd (P.D.S B u)).eq_of_eq ((W.place pr).bar_le ..) ?_ ?_
  · refine Finset.sup_le fun j hj => h.drum.bar_mono pr hd hx ?_
    rw [tier_eq]
    exact Finset.le_sup_of_le hj le_rfl
  rw [h.drum.bmass_bar pr hd hx, len_tier h, ← mul_assoc]
  simp_rw [h.bar_rect hp hd]
  refine Mosaic.join_mass (g := E.stageSites p r) (h.bar_fam hp hd B u)
    _ W.bmass.zero (fun U _ V _ => W.bmass.val U V)
    _ (vol p w) ?_ _ (face p w) (fun _ _ => face_bounds h.pos _)
  intro x xw
  rw [Mosaic.rect, ← h.bar_rect hp hd, h.drum.bmass_bar pr hd, h.len_rect _ _ xw]
  · exact (mul_assoc ..).symm
  · exact ((((h.stitched_rect ..).stable B).regular u)).le

theorem good (hm : 0 < m) :
    (ridge P w m).Good P.D (orbitRel p (E.grid p.D)) where
  nonneg := (height_pos p h.pos).le
  anti _ _ _ h := Finset.sup_mono (tiles_anti h)
  floor r s hs := by
    dsimp only [Ridge.sector, ridge]
    rw [tiles_floor h.pos hs, tiles_floor h.pos le_rfl]
  ceil r s hs := by
    dsimp only [ridge]
    rw [tiles_ceil h.pos hs, Finset.sup_empty]
  mesh r := by
    obtain ⟨S,hS⟩ := tiles_mesh p w m
    refine ⟨S, fun s hs => ?_⟩
    obtain ⟨t,ht,hst,eq⟩ := hS s hs
    exact ⟨t,ht,hst,by simp only [ridge, eq]⟩
  frac := frac_sector h hm
  stitched := stitched h m
  tight := tight h m
  low r s := (calm h m r s).low
  direct B u := by
    simp_rw [sector_eq h hm]
    exact grid (h.fam B u)
  here := Eventually.of_forall fun pr hp d hd B u => by
    simp_rw [sector_eq h hm, h.bar_rect hp hd]
    exact grid (h.bar_fam hp hd B u)
  crossing := by
    filter_upwards [E.eventually_zones p.D (E.grid_stage_le p)]
      with pr ⟨S,cover,hS⟩ d A B down u r s
    have hp := down.mem
    have hd := down.nonneg
    simp_rw [bar_tier h hp hd, Arr.map_finset_sup]
    refine Finset.sup_le fun j hj => ?_
    have loc : (W.place pr).Local ((W.place pr).bred d (P.D.S A u)).front := by
      rw [Place.bred, Ob.front_back]; exact (W.place pr).local_red hd _
    conv_lhs =>
      arg 2
      rw [Drum.bar, ← W.bpjt_cover loc cover ((W.place pr).bar_le ..)]
    rw [Arr.map_finset_sup]
    refine Finset.sup_le fun z hz => ?_
    obtain ⟨σ,sends⟩ := hS z hz
    have ho : σ ∘ r ∈ Ridge.orbit (orbitRel p (E.grid p.D)) r := by
      classical
      unfold Ridge.orbit
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, σ, fun _ => rfl⟩
    exact Finset.le_sup_of_le ho (Finset.le_sup_of_le hj
      (h.cross_rect down (fun i => sends (r i)) u _))

end Build

public theorem shale [BackAPI] [DrumAPI] [BackLocal] : Shale := by
  constructor
  intro W _ p E w P h
  exact {
    toGood := h.vert
    prime := rfl
    mass B u t δ hδ := Build.constant h δ hδ t B u
    ridge m hm := ⟨Build.ridge P w m, Build.good h hm, rfl, Build.tier_eq P w m⟩
  }

end OAI.NumberTheory.BSD.RADCOM.C14.Terrain
