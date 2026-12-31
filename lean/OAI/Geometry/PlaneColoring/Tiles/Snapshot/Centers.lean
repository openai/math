module

public import OAI.Geometry.PlaneColoring.Tiles.Snapshot.System
public import OAI.Geometry.PlaneColoring.Post.Star.CarrierStar

/-!
# Center junctions

A junction with a center has no pure band. The key uniqueness statement:
if a second junction of the same three colors shares even one of the
exterior tiles, it must be identical. The spoke rule forces the center;
testing against an opposite identifies the common tile's spoke. Finally,
the spokes before and after it have different colors, so the third
spoke is forced. We use here that each actual center corner is recovered
at most once as a junction in the sample.

Existence of sampled junctions at centers only requires recovering
one actual corner per center. The rest of the incidences will be
recovered in the orientation proof by following bands.
-/

@[expose] public section
noncomputable section

namespace OAI.Geometry.PlaneColoring.Tiles.Snapshot

open Function Grid Relation Set

variable {P : Post} {C : Carrier P} {δ : ℝ} (S : Snapshot C δ)

variable {c s t : P.Token} {T : S.Tile} {j k : S.J}

/-- Two spokes to the same tile have to agree, by testing both against
an opposite of the first one. -/
theorem spoke_unique (hc : P.Center c) (he : P.Edge c s) (he' : P.Edge c t)
    (hs : S.Carries T s) (ht : S.Carries T t) : s = t := by
  obtain ⟨u,⟨hu,hcolor,hop⟩,_⟩ := P.spoke_opposite hc he
  apply (P.spoke_opposite hc hu).unique
  · exact ⟨he,hcolor.symm,(P.nu_symm ..).trans hop⟩
  · refine ⟨he',(ht.color.trans hs.color.symm).trans hcolor.symm,?_⟩
    have hf := P.spoke_firm hc hu
    rwa [P.nu_symm, ← S.B.firm_right hf, S.tile_bit ht hs (P.spoke_not_light hc hu),
      S.B.firm_right hf]

theorem spoke_match (hc : P.Center c) (he : P.Edge c s) {u} (he' : P.Edge u t)
    (hs : S.Carries T s) (ht : S.Carries T t) (hu : P.color c = P.color u) :
    c = u ∧ s = t := by
  have e : u = c := by
    by_cases hb : S.B.b c u = S.B.b s t
    · exact (S.B.center_near hc).mp (hb.trans (S.near_refl _ hs ht))
    exact S.B.spoke_rule hc he he' hu (hs.color.trans ht.color.symm) hb
  subst u
  exact ⟨rfl,S.spoke_unique hc he he' hs ht⟩

theorem neighbor_cases {z : P.Star c} (hz : z.Adapted C.pal)
    {x i} (h : c ∈ C.pal x) (hi : z.spoke i ∈ C.pal x) (ht : t ∈ C.pal x)
    (hne : c ≠ t) (hne' : z.spoke i ≠ t) :
    t = z.spoke (i+1) ∨ t = z.spoke (i-1) := by
  obtain ⟨a,he⟩ := hz.pair h hi ht (P.edge_ne (z.edge i)) hne hne'
  rcases he with ⟨e,rfl⟩|⟨rfl,e⟩
  · exact .inl (z.spoke_eq.mpr ((z.spoke_eq.mp e).symm.add_right _))
  · right
    rw [z.spoke_eq]
    simpa using (z.spoke_eq.mp e).symm.sub (Int.ModEq.refl 1)

theorem neighbor_unique (hc : P.Center c) {x y u}
    (hx : c ∈ C.pal x) (hs : s ∈ C.pal x) (ht : t ∈ C.pal x)
    (hy : c ∈ C.pal y) (hs' : s ∈ C.pal y) (hu : u ∈ C.pal y)
    (hne : c ≠ s) (h₁ : P.color c ≠ P.color t) (h₂ : P.color s ≠ P.color t)
    (he : P.color t = P.color u) : t = u := by
  obtain ⟨i,rfl⟩ := (C.star c hc).full (C.edge hx hs hne)
  have ht' := neighbor_cases (C.adapted c hc) hx hs ht
    (ne_of_apply_ne _ h₁) (ne_of_apply_ne _ h₂)
  rw [he] at h₁ h₂
  have hu' := neighbor_cases (C.adapted c hc) hy hs' hu
    (ne_of_apply_ne _ h₁) (ne_of_apply_ne _ h₂)
  have h := (C.star c hc).spoke_color_add_two_ne (i-1)
  rw [show i-1+2=i+1 by omega] at h
  rcases ht' with rfl|rfl <;> rcases hu' with rfl|rfl
  · rfl
  · exact (h he).elim
  · exact (h he.symm).elim
  · rfl

theorem center_corner_unique (hc : P.Center c)
    (hj : c ∈ C.pal (S.site j.1)) (hs : s ∈ C.pal (S.site j.1)) (ht : t ∈ C.pal (S.site j.1))
    (hk : c ∈ C.pal (S.site k.1)) (hs' : s ∈ C.pal (S.site k.1)) (ht' : t ∈ C.pal (S.site k.1))
    (h₁ : c ≠ s) (h₂ : c ≠ t) (h₃ : s ≠ t) : j = k := by
  have he : S.site j.1 = S.site k.1 := by
    have hz := C.adapted c hc
    obtain ⟨i,p⟩ := hz.pair hj hs ht h₁ h₂ h₃
    apply (hz.junction i).unique
    · rcases p with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
      · exact ⟨hj,hs,ht⟩
      · exact ⟨hj,ht,hs⟩
    · rcases p with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
      · exact ⟨hk,hs',ht'⟩
      · exact ⟨hk,ht',hs'⟩
  rw [← S.wit_range] at hj
  obtain ⟨i,rfl⟩ := hj
  exact (S.corner_unique (S.corner_of_center
    ((S.carries_wit j i).center_iff.mp hc))).unique rfl he.symm

theorem center_unique {a b r} (hc : S.Center (S.region j a))
    (hne : a ≠ b) (h : S.region j b = S.region k r) (e : S.colors j = S.colors k) :
    j = k := by
  have hc' := (S.carries_wit ..).center_iff.mpr hc
  have hcolors : P.HasColors (C.pal (S.site k.1)) (S.colors j) := e.symm ▸ S.hasColors k
  obtain ⟨u,hu,eu⟩ := hcolors _ (S.label_mem j a)
  have hne' : u ≠ S.wit k r := by
    apply ne_of_apply_ne P.color
    rw [eu, S.wit_color, ← h]
    exact (S.color_inj _).ne hne
  obtain ⟨rfl,es⟩ := S.spoke_match hc' (S.wit_edge j hne)
    (C.edge hu (S.wit_mem ..) hne') (S.carries_wit ..)
    (by rw [h]; exact S.carries_wit ..)
    ((S.wit_color ..).trans eu.symm)
  have hs := S.wit_mem k r
  rw [← es] at hs
  obtain ⟨i,ha,hb⟩ := (by decide : ∀ a b : Fin 3, ∃ i, a ≠ i ∧ b ≠ i) a b
  obtain ⟨t,ht,et⟩ := hcolors _ (S.label_mem j i)
  have hab := (S.wit_inj j).ne hne
  have he := neighbor_unique hc' (S.wit_mem ..) (S.wit_mem ..) (S.wit_mem j i) hu hs ht hab
    (by rw [S.wit_color,S.wit_color]; exact (S.color_inj _).ne ha)
    (by rw [S.wit_color,S.wit_color]; exact (S.color_inj _).ne hb)
    ((S.wit_color ..).trans et.symm)
  rw [← he] at ht
  exact S.center_corner_unique hc' (S.wit_mem ..) (S.wit_mem ..) (S.wit_mem ..)
    hu hs ht hab ((S.wit_inj j).ne ha) ((S.wit_inj j).ne hb)

theorem center_through {d : S.D} {i} (hc : S.Center (S.region d.1 i)) : S.Through d := by
  intro e
  apply S.back_ne d
  rcases eq_or_ne i d.2 with rfl|hne
  · exact (S.center_unique hc (next_ne _) (S.src_back d).symm e).symm
  exact (S.center_unique hc hne (S.tgt_back d).symm e).symm

theorem center_single {i} (hc : S.Center (S.region j i)) (e : S.sys j = S.sys k) : j = k := by
  rw [S.sys_iff] at e
  induction e with
  | refl => rfl
  | tail _ h ih =>
    obtain ⟨d,rfl,rfl,hd⟩ := h
    rw [ih] at hc
    exact (hd (S.center_through hc)).elim

theorem center_link {U} (hc : S.Center T) (h : S.Link T U) : ¬ S.Center U := by
  obtain ⟨d,_,rfl,rfl⟩ := h
  intro hc'
  exact P.spoke_noncenter ((S.carries_wit ..).center_iff.mpr hc)
    (S.dart_edge d) ((S.carries_wit ..).center_iff.mpr hc')

theorem exists_hub_dart (hc : P.Center c) : ∃ d, S.src d = S.hub hc := by
  let z := C.star c hc
  obtain ⟨x,⟨h,h₁,h₂⟩,_⟩ := (C.adapted c hc).junction 0
  have hx : Corner C x :=
    ⟨_,h,hc,_,h₁,_,h₂,P.spoke_color hc (z.edge _), P.spoke_color hc (z.edge _),
      (z.spoke_color_add_one_ne 0).symm⟩
  obtain ⟨j,e,_⟩ := S.corner_unique hx
  change S.site j.1 = x at e
  rw [← e, ← S.wit_range] at h
  obtain ⟨i,hi⟩ := h
  exact ⟨(j,i), (S.hub_iff hc (S.carries_wit ..)).mpr hi⟩

theorem center_active (hc : S.Center T) : S.Active T := by
  obtain ⟨c,hcarries,h⟩ := id hc
  obtain ⟨d,hd⟩ := S.exists_hub_dart h
  have e : T = S.src d := by rw [hd]; exact (S.hub_iff h hcarries).mpr rfl
  subst T
  exact (S.center_through (d := d) hc).link.active

end OAI.Geometry.PlaneColoring.Tiles.Snapshot
