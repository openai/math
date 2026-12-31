module

public import OAI.Geometry.PlaneColoring.Tiles.Snapshot
import OAI.Geometry.PlaneColoring.Tiles.Cone
import OAI.Geometry.PlaneColoring.Tiles.Stretch
import OAI.GeometricTopology.Continuum.DustPatchCover

/-!
# Capturing the comparison rows
-/

noncomputable section

namespace OAI.Geometry.PlaneColoring.Tiles

open Grid Set Filter _root_.Topology Metric

variable {P : Post} (C : Carrier P) {δ : ℝ}

/-- First isolate the exceptional dust in small disjoint patches. Choose
the comparison so that non-spoke conflicts require a site in some patch. -/
private theorem prep (hδ : 0 < δ) : Nonempty (Prep C δ) := by
  classical
  let tag (s) := (P.color s, fun t : {t // P.Firm t} => P.nu s t)
  have hc : IsLocallyConstant tag := by
    refine (IsLocallyConstant.iff_eventually_eq _).mpr fun s => ?_
    filter_upwards [P.lc_color.eventually_eq s, P.lc_firm_row.eventually_eq s]
      with _ h h' using Prod.ext h h'
  let U x := {y | dist (C.proj y) (C.proj x) < δ/2 ∧
    tag '' C.pal y ⊆ tag '' C.pal x}
  have hU x : U x ∈ 𝓝 x :=
    (C.proper.continuous.continuousAt.eventually (ball_mem_nhds _ (half_pos hδ))).and
      (C.pal_usc_attribute hc x)
  obtain ⟨D,hcov,hdis,_,hD⟩ := C.isDust_dust.patch C.closed_dust (fun x _ => hU x)
  obtain ⟨B,hB⟩ := C.compare hδ (isOpen_sUnion (fun _ hu => (hD _ hu).1)) hcov
  refine ⟨⟨D, fun hu => (hD _ hu).1, ?_, B,hB, ?_, ?_, ?_⟩⟩
  · intro u v x hu hv hx hx'
    by_contra hne
    exact disjoint_left.mp (hdis hu hv hne) (subset_closure hx) (subset_closure hx')
  · intro u x y hu hx hy
    obtain ⟨z,_,h⟩ := (hD _ hu).2.2
    apply (dist_triangle _ (C.proj z) _).trans_lt
    rw [dist_comm (C.proj z)]
    linarith [(h (subset_closure hx)).1, (h (subset_closure hy)).1]
  · intro u hu
    obtain ⟨z,_,h⟩ := (hD _ hu).2.2
    let S := (C.pal_finite z).toFinset
    refine ⟨S.image P.color, Finset.card_image_le.trans ?_, ?_⟩
    · have : (S : Set P.Token).encard ≤ 3 := by simpa [S] using C.card z
      simpa using this
    intro x t hx ht
    obtain ⟨t',ht',e⟩ := (h (subset_closure hx)).2 (mem_image_of_mem _ ht)
    exact Finset.mem_image.mpr ⟨t', (C.pal_finite z).mem_toFinset.mpr ht', congrArg Prod.fst e⟩
  · intro u x y s t w hu hx hy hs ht e hw
    obtain ⟨z,hz,h⟩ := (hD _ hu).2.2
    obtain ⟨s',hs',es⟩ := (h (subset_closure hx)).2 (mem_image_of_mem _ hs)
    obtain ⟨t',ht',et⟩ := (h (subset_closure hy)).2 (mem_image_of_mem _ ht)
    have es' : P.color s' = P.color s := congrArg Prod.fst es
    have et' : P.color t' = P.color t := congrArg Prod.fst et
    obtain rfl : s' = t' := (C.fresh_dust hz).self_of_nhds hs' ht' (by rw [es', et', e])
    rw [B.firm_right hw, B.firm_right hw]
    exact congrFun (congrArg Prod.snd (es.symm.trans et)) ⟨w,hw⟩

private theorem finite_corners (b : ℝ) : {x | Corner C x ∧ ‖x‖ ≤ b}.Finite := by
  let K := C.proj '' closedBall 0 b
  let S := {t | P.Firm t ∧ ∃ y ∈ K, P.Pos t y}
  have hS : S.Finite := P.finite_firm_over ((isCompact_closedBall ..).image C.proper.continuous)
  let points c s t := {x | c ∈ C.pal x ∧ s ∈ C.pal x ∧ t ∈ C.pal x ∧
    P.Center c ∧ c ≠ s ∧ c ≠ t ∧ s ≠ t}
  have hf c s t : (points c s t).Finite := by
    apply Subsingleton.finite
    rintro x ⟨xc,xs,xt,hc,ne1,ne2,ne3⟩ y ⟨yc,ys,yt,-⟩
    rcases (C.adapted c hc).pair xc xs xt ne1 ne2 ne3 with ⟨i,⟨rfl,rfl⟩|⟨rfl,rfl⟩⟩
    · exact ((C.adapted c hc).junction i).unique ⟨xc,xs,xt⟩ ⟨yc,ys,yt⟩
    · exact ((C.adapted c hc).junction i).unique ⟨xc,xt,xs⟩ ⟨yc,yt,ys⟩
  apply (hS.biUnion fun c _ => hS.biUnion fun s _ => hS.biUnion fun t _ => hf c s t).subset
  rintro x ⟨⟨c,xc,hc,s,xs,t,xt,e1,e2,e3⟩,hx⟩
  have ne1 : c ≠ s := ne_of_apply_ne _ e1
  have ne2 : c ≠ t := ne_of_apply_ne _ e2
  have mem (t) (ht : t ∈ C.pal x) (hf : P.Firm t) : t ∈ S :=
    ⟨hf, C.proj x, ⟨x,by simpa using hx,rfl⟩, C.position ht⟩
  refine mem_iUnion₂.mpr ⟨c, mem _ xc (P.center_firm hc),
    mem_iUnion₂.mpr ⟨s, mem _ xs (P.spoke_firm hc (C.edge xc xs ne1)),
    mem_iUnion₂.mpr ⟨t, mem _ xt (P.spoke_firm hc (C.edge xc xt ne2)),
      xc,xs,xt,hc,ne1,ne2,ne_of_apply_ne _ e3⟩⟩⟩

private theorem isolated (x) : ∀ᶠ y in 𝓝 x, Corner C y → y = x := by
  let E := {y | Corner C y ∧ ‖y‖ ≤ ‖x‖+1} \ {x}
  have h : IsClosed E := ((finite_corners C _).sdiff).isClosed
  filter_upwards [continuous_norm.continuousAt.eventually
      (gt_mem_nhds (show ‖x‖ < ‖x‖+1 by linarith)),
    h.isOpen_compl.mem_nhds (show x ∈ Eᶜ by rintro ⟨-,hn⟩; exact hn rfl)]
    with y hy hy'
  exact fun hc => by_contra fun hn => hy' ⟨⟨hc,(show ‖y‖ < ‖x‖+1 from hy).le⟩,hn⟩

private def OnWedge (x : ℂ) (c l r : P.Token) (y : ℂ) : Prop :=
  ∀ t, t ∈ C.pal y ↔
    (t = c ∧ y.im ≤ x.im) ∨ (t = l ∧ x.im ≤ y.im ∧ y.re ≤ x.re) ∨
    (t = r ∧ x.im ≤ y.im ∧ x.re ≤ y.re)

variable {C}

private structure Window (F : Prep C δ) (x y : ℂ) : Prop where
  tiny : dist y x < δ/2
  rows : F.B.b '' C.pal y ⊆ F.B.b '' C.pal x
  patch : ∀ u ∈ F.patches, x ∈ u → y ∈ u
  corner : Corner C y → y = x
  wedge : ∀ c ∈ C.pal x, ∀ l ∈ C.pal x, ∀ r ∈ C.pal x,
    Post.Junction C.pal x c l r → OnWedge C x c l r y

private theorem window (F : Prep C δ) (hδ : 0 < δ) (x) :
    ∀ᶠ y in 𝓝 x, Window F x y := by
  have patch : ∀ᶠ y in 𝓝 x, ∀ u ∈ F.patches, x ∈ u → y ∈ u := by
    by_cases h : x ∈ ⋃₀ F.patches
    · obtain ⟨u,hu,hx⟩ := h
      filter_upwards [(F.patch_open hu).mem_nhds hx] with y hy v hv hx'
      rwa [F.patch_unique hv hu hx' hx]
    exact Eventually.of_forall fun _ u hu hx => (h ⟨u,hu,hx⟩).elim
  have wedge : ∀ᶠ y in 𝓝 x, ∀ c ∈ C.pal x, ∀ l ∈ C.pal x, ∀ r ∈ C.pal x,
      Post.Junction C.pal x c l r → OnWedge C x c l r y := by
    simp only [(C.pal_finite x).eventually_all]
    intro c _ l _ r _
    exact eventually_all.mpr fun h => h
  filter_upwards [ball_mem_nhds x (half_pos hδ), C.pal_usc_attribute F.B.lc x,
    patch, isolated C x, wedge] with _ h1 h2 h3 h4 h5 using ⟨h1,h2,h3,h4,h5⟩

private theorem Window.center {F : Prep C δ} {x y} (h : Window F x y)
    {c} (hc : P.Center c) (hy : c ∈ C.pal y) : c ∈ C.pal x := by
  obtain ⟨s,hs,e⟩ := h.rows (mem_image_of_mem _ hy)
  rwa [← (F.B.center_near hc).mp ((congrFun e s).symm.trans (F.B.diag s))]

private theorem Window.light {F : Prep C δ} {x y} (h : Window F x y)
    (hy : y ∈ C.light) : x ∈ C.light := by
  obtain ⟨t,ht,hl⟩ := hy
  obtain ⟨s,hs,e⟩ := h.rows (mem_image_of_mem _ ht)
  exact ⟨s,hs,(F.B.light_congr e).mpr hl⟩

/-- Our priority rule at a grid vertex. -/
private structure Pick (C : Carrier P) (h : ℂ ≃ₜ ℂ) (v : V) (t : P.Token) : Prop where
  somewhere : ∃ y ∈ box v, t ∈ C.pal (h y)
  center : ∀ c, P.Center c → (∃ y ∈ box v, c ∈ C.pal (h y)) → t = c
  light : (∃ y ∈ box v, h y ∈ C.light) → P.Light t
  at_vertex : ¬P.Center t → ¬P.Light t → t ∈ C.pal (h (pt v))

private theorem pick {F : Prep C δ} (h : ℂ ≃ₜ ℂ) (v : V) (x)
    (window : ∀ y ∈ box v, Window F x (h y)) : ∃ t, Pick C h v t := by
  by_cases hc : ∃ c, P.Center c ∧ ∃ y ∈ box v, c ∈ C.pal (h y)
  · obtain ⟨c,hc,y,hy,hy'⟩ := hc
    have hcx := (window y hy).center hc hy'
    refine ⟨c, ⟨y,hy,hy'⟩, ?_, ?_, fun hn => (hn hc).elim⟩
    · rintro d hd ⟨z,hz,hz'⟩
      have hdx := (window z hz).center hd hz'
      by_contra hne
      exact P.spoke_noncenter hc (C.edge hcx hdx hne) hd
    · rintro ⟨z,hz,hz'⟩
      exact (disjoint_left.mp (C.disjoint_light hc) hcx ((window z hz).light hz')).elim
  by_cases hl : ∃ y ∈ box v, h y ∈ C.light
  · obtain ⟨y,hy,t,ht,ht'⟩ := hl
    exact ⟨t, ⟨y,hy,ht⟩, fun c a b => (hc ⟨c,a,b⟩).elim, fun _ => ht',
      fun _ hn => (hn ht').elim⟩
  obtain ⟨t,ht⟩ := C.nonempty (h (pt v))
  exact ⟨t, ⟨_, pt_mem_box v, ht⟩, fun c a b => (hc ⟨c,a,b⟩).elim,
    fun h => (hl h).elim, fun _ _ => ht⟩

private def Aligned (h : ℂ ≃ₜ ℂ) (x y : ℂ) :=
  ∃ t : ℝ, 0 < t ∧ y - h.symm x = t • (h y - x)

private theorem Aligned.im {h : ℂ ≃ₜ ℂ} {x y} (ha : Aligned h x y) :
    (h y).im ≤ x.im ↔ y.im ≤ (h.symm x).im := by
  obtain ⟨t,ht,e⟩ := ha
  have e' : y.im - (h.symm x).im = t * ((h y).im - x.im) := by simpa using congrArg Complex.im e
  rw [← sub_nonpos, ← sub_nonpos (a := y.im), e', ← mul_le_mul_iff_right₀ ht, mul_zero]

private theorem Aligned.re {h : ℂ ≃ₜ ℂ} {x y} (ha : Aligned h x y) :
    ((h y).re ≤ x.re → y.re ≤ (h.symm x).re) ∧
    (x.re ≤ (h y).re → (h.symm x).re ≤ y.re) := by
  obtain ⟨t,ht,e⟩ := ha
  have e' : y.re - (h.symm x).re = t * ((h y).re - x.re) := by simpa using congrArg Complex.re e
  constructor <;> intro h'
  · rw [← sub_nonpos, e']
    exact mul_nonpos_of_nonneg_of_nonpos ht.le (sub_nonpos.mpr h')
  · rw [← sub_nonneg, e']
    exact mul_nonneg ht.le (sub_nonneg.mpr h')

private theorem Pick.cone {F : Prep C δ} {h : ℂ ≃ₜ ℂ} {v t} (pk : Pick C h v t)
    {x c l r} (hc : P.Center c) (cc : c ∈ C.pal x) (cl : l ∈ C.pal x) (cr : r ∈ C.pal x)
    (nl : c ≠ l) (nr : c ≠ r)
    (hj : Post.Junction C.pal x c l r)
    (win : ∀ y ∈ box v, Window F x (h y) ∧ Aligned h x y) :
    ConeRule (h.symm x) (P.color c) (P.color l) (P.color r) v (P.color t) := by
  have chart y (hy : y ∈ box v) := (win y hy).1.wedge c cc l cl r cr hj
  constructor
  · intro hv
    let y : ℂ := ⟨v.1, v.2-1⟩
    have hy : y ∈ box v := by simp [box,y]
    have hc' : c ∈ C.pal (h y) := by
      refine (chart y hy c).mpr (.inl ⟨rfl,(win y hy).2.im.mpr ?_⟩)
      dsimp [y]; linarith
    rw [pk.center c hc ⟨y,hy,hc'⟩]
  · intro hv
    obtain ⟨y,hy,ht⟩ := pk.somewhere
    have high z (hz : z ∈ box v) : ¬ (h z).im ≤ x.im := by
      rw [(win z hz).2.im]
      linarith [(abs_le.mp hz.2).1]
    have ht' : P.Edge c t := by
      rcases (chart y hy t).mp ht with ⟨_,h⟩|⟨e,-⟩|⟨e,-⟩
      · exact (high y hy h).elim
      · rw [e]; exact C.edge cc cl nl
      · rw [e]; exact C.edge cc cr nr
    have hp := pt_mem_box v
    have hv' := pk.at_vertex (P.spoke_noncenter hc ht') (P.spoke_not_light hc ht')
    rcases (chart _ hp t).mp hv' with ⟨_,h⟩|⟨e,_,hle⟩|⟨e,_,hle⟩
    · exact (high _ hp h).elim
    · exact .inl ⟨congrArg _ e, (win _ hp).2.re.1 hle⟩
    · exact .inr ⟨congrArg _ e, (win _ hp).2.re.2 hle⟩

private def Good (F : Prep C δ) (h : ℂ ≃ₜ ℂ) (p x : ℂ) : Prop :=
  ∀ z, dist p z ≤ 100 → Window F x (h z) ∧ (Corner C x → Aligned h x z)

private theorem dist_face {f : Face} {i : Fin 3} {z} (hz : z ∈ box (f.vert i)) :
    dist (pt f.base) z ≤ 100 := by
  have hex : ∃ j, f.vert j = f.base := by
    obtain ⟨v,b⟩ := f
    cases b
    · exact ⟨0,add_zero _⟩
    exact ⟨2,add_zero _⟩
  obtain ⟨j,hj⟩ := hex
  rw [← hj]
  apply (dist_triangle _ (pt (f.vert i)) _).trans
  rw [dist_comm _ z]
  exact (add_le_add (dist_le_of_mem_box (f.pt_mem_box _ _))
    (dist_le_of_mem_box hz)).trans (by norm_num)

private theorem corner_unique {F : Prep C δ} {h : ℂ ≃ₜ ℂ} {tok : V → P.Token}
    (pk : ∀ v, Pick C h v (tok v)) {site : Face → ℂ}
    (hs : ∀ f, Good F h (pt f.base) (site f)) {x} (hx : Corner C x) :
    ∃! f : Face, site f = x ∧ Function.Injective (fun i => P.color (tok (f.vert i))) := by
  have near (f : Face) (hf : dist (pt f.base) (h.symm x) ≤ 10) : site f = x := by
    have hw := (hs f (h.symm x) (hf.trans (by norm_num))).1
    rw [h.apply_symm_apply] at hw
    exact (hw.corner hx).symm
  obtain ⟨c,cc,hc,s,cs,t,ct,ne1,ne2,ne3⟩ := hx
  have n1 := ne_of_apply_ne _ ne1
  have n2 := ne_of_apply_ne _ ne2
  have hw (f : Face) (hf : site f = x) (i) (z) (hz : z ∈ box (f.vert i)) :
      Window F x (h z) ∧ Aligned h x z := by
    have hz' := hs f z (dist_face hz)
    rw [hf] at hz'
    exact ⟨hz'.1, hz'.2 ⟨c,cc,hc,s,cs,t,ct,ne1,ne2,ne3⟩⟩
  rcases C.wedge hc cc cs ct n1 n2 (ne_of_apply_ne _ ne3) with hj|hj
  · exact sampling_cone (g := P.color ∘ tok) _ _ near ne1 ne2 ne3
      (fun f hf i => (pk _).cone hc cc cs ct n1 n2 hj (hw f hf i))
  · exact sampling_cone (g := P.color ∘ tok) _ _ near ne2 ne1 ne3.symm
      (fun f hf i => (pk _).cone hc cc ct cs n2 n1 hj (hw f hf i))

public theorem capture (C : Carrier P) (hδ : 0 < δ) (small : δ < 1/100000)
    (close : C.Close δ) : Nonempty (Snapshot C δ) := by
  obtain ⟨F⟩ := prep C hδ
  obtain ⟨h,hrad,hgood⟩ := stretch {x | Corner C x} (finite_corners C)
    (fun x => {y | Window F x y}) (window F hδ) 100 (by norm_num)
  change ∀ p, ∃ x, Good F h p x at hgood
  have pick' v : ∃ t, Pick C h v t := by
    obtain ⟨x,hx⟩ := hgood (pt v)
    exact pick (F := F) h v x fun y hy =>
      (hx y (by rw [dist_comm]; exact (dist_le_of_mem_box hy).trans (by norm_num))).1
  choose tok pk using pick'
  choose site hs using (fun f : Face => hgood (pt f.base))
  have rep' (f : Face) i : ∃ t ∈ C.pal (site f), F.B.b t = F.B.b (tok (f.vert i)) := by
    obtain ⟨y,hy,ht⟩ := (pk (f.vert i)).somewhere
    exact (hs f y (dist_face hy)).1.rows (mem_image_of_mem _ ht)
  choose rep mem row using rep'
  have win (f : Face) i : Window F (site f) (h (pt (f.vert i))) :=
    (hs f _ (dist_face (pt_mem_box _))).1
  refine ⟨{
    toPrep := F
    posδ := hδ
    smallδ := small
    close := close
    h := h
    radial := hrad
    mesh := ?_
    tok := tok
    site := site
    site_near := ?_
    site_patch := fun hu hs i => (win _ i).patch _ hu hs
    rep := rep
    rep_mem := mem
    row := row
    center_box := ?_
    light_box := fun hy hl => (pk _).light ⟨_,hy,hl⟩
    corner := fun hx => corner_unique pk hs hx
  }⟩
  · intro x y hd
    obtain ⟨z,hz⟩ := hgood x
    apply (dist_triangle _ z _).trans_lt
    rw [dist_comm z]
    linarith [(hz x (by simp)).1.tiny, (hz y (hd.trans (by norm_num))).1.tiny]
  · intro f i
    apply (dist_triangle _ (site f) _).trans_lt
    linarith [(win f i).tiny, close (site f)]
  · intro c hc v
    exact ⟨fun e => e ▸ (pk v).somewhere, (pk v).center _ hc⟩

end OAI.Geometry.PlaneColoring.Tiles
