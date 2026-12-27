module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.RS.Arena.Height
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.RS.QParam
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.RS.Metrizable

/-! # Compactifying the quotient at a finite normal level
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.RS
open Set Filter Topology Metric
open MeasureTheory
open scoped NNReal ENNReal Real


namespace FillProof

/-! ### A chart gluing lemma -/

structure Raw (X I : Type) where
  map : I → ℂ → X
  dom : I → Set ℂ
  isOpen (i) : IsOpen (dom i)
  inj (i) : InjOn (map i) (dom i)
  cover (x : X) : ∃ i, x ∈ map i '' dom i
  lift {i j z w} (hz : z ∈ dom i) (hw : w ∈ dom j) (he : map i z = map j w) :
    ∃ f : ℂ → ℂ, f z = w ∧ HolAt f z ∧ map i =ᶠ[𝓝 z] (map j ∘ f)

namespace Raw

variable {X I : Type} (r : Raw X I)

@[instance_reducible] def top : TopologicalSpace X where
  IsOpen t := ∀ i z, z ∈ r.dom i → r.map i z ∈ t → r.map i ⁻¹' t ∈ 𝓝 z
  isOpen_univ := fun _ _ _ _ ↦ univ_mem
  isOpen_inter _ _ hs ht i z hz he := inter_mem (hs i z hz he.1) (ht i z hz he.2)
  isOpen_sUnion s h i z hz he := by
    obtain ⟨t,ht,he⟩ := he
    exact mem_of_superset (h t ht i z hz he) fun _ hw ↦ ⟨t,ht,hw⟩

lemma open_image (j : I) {s : Set ℂ} (hs : IsOpen s) (h : s ⊆ r.dom j) :
    letI := r.top; IsOpen (r.map j '' s) := by
  rintro i z hz ⟨w,hw,he⟩
  obtain ⟨f,rfl,hf,hf'⟩ := r.lift hz (h hw) he.symm
  filter_upwards [hf',hf.continuousAt.eventually (hs.mem_nhds hw)]
    with y he hy using ⟨_,hy,he.symm⟩

def c (i : I) : letI := r.top; OpenPartialHomeomorph ℂ X := by
  letI := r.top
  refine .ofContinuousOpenRestrict ((r.inj i).toPartialEquiv ..) ?_ ?_ (r.isOpen i)
  · refine fun z hz ↦ ContinuousAt.continuousWithinAt ?_
    intro t ht
    obtain ⟨u,hu,hu',h⟩ := mem_nhds_iff.mp ht
    exact mem_of_superset (hu' i z hz h) (preimage_mono hu)
  · change IsOpenMap ((r.dom i).domRestrict (r.map i))
    intro s hs
    change IsOpen ((r.map i ∘ Subtype.val) '' s)
    rw [image_comp]
    exact r.open_image i ((r.isOpen i).isOpenMap_subtype_val _ hs)
      (image_subset_iff.mpr fun z _ ↦ z.property)

@[instance_reducible] def surface : letI := r.top; Surface X := by
  letI := r.top
  refine ⟨range r.c,fun x ↦ ?_,?_⟩
  · obtain ⟨i,hi⟩ := r.cover x
    exact ⟨_,mem_range_self i,hi⟩
  · rintro _ ⟨i,rfl⟩ _ ⟨j,rfl⟩ z hz hw
    obtain ⟨w,hw,he⟩ := hw
    obtain ⟨f,rfl,hf,hf'⟩ := r.lift hz hw he.symm
    apply holAt_complex.mp
    refine hf.congr ?_
    filter_upwards [hf',hf.continuousAt.eventually ((r.isOpen j).mem_nhds hw)] with y hy hfy
    exact ((congrArg (r.c j).symm hy).trans ((r.c j).left_inv hfy)).symm

def chart (i : I) : letI := r.top; letI := r.surface; Chart X := by
  letI := r.top
  letI := r.surface
  exact Surface.patch (mem_range_self (f:=r.c) i)

end Raw

variable {R Γ : Type} [TopologicalSpace R] [Surface R] [Group Γ] [MulAction Γ R]
  (a : Arena R Γ) (K : Subgroup Γ)

def ends : Setoid (a.Cusp × Γ) where
  r x y := x.1 = y.1 ∧ ∃ n : ℤ, y.2 * a.delta x.1 ^ n * x.2⁻¹ ∈ K
  iseqv := by
    constructor
    · exact fun _ ↦ ⟨rfl,0,by simp⟩
    · rintro x y ⟨h,n,hn⟩
      exact ⟨h.symm,-n,by simpa [h,mul_assoc] using K.inv_mem hn⟩
    · rintro x y z ⟨h,m,hm⟩ ⟨h',n,hn⟩
      exact ⟨h.trans h', n+m, by simpa [h,zpow_add,mul_assoc] using K.mul_mem hn hm⟩

def X : Type := Quotient (MulAction.orbitRel K R) ⊕ Quotient (ends a K)
def proj (x : R) : X a K := Sum.inl (Quotient.mk _ x)
def center (i : a.Cusp) (g : Γ) : X a K := Sum.inr (Quotient.mk _ (i,g))

lemma casesX (x : X a K) : (∃ y, x = proj a K y) ∨ ∃ i g, x = center a K i g := by
  rcases x with q|q
  · exact Or.inl ⟨q.out,congrArg Sum.inl q.out_eq.symm⟩
  · exact Or.inr ⟨q.out.1,q.out.2,congrArg Sum.inr q.out_eq.symm⟩

variable {i j : a.Cusp} {g h : Γ} {z w : ℂ}

lemma proj_eq {x y : R} : proj a K x = proj a K y ↔ ∃ k ∈ K, k • x = y := by
  unfold proj X
  rw [eq_comm, Sum.inl.injEq, Quotient.eq, MulAction.orbitRel_apply, MulAction.mem_orbit_iff]
  exact ⟨fun ⟨k,h⟩ ↦ ⟨k,k.property,h⟩, fun ⟨k,hk,h⟩ ↦ ⟨⟨k,hk⟩,h⟩⟩

lemma center_eq :
    center a K i g = center a K j h ↔ i = j ∧ ∃ n : ℤ, h * a.delta i ^ n * g⁻¹ ∈ K := by
  unfold center X
  rw [Sum.inr.injEq,Quotient.eq]
  rfl

lemma proj_sheet (hz : z ∈ high a.bottom) (hw : w ∈ high a.bottom) :
    proj a K (g • a.tube i z) = proj a K (h • a.tube j w) ↔
    i = j ∧ ∃ n : ℤ, w = z + n * a.width i ∧ h * a.delta i ^ n * g⁻¹ ∈ K := by
  rw [proj_eq]
  constructor
  · rintro ⟨k,hk,he⟩
    obtain ⟨he',n,hn,hn'⟩ := (a.tube_eq hz hw i j (h⁻¹ * (k*g))).mp
      (by rw [mul_smul,mul_smul,he,inv_smul_smul])
    exact ⟨he',n,hn,by simpa [← hn']⟩
  · rintro ⟨rfl,n,rfl,hn⟩
    exact ⟨_,hn,by rw [mul_smul,inv_smul_smul,mul_smul,a.delta_tube i hz]⟩

variable [K.Normal] [K.FiniteIndex]

lemma per (i : a.Cusp) : 0 < a.period K i :=
  mul_pos (Nat.cast_pos.mpr (orderOf_pos _)) (a.width_pos i)

omit [K.FiniteIndex] in
lemma delta_mem (n : ℤ) :
    g * a.delta i ^ n * g⁻¹ ∈ K ↔ (a.mult K i : ℤ) ∣ n := by
  rw [← QuotientGroup.eq_one_iff, Arena.mult, orderOf_dvd_iff_zpow_eq_one]
  simp

open Function.Periodic

lemma proj_sheet_q (hz : z ∈ high a.bottom) (hw : w ∈ high a.bottom) :
    proj a K (g • a.tube i z) = proj a K (g • a.tube i w) ↔
    qParam (a.period K i) z = qParam (a.period K i) w := by
  rw [proj_sheet a K hz hw, qParam_eq (per a K i).ne']
  simp only [delta_mem]
  constructor
  · rintro ⟨_,n,rfl,u,rfl⟩
    exact ⟨u,by unfold Arena.period; push_cast; ring⟩
  · rintro ⟨u,rfl⟩
    exact ⟨trivial,_,by unfold Arena.period; push_cast; ring,u,rfl⟩

def D (i : a.Cusp) : Set ℂ := ball 0 (rad (a.period K i) a.bottom)

omit [K.FiniteIndex] in
lemma zeroD : (0:ℂ) ∈ D a K i := mem_ball_self rad_pos

def disk (i : a.Cusp) (g : Γ) (q : ℂ) : X a K :=
  if q = 0 then center a K i g
  else proj a K (g • a.tube i (invQParam (a.period K i) q))

omit [K.FiniteIndex] in
@[simp] lemma disk_zero : disk a K i g 0 = center a K i g := _root_.ite_eq_left rfl

lemma disk_q (hz : z ∈ high a.bottom) :
    disk a K i g (qParam (a.period K i) z) = proj a K (g • a.tube i z) := by
  rw [disk, _root_.ite_eq_right (qParam_ne_zero _)]
  have he := qParam_right_inv (per a K i).ne' (qParam_ne_zero (h:=a.period K i) z)
  rw [proj_sheet_q _ _ _ hz]
  · exact he
  · rwa [← qParam_mem (per a K i), he, qParam_mem (per a K i)]

lemma memD (hz : z ∈ high a.bottom) : qParam (a.period K i) z ∈ D a K i :=
  (qParam_mem (per a K i)).mpr hz

lemma casesD (hz : z ∈ D a K i) :
    z = 0 ∨ ∃ w ∈ high a.bottom, qParam (a.period K i) w = z :=
  or_iff_not_imp_left.mpr fun hn ↦ (image_qParam (per a K i)).symm.subset ⟨hz,hn⟩

lemma inj_disk : InjOn (disk a K i g) (D a K i) := by
  intro x hx y hy he
  rcases casesD a K hx with rfl|⟨z,hz,rfl⟩ <;>
    rcases casesD a K hy with rfl|⟨w,hw,rfl⟩
  · rfl
  · rw [disk_zero,disk_q a K hw] at he; cases he
  · rw [disk_zero,disk_q a K hz] at he; cases he
  · rwa [disk_q a K hz, disk_q a K hw, proj_sheet_q a K hz hw] at he

lemma lift_center (he : center a K i g = center a K j h) :
    ∃ f : ℂ → ℂ, f 0 = 0 ∧ HolAt f 0 ∧ disk a K i g =ᶠ[𝓝 0] disk a K j h ∘ f := by
  obtain ⟨rfl,n,hn⟩ := (center_eq a K).mp he
  let u : ℂ := n * a.width i
  refine ⟨(· * qParam (a.period K i) u),zero_mul _,holAt_id.fun_mul holAt_const,?_⟩
  filter_upwards [show D a K i ∈ 𝓝 0 from ball_mem_nhds _ rad_pos] with q hq
  rcases casesD a K hq with rfl|⟨z,hz,rfl⟩
  · simpa
  · have hw : z + u ∈ high a.bottom := by simpa [u] using hz
    have e : qParam (a.period K i) (z+u) = qParam (a.period K i) z * qParam (a.period K i) u := by
      rw [qParam,qParam,qParam,mul_add,add_div,Complex.exp_add]
    rw [Function.comp_apply,← e,disk_q a K hz, disk_q a K hw, proj_sheet a K hz hw]
    exact ⟨rfl,n,rfl,hn⟩

lemma lift_q (hz : z ∈ high a.bottom) :
    ∃ p : ℂ → R, ÉtAt p (qParam (a.period K i) z) ∧
      disk a K i g =ᶠ[𝓝 (qParam (a.period K i) z)] proj a K ∘ p := by
  obtain ⟨c,hc,hq⟩ := ét_qParam (per a K i).ne' z
  rw [← hq]
  exact ⟨_ , (a.ét_sheet g i hz).comp_of_eq (c.symm.étAt (c.map_source hc)) (c.left_inv hc),
    by
      rw [← c.map_nhds_eq hc, EventuallyEq, eventually_map]
      filter_upwards [c.source_mem_nhds hc, open_high.mem_nhds hz] with w hw hw'
      rw [Function.comp_apply, Function.comp_apply, c.left_inv hw, hq, disk_q a K hw']⟩

abbrev Index := {p : Chart R // Slice Γ p.target} ⊕ (a.Cusp × Γ)

def map : Index a → ℂ → X a K
  | .inl p => proj a K ∘ p.val
  | .inr (i,g) => disk a K i g

def dom : Index a → Set ℂ
  | .inl p => p.val.source
  | .inr (i,_) => D a K i

omit [K.FiniteIndex] in
lemma map_zero : map a K (.inr (i,g)) 0 = center a K i g := disk_zero ..

lemma local_lift {p : Index a} (hz : z ∈ dom a K p) :
    (z = 0 ∧ ∃ i g, p = Sum.inr (i,g)) ∨
    (∃ f : ℂ → R, ÉtAt f z ∧ map a K p =ᶠ[𝓝 z] proj a K ∘ f) := by
  rcases p with p|⟨i,g⟩
  · exact .inr ⟨_,p.val.étAt hz,.rfl⟩
  · rcases casesD a K hz with rfl|⟨w,hw,rfl⟩
    · exact .inl ⟨rfl,i,g,rfl⟩
    · exact .inr (lift_q a K hw)

lemma transition {p q : Index a} (hz : z ∈ dom a K p) (hw : w ∈ dom a K q)
    (he : map a K p z = map a K q w) :
    ∃ f : ℂ → ℂ, f z = w ∧ HolAt f z ∧ map a K p =ᶠ[𝓝 z] map a K q ∘ f := by
  rcases local_lift a K hz with ⟨rfl,i,g,rfl⟩|⟨s,hs,es⟩ <;>
    rcases local_lift a K hw with ⟨rfl,j,h,rfl⟩|⟨t,ht,et⟩
  · rw [map_zero,map_zero] at he; exact lift_center a K he
  · rw [map_zero,et.eq_of_nhds] at he; cases he
  · rw [map_zero,es.eq_of_nhds] at he; cases he
  · obtain ⟨c,hc,rfl⟩ := ht
    obtain ⟨k,hk,h⟩ := (proj_eq a K).mp ((es.eq_of_nhds.symm.trans he).trans et.eq_of_nhds)
    have hn := (a.hol k _).comp hs.holAt
    have hf := (c.symm.holAt (c.map_source hc)).comp_of_eq hn h
    let f := c.symm ∘ (k • ·) ∘ s
    have e : f z = w := (congrArg c.symm h).trans (c.left_inv hc)
    refine ⟨f,e,hf,es.trans ?_⟩
    have ht : Tendsto f (𝓝 z) (𝓝 w) := by rw [← e]; exact hf.continuousAt
    filter_upwards [ht.eventually et,
      hn.continuousAt.eventually (c.target_mem_nhds (show k • s z ∈ _ from h.symm ▸ c.map_source hc))]
      with y ey hy
    exact ((proj_eq a K).mpr ⟨k,hk,(c.right_inv hy).symm⟩).trans ey.symm

variable [T2Space R]

include a in
lemma through (x : R) :
    ∃ p : {p : Chart R // Slice Γ p.target}, ∃ z ∈ p.val.source, p.val z = x := by
  obtain ⟨s,hs,hs'⟩ := a.exists_slice x
  obtain ⟨p,hp⟩ := exists_chart x
  let q := (p.symm.restr s).symm
  have hx : x ∈ q.target := ⟨hp,mem_interior_iff_mem_nhds.mpr hs⟩
  exact ⟨⟨q,hs'.mono (fun _ hy ↦ interior_subset hy.2)⟩,_,q.map_target hx,q.right_inv hx⟩

def raw : Raw (X a K) (Index a) where
  map := map a K
  dom := dom a K
  isOpen
    | .inl p => p.val.open_source
    | .inr (_,_) => isOpen_ball
  inj
    | .inl p => by
      intro z hz w hw he
      obtain ⟨g,_,h⟩ := (proj_eq a K).mp he
      rw [p.property (p.val.map_source hz) g (h.symm ▸ p.val.map_source hw),one_smul] at h
      exact p.val.injOn hz hw h
    | .inr (_,_) => inj_disk ..
  cover x := by
    rcases casesX a K x with ⟨x,rfl⟩|⟨i,g,rfl⟩
    · obtain ⟨p,z,hz,rfl⟩ := through a x
      exact ⟨.inl p,z,hz,rfl⟩
    · exact ⟨.inr (i,g),0,zeroD ..,map_zero ..⟩
  lift := transition a K

instance : TopologicalSpace (X a K) := (raw a K).top
instance : Surface (X a K) := (raw a K).surface

lemma ét_proj (x : R) : ÉtAt (proj a K) x := by
  obtain ⟨p,z,hz,rfl⟩ := through a x
  exact (p.val.étAt hz).étAt_comp_iff.mp (((raw a K).chart (.inl p)).étAt hz)

lemma ét_disk : ÉtOn (disk a K i g) (D a K i) :=
  fun _ hz ↦ ((raw a K).chart (.inr (i,g))).étAt hz

lemma continuous_proj : Continuous (proj a K) :=
  continuous_iff_continuousAt.mpr fun x ↦ (ét_proj a K x).continuousAt

lemma dense : DenseRange (proj a K) := by
  intro x
  rcases casesX a K x with ⟨x,rfl⟩|⟨i,g,rfl⟩
  · exact subset_closure (mem_range_self _)
  rw [← disk_zero, mem_closure_iff_frequently,
    ← (ét_disk a K _ (zeroD ..)).map_nhds_eq, frequently_map]
  refine Frequently.filter_mono ?_ (nhdsWithin_le_nhds (s:={0}ᶜ))
  apply Eventually.frequently
  filter_upwards [self_mem_nhdsWithin,
    mem_nhdsWithin_of_mem_nhds (show D a K i ∈ 𝓝 0 from ball_mem_nhds _ rad_pos)]
    with z hz hz'
  obtain ⟨w,hw,rfl⟩ := (casesD a K hz').resolve_left hz
  rw [disk_q a K hw]
  exact mem_range_self _

instance [ConnectedSpace R] : ConnectedSpace (X a K) := by
  rw [connectedSpace_iff_univ, ← (dense a K).closure_range]
  exact (isConnected_range (continuous_proj a K)).closure

lemma center_nhds {s : Set ℂ} (hs : s ∈ 𝓝 0) : disk a K i g '' s ∈ 𝓝 (center a K i g) := by
  rw [← disk_zero, ← (ét_disk a K _ (zeroD ..)).map_nhds_eq]
  exact image_mem_map hs

lemma proj_nhds {x : R} {s : Set R} (hs : s ∈ 𝓝 x) :
    proj a K '' s ∈ 𝓝 (proj a K x) := by
  rw [← (ét_proj a K x).map_nhds_eq]
  exact image_mem_map hs

lemma disjoint_center (x : R) : Disjoint (𝓝 (center a K i g)) (𝓝 (proj a K x)) := by
  let := Surface.locallyCompact R
  obtain ⟨s,hs,hx⟩ := exists_compact_mem_nhds x
  obtain ⟨h,hh,he⟩ := a.escape s hs
  refine Filter.disjoint_iff.mpr ⟨_,center_nhds a K
    (ball_mem_nhds _ (rad_pos (d:=a.period K i) (h:=h))),_,proj_nhds a K hx,
    disjoint_left.mpr ?_⟩
  rintro _ ⟨z,hz,rfl⟩ ⟨y,hy,e⟩
  have hn : z ≠ 0 := by rintro rfl; rw [disk_zero] at e; cases e
  obtain ⟨w,hw,rfl⟩ := (image_qParam (per a K i)).symm.subset ⟨hz,hn⟩
  rw [disk_q a K (high_subset hh.le hw),eq_comm,proj_eq] at e
  obtain ⟨k,_,rfl⟩ := e
  exact he i w hw (k*g) (by simpa [mul_smul])

instance : T2Space (X a K) := by
  rw [t2Space_iff_disjoint_nhds]
  intro x y ne
  rcases casesX a K x with ⟨x,rfl⟩|⟨i,g,rfl⟩ <;>
    rcases casesX a K y with ⟨y,rfl⟩|⟨j,h,rfl⟩
  · obtain ⟨s,hs,t,ht,h⟩ := Filter.mem_prod_iff.mp (a.proper_local x y)
    refine Filter.disjoint_iff.mpr ⟨_,proj_nhds a K hs,_,proj_nhds a K ht,disjoint_left.mpr ?_⟩
    rintro _ ⟨u,hu,rfl⟩ ⟨v,hv,e⟩
    obtain ⟨g,hg,e⟩ := (proj_eq a K).mp e.symm
    exact ne ((proj_eq a K).mpr ⟨g,hg,h (a:=(u,v)) ⟨hu,hv⟩ g e⟩)
  · exact (disjoint_center ..).symm
  · exact disjoint_center ..
  · have hd i : D a K i ∈ 𝓝 0 := ball_mem_nhds _ rad_pos
    refine Filter.disjoint_iff.mpr ⟨_,center_nhds a K (hd i),_,center_nhds a K (hd j),
      disjoint_left.mpr ?_⟩
    rintro _ ⟨u,hu,rfl⟩ ⟨v,hv,e⟩
    rcases casesD a K hu with rfl|⟨z,hz,rfl⟩ <;>
      rcases casesD a K hv with rfl|⟨w,hw,rfl⟩
    · rw [disk_zero,disk_zero] at e; exact ne e.symm
    · rw [disk_zero,disk_q a K hw] at e; cases e
    · rw [disk_zero,disk_q a K hz] at e; cases e
    · rw [disk_q a K hz,disk_q a K hw,eq_comm,proj_sheet a K hz hw] at e
      obtain ⟨hij,n,_,hn⟩ := e
      exact ne ((center_eq a K).mpr ⟨hij,n,hn⟩)

instance : CompactSpace (X a K) := by
  obtain ⟨h,hh⟩ := exists_gt a.bottom
  obtain ⟨s,hs,hcore⟩ := a.core hh
  let B (i : a.Cusp) := closedBall (0:ℂ) (rad (a.period K i) h)
  have hb i : B i ⊆ D a K i :=
    closedBall_subset_ball ((antitone_rad (per a K i)) hh)
  let T := ⋃ q : Γ ⧸ K, (proj a K ∘ (q.out • ·)) '' s ∪ ⋃ i, disk a K i q.out '' B i
  have ht : IsCompact T := isCompact_iUnion fun q ↦
    (hs.image ((continuous_proj a K).comp (a.continuous_smul _))).union <|
      isCompact_iUnion fun i ↦ (isCompact_closedBall ..).image_of_continuousOn
        ((ét_disk a K).holOn.continuousOn.mono (hb i))
  constructor
  rw [← (dense a K).closure_range]
  apply ht.closure_of_subset
  rintro _ ⟨x,rfl⟩
  obtain ⟨g,hg⟩ := hcore x
  let q : Γ ⧸ K := QuotientGroup.mk g⁻¹
  have hq : q.out * g ∈ K := by
    simpa using (QuotientGroup.eq_iff_div_mem (N:=K) (x:=q.out) (y:=g⁻¹)).mp (by simp [q])
  rw [(proj_eq a K).mpr ⟨_,hq,mul_smul ..⟩]
  refine mem_iUnion.mpr ⟨q,?_⟩
  rcases hg with hs|⟨i,z,hz,e⟩
  · exact .inl ⟨_,hs,rfl⟩
  · rw [e]
    exact .inr (mem_iUnion.mpr ⟨i,_,(qParam_closed (per a K i)).mpr hz.le,
      disk_q a K (hh.trans hz)⟩)

theorem exists_filling [ConnectedSpace R] : Nonempty (a.Filling K) := by
  let := borel (X a K)
  refine ⟨{
    X := X a K
    metric := Surface.metric _
    goodMetric := Surface.goodMetric_metric
    meas := borel _
    borel := ⟨rfl⟩
    proj := proj a K
    ét_proj := ét_proj a K
    proj_eq := proj_eq a K
    disk := fun i g ↦ (raw a K).chart (.inr (i,g))
    disk_source := fun i g ↦ ?_
    disk_q := fun _ _ _ hz ↦ disk_q a K hz
    ends := ?_
    center_eq := ?_ }⟩


  · change D a K i = _
    simp [D,rad,Arena.radius,neg_div]
  · ext x
    change _ ↔ ∃ i g, x = disk a K i g 0
    simp only [disk_zero]
    constructor
    · intro hx
      exact (casesX a K x).resolve_left (fun ⟨y,e⟩ ↦ hx ⟨y,e.symm⟩)
    · rintro ⟨i,g,rfl⟩ ⟨y,e⟩; cases e
  · intro i j g h
    change disk a K i g 0 = disk a K j h 0 ↔ _
    rw [disk_zero,disk_zero,eq_comm,center_eq]
    constructor <;> rintro ⟨rfl,hn⟩ <;> exact ⟨rfl,hn⟩

end FillProof
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.RS
