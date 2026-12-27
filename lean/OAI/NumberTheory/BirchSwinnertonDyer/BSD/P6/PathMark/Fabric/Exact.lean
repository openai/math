module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.PathMark.FabricBasic

/-!
# Calculus of clean and short exact maps
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open BSD.Plate BSD.Common BSD.Common.Sch CategoryTheory Filter Topology

namespace BSD.P6.PathMark.Fabric

variable {X : QP ℚ}
variable {F G H : Fabric X}
variable {f : F ⟶ G} {g : G ⟶ H}
variable {x : X.space.All} {v w : F.Raw}

theorem Hom.act_congr (f : F ⟶ G) (h : v x = w x) : f.act v x = f.act w x :=
  congrArg (f.atPt x) h

theorem Hom.act_zero (f : F ⟶ G) (h : v x = 0) : f.act v x = 0 := by
  rw [act_apply,h,map_zero]

theorem Short.eventually_cancel (h : Short f g) (hv : F.Valid v x) :
    ∀ᶠ y in 𝓝 x, g.act (f.act v) y = 0 :=
  (F.event hv).mono fun _ k ↦ h.cancel k

theorem Thin.comp (hf : Thin f) (hg : Thin g) : Thin (f ≫ g) :=
  fun _ _ hv he ↦ hf hv (hg (f.valid hv) he)

theorem Thin.of_comp (h : Thin (f ≫ g)) : Thin f :=
  fun _ _ hv he ↦ h hv (he.mono fun _ k ↦ g.act_zero k)

theorem Thick.comp (hf : Thick f) (hg : Thick g) : Thick (f ≫ g) := by
  intro x v hv
  obtain ⟨a,ha,e⟩ := hg hv
  obtain ⟨b,hb,r⟩ := hf ha
  refine ⟨b,hb,?_⟩
  filter_upwards [r,e] with y hy hy' using (g.act_congr hy).trans hy'

theorem Thick.of_comp (h : Thick (f ≫ g)) : Thick g := by
  intro x v hv
  obtain ⟨a,ha,e⟩ := h hv
  exact ⟨_,f.valid ha,e⟩

theorem Thin.of_thick (h : Thin (f ≫ g)) (hf : Thick f) : Thin g := by
  intro x v hv he
  obtain ⟨a,ha,e⟩ := hf hv
  have hz := h ha (by filter_upwards [e,he] with y hy hy' using (g.act_congr hy).trans hy')
  filter_upwards [hz,e] with y hy hy' using hy'.symm.trans (f.act_zero hy)

theorem Thick.of_thin (h : Thick (f ≫ g)) (hg : Thin g) : Thick f := by
  intro x v hv
  obtain ⟨a,ha,e⟩ := h (g.valid hv)
  exact ⟨a,ha,hg.ext g (f.valid ha) hv e⟩

theorem Clean.comp (hf : Clean f) (hg : Clean g) : Clean (f ≫ g) :=
  ⟨hf.1.comp hg.1, hf.2.comp hg.2⟩

theorem clean_id : Clean (𝟙 F) :=
  ⟨fun _ _ _ h ↦ h, fun _ v h ↦ ⟨v,h,.of_forall fun _ ↦ rfl⟩⟩

theorem clean_iso (f : F ⟶ G) [IsIso f] : Clean f :=
  have a : Clean (f ≫ inv f) := by simpa using clean_id
  have b : Clean (inv f ≫ f) := by simpa using clean_id
  ⟨a.1.of_comp,b.2.of_comp⟩

theorem Clean.null (h : Clean f) : F.Null ↔ G.Null := by
  constructor
  · intro k x v hv
    obtain ⟨a,ha,e⟩ := h.2 hv
    exact e.self_of_nhds.symm.trans (f.act_zero (k ha))
  · intro k x v hv
    exact (h.1 hv ((F.event hv).mono fun _ hy ↦ k (f.valid hy))).self_of_nhds

/-- Lift simultaneously on the entire valid locus. -/
theorem Clean.lift (h : Clean f) (v : G.Raw) :
    ∃ a : F.Raw, ∀ x, G.Valid v x → F.Valid a x ∧ f.act a x = v x := by
  classical
  choose b hb eb using show ∀ x, G.Valid v x → ∃ a : F.Raw, F.Valid a x ∧
      ∀ᶠ y in 𝓝 x, f.act a y = v y from fun _ hy ↦ h.2 hy
  let a : F.Raw := fun x ↦ if hx : G.Valid v x then b x hx x else 0
  refine ⟨a,fun x hx ↦ ⟨F.cong (hb x hx) ?_, ?_⟩⟩
  · filter_upwards [G.event hx,F.event (hb x hx),(eb x hx).eventually_nhds]
      with y hy hy' hy''
    rw [show a y = _ from _root_.dite_eq_left hy]
    refine (h.1.ext f hy' (hb y hy) ?_).self_of_nhds
    filter_upwards [hy'',eb y hy] with z hz hz' using hz.trans hz'.symm
  · rw [act_apply, show a x = _ from _root_.dite_eq_left hx]
    exact (eb x hx).self_of_nhds

variable {ι : Type} [Fintype ι] {s t : ι → F.Raw}

theorem GeneratesAt.congr (h : F.GeneratesAt s x)
    (e : ∀ i, ∀ᶠ y in 𝓝 x, s i y = t i y) : F.GeneratesAt t x where
  valid i := F.cong (h.valid i) (e i)
  spans {v} hv := by
    obtain ⟨a,ha,he⟩ := h.spans hv
    refine ⟨a,ha,?_⟩
    filter_upwards [he,eventually_all.mpr e] with y hy hy'
    simpa only [hy'] using hy

theorem FrameAt.congr (h : F.FrameAt s x)
    (e : ∀ i, ∀ᶠ y in 𝓝 x, s i y = t i y) : F.FrameAt t x := by
  refine ⟨h.toGeneratesAt.congr e, fun a ha he ↦ h.independent a ha ?_⟩
  filter_upwards [he,eventually_all.mpr e] with y hy hy'
  simp only [hy',hy]

theorem GeneratesAt.map (h : F.GeneratesAt s x) (k : Thick f) :
    G.GeneratesAt (fun i ↦ f.act (s i)) x where
  valid i := f.valid (h.valid i)
  spans {w} hw := by
    obtain ⟨v,hv,e⟩ := k hw
    obtain ⟨a,ha,he⟩ := h.spans hv
    refine ⟨a,ha,?_⟩
    filter_upwards [e,he] with y hy hy'
    rw [act_apply, ←hy'] at hy
    simpa only [act_apply,map_sum,map_smul] using hy

theorem Thin.combo_zero (k : Thin f) (hs : ∀ i, F.Valid (s i) x)
    {a : ι → X.space.All → ℂ} (ha : ∀ i, AlgAt (a i) x) (hv : F.Valid v x)
    (he : ∀ᶠ y in 𝓝 x, ∑ i, a i y • f.act (s i) y = f.act v y) :
    ∀ᶠ y in 𝓝 x, ∑ i, a i y • s i y = v y := by
  have h : F.Valid (∑ i, a i • s i) x := F.sum fun i _ ↦ F.smul (ha i) (hs i)
  simpa only [Finset.sum_apply, Pi.smul_apply'] using k.ext f h hv (by
    simpa only [map_sum,map_smul,Finset.sum_apply, Pi.smul_apply'])

theorem GeneratesAt.reflect (k : Thin f) (hs : ∀ i, F.Valid (s i) x)
    (h : G.GeneratesAt (fun i ↦ f.act (s i)) x) : F.GeneratesAt s x where
  valid := hs
  spans {v} hv := by
    obtain ⟨a,ha,he⟩ := h.spans (f.valid hv)
    exact ⟨a,ha,k.combo_zero hs ha hv he⟩

theorem FrameAt.map (h : F.FrameAt s x) (k : Clean f) :
    G.FrameAt (fun i ↦ f.act (s i)) x :=
  ⟨h.toGeneratesAt.map k.2, fun a ha he ↦
    h.independent a ha (k.1.combo_zero (v := 0) h.valid ha (F.zero _) (by simpa))⟩

theorem FrameAt.reflect (k : Thin f) (hs : ∀ i, F.Valid (s i) x)
    (h : G.FrameAt (fun i ↦ f.act (s i)) x) : F.FrameAt s x := by
  refine ⟨h.toGeneratesAt.reflect k hs, fun a ha he ↦ h.independent a ha ?_⟩
  filter_upwards [he] with y hy
  simpa only [map_sum,map_smul,map_zero,act_apply] using congrArg (f.atPt y) hy

theorem Co.map (h : F.Co) (k : Thick f) : G.Co := by
  intro x
  obtain ⟨_,_,s,hs⟩ := h x
  exact ⟨_,_,_,hs.mono fun _ hy ↦ hy.map k⟩

theorem Clean.co (k : Clean f) : F.Co ↔ G.Co := by
  refine ⟨fun h ↦ h.map k.2, fun h x ↦ ?_⟩
  obtain ⟨_,_,s,hs⟩ := h x
  choose a ha using fun i ↦ k.lift (s i)
  exact ⟨_,_,a,hs.mono fun y hy ↦ .reflect k.1
    (fun i ↦ (ha i y (hy.valid i)).1)
    (hy.congr fun i ↦ (G.event (hy.valid i)).mono fun z hz ↦ (ha i z hz).2.symm)⟩

theorem Clean.pack (k : Clean f) : F.Pack ↔ G.Pack := by
  constructor
  · intro h x
    obtain ⟨_,_,s,hs⟩ := h x
    exact ⟨_,_,_,hs.mono fun _ hy ↦ hy.map k⟩
  · intro h x
    obtain ⟨_,_,s,hs⟩ := h x
    choose a ha using fun i ↦ k.lift (s i)
    exact ⟨_,_,a,hs.mono fun y hy ↦ .reflect k.1
      (fun i ↦ (ha i y (hy.valid i)).1)
      (hy.congr fun i ↦ (G.event (hy.valid i)).mono fun z hz ↦ (ha i z hz).2.symm)⟩

/-- Transport short exactness across clean comparisons. -/
theorem clean_short {F' G' H' : Fabric X} {f' : F' ⟶ G'} {g' : G' ⟶ H'}
    {a : F ⟶ F'} {b : G ⟶ G'} {c : H ⟶ H'}
    (ha : Clean a) (hb : Clean b) (hc : Clean c)
    (hf : f ≫ b = a ≫ f') (hg : g ≫ c = b ≫ g') :
    Short f g ↔ Short f' g' := by
  have both : (f ≫ g) ≫ c = a ≫ (f' ≫ g') := by
    rw [Category.assoc,hg,←Category.assoc,hf,Category.assoc]
  constructor
  · intro s
    refine ⟨(hf ▸ s.thin.comp hb.1 : Thin (a ≫ f')).of_thick ha.2,
      (hg ▸ s.thick.comp hc.2 : Thick (b ≫ g')).of_comp, ?_, ?_⟩
    · intro x v hv
      obtain ⟨u,hu,e⟩ := ha.2 hv
      rw [←(f' ≫ g').act_congr e.self_of_nhds,← comp_act,←both]
      exact c.act_zero (s.cancel hu)
    · intro x v hv he
      obtain ⟨w,hw,e⟩ := hb.2 hv
      have hz : ∀ᶠ y in 𝓝 x, g.act w y = 0 := by
        apply hc.1 (g.valid hw)
        filter_upwards [e,he] with y hy hy'
        rw [←comp_act,hg]
        exact (g'.act_congr hy).trans hy'
      obtain ⟨u,hu,r⟩ := s.lift hw hz
      refine ⟨_,a.valid hu,?_⟩
      filter_upwards [r,e] with y hy hy'
      rw [←comp_act,←hf]
      exact (b.act_congr hy).trans hy'
  · intro s
    refine ⟨(hf.symm ▸ ha.1.comp s.thin : Thin (f ≫ b)).of_comp,
      (hg.symm ▸ hb.2.comp s.thick : Thick (g ≫ c)).of_thin hc.1, ?_, ?_⟩
    · intro x v hv
      refine (hc.1 ((f ≫ g).valid hv) ?_).self_of_nhds
      simp_rw [←comp_act,both]
      exact s.eventually_cancel (a.valid hv)
    · intro x v hv he
      obtain ⟨w,hw,e⟩ := s.lift (b.valid hv)
        (he.mono fun y hy ↦ by rw [←comp_act,←hg]; exact c.act_zero hy)
      obtain ⟨u,hu,r⟩ := ha.2 hw
      refine ⟨u,hu,hb.1.ext b (f.valid hu) hv ?_⟩
      filter_upwards [r,e] with y hy hy'
      rw [←comp_act,hf]
      exact (f'.act_congr hy).trans hy'

/-- Kernel on valid sections (same raw family as the source). -/
@[instance_reducible] def ker (f : F ⟶ G) : Fabric X where
  fiber := F.fiber
  Valid v x := F.Valid v x ∧ ∀ᶠ y in 𝓝 x, f.act v y = 0
  event h := (F.event h.1).and h.2.eventually_nhds
  cong h e := ⟨F.cong h.1 e, (h.2.and e).mono fun _ k ↦ (f.act_congr k.2).symm.trans k.1⟩
  zero x := ⟨F.zero _,.of_forall fun _ ↦ f.act_zero rfl⟩
  add h k := ⟨F.add h.1 k.1, (h.2.and k.2).mono fun _ ⟨hy,ky⟩ ↦ by
    rw [map_add,Pi.add_apply,hy,ky,add_zero]⟩
  smul hr h := ⟨F.smul hr h.1, h.2.mono fun _ hy ↦ by
    rw [map_smul,Pi.smul_apply',hy,smul_zero]⟩

def inc (f : F ⟶ G) : ker f ⟶ F := ⟨fun _ ↦ .id, fun h ↦ h.1⟩

theorem thin_inc (f : F ⟶ G) : Thin (inc f) := fun _ _ _ h ↦ h

theorem Thick.short (k : Thick f) : Short (inc f) f where
  thin := thin_inc f
  thick := k
  cancel {_ _} hv := hv.2.self_of_nhds
  lift {_ _} hv he := ⟨_,⟨hv,he⟩,.of_forall fun _ ↦ rfl⟩

def Short.intoKer (s : Short f g) : F ⟶ ker g :=
  ⟨f.atPt, fun h ↦ ⟨f.valid h,s.eventually_cancel h⟩⟩

theorem Short.clean_intoKer (s : Short f g) : Clean s.intoKer :=
  ⟨s.thin, fun _ _ h ↦ s.lift h.1 h.2⟩

variable {F' G' H' : Fabric X} {f' : F' ⟶ G'} {g' : G' ⟶ H'}
  {a : F ⟶ F'} {b : G ⟶ G'} {c : H ⟶ H'}

def kerMap (h : f ≫ b = a ≫ f') : ker a ⟶ ker b :=
  ⟨f.atPt, fun hv ↦ ⟨f.valid hv.1, hv.2.mono fun _ hy ↦ by
    change (f ≫ b).act _ _ = 0
    rw [h]; exact f'.act_zero hy⟩⟩

/-- Kernel preserves a short pair in a commuting diagram
with short rows and leftmost vertical thick. -/
theorem ker_short (s : Short f g) (s' : Short f' g') (ha : Thick a)
    (hf : f ≫ b = a ≫ f') (hg : g ≫ c = b ≫ g') :
    Short (kerMap hf) (kerMap hg) where
  thin := fun _ _ h ↦ s.thin h.1
  cancel {_ _} h := s.cancel h.1
  lift {x v} hv he := by
    obtain ⟨u,hu,e⟩ := s.lift hv.1 he
    refine ⟨u, ⟨hu,s'.thin (a.valid hu) ?_⟩,e⟩
    filter_upwards [e,hv.2] with y hy hy'
    rw [←comp_act,←hf]
    exact (b.act_congr hy).trans hy'
  thick := by
    intro x v hv
    obtain ⟨w,hw,e⟩ := s.thick hv.1
    obtain ⟨u',hu',r⟩ := s'.lift (b.valid hw) (by
      filter_upwards [e,hv.2] with y hy hy'
      rw [←comp_act,←hg]; exact (c.act_congr hy).trans hy')
    obtain ⟨u,hu,t⟩ := ha hu'
    refine ⟨w - f.act u, ⟨G.sub hw (f.valid hu),?_⟩,?_⟩
    · filter_upwards [t,r] with y hy hy'
      rw [map_sub,Pi.sub_apply,sub_eq_zero,←comp_act,hf]
      exact ((f'.act_congr hy).trans hy').symm
    · filter_upwards [e,s.eventually_cancel hu] with y hy hy'
      change g.act (w - _) y = _
      rw [map_sub,Pi.sub_apply,hy',sub_zero,hy]

theorem short_of_ladder {L M N : Fabric X} {i : L ⟶ M} {j : M ⟶ N}
    {p : L ⟶ F} {q : M ⟶ G} {r : N ⟶ H}
    (s : Short f g) (s' : Short f' g')
    (sa : Short p a) (sb : Short q b) (sc : Short r c)
    (hi : i ≫ q = p ≫ f) (hj : j ≫ r = q ≫ g)
    (hf : f ≫ b = a ≫ f') (hg : g ≫ c = b ≫ g') :
    Short i j := by
  refine (clean_short sa.clean_intoKer sb.clean_intoKer sc.clean_intoKer ?_ ?_).mpr
    (ker_short s s' sa.thick hf hg)
  · exact hom_ext (fun x v ↦ congrArg (fun k : L ⟶ G ↦ k.atPt x v) hi)
  · exact hom_ext (fun x v ↦ congrArg (fun k : M ⟶ H ↦ k.atPt x v) hj)

universe u v
variable {C : Type u} [Category.{v} C] {S T : C ⥤ Fabric X}

def kerFun (η : S ⟶ T) : C ⥤ Fabric X where
  obj A := ker (η.app A)
  map f := kerMap (η.naturality f)
  map_id A := hom_ext fun x v ↦ congrArg
    (fun k : S.obj A ⟶ S.obj A ↦ k.atPt x v) (S.map_id A)
  map_comp f g := hom_ext fun x v ↦ congrArg
    (fun k : S.obj _ ⟶ S.obj _ ↦ k.atPt x v) (S.map_comp f g)

def kerNat (η : S ⟶ T) : kerFun η ⟶ S where
  app A := inc (η.app A)
  naturality _ _ _ := rfl

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.PathMark.Fabric
