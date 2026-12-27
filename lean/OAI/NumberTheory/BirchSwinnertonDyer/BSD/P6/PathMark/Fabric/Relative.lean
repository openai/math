module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.PathMark.Fabric.Push
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.PathMark.Fabric.Projective

/-!
# Relative charts and sections
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open BSD.Plate BSD.Common BSD.Common.Sch CategoryTheory Filter Topology

namespace BSD.P6.PathMark.Fabric

variable {X Y : QP ℚ} {F G H : Fabric X} {p : X ⟶ Y}
  {c : Y.space.AffChart} {d : X.space.AffChart} {x : X.space.All}

theorem on_push (F : Fabric X) (p : X ⟶ Y) {U} (o : IsOpen U) {w} :
    (F.push p).On U w ↔ F.On (p.hom.allApp ⁻¹' U) (F.unpack p w) := by
  refine ⟨fun h _ hx ↦ unpack_valid (h hx),fun h y hy ↦ ?_⟩
  rw [valid_push]
  filter_upwards [o.mem_nhds hy] with z hz
  rintro x rfl; exact h hz

theorem Co.push_quasi (h : F.Co) (p : X ⟶ Y) : (F.push p).Quasi := by
  intro c a w hw
  rw [F.on_push p (c.away a).isOpen_region] at hw
  have o := c.isOpen_region.preimage p.hom.continuous_allApp
  filter_upwards [h.extend o (fun _ k ↦ (c.algAt k a).comp p.hom)
    (fun _ _ e ↦ hw ((c.mem_region_away _ _).mpr e))] with n hn
  rw [F.on_push p c.isOpen_region,unpack_smul]
  intro x hx
  refine F.cong (hn hx) ?_
  filter_upwards [o.mem_nhds hx] with z hz
  rw [Pi.smul_apply',Pi.smul_apply',Pi.pow_apply,Function.comp_apply,
    Function.comp_apply,c.value_pow hz]

/-- Region over base chart. -/
abbrev over (p : X ⟶ Y) (c : Y.space.AffChart) := p.hom.allApp ⁻¹' c.region

theorem over_open (p : X ⟶ Y) (c : Y.space.AffChart) : IsOpen (over p c) :=
  c.isOpen_region.preimage p.hom.continuous_allApp

/-- Underlying relative section on the region. -/
def Sect.field (s : (F.push p).Sect c) := F.unpack p s.val

theorem Sect.on_field (s : (F.push p).Sect c) : F.On (over p c) s.field :=
  (F.on_push p c.isOpen_region).mp s.on

theorem field_ext {s t : (F.push p).Sect c}
    (h : ∀ x ∈ over p c, s.field x = t.field x) : s = t :=
  Sect.ext fun _ hy ↦ push_ext fun x e ↦ h x (show _ ∈ c.region from e.symm ▸ hy)

@[simp] theorem field_zero : (0 : (F.push p).Sect c).field = 0 := rfl

@[simp] theorem field_add (s t : (F.push p).Sect c) :
    (s+t).field = s.field+t.field := rfl

@[simp] theorem field_sub (s t : (F.push p).Sect c) :
    (s-t).field = s.field-t.field := by
  rw [Sect.field,Sect.val_sub]; rfl

@[simp] theorem field_smul (s : (F.push p).Sect c) (a : c.S) :
    (a • s).field = (c.value a ∘ p.hom.allApp) • s.field := rfl

@[simp] theorem field_sect (s : (F.push p).Sect c) (f : F ⟶ G) :
    ((f.push p).sect c s).field = f.act s.field := rfl

def relativeSect {v} (h : F.On (over p c) v) : (F.push p).Sect c :=
  cut c ((F.on_push p c.isOpen_region (w := F.wrap p v)).mpr h)

theorem field_relativeSect {v} (h : F.On (over p c) v) (hx : x ∈ over p c) :
    (relativeSect h).field x = v x := by
  unfold Sect.field relativeSect unpack
  rw [cut_val _ hx]
  rfl

variable (F)

/-- Restrict to chart upstairs. -/
def localizeAt (m : d.MapsTo p.hom c) : (F.push p).Sect c →ₛₗ[m.map] F.Sect d where
  toFun s := cut d (fun _ hx ↦ s.on_field (m.region_mapsTo hx))
  map_add' s t := Sect.ext fun x hx ↦ by simp [cut_val _ hx]
  map_smul' a s := Sect.ext fun x hx ↦ by simp [cut_val _ hx,m.value a hx]

variable {F}

theorem val_local (m : d.MapsTo p.hom c) (s : (F.push p).Sect c)
    (hx : x ∈ d.region) :
    (F.localizeAt m s).val x = s.field x :=
  cut_val (fun _ hx ↦ s.on_field (m.region_mapsTo hx)) hx

theorem local_sect (m : d.MapsTo p.hom c) (s : (F.push p).Sect c) (f : F ⟶ G) :
    G.localizeAt m ((f.push p).sect c s) = f.sect d (F.localizeAt m s) :=
  Sect.ext fun _ hx ↦ by rw [val_local _ _ hx,field_sect,val_sect,act_apply,act_apply,val_local _ _ hx]

theorem local_bijective (F : Fabric X) (m : d.MapsTo p.hom c)
    (k : over p c ⊆ d.region) : Function.Bijective (F.localizeAt m) := by
  constructor
  · exact fun _ _ e ↦ field_ext fun _ hx ↦ by
      rw [←val_local m _ (k hx),←val_local m _ (k hx),e]
  · exact fun s ↦ ⟨relativeSect (fun _ hx ↦ s.valid (k hx)),Sect.ext fun _ hx ↦
      (val_local _ _ hx).trans (field_relativeSect _ (m.region_mapsTo hx))⟩

variable {E : Fabric Y}

/-- Pull sections between affine charts. -/
def pullSect (E : Fabric Y) (m : d.MapsTo p.hom c) :
    E.Sect c →ₛₗ[m.map] (E.pull p).Sect d where
  toFun s := cut d (fun _ hx ↦ E.valid_rebase p (s.valid (m.region_mapsTo hx)))
  map_add' s t := Sect.ext fun _ hx ↦ by simp [cut_val _ hx,rebase]
  map_smul' a s := Sect.ext fun _ hx ↦ by simp [cut_val _ hx,rebase,m.value a hx]

theorem val_pull (m : d.MapsTo p.hom c) (s : E.Sect c) (hx : x ∈ d.region) :
    (E.pullSect m s).val x = s.val (p.hom.allApp x) :=
  cut_val (fun _ hx ↦ E.valid_rebase p (s.valid (m.region_mapsTo hx))) hx

theorem Co.pull_span (h : E.Co) (m : d.MapsTo p.hom c) :
    Submodule.span d.S (Set.range (E.pullSect m)) = ⊤ := by
  have := h.finite c
  obtain ⟨_,s,hs⟩ := Module.Finite.exists_fin (R := c.S) (M := E.Sect c)
  refine top_unique ?_
  have k : Submodule.span d.S (Set.range fun i ↦ E.pullSect m (s i)) = ⊤ :=
    span_of_generates fun _ hx ↦
      ((h.quasi.generates hs (m.region_mapsTo hx)).pull p).congr fun _ ↦
        (d.region_mem hx).mono fun _ hy ↦ (val_pull _ _ hy).symm
  rw [←k]
  exact Submodule.span_mono (by rintro _ ⟨_,rfl⟩; exact ⟨_,rfl⟩)

theorem eval_pull (m : d.MapsTo p.hom c) (s : (F.push p).Sect c) :
    (F.eval p).sect d ((F.push p).pullSect m s) = F.localizeAt m s :=
  Sect.ext fun x hx ↦ by
    rw [val_sect,act_apply,val_pull _ _ hx,val_local _ _ hx]
    rfl

theorem Co.relative_of_local (h : F.Co)
    (k : ∀ x, ∃ (c : Y.space.AffChart) (d : X.space.AffChart) (m : d.MapsTo p.hom c),
      x ∈ d.region ∧ Submodule.span d.S (Set.range (F.localizeAt m)) = ⊤) :
    F.Relative p := by
  refine thick_of_sect h.quasi fun x ↦ ?_
  obtain ⟨c,d,m,hx,e⟩ := k x
  refine ⟨d,hx,LinearMap.range_eq_top.mp (top_unique ?_)⟩
  rw [←e,Submodule.span_le]
  rintro _ ⟨_,rfl⟩
  exact ⟨_,eval_pull m _⟩

variable {f : F ⟶ G} {g : G ⟶ H} {U : Set X.space.All}

theorem Short.lift_on (s : Short f g) (o : IsOpen U)
    {w} (hw : G.On U w) (e : ∀ x ∈ U, g.act w x = 0) :
    ∃ v, F.On U v ∧ ∀ x ∈ U, f.act v x = w x := by
  obtain ⟨v,hv⟩ := s.clean_intoKer.lift w
  have k : (ker g).On U w :=
    fun _ hx ↦ ⟨hw hx, (show ∀ᶠ y in _, y ∈ U from o.mem_nhds hx).mono e⟩
  exact ⟨v,fun _ hx ↦ (hv _ (k hx)).1,fun _ hx ↦ (hv _ (k hx)).2⟩

theorem Short.exact_relative (s : Short f g) (p : X ⟶ Y) (c : Y.space.AffChart) :
    Function.Exact ((f.push p).sect c) ((g.push p).sect c) := by
  intro w
  constructor
  · intro e
    obtain ⟨v,hv,r⟩ := s.lift_on (over_open ..) w.on_field
      (fun x _ ↦ congrArg (fun t ↦ t.field x) e)
    exact ⟨relativeSect hv,field_ext fun _ hx ↦ by
      rw [field_sect, f.act_congr (field_relativeSect _ hx),r _ hx]⟩
  · rintro ⟨v,rfl⟩
    exact field_ext fun _ hx ↦ s.cancel (v.on_field hx)

theorem Short.push_of_local (s : Short f g) (k : G.Co)
    (h : ∀ y, ∃ c : Y.space.AffChart, y ∈ c.region ∧ Function.Surjective ((g.push p).sect c)) :
    Short (f.push p) (g.push p) :=
  short_of_sect ((s.co k).push_quasi p) (k.push_quasi p) ((k.map s.thick).push_quasi p) fun y ↦
    have ⟨c,hy,u⟩ := h y
    ⟨c,hy,⟨(s.thin.push p).sect c,u,s.exact_relative p c⟩⟩

theorem glue_local {e : X.space.AffChart} (m : d.MapsTo p.hom c) (n : e.MapsTo p.hom c)
    (cover : over p c ⊆ d.region ∪ e.region)
    (v : F.Sect d) (w : F.Sect e)
    (k : ∀ x ∈ d.region ∩ e.region, v.val x = w.val x) :
    ∃ s, F.localizeAt m s = v ∧ F.localizeAt n s = w := by
  classical
  let a : F.Raw := fun x ↦ if x ∈ d.region then v.val x else w.val x
  have va x (hx : x ∈ d.region) : v.val x = a x := (_root_.ite_eq_left hx).symm
  have wa x (hx : x ∈ e.region) : w.val x = a x := by
    by_cases h : x ∈ d.region
    · rw [←va x h, k x ⟨h,hx⟩]
    · exact (_root_.ite_eq_right h).symm
  have h : F.On (over p c) a := by
    intro x hx
    rcases cover hx with r|r
    · exact F.cong (v.valid r) ((d.region_mem r).mono va)
    · exact F.cong (w.valid r) ((e.region_mem r).mono wa)
  exact ⟨relativeSect h,
    Sect.ext (fun x hx ↦ by rw [val_local _ _ hx,field_relativeSect (p := p) h (x := x) (m.region_mapsTo hx),va _ hx]),
    Sect.ext (fun x hx ↦ by rw [val_local _ _ hx,field_relativeSect (p := p) h (x := x) (n.region_mapsTo hx),wa _ hx])⟩

theorem ext_local {e : X.space.AffChart} (m : d.MapsTo p.hom c) (n : e.MapsTo p.hom c)
    (cover : over p c ⊆ d.region ∪ e.region)
    {s t : (F.push p).Sect c} (a : F.localizeAt m s = F.localizeAt m t)
    (b : F.localizeAt n s = F.localizeAt n t) : s = t := by
  refine field_ext fun x hx ↦ ?_
  rcases cover hx with r|r
  · rw [←val_local m _ r,←val_local m _ r,a]
  · rw [←val_local n _ r,←val_local n _ r,b]

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.PathMark.Fabric
