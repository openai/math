module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Formal.FTag.Gallery
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Probe.Towers
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Probe.Up.UpSat
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Wide.Approx
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Formal.Issue

/-!
# The ind-pro presentations

We identify the tags' formal panels with
* jet = limit over bands;
* Laurent = filtered colimit over jets;
* meromorphic = filtered colimit over high pole stages.

And give the map formulas at these stages.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits Opposite

namespace BSD.P3.Formal.PanelTags

open Raw P4 Wide SharedCat Common

variable {C : Context}
variable {X Y : Wide (Place ℚ) (Curr C)}
variable (t : PanelTags X) (u : PanelTags Y)
variable (v : Place ℚ) (d d' e e' : ℝ)

abbrev J : FTag ((incl C).obj ((X.band v).J d)) := t.tag (.jet v d)
abbrev L : FTag ((incl C).obj (X.band v).L) := t.tag (.laur v)
abbrev M (S) : FTag ((incl C).obj (X.M (Splaces ℚ S))) := t.tag (.mero S)

instance : IsIso (t.J v d).ba := t.jet_b v d

section Jet

lemma through_depth_iff (B : Band (Curr C))
    {Z} (y : Z ⟶ (incl C).obj (B.J d)) :
    Feeds ((incl C).map (B.jetι e)) (y ≫ (incl C).map (B.jetι d)) ↔
      y ≫ (incl C).map (B.jetπ d e) = 0 := by
  rcases le_total d e with h|h
  · have s : IsSES (B.jetInc h) (B.jetπ d e) := by
      exact ⟨⟨_,B.jet_exact h⟩,inferInstance,inferInstance⟩
    have m := s.map (incl C)
    rw [← B.jetInc_ι h, Functor.map_comp]
    constructor
    · intro p
      obtain ⟨_,q⟩ := Feeds.strip _ p
      rw [← q, Category.assoc, m.zero, comp_zero]
    · intro z; exact Feeds.post ⟨_,m.lift_f _ z⟩ _
  · refine ⟨fun _ => ((incl C).map_isZero (B.empty h)).eq_of_tgt _ _,fun _ => ?_⟩
    rw [← B.jetInc_ι h, Functor.map_comp]; exact ⟨_,Category.assoc ..⟩

lemma jet_ker {Z} (y : Z ⟶ (incl C).obj ((X.band v).J d)) :
    Feeds (t.J v d).ka y ↔ ∀ e, y ≫ (incl C).map ((X.band v).jetπ d e) = 0 := by
  rw [t.jet_k, t.laur_k]
  exact forall_congr' (fun e => through_depth_iff ..)

abbrev displayJet :
    FTag.Tower (X := Pro.const.obj _) (t.J v d)
      ((X.band v).jetSystem d ⋙ Pro.const) where
  π := Functor.whiskerRight ((X.band v).jetTowerCone d).π _
  epi i := inferInstanceAs (Epi (Pro.const.map ((X.band v).jetπ d i.unop)))
  ker y := (t.jet_ker v d y).trans ⟨fun h i => h i.unop,fun h e => h (op e)⟩

local instance :
    IsIso (FTag.ba (x := Ind.yoneda.obj (Pro.const.obj ((X.band v).J d))) (t.J v d)) :=
  t.jet_b v d

/-- Projection to band. -/
def proj : (t.J v d).f ⟶ (incl C).obj ((X.band v).B d e) :=
  (t.displayJet v d).proj (op e)

@[reassoc] lemma total_proj :
    (t.J v d).total ≫ t.proj v d e = (incl C).map ((X.band v).jetπ d e) :=
  (t.displayJet v d).total_proj (op e)

/-- The jet cone. -/
abbrev coneJet : Cone ((X.band v).jetSystem d ⋙ incl C) :=
  (t.displayJet v d).cone

lemma coneJet_proj : (t.coneJet v d).π.app (op e) = t.proj v d e := rfl

/-- The jet tag indeed presents the limit over bands
(taken in Ind(Pro Curr), thus giving the desired pro-object). -/
def jetIsLimit : IsLimit (t.coneJet v d) := (t.displayJet v d).isLimit

variable {t u v d d' e e'}

lemma map_proj {j : (X.band v).J d ⟶ (Y.band v).J d'}
    (m : (t.J v d).Maps (u.J v d') ((incl C).map j))
    (g : (X.band v).B d e ⟶ (Y.band v).B d' e')
    (sq : j ≫ (Y.band v).jetπ d' e' = (X.band v).jetπ d e ≫ g) :
    m.f ≫ u.proj v d' e' = t.proj v d e ≫ (incl C).map g := by
  rw [← cancel_epi (t.J v d).total, m.total_assoc, u.total_proj, t.total_proj_assoc,
    ← Functor.map_comp, sq]
  exact (incl C).map_comp ..

/-- Jet wire projects to the individual band wire. -/
lemma jet_wire {f : X.band v ⟶ Y.band v} (h : f.Allows d d')
    (m : (t.J v d).Maps (u.J v d') ((incl C).map (f.mapJ h))) (k : f.Allows e e') :
    m.f ≫ u.proj v d' e' = t.proj v d e ≫ (incl C).map (f.app h k) :=
  map_proj m _ (f.mapJ_π h k)

end Jet

section Laurent

lemma bounded :
    Feeds (t.L v).ba ((incl C).map ((X.band v).jetι d)) :=
  (t.laur_b v _).mpr ⟨d, Feeds.refl _⟩

lemma inlet_maps :
    (t.J v d).Maps (t.L v) ((incl C).map ((X.band v).jetι d)) :=
  FTag.Maps.iff_factors.mpr
    ⟨(t.jet_k v d _).mp (Feeds.refl _), (t.bounded v d).pre _⟩

/-- Jet injection. -/
def inlet : (t.J v d).f ⟶ (t.L v).f := (t.inlet_maps v d).f

instance : Mono (t.inlet v d) :=
  (t.inlet_maps v d).mono_f (fun y => (t.jet_k v d y).mpr)

lemma total_inlet :
    (t.J v d).total ≫ t.inlet v d = (t.L v).cert (t.bounded v d) :=
  (t.inlet_maps v d).total_cert _

section
variable {t u v d d'}
variable {x : (X.band v).L ⟶ (Y.band v).L}
variable (h : (t.L v).Maps (u.L v) ((incl C).map x))
variable (j : (X.band v).J d ⟶ (Y.band v).J d')
variable (sq : (X.band v).jetι d ≫ x = j ≫ (Y.band v).jetι d')
include h sq

lemma via_stage :
    (t.J v d).Maps (u.J v d') ((incl C).map j) := by
  refine FTag.Maps.iff_factors.mpr ⟨(u.jet_k v d' _).mpr ?_,Feeds.of_isIso (u.J v d').ba _⟩
  rw [Category.assoc, ← Functor.map_comp, ← sq, Functor.map_comp]
  exact ⟨_,((t.inlet_maps v d).comp h).ka⟩

lemma via_inlet :
    t.inlet v d ≫ h.f = (via_stage h j sq).f ≫ u.inlet v d' :=
  (t.inlet_maps v d).child_sq h (via_stage h j sq) (u.inlet_maps v d')
    (by rw [← Functor.map_comp, ← Functor.map_comp, sq]) .f

end

/-- Laurent wire is the induced map of ind-pro stages. -/
lemma laur_wire {v d d'} {f : X.band v ⟶ Y.band v} (h : f.Allows d d')
    (m : (t.L v).Maps (u.L v) ((incl C).map f.mapL)) :
    ∃ g : (t.J v d).f ⟶ (u.J v d').f,
      (t.inlet v d ≫ m.f = g ≫ u.inlet v d') ∧
      ∀ {e e'} (k : f.Allows e e'),
        g ≫ u.proj v d' e' = t.proj v d e ≫ (incl C).map (f.app h k) :=
  ⟨_,via_inlet m _ (f.jetι_mapL h),fun k => jet_wire h _ k⟩

section
variable {d d'}

lemma self : (t.L v).Maps (t.L v) ((incl C).map (𝟙 ((X.band v).L))) := by
  rw [(incl C).map_id]; exact .id _

lemma rise_maps (h : d' ≤ d) :
    (t.J v d).Maps (t.J v d') ((incl C).map ((X.band v).jetInc h)) :=
  via_stage (t.self v) _ (by simp)

def rise (h : d' ≤ d) : (t.J v d).f ⟶ (t.J v d').f :=
  (t.rise_maps v h).f

lemma rise_proj (h : d' ≤ d) :
    t.rise v h ≫ t.proj v d' e =
    t.proj v d e ≫ (incl C).map ((X.band v).tr h le_rfl) :=
  map_proj (t.rise_maps v h) _ ((X.band v).jetInc_π ..)

lemma rise_inlet (h : d' ≤ d) : t.rise v h ≫ t.inlet v d' = t.inlet v d :=
  ((t.rise_maps v h).relates.comp (t.inlet_maps v d').relates).unique
    (t.inlet_maps v d).relates (by simp only [← Functor.map_comp, Band.jetInc_ι]) .f
end

/-- Jet stages. -/
abbrev systemLaur : ℝᵒᵖ ⥤ IP C where
  obj i := (t.J v i.unop).f
  map f := t.rise v (leOfHom f.unop)
  map_id i := (cancel_mono (t.inlet v _)).mp (by rw [t.rise_inlet, Category.id_comp])
  map_comp _ _ := (cancel_mono (t.inlet v _)).mp
    (by rw [Category.assoc, t.rise_inlet, t.rise_inlet, t.rise_inlet])

abbrev coconeLaur : Cocone (t.systemLaur v) := Cocone.mk (t.L v).f {
  app i := t.inlet v i.unop
  naturality _ _ f := (t.rise_inlet _ (leOfHom f.unop)).trans (Category.comp_id _).symm }

/-- The Laurent tag presents the filtered colimit of jet stages. -/
def laurIsColimit : IsColimit (t.coconeLaur v) := by
  refine (t.L v).colimit_cover _
    (fun i => inferInstanceAs (Mono (t.inlet v i.unop))) (fun x h => ?_)
  obtain ⟨d,i,w⟩ := (t.laur_b v x).mp h
  refine ⟨op d, i ≫ (t.J v d).total, (Category.assoc ..).trans ?_⟩
  erw [t.total_inlet]
  exact (t.L v).cert_pre _ i h w

end Laurent

section Meromorphic
variable (S : Finset Nat.Primes) {a b : Pole (Place ℚ)}
local notation "Σₛ" => Splaces ℚ S

/-- A finite set of depth bounds still recognizes a global stage
after exact inclusion. -/
lemma stage_of_depth (ha : X.High a) (sa : Supported Σₛ a)
    {Z} (x : Z ⟶ (incl C).obj (X.M Σₛ))
    (h : ∀ v : SPlace ℚ S, Feeds ((incl C).map ((X.band v.val).jetι (-a v.val)))
      (x ≫ (incl C).map (X.loc _ v.val))) :
    Feeds ((incl C).map (X.ofE _ ha sa.allowed)) x := by
  obtain ⟨y,e⟩ := (Issue.tails_test X S (depths Σₛ a) (x ≫ (Issue.packer X S).diag)).mpr
    (fun v => by rw [Category.assoc, Issue.diag]; exact h v)
  have z : y ≫ (incl C).map (X.tailsY _ (depths Σₛ a)) = 0 := by
    rw [← Issue.tails_quo, ← Category.assoc, e, Category.assoc]
    exact (congrArg (x ≫ ·) (Issue.packer X S).ses.zero).trans (comp_zero ..)
  have s := X.tails_high ha sa
  have k : IsSES (X.tailsRead Σₛ ha) (X.tailsY _ (depths Σₛ a)) :=
    ⟨⟨_,s.exact⟩,s.mono_f,s.epi_g⟩
  have l := (k.map (incl C)).lift_f y z
  refine ⟨(k.map (incl C)).lift y z, ?_⟩
  rw [← cancel_mono ((incl C).map (X.diag Σₛ)), Category.assoc, ← Functor.map_comp,
    ← X.tailsRead_in, Functor.map_comp, ← Category.assoc, l]
  exact e

lemma stage_of_probe {P} (x : Ind.yoneda.obj P ⟶ (incl C).obj (X.M Σₛ)) (h : Feeds (t.M S).ba x) :
    ∃ i : X.OpenPole Σₛ, Feeds ((incl C).map (X.openι Σₛ i)) x := by
  choose d k using fun v : SPlace ℚ S => (t.laur_b v.val _).mp ((t.mero_b S x).mp h v)
  obtain ⟨a,_,rfl⟩ := exists_supported_depth d
  obtain ⟨⟨b,hb,sb⟩,le⟩ := X.exists_open_pole (S := Σₛ) a
  refine ⟨⟨b,hb,sb⟩,stage_of_depth S hb sb x (fun v => Feeds.trans (Feeds.map _ ?_) (k v))⟩
  exact ⟨_,(X.band v.val).jetInc_ι (neg_le_neg (le _ v.property))⟩

section
variable (ha : X.High a) (sa : Allowed (Splaces ℚ S) a)

lemma boundedE :
    Feeds (t.M S).ba ((incl C).map (X.ofE _ ha sa)) := by
  refine (t.mero_b S _).mpr (fun v => (t.bounded v.val (-a v.val)).trans ?_)
  rw [← Functor.map_comp, X.ofE_loc _ _ _ _ le_rfl, Functor.map_comp]
  exact ⟨_,rfl⟩

/-- Injection at any global stage. -/
def post : (incl C).obj (X.E a) ⟶ (t.M S).f :=
  (t.M S).cert (t.boundedE S ha sa)

instance : Mono (t.post S ha sa) := (t.M S).cert_mono _ (t.mero_k S)

lemma inc_post (h : a ≤ b) (sb : Allowed Σₛ b) :
    (incl C).map (X.inc ha h) ≫ t.post S (ha.mono h) sb = t.post S ha sa :=
  (t.M S).cert_pre _ _ _ (by rw [← Functor.map_comp, X.inc_ofE])

/-- Meromorphic wire is given by the denominator-cleared finite wire. -/
lemma mero_wire (f : X ⟶ Y) (h : f.Integral Σₛ)
    (m : (t.M S).Maps (u.M S) ((incl C).map (f.mapM h)))
    (hb : Y.High b) (sb : Allowed Σₛ b) (k : f.Allows a b) :
    t.post S ha sa ≫ m.f =
      (incl C).map (f.onE ha hb k) ≫ u.post S hb sb :=
  m.square _ _ _ (by rw [← Functor.map_comp, ← Functor.map_comp, f.ofE_mapM h ha hb sa sb k])

lemma enlarge {T} (h : Σₛ ⊆ Splaces ℚ T)
    (m : (t.M S).Maps (t.M T) ((incl C).map (X.enlarge h))) :
    t.post S ha sa ≫ m.f = t.post T ha (fun v hv => sa v (mt (@h v) hv)) := by
  refine (m.square _ (𝟙 _) (t.boundedE _ _ _) ?_).trans (Category.id_comp _)
  rw [Category.id_comp, ← Functor.map_comp]
  congr 1
  rw [← cancel_mono (X.mero (Splaces ℚ T)).arrow]
  simp

end
section
variable (ha : X.High a) (hd : d ≤ -a v)

/-- Readings of a global stage. -/
def observe (ha : X.High a) (hd : d ≤ -a v) : (incl C).obj (X.E a) ⟶ (t.J v d).f :=
  (incl C).map (X.jetRead v ha hd) ≫ (t.J v d).total

lemma observe_proj :
    t.observe v d ha hd ≫ t.proj v d e =
    (incl C).map (X.read v e ha hd) := by
  rw [observe, Category.assoc, t.total_proj, ← Functor.map_comp, X.jetRead_π]

lemma loc (sa : Allowed Σₛ a)
    (m : (t.M S).Maps (t.L v) ((incl C).map (X.loc _ v))) :
    t.post S ha sa ≫ m.f = t.observe v d ha hd ≫ t.inlet v d := by
  rw [observe, Category.assoc, t.total_inlet]
  exact m.square _ _ _ (by rw [← Functor.map_comp, ← Functor.map_comp, X.ofE_loc _ _ _ _ hd])

lemma locJet (sa : Allowed Σₛ a) (hv : v ∉ Σₛ)
    (m : (t.M S).Maps (t.J v 0) ((incl C).map (X.locJet hv))) :
    t.post S ha sa ≫ m.f = t.observe v 0 ha (neg_nonneg.mpr (sa v hv)) := by
  refine m.square _ _ _ ?_
  rw [← Functor.map_comp, Category.comp_id]
  congr 1
  rw [← cancel_mono ((X.band v).jetι 0), Category.assoc, X.locJet_ι,
    X.ofE_loc _ _ _ _ (neg_nonneg.mpr (sa v hv))]
end

abbrev coconeMero : Cocone (X.openSystem Σₛ ⋙ incl C) := Cocone.mk (t.M S).f {
  app i := t.post S i.property.1 i.property.2.allowed
  naturality i j f := (t.inc_post S i.property.1 i.property.2.allowed (leOfHom f)
    j.property.2.allowed).trans (Category.comp_id _).symm }

/-- The meromorphic tag presents the ind-object of open pole stages. -/
def meroIsColimit : IsColimit (t.coconeMero S) := by
  refine (t.M S).colimit_cover _
    (fun i => inferInstanceAs (Mono (t.post S i.property.1 i.property.2.allowed)))
    (fun x h => ?_)
  obtain ⟨i,y,w⟩ := t.stage_of_probe S x h
  exact ⟨i,y,(t.M S).cert_pre (t.boundedE S i.property.1 i.property.2.allowed) y h w⟩

end Meromorphic

end BSD.P3.Formal.PanelTags

end OAI.NumberTheory.BirchSwinnertonDyer
