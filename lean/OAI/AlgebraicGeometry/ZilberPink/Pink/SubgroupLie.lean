module

public import OAI.AlgebraicGeometry.ZilberPink.Pink.RationalLie
public import OAI.NumberTheory.Transcendence.Groups.Structure.Radical
import OAI.NumberTheory.Transcendence.Groups.Group.Rational

/-!
# Rational subgroups and their Lie algebra subspaces
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.Pink

open OAI.NumberTheory.Transcendence Groups Matrix Set

attribute [local instance 100] LieRing.ofAssociativeRing

namespace QGrp
variable {G H J : QGrp}

namespace QSub

variable (S T : G.QSub)

abbrev Conn : Prop := S.group.Conn
abbrev Normal : Prop := G.sub ≤ Subgroup.normalizer (S.sub : Set (GL G.n ℂ))

/-- Lie algebra of the subgroup, as a submodule of Lie G. -/
abbrev skin := G.slice S.sub

lemma inside_le_iff : S.inside ≤ T.inside ↔ S.sub ≤ T.sub :=
  ⟨fun h g hg => @h ⟨g,S.le hg⟩ hg, fun h _ hg => h hg⟩

instance : PartialOrder G.QSub :=
  PartialOrder.lift inside fun S T h => QSub.ext <| le_antisymm
    ((inside_le_iff S T).mp h.le) ((inside_le_iff T S).mp h.ge)

lemma le_iff : S ≤ T ↔ S.sub ≤ T.sub := S.inside_le_iff T

instance : SemilatticeInf G.QSub where
  inf S T := ⟨S.sub ⊓ T.sub,S.closed.inf T.closed,
    S.rational.inter T.rational, inf_le_left.trans S.le⟩
  inf_le_left _ _ _ hg := hg.1
  inf_le_right _ _ _ hg := hg.2
  le_inf _ _ _ h h' _ hg := ⟨h hg,h' hg⟩

instance : OrderTop G.QSub where
  top := ⟨G.sub,G.closed,G.rational, le_rfl⟩
  le_top _ g _ := g.property

instance : OrderBot G.QSub where
  bot := ⟨⊥,zClosed_subgroup_bot,definedOver_subgroup_bot,bot_le⟩
  bot_le S := (le_iff _ S).mpr bot_le

lemma ext_mem (h : ∀ g, g ∈ S.inside ↔ g ∈ T.inside) : S = T :=
  le_antisymm (fun g => (h g).mp) (fun g => (h g).mpr)

lemma inc_mem (g : S.group) : S.inc g ∈ S.inside := g.property

lemma mem_iff (g : G) : g ∈ S.inside ↔ ∃ y, S.inc y = g :=
  ⟨fun hg => ⟨⟨_,hg⟩,rfl⟩,by rintro ⟨y,rfl⟩; exact y.property⟩

lemma mem_bot (g : G) : g ∈ (⊥ : G.QSub).inside ↔ g = 1 :=
  (Subgroup.mem_bot (x := g.val)).trans (Subtype.val_inj (a := g) (b := 1))

lemma gal_mem (σ) (g : G) : G.gal σ g ∈ S.inside ↔ g ∈ S.inside :=
  S.rational.twist_mem_iff (.rat σ)

lemma skin_mono : Monotone (skin (G := G)) :=
  fun S T h _ hX => lieOf_mono ((S.le_iff T).mp h) hX

lemma skin_le (hc : S.Conn) : S.skin ≤ T.skin ↔ S ≤ T := by
  refine ⟨fun h => ?_, fun h => skin_mono h⟩
  apply (S.le_iff T).mpr
  apply (S.group.api.le_iff_lieOf_le hc T.closed).mpr
  intro X hX
  exact @h ⟨X,lieOf_mono S.le hX⟩ hX

lemma d_inc (X) : (S.inc.d X).val = X.val :=
  coe_lieMap_inclusion S.le X

lemma d_mem (X) : S.inc.d X ∈ S.skin := by
  change (S.inc.d X).val ∈ lieOf S.sub
  rw [S.d_inc]; exact X.property

lemma mem_skin (X) : X ∈ S.skin ↔ ∃ Y, S.inc.d Y = X :=
  ⟨fun hX => ⟨⟨_,hX⟩,Subtype.ext (S.d_inc _)⟩, by rintro ⟨Y,rfl⟩; exact S.d_mem Y⟩

lemma skin_eq_range : S.skin = S.inc.d.toLinearMap.range :=
  Submodule.ext S.mem_skin

lemma gal_skin (σ) (X) : G.lieGal σ X ∈ S.skin ↔ X ∈ S.skin :=
  S.rational.lieOf.twist_mem_iff (.rat σ)

lemma skin_top : (⊤ : G.QSub).skin = ⊤ := top_unique fun X _ => X.property

lemma skin_bot : (⊥ : G.QSub).skin = ⊥ := by
  refine bot_unique fun X hX => show X = 0 from Subtype.ext ?_
  change X.val ∈ lieOf ⊥ at hX
  rw [lieOf_bot] at hX; exact hX

lemma skin_inf : (S ⊓ T).skin = S.skin ⊓ T.skin := by
  refine Submodule.ext fun X => ?_
  change X.val ∈ lieOf (S.sub ⊓ T.sub) ↔ _
  rw [S.group.api.lieOf_inf T.closed]; rfl

/-- Identity component. -/
abbrev component : G.QSub where
  sub := zIdentityComponent S.sub
  closed := S.closed.zIdentityComponent
  rational := S.rational.zIdentityComponent
  le := (zIdentityComponent_le _).trans S.le

lemma conn_component : S.component.Conn := zConnected_zIdentityComponent _
lemma component_le : S.component ≤ S := (le_iff _ _).mpr (zIdentityComponent_le _)
lemma skin_component : S.component.skin = S.skin :=
  Submodule.ext (fun X => by
    change X.val ∈ lieOf (zIdentityComponent S.sub) ↔ _
    rw [lieOf_component]; rfl)

end QSub

namespace Hom
variable (f : G.Hom H)

lemma mem_im (g : H) : g ∈ f.im.inside ↔ ∃ y, f y = g :=
  exists_congr fun _ => Subtype.val_inj

lemma conn_im (hc : G.Conn) : f.im.Conn :=
  f.toIm.conn f.surj_toIm hc

lemma skin_im : f.im.skin = f.d.toLinearMap.range := by
  have e (X) : f.im.inc.d (f.toIm.d X) = f.d X := by
    rw [← d_comp, comp_toIm]
  apply le_antisymm
  · intro X hX
    obtain ⟨Y,rfl⟩ := (f.im.mem_skin X).mp hX
    obtain ⟨Z,rfl⟩ := f.toIm.surj_d f.surj_toIm Y
    exact ⟨Z,(e Z).symm⟩
  · rintro _ ⟨X,rfl⟩
    exact (f.im.mem_skin _).mpr ⟨_,e X⟩

abbrev push (S : G.QSub) : H.QSub := (f.comp S.inc).im

lemma push_eq (S : G.QSub) :
    (f.push S).sub = relMap f.rep S.sub :=
  range_comp_inclusion f.rep S.le

lemma inside_push (S : G.QSub) :
    (f.push S).inside = S.inside.map f.hom := by
  ext g
  rw [push, mem_im]
  exact ⟨fun ⟨x,hx⟩ => ⟨S.inc x,S.inc_mem x,hx⟩,
    fun ⟨x,hx,e⟩ => ⟨⟨_,hx⟩,e⟩⟩

lemma skin_push (S : G.QSub) :
    (f.push S).skin = S.skin.map f.d.toLinearMap := by
  rw [push,skin_im,S.skin_eq_range, ← LinearMap.range_comp]
  exact congrArg LinearMap.range (LinearMap.ext fun _ => d_comp ..)

abbrev pull (T : H.QSub) : G.QSub where
  sub := relComap f.rep T.sub
  closed := f.regular_rep.relComap_closed G.closed T.closed
  rational := T.rational.comap_on G.rational f.rationalOn_rep
  le := relComap_le _ _

lemma mem_pull (T : H.QSub) (g) :
    g ∈ (f.pull T).inside ↔ f g ∈ T.inside :=
  mem_relComap f.rep g

lemma inside_pull (T : H.QSub) :
    (f.pull T).inside = T.inside.comap f.hom :=
  Subgroup.ext (f.mem_pull T)

lemma skin_pull (T : H.QSub) :
    (f.pull T).skin = T.skin.comap f.d.toLinearMap := by
  apply Submodule.ext; intro X
  refine (G.api.mem_lieOf_preimage f.rep f.regular_rep T.closed X).trans ?_
  change lieMatrixMap (H.sub.subtype.comp f.hom) _ X ∈ _ ↔ _
  rw [lieMatrixMap_subtype_comp _ f.regular]; rfl

lemma push_le (S) (T) : f.push S ≤ T ↔ S ≤ f.pull T := by
  change (f.push S).inside ≤ _ ↔ S.inside ≤ _
  rw [inside_push, inside_pull, Subgroup.map_le_iff_le_comap]

abbrev kernel := f.pull ⊥

lemma mem_kernel (g) : g ∈ f.kernel.inside ↔ f g = 1 :=
  (f.mem_pull ⊥ g).trans (QSub.mem_bot _)

lemma skin_kernel : f.kernel.skin = LinearMap.ker f.d.toLinearMap := by
  rw [kernel,skin_pull,QSub.skin_bot]; rfl

lemma quotientBy_iff (S : G.QSub) :
    f.QuotientBy S.sub ↔ Function.Surjective f ∧ f.kernel = S :=
  and_congr Iff.rfl
    ⟨fun h => QSub.ext_mem _ _ (fun g => (f.mem_kernel g).trans (h g)),
     by rintro rfl g; exact (f.mem_kernel g).symm⟩

lemma push_le_iff (S) (T) (hc : S.Conn) :
    f.push S ≤ T ↔ S.skin.map f.d.toLinearMap ≤ T.skin := by
  rw [f.push_le,← S.skin_le _ hc, f.skin_pull,Submodule.map_le_iff_le_comap]

lemma push_eq_iff (S) (T) (hc : S.Conn) (hc' : T.Conn) :
    f.push S = T ↔ S.skin.map f.d.toLinearMap = T.skin := by
  rw [le_antisymm_iff, f.push_le_iff _ _ hc, ← T.skin_le _ hc', f.skin_push, ← le_antisymm_iff]
