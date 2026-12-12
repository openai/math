module

public import OAI.AlgebraicGeometry.ZilberPink.Pink.AdjointProduct
public import OAI.AlgebraicGeometry.ZilberPink.Pink.SubgroupComponents

/-!
# Tori and the multiplicative group
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.Pink

open OAI.NumberTheory.Transcendence Groups Matrix Set

attribute [local instance 100] LieRing.ofAssociativeRing

namespace QGrp
variable {G H : QGrp}

abbrev Torus (G : QGrp) := IsTorus G.sub

lemma Torus.comm (h : G.Torus) (a b : G) : Commute a b :=
  h.diagonalizable.commute ..

lemma Torus.sub (h : G.Torus) (S : G.QSub) (hc : S.Conn) : S.group.Torus :=
  ⟨S.closed,hc,h.diagonalizable.subgroup_GL S.le⟩

lemma Torus.map (h : G.Torus) (f : G.Hom H) (hf : Function.Surjective f) : H.Torus := by
  rw [Torus,← f.rep_range hf]
  exact h.range _ f.regular_rep

lemma Torus.pair (hg : G.Torus) (hh : H.Torus) : (G.pair H).Torus :=
  ⟨(G.pair H).closed,conn_pair _ _ hg.connected hh.connected,
    (hg.diagonalizable.prod hh.diagonalizable).range_GL _ (regular_glPair ..)⟩

lemma SplitTorus.pair (hg : G.SplitTorus) (hh : H.SplitTorus) : (G.pair H).SplitTorus := by
  refine ⟨Torus.pair hg.1 hh.1,fun χ hχ σ x => ?_⟩
  rw [← both_unpair x,gal_both,both_split,both_split (fst x),map_mul,map_mul,twist_mul]
  exact congrArg₂ _ (hg.2 (χ.comp (inl H).hom) (hχ.comp (inl H).regular) σ (fst x))
    (hh.2 (χ.comp (inr G).hom) (hχ.comp (inr G).regular) σ (snd x))

lemma SplitTorus.map (hg : G.SplitTorus) (f : G.Hom H) (hf : Function.Surjective f) :
    H.SplitTorus := by
  refine ⟨Torus.map hg.1 f hf,fun χ hχ σ y => ?_⟩
  obtain ⟨x,rfl⟩ := hf y
  rw [← f.gal]
  exact hg.2 (χ.comp f.hom) (hχ.comp f.regular) σ x

lemma MixedTorus.pair (hg : G.MixedTorus) (hh : H.MixedTorus) : (G.pair H).MixedTorus := by
  obtain ⟨tg,S,C,a,b,ss,tc,kc,ia,ib,u,v⟩ := hg
  obtain ⟨th,S',C',a',b',ss',tc',kc',ia',ib',u',v'⟩ := hh
  refine ⟨Torus.pair tg th,S.pair S',C.pair C',a.cross a',b.cross b', ss.pair ss',
    Torus.pair tc tc',kc.pair kc',a.inj_cross _ ia ia',b.inj_cross _ ib ib',?_,?_⟩
  · intro x
    obtain ⟨s,c,e⟩ := u (fst x)
    obtain ⟨s',c',e'⟩ := u' (snd x)
    exact ⟨both s s',both c c', by rw [Hom.cross_both,Hom.cross_both,← both_mul,e,e',both_unpair]⟩
  · refine ((v.prod v').image (duo G H)).subset ?_
    rintro x ⟨⟨s,es⟩,⟨c,ec⟩⟩
    rw [Hom.cross_apply,pair_eq,fst_both,snd_both] at es ec
    exact ⟨(fst x,snd x),⟨⟨⟨_,es.1⟩,⟨_,ec.1⟩⟩,⟨⟨_,es.2⟩,⟨_,ec.2⟩⟩⟩,both_unpair _⟩

lemma SplitTorus.mixed (hg : G.SplitTorus) : G.MixedTorus := by
  let S : G.QSub := ⊥
  have : Finite S.group := inferInstanceAs (Finite (⊥ : Subgroup (GL G.n ℂ)))
  exact ⟨hg.1,G,S.group,G.id,S.inc,hg,IsTorus.bot, (Set.toFinite _).isCompact, fun _ _ e => e,
    S.injective, fun x => ⟨x,1, by rw [map_one,mul_one]; rfl⟩, (finite_range _).subset inter_subset_right⟩

/-- Multiplicative group. -/
abbrev gm := gl Unit

def scalar : gm ≃* ℂˣ := Subgroup.topEquiv.trans gl1

lemma regular_scalar : Regular scalar := regular_gl1.comp regular_subtype_val

lemma regular_scalar_symm : Regular scalar.symm := regular_gl1_symm.subtype_mk _

lemma scalar_gal (σ) (x) : scalar (gm.gal σ x) = twist σ (scalar x) :=
  gl1_map (σ : ℂ →+* ℂ) x.val

lemma gal_scalar (σ) (t) : gm.gal σ (scalar.symm t) = scalar.symm (twist σ t) := by
  apply scalar.injective
  rw [scalar_gal,MulEquiv.apply_symm_apply,MulEquiv.apply_symm_apply]

lemma torus_gm : gm.Torus := by
  let f : ℂˣ →* GL Unit ℂ := (gl1 (R := ℂ)).symm.toMonoidHom
  have e : f.range = gm.sub := MonoidHom.range_eq_top.mpr (gl1 (R := ℂ)).symm.surjective
  rw [Torus,← e]
  exact IsTorus.range_cochar f regular_gl1_symm

lemma split_gm : gm.SplitTorus := by
  refine ⟨torus_gm,fun χ hχ σ x => ?_⟩
  obtain ⟨k,h⟩ := (hχ.comp regular_scalar_symm).exists_zpow_units (by simp)
  change ∀ t, χ (scalar.symm t) = t^k at h
  obtain ⟨t,rfl⟩ := scalar.symm.surjective x
  rw [gal_scalar,h,h,twist_zpow]

abbrev Char (G : QGrp) := G.Hom gm

def ofChar (χ : G →* ℂˣ) (h : Regular χ)
    (r : ∀ σ x, χ (G.gal σ x) = twist σ (χ x)) : G.Char where
  hom := scalar.symm.toMonoidHom.comp χ
  regular := regular_scalar_symm.comp h
  gal σ x := by
    change scalar.symm (χ _) = gm.gal σ (scalar.symm (χ _))
    rw [r,gal_scalar]

def ofCochar (f : ℂˣ →* G) (h : Regular f)
    (r : ∀ σ t, f (twist σ t) = G.gal σ (f t)) : gm.Hom G where
  hom := f.comp scalar.toMonoidHom
  regular := h.comp regular_scalar
  gal σ t := by
    change f (scalar _) = G.gal σ (f (scalar _))
    rw [scalar_gal,r]

lemma SplitTorus.ext (hg : G.SplitTorus) {x y : G}
    (h : ∀ f : G.Char, f x = f y) : x = y :=
  hg.1.diagonalizable.ext fun χ hχ =>
    scalar.symm.injective (h (ofChar χ hχ (hg.2 χ hχ)))
