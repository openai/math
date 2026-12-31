module

public import OAI.AlgebraicGeometry.Langlands.Betti.Nest.Sphere.Band
public import OAI.AlgebraicGeometry.Langlands.Betti.Nest.SkyMap
import OAI.AlgebraicGeometry.Langlands.Betti.Nest.Obstruction
import OAI.AlgebraicGeometry.Langlands.EtaleTheory.SES
import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Mu.Residue

/-! # Nonvanishing in degree two -/

noncomputable section

namespace OAI.AlgebraicGeometry.Langlands.Betti.Nest

open EtaleTheory CategoryTheory NumberTheory.Langlands.AG Space Function

namespace Sphere

variable [Concrete] {n : ℕ} [NeZero n]

section
variable (b : Mu.Basis W.left n)

private def φ : (Mu W.left n).psh.one.Hom (AT W (EtaleTheory.Ab.residue n)) :=
  (skyMap W (EtaleTheory.Ab.residue n)).comp ((Mu.Basis.toResidue b).psh.one)

private abbrev g := atUnit 1 one_ne_zero
private def y : An (dom W g) :=
  An.ofHom (𝟙 (spec ℂ)) (enter 1 one_ne_zero).hom_over

omit [Concrete] [NeZero n] in
private lemma split : (tag y).Split := by
  unfold tag y
  rw [An.hom_ofHom]
  exact fun N => ⟨N.t,rfl,N.w⟩

omit [Concrete] [NeZero n] in
private lemma gm_res {q : spec ℂ ⟶ bandSpace} (p : spec ℂ ⟶ bandSpace)
    (e : p ≫ power n = q) :
    (Gm bandSpace).res p e coord = Gm.res p coord := by subst q; rfl

private lemma sky_inj {X : Over (spec ℂ)} {U : Spc} {u : U ⟶ X.left}
    {F : Sh etale X.left} {M : EtaleTheory.Ab}
    {h : F.Hom (constSheaf X.left M)} (b : h.Bijective)
    (x : An (dom X u)) (s : (tag x).Split) :
    Injective ((((skyMap X M).comp h.psh.one).app u).f 0) := by
  intro v w e
  change T.fn (A := M) (fun z : An (dom X u) => h.pt ((tag z).map u) (v.1 (tag z))) =
    T.fn (fun z => h.pt ((tag z).map u) (w.1 (tag z))) at e
  exact ((F.pull u).split_eval _ s).1 ((b ((tag x).map u)).1 (congrFun (T.fn_bijective.1 e) x))

variable [LocalAn] [LynFacts]

private lemma spark (ζ : ℂ) (nz : ζ ≠ 0) (ne : ζ ≠ 1) (e : ζ^n = 1) :
    ∃ x, (φ b).HH etale 1 x ≠ 0 := by
  have hconn := conn
  have := schemeW
  have se : Coeff.SES ((Mu.inclusion b.inv).derived etale) ((Gm.power _ n).derived etale) :=
    fun _ u => (Mu.ses (b.inv.pull u)).R
  refine detects_presheaf se (φ b) (power n) g _ _ (unit_power n ζ nz e)
    (unit_power n 1 one_ne_zero (one_pow _))
    (AT.enter_bijective W _ 0).2 _ split ?_ (sky_inj b.bijective_to y split) coord coord
    (pull_coord n).symm ?_
  · intro v
    change (T (An W) (EtaleTheory.Ab.residue n)).H 0 at v
    obtain ⟨a,ha⟩ := T.unit_surj (A := EtaleTheory.Ab.residue n) (X := An W) v
    exact ⟨T.unit (An W) _ a,ha⟩
  · intro h
    erw [gm_res,gm_res] at h
    exact ne ((read_coord ζ nz).symm.trans (by rw [h,read_coord]))

end

variable [LocalAn] [LynFacts]

private lemma overlap_ne (hn : 1 < n) :
    ∃ x, (skyMap W (EtaleTheory.Ab.residue n)).HH etale 1 x ≠ 0 := by
  obtain ⟨ζ,hζ⟩ := Mu.primitive_exists n (K := ℂ) (by exact_mod_cast NeZero.ne n)
  let b := (Mu.Basis.ofRoot _ hζ).pull W.hom
  obtain ⟨x,hx⟩ := spark b ζ (hζ.ne_zero (NeZero.ne n)) (hζ.ne_one hn) hζ.pow_eq_one
  unfold φ at hx
  rw [Coeff.Hom.comp_HH,AddMonoidHom.comp_apply] at hx
  exact ⟨_,hx⟩

omit [LocalAn] in
private lemma cover : etale.Binary (c 0) (c 1) := by
  have h (i) : etale.Chart (c i) := Site.Spatial.chart (chart_open i)
  refine ⟨h 0,h 1,(chart_open 0).mono,(chart_open 1).mono,fun p => ?_⟩
  obtain ⟨i,hi⟩ := (Lyn.facts _).cover p.loc
  have := etale.map_lift (h i) p hi
  rcases show i = 0 ∨ i = 1 by omega with rfl | rfl
  · exact .inl this
  · exact .inr this

omit [Concrete] [LocalAn] [LynFacts] in
private lemma van {M : EtaleTheory.Ab} (h : ∀ x : (T ℂ M).H 1, x = 0)
    (x : (T (An A) M).H 1) : x = 0 := by
  obtain ⟨y,rfl⟩ := (T.pull_qi home 1).2 x
  rw [h y,map_zero]

private lemma vanish {M : EtaleTheory.Ab} (h : ∀ x : (T ℂ M).H 1, x = 0)
    (x : (AT A M).HH etale 1) : x = 0 := by
  have := schemeA
  obtain ⟨y,rfl⟩ := (AT.enter_bijective A M 1).2 x
  rw [show y = 0 from van h y,map_zero]

public theorem ne [IsScheme P.left] (hn : 1 < n)
    (h : ∀ x : (T ℂ (EtaleTheory.Ab.residue n)).H 1, x = 0) :
    ∃ x, cmp P (EtaleTheory.Ab.residue n) 2 x ≠ 0 := by
  obtain ⟨x,hx⟩ := detects_binary (skyMap P (EtaleTheory.Ab.residue n)) cover sq (vanish h) (vanish h)
    (overlap_ne hn)
  exact ⟨x, fun e => hx ((enter_cmp ..).symm.trans (by rw [e]; exact map_zero ((AT P _).enter etale 2)))⟩

public lemma one {M : EtaleTheory.Ab} (h : ∀ x : (T ℂ M).H 1, x = 0)
    (x : (T (An P) M).H 1) : x = 0 := by
  have p := schemeP
  have w := schemeW
  have wc := conn
  have m := cover.coeff sq (AT P M)
  refine (AT.enter_bijective P M 1).1 (Eq.trans ?_ (map_zero _).symm)
  obtain ⟨y,e⟩ := (m.exact_left 0 ((AT P M).enter etale 1 x)).mp ⟨vanish h _,vanish h _⟩
  obtain ⟨v,rfl⟩ := (AT.enter_bijective W M 0).2 y
  change (T (An W) M).H 0 at v
  obtain ⟨c,rfl⟩ := T.unit_surj v
  refine e.symm.trans ((m.exact_right 0 _).mpr ⟨(AT A M).enter etale 0 (T.unit _ _ c),0,?_⟩)
  rw [map_zero, sub_zero]
  exact (AT A M).pullH_enter etale l 0 _

end Sphere

end OAI.AlgebraicGeometry.Langlands.Betti.Nest
