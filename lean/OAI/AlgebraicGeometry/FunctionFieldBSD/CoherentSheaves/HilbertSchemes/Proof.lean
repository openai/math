module

public import OAI.AlgebraicGeometry.FunctionFieldBSD.InfinitesimalLifting.Hilbert
import OAI.AlgebraicGeometry.FunctionFieldBSD.CoherentSheaves.HilbertSchemes.Origin
import OAI.AlgebraicGeometry.FunctionFieldBSD.CoherentSheaves.HilbertSchemes.Closure


noncomputable section

open _root_.AlgebraicGeometry CategoryTheory

namespace OAI.AlgebraicGeometry.FunctionFieldBSD.Lift
namespace HilbertProof.Chart

variable {R A B k S : Type} [CommRing R] [CommRing A] [CommRing B] [Field k] [CommRing S]
  {X : SchFT S} {Y : SchFT R} {p : R →+* S} {i : X.X ⟶ Y.X} {d : Chart Y}

def Good (d : Chart Y) (x : d.P →+* A) : Prop :=
  ∀ ⦃U : SchFT A⦄ (j : U.X ⟶ Y.X), d.Cut x j → Flat U.π

lemma stable [IsProjective Y.π] {x : d.P →+* A}
    (g : d.Good x) (a : A →+* B) : d.Good (a.comp x) := by
  intro Z j cut
  obtain ⟨U,j',cut'⟩ := d.exists_cut x
  obtain ⟨e,-⟩ := cut'.cart cut a rfl
  exact MorphismProperty.of_isPullback (P := @Flat) e.pb (g j' cut')

def Test (d : Chart Y) (i : X.X ⟶ Y.X) (x : d.P →+* B) (r : B →+* k) (a : S →+* k) : Prop :=
  ∃ (W : SchFT B) (_ : IsProper W.π) (_ : Flat W.π) (j : W.X ⟶ Y.X)
    (Z : SchFT k) (g : SFT.Cart (Sp.map a) Z X) (h : SFT.Cart (Sp.map r) Z W),
    g.hom ≫ i = h.hom ≫ j ∧ d.Sat x W.π j

lemma step [IsProjective Y.π] [Flat X.π] [IsNoetherianRing S]
    {v : d.P →+* S} (cutX : d.Cut v i) (bas : d.Based i)
    (h : Unobstructed (v.comp d.f) i)
    [IsLocalRing B] [IsArtinianRing B] [IsLocalRing A] [IsArtinianRing A]
    (s : Step B A k) (x : d.P →+* A) (good : d.Good x)
    (a : S →+* k) (ea : s.r.comp x = a.comp v)
    (b : R →+* B) (eb : s.q.comp b = x.comp d.f) :
    ∃ y : d.P →+* B, s.q.comp y = x ∧ y.comp d.f = b ∧ d.Test i y s.ρ a := by
  -- Pick a flat embedding cut out by x.
  let Y' := Y.baseChange (Sp.map b)
  let g : SFT.Cart (Sp.map b) Y' Y := Y.cart _
  let w := Y'.cart (Sp.map s.q)
  have : IsClosedImmersion w.hom :=
    MorphismProperty.of_isPullback (P := @IsClosedImmersion) w.pb.flip inferInstance
  have wc : Sp.map s.q ≫ Sp.map b = Sp.map (x.comp d.f) := by
    rw [← Sp.map_comp, eb]
  obtain ⟨U,e,cl,cut⟩ := d.exists_cut_embedded x ((w.comp g).cast wc)
  let j := e.hom ≫ w.hom
  have : IsClosedImmersion j := by unfold j; infer_instance
  change d.Cut x (e.hom ≫ w.hom ≫ g.hom) at cut
  rw [← Category.assoc] at cut
  change d.Cut x (j ≫ g.hom) at cut
  have := good _ cut
  obtain ⟨Z,t,cutZ⟩ := d.exists_cut (a.comp v)
  obtain ⟨z,ez⟩ := cut.cart cutZ s.r ea
  obtain ⟨f,ef⟩ := cutX.cart cutZ a rfl
  have eρ : s.ρ.comp b = a.comp (v.comp d.f) := by
    rw [Step.ρ, RingHom.comp_assoc, eb, ← RingHom.comp_assoc, ea, RingHom.comp_assoc]
  have jw : j ≫ Y'.π = U.π ≫ Sp.map s.q := by
    unfold j
    rw [Category.assoc, w.over, ← Category.assoc, e.over]

  -- Lift the embedding.
  obtain ⟨W,j',c,ec,cl',flat⟩ := h s b a eρ g j jw z f (ez.trans ef.symm)
  have := cutX.proj
  have := IsProjective.isProper X.π
  have := cut.proj
  have := IsProjective.isProper U.π
  have := IsProjective.isProper Y.π
  have : IsProper Y'.π :=
    MorphismProperty.of_isPullback (P := @IsProper) g.pb inferInstance
  have : IsProper W.π := by rw [← j'.over]; infer_instance
  have sq : (j'.hom ≫ g.hom) ≫ Y.π = W.π ≫ Sp.map b := by
    rw [Category.assoc, g.over, ← Category.assoc, j'.over]
  let z' : SFT.Cart (Sp.map s.ρ) Z W :=
    (z.comp c).cast (by rw [← Sp.map_comp]; rfl)
  have comm : f.hom ≫ i = z'.hom ≫ j'.hom ≫ g.hom := by
    rw [ef, ← ez, ← ec]
    change _ = (z.hom ≫ c.hom) ≫ _
    simp only [Category.assoc]

  -- Read coefficients via lifted basis.
  have basedW : d.Based (j'.hom ≫ g.hom) :=
    based_deform (t := d.t) cutX.sat.sq bas sq s.ρ_surj f z' comm
  have basedU : d.Based (j ≫ g.hom) :=
    based_deform (t := d.t) cutX.sat.sq bas cut.sat.sq s.residue f z
      (ef.trans ez.symm)
  obtain ⟨y,⟨yf,sat⟩,-⟩ := d.unique_solution sq basedW
  refine ⟨y, ?_, yf, W, inferInstance, flat, j'.hom ≫ g.hom, Z, f, z', comm, sat⟩
  -- Coefficients reduce by uniqueness.
  refine (d.unique_solution cut.sat.sq basedU).unique ⟨?_,?_⟩ ⟨rfl,cut.sat⟩
  · rw [RingHom.comp_assoc, yf, eb]
  · have h' := sat.pre c.hom
    rw [← Category.assoc, ec, c.over] at h'
    exact (d.sat_move rfl _ _).mp h'

def problem [IsProjective Y.π] [Flat X.π] [IsDomain S] [IsPrincipalIdealRing S]
    {v : d.P →+* S} (cutX : d.Cut v i) (bas : d.Based i)
    (h : Unobstructed (v.comp d.f) i) :
    ClosureProblem d.f v where
  good := d.Good
  stable := stable
  test := d.Test i
  lift := step cutX bas h
  detect := by
    intro T _ _ x r er surj jac sep U j cut
    have := cut.proj
    obtain ⟨c,ec⟩ := cut.cart cutX r er
    apply flat_detect surj jac c
    intro z rz test
    apply sep z rz
    intro B k _ _ _ _ ρ a u surj' eρ tst
    obtain ⟨W,pr,flat,k',Z,g,f,comm,sat⟩ := tst
    obtain ⟨l,el,wl⟩ := cut.fac ((d.sat_move rfl _ _).mpr sat)
    refine test u l wl surj' g f (cut.ext ?_ ?_)
    · rw [Category.assoc, ec, comm, Category.assoc, el]
    · rw [Category.assoc, c.over, ← Category.assoc, g.over, Category.assoc,
        Category.assoc, wl, ← Category.assoc f.hom, f.over, Category.assoc,
        ← Sp.map_comp, ← Sp.map_comp, eρ]

lemma lift [IsProjective Y.π] [Flat X.π] [IsClosedImmersion i]
    [IsNoetherianRing R] [IsDomain S] [IsPrincipalIdealRing S]
    (hp : Hensel p) (sq : i ≫ Y.π = X.π ≫ Sp.map p)
    (h : Unobstructed p i) : Liftable p i := by
  obtain ⟨d,v,ev,cutX,bas⟩ := exists_chart hp.surj sq
  subst p
  obtain ⟨x,xf,xv,good⟩ := (problem cutX bas h).solution hp d.finiteType
  obtain ⟨U,j,cl,cut⟩ := d.exists_cut_embedded x
    ((SFT.Cart.id Y).cast (by rw [xf, Sp.map_id]))
  change d.Cut x (j.hom ≫ 𝟙 _) at cut
  rw [Category.comp_id] at cut
  obtain ⟨c,ec⟩ := cut.cart cutX _ xv
  exact ⟨U,j,c,ec,cl,good j.hom cut⟩

end HilbertProof.Chart

public instance : Hilbert where
  liftable hp _ _ _ _ _ _ _ sq h := HilbertProof.Chart.lift hp sq h

end OAI.AlgebraicGeometry.FunctionFieldBSD.Lift
