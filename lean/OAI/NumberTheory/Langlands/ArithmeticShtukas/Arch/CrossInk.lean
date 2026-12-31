module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Arch.Aperture
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Arch.Ward
import OAI.NumberTheory.Langlands.DG.UnderlyingFunctor

/-!
# Ward API: gauge deputy

For the Wake's booth and the two aperture display slots. The booth
determines our socket: starting map on bell. Given antennas for the
two apertures over the Wake, take gauges on both sides and compare.

Using AntennaLaw the aperture square transmits ink from slot A to
slot O at every level with cert (high). This comparison need not give
literal ink transmission for all levels. And even at high levels it
uses coefficient disagreement in bottom support: any cover chosen by
the certs provides such a coefficient (the zip). This is exactly
the allowance in the Sword argument, so the Gauge bridge works.
-/

public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Arch
open scoped Ac

open DG _root_.CategoryTheory LatticeModifications Emission PIT Supply Filter Galley Brine SSP Probe

variable {K : Ac.{0}} [Tensor K] {S : Store.{0}} {I J : Type} {U : UFrame I} {V : UFrame J}
  [Serre.Available.{0}] {x : Brine K S U} {y : Brine K S V}
  {g : Gate x.W y.W} {z : Bow x} {w : Bow y} {b : U.Branch V}
  {H : Flight z w b g} {F : Face} {L : Layout S}
  {A : Dock z F L} {B : Dock w F L} {η : Enh A.D B.D} (W : Wake H A B η)

private def square {A B C D : DGCat.{0}} {f : Enh A B} {g : Enh B D}
    {f' : Enh A C} {g' : Enh C D}
    (i : g.comp f ≅ g'.comp f') : f.h ⋙ g.h ≅ f'.h ⋙ g'.h :=
  NatIso.ofComponents ((underlyingIso i).app) (by
    intro _ _ h
    simp only [Functor.comp_map, ← DGCat.Obj.comp_h_map]
    exact (underlyingIso i).hom.naturality h)

omit [Serre.Available] in
private lemma square_test {A B C : DGCat.{0}} {K : DG.Shape} {E : DGCat.{0}}
    {f : Enh A B} {g : Enh B (K.diag E)} {f' : Enh A C} {g' : Enh C (K.diag E)}
    (i : g.comp f ≅ g'.comp f') (X : A.Obj) (k : K.Obj) :
    (vert E k).h.map ((square i).app X).hom = atV (atV i.hom X) k := rfl


omit [Serre.Available] in
private lemma chop {A B C : DGCat.{0}} {K : DG.Shape} {E : DGCat.{0}}
    {f : Enh A B} {g : Enh B (K.diag E)} {f' : Enh A C} {g' : Enh C (K.diag E)}
    (i : g.comp f ≅ g'.comp f') (X : A.Obj) (k : K.Obj)
    {Y : C.Obj} (e : f'.h.obj X ≅ Y) {w} (he : e.hom = w)
    {D R R' : E.Obj}
    {cmp : D ⟶ R} {step : R ⟶ R'} {dye : D ⟶ R'}
    {l : R ⟶ (vert E k).h.obj (g.h.obj (f.h.obj X))}
    {l' : R' ⟶ (vert E k).h.obj (g'.h.obj Y)}
    (shade : cmp ≫ step = dye)
    (ink : l ≫ atV (atV i.hom X) k ≫ (vert E k).h.map (g'.h.map w) = step ≫ l') :
    dye ≫ l' = (cmp ≫ l ≫ 𝟙 _) ≫
      (vert E k).h.map ((square i).app X ≪≫ g'.h.mapIso e).hom := by
  rw [← shade, Category.assoc, ← ink, Category.comp_id, Category.assoc,
    Iso.trans_hom,Functor.mapIso_hom,he]
  have right := (vert E k).h.map_comp (((square i).app X).hom :
      g.h.obj (f.h.obj X) ⟶ g'.h.obj (f'.h.obj X)) (g'.h.map w)
  exact congrArg (fun t => cmp ≫ l ≫ t)
    ((congrArg (· ≫ _) (square_test i X k).symm).trans right.symm)

variable [Db.Law] {σ : Type} [Fintype σ] {d : σ → ℕ}
  {a : Aperture z F d} {o : Aperture w F d} {r : Antenna H a o} {m : S.Move}
  {e : η.h.obj (bell A) ≅ bell B}

theorem wake_bridge [CertLaw] (h : r.Ready W m)
    (c : Cover g (tUnit _) (tUnit _)) (he : e.hom = W.start ∅ c)
    (ha : a.Inked A m) (ho : o.Inked B m) :
    Gauge.Bridge g (gauge ha) (gauge ho) η e := by
  refine ⟨g.pour,g.shade,square h.fits.iso,?_⟩
  have high : ∀ᶠ i in atTop, a.Sees (∅ : z.Y F L) (bundle d i) := ha.opens.high ∅
  intro
  filter_upwards [high] with i hi
  obtain ⟨k, cert⟩ := r.exists_cert W ha.opens ho.opens hi
  refine ⟨(c.zip k).hom, (c.zip k).free, ?_⟩
  exact chop h.fits.iso (bell A) (corner d i) e he (c.zip k).shade_step (h.ink ∅ c hi cert)

private theorem lock [PricingAPI] [SwordAPI] [CertLaw] [AntennaLaw] [InkLaw]
    [Rollout.Tools] [S.Pulls] [U.CI] [V.CI]
    (r : Antenna H a o) (ha : a.Opens A) (ho : o.Opens B) : Locks W := by
  intro _ _ _ _ _ _ he ch ht m hm core q
  have bay : Bay L m := hm.le
  have tuning := r.tune W ha ho bay
  have mo := ho.inked W.right.ready bay
  have bridge := wake_bridge W tuning (.unit _) he (ha.inked W.left.ready bay) mo
  exact Gauge.equalizes g bridge (gauge_live mo hm) ch (gauge_range mo ht) core q

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Arch

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Arch
open LatticeModifications Emission PIT Galley SSP Probe DG

theorem wardAPI [Db.Law] [PricingAPI] [SwordAPI] [CertLaw] [AntennaLaw] [InkLaw]
    [Rollout.Tools] : WardAPI :=
  ⟨fun W r => lock W r⟩

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Arch
