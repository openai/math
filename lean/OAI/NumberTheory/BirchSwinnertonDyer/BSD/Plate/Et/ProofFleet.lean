module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Et.Storm
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Et.Thaw
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.BCoeffs
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.QP.QPFinite

/-!
# Proof of existence of comparisons, and uniqueness

The maps in a fleet are required to come from zigzags of
quasi-isomorphisms and preserve constants. This implies they're
given by flights (the arrows themselves preserve constants).
So they equal our particular construction, by the forced comparison
principle. Thus the choice of fleet doesn't matter.
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory
namespace BSD.Plate.Et

open Theory Cloud

variable {k : Type} [Field k]

namespace Stamp

private lemma lift_unique {D : DG} (d : D.GE 0) {x y} (hx : D.Cycle x) (hy : D.Cycle y)
    (dx : D.Deg 0 x) (dy : D.Deg 0 y)
    (eq : D.cl _ hx = D.cl _ hy) : x = y := by
  rw [DG.cl_eq] at eq
  obtain ⟨z,dz,hz⟩ := eq.lift_deg (dx.sub dy)
  rw [d (by decide) dz, map_zero] at hz
  exact sub_eq_zero.mp hz.symm

variable {A : Type} [AddCommGroup A]
variable {T U : Theory (QP k)} (s : Stamp A T)

lemma deg (P) (a : A) : (T.obj P).Deg 0 (s.app P a) :=
  (s.app P).deg₀ (DG.single_deg _)

lemma cyc (P) (a : A) : (T.obj P).Cycle (s.app P a) :=
  (s.app P).cycle rfl

abbrev cl (P) (a : A) := (T.obj P).cl _ (s.cyc P a)

lemma cl_add (P) (a b : A) : s.cl P (a+b) = s.cl P a + s.cl P b :=
  (DG.cl_congr (map_add (s.app P) _ _)).trans (DG.cl_add ..)

lemma pull_cl {P Q} (f : P ⟶ Q) (a : A) :
    (T.pull f).H (s.cl Q a) = s.cl P a :=
  ((T.pull f).H_cl _ _).trans (DG.cl_congr (s.natural f a))


lemma push {p : Pass T U} (h : p.Natural) (hu : NN U) :
    ∃ t : Stamp A U, ∀ P a, p (.of P) (s.cl P a) = t.cl P a := by
  let z (P) (a) : (U.obj P).H := p (.of P) (s.cl P a)
  have dz (P a) : (U.obj P).H.Deg 0 (z P a) :=
    (p (.of P)).deg₀ ((s.deg P a).cl _)
  choose x cx dx hx using fun P a => (dz P a).exists_cl
  have add (P a b) : x P (a + b) = x P a + x P b := by
    apply lift_unique (hu P) (cx _ _) ((cx P a).add (cx P b))
      (dx _ _) ((dx P a).add (dx P b))
    rw [hx, DG.cl_add (cx P a) (cx P b), hx, hx]
    simp only [z, cl_add, map_add]
  let f (P) : A →+ (U.obj P) := ⟨⟨x P, by simpa using (add P 0 0).symm⟩, add P⟩
  refine ⟨⟨fun P => DG.ofSingle _ _ (f P) (dx P) (cx P), ?_⟩, fun P a => (hx P a).symm⟩
  intro P Q g a
  apply lift_unique (hu P) ((U.pull g).cycle (cx Q a)) (cx P a)
    ((U.pull g).deg₀ (dx Q a)) (dx P a)
  rw [← DG.Hom.H_cl _ _ (cx Q a), hx, hx]
  unfold z
  rw [← s.pull_cl g]
  exact (h (Dia.ofHom g) _).symm


variable {s}

lemma respects {t : Stamp A U} (u : T.Hom U) (hu : NN U)
    (h : ∀ P a, u.pass (.of P) (s.cl P a) = t.cl P a) :
    Respects s t u := by
  intro P a
  apply lift_unique (hu P) ((u.app P).cycle (s.cyc P a)) (t.cyc P a)
    ((u.app P).deg₀ (s.deg P a)) (t.deg P a)
  rw [← DG.Hom.H_cl _ _ (s.cyc P a)]
  exact h P a

lemma link {p} (h : Connect T U p) {t : Stamp A U}
    (e : ∀ P a, p (.of P) (s.cl P a) = t.cl P a) :
    Flight ⟨_,h.ge.1,s⟩ ⟨_,h.ge.2,t⟩ p ∧
    Flight ⟨_,h.ge.2,t⟩ ⟨_,h.ge.1,s⟩ (p.inv h.iso) := by
  induction h with
  | direct u ht hu i =>
    exact ⟨.fwd ⟨_,respects u hu e⟩,.back ⟨_,respects u hu e⟩ i⟩
  | @comp T U V p q h g i j =>
    obtain ⟨r,er⟩ := s.push g.natural g.ge.2
    obtain ⟨a,b⟩ := j er
    have et (P x) : p (.of P) (r.cl P x) = t.cl P x := by
      rw [← er,← Pass.comp_apply,e]
    obtain ⟨c,d⟩ := i et
    refine ⟨c.comp a,?_⟩
    convert b.comp d using 1
    apply Pass.ext
    intro D x
    rw [Pass.inv_eq_iff,Pass.comp_apply,Pass.comp_apply,Pass.apply_inv,Pass.apply_inv]
  | @inv T U p h i ih =>
    have et (P x) : p (.of P) (t.cl P x) = s.cl P x := by rw [← e, Pass.apply_inv]
    obtain ⟨a,b⟩ := ih et
    rw [Pass.inv_inv]
    exact ⟨b,a⟩

end Stamp


lemma flight_of_connect {A : Type} [AddCommGroup A] {X Y : Cloud k A} {p}
    (h : Connect X.T Y.T p)
    (e : ∀ P a, p (.of P) (X.s.cl P a) = Y.s.cl P a) :
    Flight X Y p :=
  (Stamp.link h e).1

lemma snow_cl {A : Type} [AddCommGroup A] (σ : k →+* ℂ) (P) (a : A) :
    (snow A σ).s.cl P a = label (QP.ptFunctor σ) P A a := Sing.cl_cnst _ _

lemma flight_race (b : Race (QP.ptFunctor (R := k)))
    (A : Type) [CommRing A] [Finite A] (σ τ : k →+* ℂ) :
    Flight (snow A σ) (snow A τ) (b.glide A σ τ) := by
  apply flight_of_connect (b.connect A σ τ)
  intro P a
  rw [snow_cl, snow_cl]
  exact b.cnst P A σ τ a

lemma Storm.race_unique (s : Storm k) (b : Race (QP.ptFunctor (R := k))) :
    b = s.race := by
  apply Race.ext
  intro A _ _ σ τ D
  exact congrFun ((s.climate A).forced σ τ (flight_race b A σ τ)) D


lemma Storm.navigation_unique (s : Storm k) (b : Navigation k) :
    b = s.nav := by
  have m : b.race = s.nav.race := s.race_unique b.race
  generalize s.nav = a at *
  cases b; cases a; cases m; rfl

lemma runFleet_unique
    (s : ∀ (k : Type) [Field k] [IsAlgClosed k], Storm k)
    (f : Fleet) : f = runFleet s := by
  have h : f.nav = (runFleet s).nav := by
    funext k _ _
    exact (s k).navigation_unique _
  generalize runFleet s = g at *
  cases f; cases g; cases h; rfl


@[no_expose] def storm (k : Type) [Field k] [IsAlgClosed k] : Storm k where
  test := ClimateFactory.test
  fin D σ A _ _ :=
    have h : (D.pt σ).FiniteType := fun i => (D.X i).finiteType_pt σ
    h.finite_type A
  tamp A _ _ τ := ClimateFactory.tamp τ A

theorem exists_fleet_impl : Nonempty Fleet := ⟨runFleet storm⟩

theorem subsingleton_fleet : Subsingleton Fleet :=
  ⟨fun a b => (runFleet_unique storm a).trans (runFleet_unique storm b).symm⟩

end BSD.Plate.Et

end OAI.NumberTheory.BirchSwinnertonDyer
