module

public import OAI.NumberTheory.Transcendence.Geo.Smooth.NilLift
public import OAI.AlgebraicGeometry.FunctionFieldBSD.SurfaceFlags.Jet
public import OAI.AlgebraicGeometry.FunctionFieldBSD.SurfaceDeformation.Functor

@[expose] public section
noncomputable section

open _root_.AlgebraicGeometry CategoryTheory Limits OAI.NumberTheory.Transcendence

namespace OAI.AlgebraicGeometry.FunctionFieldBSD


namespace Deformation

variable {Z X S T : Scheme.{0}}

open Scheme.Hom

lemma lift_etale {i : Z ⟶ T} [IsClosedImmersion i] [Surjective i]
    {a : Z ⟶ X} {r : T ⟶ S} {f : X ⟶ S} (w : a ≫ f = i ≫ r)
    (et : ∀ z, f.EtaleAt (a z)) :
    ∃! b, i ≫ b = a ∧ b ≫ f = r := by
  let U : X.Opens := ⟨{x | f.EtaleAt x}, isOpen_iff_mem_nhds.mpr fun _ hx => EtaleAt.eventually hx⟩
  have : Etale (U.ι ≫ f) := etale_iff_forall_etaleAt.mpr fun x => (U.ι.etaleAt _).comp x.prop
  obtain ⟨a',e⟩ : ∃ a', a' ≫ U.ι = a := by
    refine ⟨_, IsOpenImmersion.lift_fac _ _ ?_⟩
    rw [U.range_ι]
    exact Set.range_subset_iff.mpr et
  subst a
  rw [Category.assoc] at w
  obtain ⟨b,⟨h,g⟩,u⟩ := Etale.lift_homeo w
  refine ⟨b ≫ U.ι, ⟨by rw [← Category.assoc,h], by rw [Category.assoc,g]⟩, ?_⟩
  rintro c ⟨m,n⟩
  obtain ⟨c',e⟩ : ∃ c', c' ≫ U.ι = c := by
    refine ⟨_, IsOpenImmersion.lift_fac _ _ ?_⟩
    rintro _ ⟨t,rfl⟩
    obtain ⟨z,rfl⟩ := i.surjective t
    rw [← comp_apply,m]
    exact ⟨_,rfl⟩
  subst c
  rw [u c' ⟨(cancel_mono U.ι).mp ((Category.assoc ..).trans m),
    (Category.assoc ..).symm.trans n⟩]

structure Stamp (Z S : Scheme.{0}) where
  X : Scheme.{0}
  i : Z ⟶ X
  L : X.Line
  t : X.Raw
  reg : L.Reg t
  hyp : i.IsHypersurface t
  f : X ⟶ S
  et (z : Z) : f.EtaleAt (i z)

namespace Stamp

variable (A B : Stamp Z S)

abbrev J (n : ℕ) := A.X.thick A.t n
abbrev ι (n : ℕ) := A.X.thickι A.t n

lemma cut (n) : (A.ι n).IsHypersurface (A.t ^ n) := A.reg.thick n

variable {m n : ℕ}

lemma pos (x : A.J n) : 0 < n :=
  Nat.pos_of_ne_zero fun h => (A.cut n).nonunit x (by subst n; rw [pow_zero]; exact isUnit_one)

def point (h : 0 < n) : Z ⟶ A.J n :=
  A.X.cutLift A.i (by rw [map_pow,A.hyp.eq_zero,zero_pow h.ne'])

@[reassoc]
lemma point_ι (h : 0 < n) : A.point h ≫ A.ι n = A.i := A.X.cutLift_ι ..

lemma factor (h : 0 < n) : (A.point h).IsHypersurface ((A.ι n).rawMap A.t) :=
  A.hyp.factor (A.point_ι h)

instance (h : 0 < n) : IsClosedImmersion (A.point h) := (A.factor h).closed

instance (h : 0 < n) : Surjective (A.point h) := by
  constructor
  intro x
  apply ((A.factor h).mem_range_iff x).mpr
  rw [rawMap_apply,isUnit_map_iff]
  exact fun hx => (A.cut n).nonunit x (hx.pow _)

def Across (g : A.J n ⟶ B.X) :=
  (∀ h : 0 < n, A.point h ≫ g = B.i) ∧ g ≫ B.f = A.ι n ≫ A.f

variable (e : A.i ≫ A.f = B.i ≫ B.f)
include e

lemma unique (n : ℕ) : ∃! g : A.J n ⟶ B.X, A.Across B g := by
  by_cases h : 0 < n
  · obtain ⟨g,⟨a,b⟩,u⟩ := lift_etale
      (show _ = A.point h ≫ A.ι n ≫ A.f by rw [A.point_ι_assoc,e]) B.et
    exact ⟨g, ⟨fun _ => a,b⟩, fun g hg => u g ⟨hg.1 h, hg.2⟩⟩
  · have : IsEmpty (A.J n) := ⟨fun x => h (A.pos x)⟩
    exact ⟨isInitialOfIsEmpty.to _, ⟨fun h' => (h h').elim,isInitialOfIsEmpty.hom_ext ..⟩,
      fun _ _ => isInitialOfIsEmpty.hom_ext ..⟩

def Cross (g : A.J n ⟶ B.J n) :=
  (∀ h : 0 < n, A.point h ≫ g = B.point h) ∧ g ≫ B.ι n ≫ B.f = A.ι n ≫ A.f

private lemma cross (n) : ∃ g : A.J n ⟶ B.J n, A.Cross B g := by
  obtain ⟨g,⟨a,b⟩,_⟩ := A.unique B e n
  have zero : g.rawMap (B.t ^ n) = 0 := by
    rw [map_pow]
    funext x
    have h := A.pos x
    obtain ⟨z,rfl⟩ := (A.point h).surjective x
    apply zero_dvd_iff.mp
    rw [Pi.pow_apply]
    have eq : (A.point h).rawMap (g.rawMap B.t) = 0 := by rw [← raw_comp,a,B.hyp.eq_zero]
    have dvd := pow_dvd_pow_of_dvd (((A.factor h).mapOs_zero_iff z _).mp (congrFun eq z)) n
    rwa [← Pi.pow_apply,← map_pow,(A.cut n).eq_zero] at dvd
  obtain ⟨g',rfl⟩ := (B.cut n).lift g zero
  exact ⟨g',fun h => (cancel_mono (B.ι n)).mp (by rw [Category.assoc,a,B.point_ι]),
    (Category.assoc ..).symm.trans b⟩

omit e in
private lemma roundTrip {g : A.J n ⟶ B.J n} {l : B.J n ⟶ A.J n}
    (hg : A.Cross B g) (hl : B.Cross A l) : g ≫ l = 𝟙 _ := by
  apply (cancel_mono (A.ι n)).mp
  rw [Category.id_comp,Category.assoc]
  refine (A.unique A rfl n).unique ⟨fun h => ?_,?_⟩ ⟨A.point_ι,rfl⟩
  · rw [← Category.assoc,hg.1,← Category.assoc,hl.1,A.point_ι]
  · rw [Category.assoc,Category.assoc,hl.2,hg.2]

lemma hyp_across {g : A.J n ⟶ B.X} (hg : A.Across B g) :
    g.IsHypersurface (B.t ^ n) := by
  obtain ⟨u,hu⟩ := A.cross B e n
  obtain ⟨v,hv⟩ := B.cross A e.symm n
  have : IsIso u := ⟨v,A.roundTrip B hu hv,B.roundTrip A hv hu⟩
  have sq : IsPullback u g (B.ι n) (𝟙 _) := by
    refine .of_horiz_isIso ⟨?_⟩
    rw [Category.comp_id]
    exact (A.unique B e n).unique
      ⟨fun h => by rw [← Category.assoc, hu.1, B.point_ι], by rw [Category.assoc,hu.2]⟩ hg
  simpa using (B.cut n).pull sq

lemma shift :
    ∃ g : ∀ n, A.J n ⟶ B.X, (∀ n, g n ≫ B.f = A.ι n ≫ A.f) ∧
      (∀ {n} (h : 0 < n), A.point h ≫ g n = B.i) ∧
      (∀ n, (g n).IsHypersurface (B.t ^ n)) ∧
      ∀ {m n} (h : m ≤ n), A.X.thickIncl A.t h ≫ g n = g m := by
  choose g hg using fun n => (A.unique B e n).exists
  refine ⟨g, fun n => (hg n).2, fun {_} => (hg _).1, fun n => A.hyp_across B e (hg n), ?_⟩
  intro m n h
  have q : A.X.thickIncl A.t h ≫ A.ι n = A.ι m := A.X.cutIncl_ι ..
  refine (A.unique B e m).unique ⟨fun hm => ?_, ?_⟩ (hg m)
  · have hw : A.point hm ≫ A.X.thickIncl A.t h = A.point (hm.trans_le h) := by
      rw [← cancel_mono (A.ι n),Category.assoc,q,A.point_ι,A.point_ι]
    rw [← Category.assoc,hw,(hg n).1]
  · rw [Category.assoc,(hg n).2,← Category.assoc,q]

end Stamp
end Deformation
end OAI.AlgebraicGeometry.FunctionFieldBSD
