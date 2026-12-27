module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Reverb.Axis
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Strict.Plumb.Galois
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.StrictLamp
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.LRep
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Raw.Finite


@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

namespace BSD.P4.Reverb

open _root_.CategoryTheory CategoryTheory Common SharedCat _root_.HomologicalComplex HomologicalComplex _root_.CochainComplex CochainComplex

section

variable {R : Type} [CommRing R]

abbrev vector {A : ModuleCat.{0} R} (x : A) : ModuleCat.of R R ⟶ A :=
  ModuleCat.ofHom (LinearMap.toSpanSingleton R A x)

lemma vector_one {A : ModuleCat.{0} R} (x : A) : vector x (1:R) = x := one_smul R x

variable {K : CochainComplex (ModuleCat.{0} R) ℤ} {i : ℤ}

lemma vector_cycle {x : K.X i} (hx : K.d i (i+1) x = 0) : vector x ≫ K.d i (i+1) = 0 :=
  ModuleCat.hom_ext (LinearMap.ext_ring (show K.d _ _ (vector x (1:R)) = 0 by rw [vector_one, hx]))

lemma clsHom_vector (x : K.X i) (hx : K.d i (i+1) x = 0) :
    K.clsHom i (vector x) (vector_cycle hx) = vector (K.cls i x hx) := by
  refine ModuleCat.hom_ext (LinearMap.ext_ring ?_)
  refine Eq.trans ?_ (vector_one _).symm
  rw [clsHom_apply]
  exact cls_congr _ _ (vector_one x)

end

def zlift {A : ModuleCat.{0} ℤ} {n : ℕ} (x : A) (h : n • x = 0) :
    ModuleCat.of ℤ (ZMod n) ⟶ A :=
  let f : ℤ →+ A := ⟨⟨fun k => k • x, zero_zsmul x⟩, fun _ _ => add_zsmul x _ _⟩
  let g := ZMod.lift n ⟨f, (natCast_zsmul x n).trans h⟩
  ModuleCat.ofHom
    { toAddHom := g.toAddHom
      map_smul' := fun k y =>
        @map_intCast_smul _ _ _ _ _ _ _ g ℤ ℤ _ _ _ A.isModule k y }

lemma zlift_one {A : ModuleCat.{0} ℤ} {n : ℕ} (x : A) (h : n • x = 0) :
    zlift x h (1 : ZMod n) = x := by
  rw [← Int.cast_one]
  refine Eq.trans ?_ (one_zsmul x)
  unfold zlift
  let f : ℤ →+ A := ⟨⟨fun k => k • x, zero_zsmul x⟩, fun _ _ => add_zsmul x _ _⟩
  exact ZMod.lift_castAddHom n ⟨f, (natCast_zsmul x n).trans h⟩ 1

lemma cyc_ext {A : ModuleCat.{0} ℤ} {n : ℕ}
    {f g : ModuleCat.of ℤ (ZMod n) ⟶ A}
    (h : f (1 : ZMod n) = g (1 : ZMod n)) : f = g :=
  ModuleCat.hom_ext (LinearMap.ext fun x => by
    obtain ⟨k, rfl⟩ := ZMod.intCast_surjective x
    rw [← zsmul_one, map_zsmul, map_zsmul]
    exact congrArg (k • ·) h)

variable {p : Nat.Primes}

lemma zp_ext {A : ModuleCat.{0} ℤ} {n : ℕ} (ha : ∀ x : A, p.val ^ n • x = 0)
    {f g : ModuleCat.of ℤ ℤ_[p] ⟶ A}
    (h : f (1 : ℤ_[p]) = g (1 : ℤ_[p])) : f = g :=
  ModuleCat.hom_ext (LinearMap.ext fun x => by
    obtain ⟨t,ht⟩ := Ideal.mem_span_singleton.mp (PadicInt.appr_spec n x)
    have e : x = p.val ^ n • t + (PadicInt.appr x n) • (1 : ℤ_[p]) := by
      simpa [nsmul_eq_mul] using sub_eq_iff_eq_add.mp ht
    rw [e, map_add, map_add, map_nsmul, map_nsmul, map_nsmul, map_nsmul, ha, ha]
    exact congrArg (fun y => 0 + PadicInt.appr x n • y) h)

variable {H G : Type} [Group H] [Group G] [TopologicalSpace H] [TopologicalSpace G]
variable (M : CRep ℤ_[p] H) (ι : H →ₜ* G)
variable {i : ℕ} (z : M.Amb ι i)

section
variable [IsTopologicalGroup H]

abbrev resAmb : M.cochains.X i := (M.ambientRes ι).f i z

lemma resAmb_cycle (hz : (M.ambient ι).d i (i+1) z = 0) :
    M.cochains.d i (i+1) (resAmb M ι z) = 0 := by
  rw [resAmb, ← ModuleCat.comp_apply, HomologicalComplex.Hom.comm, ModuleCat.comp_apply,
    hz, map_zero]

end

variable [IsModuleTopology ℤ_[p] M]

/-- Cochain reduced to precision n, viewed as a morphism out of the cyclic module. -/
def redAmb (n : ℕ) :
    ModuleCat.of ℤ (ZMod (p.val ^ n)) ⟶ ((M.modPow n).ab.ambient ι).X i :=
  zlift (((M.toModPow n).ab.ambient ι).f i z)
    (Subtype.ext (ContinuousMap.ext fun _ => ModPow.nsmul_eq_zero _))

lemma redAmb_one (n : ℕ) : redAmb M ι z n (1 : ZMod (p.val ^ n)) =
    (((M.toModPow n).ab.ambient ι).f i z) :=
  zlift_one _ _

lemma redAmb_cycle (hz : (M.ambient ι).d i (i+1) z = 0) (n : ℕ) :
    redAmb M ι z n ≫ ((M.modPow n).ab.ambient ι).d i (i+1) = 0 := by
  have hz' : (M.ab.ambient ι).d i ↑(i+1) z = 0 := by
    erw [CRep.ambient_d]
    erw [CRep.ambient_d] at hz
    exact hz
  refine cyc_ext ?_
  erw [ModuleCat.comp_apply, redAmb_one, ← ModuleCat.comp_apply,
    HomologicalComplex.Hom.comm, ModuleCat.comp_apply, hz', map_zero]

lemma redAmb_one_apply (n : ℕ) (x : Fin (i+1) → G) :
    (show (M.modPow n).ab.Amb ι i from redAmb M ι z n (1 : ZMod (p.val ^ n))).1 x =
      M.toModPow n (z.1 x) := by
  erw [redAmb_one]
  rfl

end BSD.P4.Reverb

namespace BSD.P4.Reverb

open _root_.CategoryTheory CategoryTheory Limits Opposite Strict Plumb Common _root_.HomologicalComplex HomologicalComplex _root_.CochainComplex CochainComplex
open P3.Raw (FRep)

section

variable {p : Nat.Primes} {G : Type} [Group G] [TopologicalSpace G]
variable (M : CRep ℤ_[p] G) [IsModuleTopology ℤ_[p] M] [Module.Finite ℤ_[p] M]

abbrev reduced (n : ℕ) : FRep G := FRep.of (M.modPow n).ab

abbrev descend {n m : ℕ} (u : op n ⟶ op m) : reduced M n ⟶ reduced M m :=
  ⟨(M.modPowDesc (leOfHom u.unop)).ab⟩

variable {M} {N : CRep ℤ_[p] G} [IsModuleTopology ℤ_[p] N] [Module.Finite ℤ_[p] N]

abbrev reducedMap (f : M ⟶ N) (n : ℕ) : reduced M n ⟶ reduced N n :=
  ⟨(f.modPow n).ab⟩

end

variable {A D : Type*} [Category* A] [Category* D] [Abelian A] [Abelian D]
variable (S : Finset Nat.Primes)
variable (W : ModuleCat.{0} ℤ ⥤ A) (y : A ⥤ D) [W.Additive] [y.Additive]
variable [HasLimitsOfShape ℕᵒᵖ D]

/-- Formal complexes for the rational atlas. -/
structure Signal where
  score (M : FRep (GalS ℚ S)) : Score S D
  map {M N} (f : M ⟶ N) : (score M).Map (score N)
  evalG (M) :
    ((W ⋙ y).mapHomologicalComplex _).obj ((ambient S ℤ (Ref.canon ℚ)).obj M.obj).G ⟶
      limit (score M).G
  evalB (M) :
    ((W ⋙ y).mapHomologicalComplex _).obj ((ambient S ℤ (Ref.canon ℚ)).obj M.obj).B ⟶
      limit (score M).B
  evalL (M) (q : S) :
    ((W ⋙ y).mapHomologicalComplex _).obj (((ambient S ℤ (Ref.canon ℚ)).obj M.obj).L q) ⟶
      limit ((score M).L q)

variable {W y S}

structure Track (σ : Signal S W y) (p : Nat.Primes) where
  M : CRep ℤ_[p] (GalS ℚ S)
  [topology : IsModuleTopology ℤ_[p] M]
  [fg : Module.Finite ℤ_[p] M]
  [tf : Module.IsTorsionFree ℤ_[p] M]
  Y : ℕᵒᵖ ⥤ Plumb S A
  t : Cone Y
  conv : PlumbConverges t
  axes (n : ℕ) : Axes y (σ.score (reduced M n)) (Y.obj (op n))
  squares {n m} (u : op n ⟶ op m) :
    (axes n).Square (axes m) (σ.map (descend M u)) (Y.map u)

attribute [instance] Track.topology Track.fg Track.tf

section
variable {p : Nat.Primes} {σ : Signal S W y} (T : Track σ p)

abbrev Track.eG (n : ℕ) :
    ((W ⋙ y).mapHomologicalComplex _).obj (T.M.modPow n).ab.homogeneous ⟶
      (y.mapHomologicalComplex _).obj (T.Y.obj (op n)).G :=
  σ.evalG (reduced T.M n) ≫ (T.axes n).G.hom
abbrev Track.eB (n : ℕ) :
    ((W ⋙ y).mapHomologicalComplex _).obj
      (((T.M.loc (Ref.canon ℚ) (SPlace.arch S)).modPow n).ab.ambient ((Ref.canon ℚ).loc (SPlace.arch S))) ⟶
      (y.mapHomologicalComplex _).obj (T.Y.obj (op n)).B :=
  σ.evalB (reduced T.M n) ≫ (T.axes n).B.hom
abbrev Track.eL (q : S) (n : ℕ) :
    ((W ⋙ y).mapHomologicalComplex _).obj
      (((T.M.loc (Ref.canon ℚ) (SPlace.rat q q.prop)).modPow n).ab.ambient
        ((Ref.canon ℚ).loc (SPlace.rat q q.prop))) ⟶
      (y.mapHomologicalComplex _).obj ((T.Y.obj (op n)).L q) :=
  σ.evalL (reduced T.M n) q ≫ ((T.axes n).L q).hom

end


/-- Extension of an exact procedure on finitely generated modules. -/
structure Extend {R : Type} [CommRing R] (T : ModuleCat.{0} R ⥤ A) where
  U : ModuleCat.{0} R ⥤ A
  [add : U.Additive]
  [left : PreservesFiniteLimits U]
  [right : PreservesFiniteColimits U]
  ρ : U ⟶ T
  iso (M : ModuleCat R) [Module.Finite R M] : IsIso (ρ.app M)
  ext {M : ModuleCat R} {Z : A} {f g : U.obj M ⟶ Z} :
    (∀ x : M, U.map (vector x) ≫ f = U.map (vector x) ≫ g) → f = g

attribute [instance] Extend.add Extend.left Extend.right Extend.iso

/-- The comparison range at an arrow of complexes. -/
structure Reaches {X Y : CochainComplex A ℤ} (f : X ⟶ Y) (full : Prop) : Prop where
  iso (i) : i ≤ 1 → QuasiIsoAt f i
  two : Mono (homologyMap f 2)
  quasi : full → QuasiIso f

/-- Comparison ranges at an arrow of localization diagrams. -/
structure Levels {X Y : Plumb S A} (f : X ⟶ Y) (p : Nat.Primes) : Prop where
  compact : QuasiIso f.C
  B : Reaches f.B False
  L (q : S) : Reaches (f.L q) (q.val ≠ p)

variable [HasCountableLimits A]

/-- Exact amplification. -/
abbrev Spread (p : Nat.Primes) (W : ModuleCat.{0} ℤ ⥤ A) := Extend (amp p W)

variable {p : Nat.Primes}

def Spread.root (u : Spread p W) : lamp p W ≅ u.U.obj (amp.rootUnit p) :=
  lampAmp p W ≪≫ (asIso (u.ρ.app (amp.rootUnit p))).symm

omit [W.Additive] in
@[reassoc]
lemma Spread.root_hom_app (u : Spread p W) :
    u.root.hom ≫ u.ρ.app (amp.rootUnit p) = (lampAmp p W).hom := by
  simp [Spread.root]

/-- The point formula as chain maps projected to each precision. -/
def Point (u : Spread p W)
    {H G : Type} [Group H] [Group G] [TopologicalSpace H] [TopologicalSpace G]
    (M : CRep ℤ_[p] H) [IsModuleTopology ℤ_[p] M] (ι : H →ₜ* G)
    {Y : ℕᵒᵖ ⥤ CochainComplex A ℤ} (t : Cone Y)
    (f : (u.U.mapHomologicalComplex _).obj (M.ambient ι) ⟶ t.pt)
    (eval : ∀ n, ((W ⋙ y).mapHomologicalComplex _).obj ((M.modPow n).ab.ambient ι) ⟶
      (y.mapHomologicalComplex _).obj (Y.obj (op n))) : Prop :=
  ∀ {i : ℕ} (z : (M.ambient ι).X i) (n : ℕ),
    y.map ((u.root.hom ≫ u.U.map (vector z) ≫ f.f i) ≫ (t.π.app (op n)).f i) =
      y.map (lamp.π p W n) ≫ (W ⋙ y).map (redAmb M ι z n) ≫ (eval n).f i

/-- Compatible integral comparisons for all actual presentations. Left leg
of the zigzag is ambient restriction; here we give the right leg. -/
structure Pact (σ : Signal S W y) (u : Spread p W) where
  ev (T : Track σ p) :
    (Plumb.map u.U).obj ((ambient S _ (Ref.canon ℚ)).obj T.M) ⟶ T.t.pt
  natural {T T' : Track σ p}
    (f : T.M ⟶ T'.M) (d : T.t.pt ⟶ T'.t.pt)
    (g : ∀ n, T.Y.obj (op n) ⟶ T'.Y.obj (op n))
    (hd : ∀ n, d ≫ T'.t.π.app (op n) = T.t.π.app (op n) ≫ g n)
    (hg : ∀ n, (T.axes n).Square (T'.axes n) (σ.map (reducedMap f n)) (g n)) :
    (Plumb.map u.U).map ((ambient S _ (Ref.canon ℚ)).map f) ≫ ev T' = ev T ≫ d
  levels (T : Track σ p) : Levels (ev T) p
  point_G (T : Track σ p) :
    Point u T.M (ContinuousMonoidHom.id _) ((port A .G).mapCone T.t) (ev T).G T.eG
  point_B (T : Track σ p) :
    Point u (T.M.loc (Ref.canon ℚ) (SPlace.arch S)) ((Ref.canon ℚ).loc (SPlace.arch S))
      ((port A .B).mapCone T.t) (ev T).B T.eB
  point_L (T : Track σ p) (q : S) :
    Point u (T.M.loc (Ref.canon ℚ) (SPlace.rat q q.prop))
      ((Ref.canon ℚ).loc (SPlace.rat q q.prop))
      ((port A (.L q)).mapCone T.t) ((ev T).L q) (T.eL q)

end BSD.P4.Reverb

end OAI.NumberTheory.BirchSwinnertonDyer
