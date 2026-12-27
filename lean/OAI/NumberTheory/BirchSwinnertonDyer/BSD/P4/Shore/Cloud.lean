module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Shore.Fog
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Shore.Breeze
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Depth.Bill

/-!
# A transition between arithmetic and analysis
-/
@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Shore

open _root_.CategoryTheory CategoryTheory P2 Log _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound Wide Depth

variable {R : Realization}

open P3.Vol



abbrev Cloud (R : Realization) := MixedCat (Ban ℝ R.sat)

@[instance_reducible]
def veil (R : Realization) : Fog R ⥤ Cloud R where
  obj X := (X.seq.map (realΛ R).obj).mixed
  map f := ⟨f.mat.map (realΛ R), (R.W.visibleΛ.mixedFunctor.map f).good⟩
  map_id X := R.W.visibleΛ.mixedFunctor.map_id X
  map_comp f g := R.W.visibleΛ.mixedFunctor.map_comp f g

instance (R : Realization) : (veil R).Additive :=
  inferInstanceAs R.W.visibleΛ.mixedFunctor.Additive

@[instance_reducible]
def low (R : Realization) : Raw R.W.Λ ⥤ Cloud R where
  obj X := (veil R).obj ((cabin R).obj X)
  map f := (veil R).map ((cabin R).map f)
  map_id X := (cabin R ⋙ veil R).map_id X
  map_comp f g := (cabin R ⋙ veil R).map_comp f g

instance (R : Realization) : (low R).Additive :=
  inferInstanceAs (cabin R ⋙ veil R).Additive

@[instance_reducible]
def cirrusAt (R : Realization) {r} (h : r ≤ Regime.H) : RCat R.W.tameA r ⥤ Cloud R where
  obj X := (veil R).obj ((fogAt R h).obj X)
  map f := (veil R).map ((fogAt R h).map f)
  map_id X := (fogAt R h ⋙ veil R).map_id X
  map_comp f g := (fogAt R h ⋙ veil R).map_comp f g

instance (R : Realization) {r} (h : r ≤ Regime.H) : (cirrusAt R h).Additive :=
  inferInstanceAs (fogAt R h ⋙ veil R).Additive

abbrev cirrus (R : Realization) := cirrusAt R (Regime.L_le _)
abbrev haze (R : Realization) := cirrusAt R le_rfl

theorem veil_fog {X Y : RCat R.W.tameA .L} (f : X ⟶ Y) :
    (veil R).map ((fog R).map f) = (cirrus R).map f := rfl

theorem veil_cabin {X Y : Raw R.W.Λ} (f : X ⟶ Y) :
    (veil R).map ((cabin R).map f) = (low R).map f := rfl

theorem cirrus_core {X Y : Raw R.W.A} (f : X ⟶ Y) :
    (cirrus R).map ((RCat.core R.W.tameA .L).map f) = (low R).map (R.W.extend.map f) := rfl

theorem veil_ιCore (X : Fog R) (x : X.ι) :
    (veil R).map (X.ιCore x) = (MActs.ιCore ((veil R).obj X).seq x).arrow :=
  viaMixed (DSeq.Hom.map_ιCore ..)

theorem veil_ιCore_ext {X : Fog R} {D : Cloud R} {f g : (veil R).obj X ⟶ D}
    (e : ∀ x, (veil R).map (X.ιCore x) ≫ f = (veil R).map (X.ιCore x) ≫ g) : f = g :=
  MixedCat.ιCore_ext fun x => by simpa only [veil_ιCore] using! e x

theorem cirrus_ιCore_ext {X : RCat R.W.tameA .L} {D : Cloud R} {f g : (cirrus R).obj X ⟶ D}
    (e : ∀ x, (cirrus R).map (X.ιCore x) ≫ f = (cirrus R).map (X.ιCore x) ≫ g) : f = g :=
  veil_ιCore_ext (X:=(fog R).obj X) fun x => by rw [← fog_ιCore]; exact e x


open MixedCat

variable {r : Regime} {m n : ℤ}

theorem veil_forward {X Y : Fog R} {f : X ⟶ Y} (h : f.mat.Allows m n) :
    Forward m n ((veil R).map f) := fun _ _ => (h.map (realΛ R)).eq_zero

theorem cirrus_forward {X Y : RCat R.W.tameA r} (p : r ≤ Regime.H)
    {f : X ⟶ Y} (h : f.mat.Allows m n) :
    Forward m n ((cirrusAt R p).map f) := fun _ _ => (h.map (realA R)).eq_zero

theorem cirrus_mask (p : r ≤ Regime.H) (X : RCat R.W.tameA r) (q : X.ι → Prop) :
    (cirrusAt R p).map (X.mask q) = ((cirrusAt R p).obj X).cutMask q :=
  viaMixed (DSeq.Hom.map_mask (realA R) ..)

variable {I : Type} {u : I → ℝ}

theorem veil_bill {X Y : I → Fog R} {f : ∀ i, X i ⟶ Y i}
    (h : RWt R.W.tameΛ .H u (fun _ => Depth.Label.basic) (fun i => (f i).mat)) :
    Bill u 1 fun i => (veil R).map (f i) :=
  Bill.one.mpr (R.W.visibleΛ.mixed (.const ..) h)


theorem cirrus_billAt (p : r ≤ Regime.H)
    {X Y : I → RCat R.W.tameA r} {f : ∀ i, X i ⟶ Y i}
    (h : RWt R.W.tameA r u (fun _ => Depth.Label.basic) (fun i => (f i).mat)) :
    Bill u 1 fun i => (cirrusAt R p).map (f i) :=
  Bill.one.mpr (R.W.visibleA.mixed (.const ..) (h.relax p))

theorem cirrus_bill {X Y : I → RCat R.W.tameA .L} {f : ∀ i, X i ⟶ Y i}
    (h : RWt R.W.tameA .L u (fun _ => Depth.Label.basic) (fun i => (f i).mat)) :
    Bill u 1 fun i => (cirrus R).map (f i) :=
  cirrus_billAt _ h

private lemma core_bill {X Y : I → Ban ℝ R.sat} {f : ∀ i, X i ⟶ Y i}
    (h : (tameSys _).GoodMap u f) :
    MixedWt u (fun _ => Depth.Label.basic) 0 fun i => (DSeq.coreMap (f i)).mat :=
  (DSeq.Tame.coreMap trivial trivial h).mixed_drop (.const ..) (fun _ => DSeq.coreMap_drop _)

theorem low_bill {X Y : I → Raw R.W.Λ} {f : ∀ i, X i ⟶ Y i}
    (h : R.W.tameΛ.GoodMap u f) :
    Bill u 1 fun i => (low R).map (f i) :=
  Bill.one.mpr (core_bill (R:=R) (R.W.preservesArchΛ.map_all h))


theorem low_A_bill {X Y : I → Raw R.W.A} {f : ∀ i, X i ⟶ Y i}
    (h : R.W.tameA.GoodMap u f) :
    Bill u 1 fun i => (low R).map (R.W.extend.map (f i)) :=
  Bill.one.mpr (core_bill (R:=R) (R.W.preservesArchA.map_all h))

/-- A more flexible criterion if just the archimedean bound is available. -/
theorem low_arch_bill {X Y : I → Raw R.W.Λ} {f : ∀ i, X i ⟶ Y i}
    (h : (tameSys _).GoodMap u (fun i => (realΛ R).map (f i))) :
    Bill u 1 fun i => (low R).map (f i) :=
  Bill.one.mpr (core_bill (R:=R) h)

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Shore
