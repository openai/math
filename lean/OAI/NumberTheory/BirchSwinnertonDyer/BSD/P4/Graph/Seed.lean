module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Graph.Post

/-!
# Seeds

We will arrange reduction in the strong arithmetic category, with the
reduced complex *in* a full subcategory of cores. This lets us simply
forget depth on it. The category of seeds includes the integrality requirement
on objects (automatic over lattices) but not integrality on arrows (though
each arrow is still strong).
-/

set_option autoImplicit false

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Graph

open _root_.CategoryTheory CategoryTheory Limits
open P3.Vol Depth Landing

structure Seed (P : Probe.{0}) [P.Saturated] where
  out : Lat P
  good : Keel.FitsCore (Lat.tameSys P) out

variable {P : Probe.{0}} [P.Saturated]

namespace Seed

abbrev under (X : Seed P) : Strong P := Keel.solo .H X.out X.good

instance : Category (Seed P) where
  Hom X Y := X.under ⟶ Y.under
  id X := 𝟙 X.under
  comp f g := CategoryStruct.comp (obj := Strong P) f g
  id_comp := Category.id_comp
  comp_id := Category.comp_id
  assoc := Category.assoc

instance : Preadditive (Seed P) where
  homGroup X Y := inferInstanceAs (AddCommGroup (X.under ⟶ Y.under))
  add_comp X Y Z := Preadditive.add_comp X.under Y.under Z.under
  comp_add X Y Z := Preadditive.comp_add X.under Y.under Z.under

variable (P)

/-- Fully faithful inclusion. -/
abbrev plant : Seed P ⥤ Strong P where
  obj := under
  map f := f

instance : (plant P).Additive where
  map_add := by intros; rfl

instance : (plant P).Full where
  map_surjective f := ⟨f,rfl⟩

instance : (plant P).Faithful where
  map_injective h := h

/-- Throw away depth (singleton anyway). -/
@[instance_reducible]
def forget : Seed P ⥤ Lat P where
  obj := out
  map f := ((plant P).map f).mat () ()
  map_id X := by
    change Mat.id X.under.seq () () = _
    simp
  map_comp f g := by
    change Mat.comp ((plant P).map f).mat ((plant P).map g).mat () () = _
    rw [Mat.comp_apply]
    exact tsum_eq_single () (fun _ ne => False.elim (ne rfl))

instance : (forget P).Additive where
  map_add := by intros; rfl

instance : (forget P).Faithful where
  map_injective h := (plant P).map_injective (by
    apply MatSystem.hom_ext
    apply Mat.ext
    intro _ _
    exact h)

variable {P}

/-- Calibration to seed forgetful realization. -/
def calib {p : Nat.Primes} (K : Fleet P p .H) :
    forget P ⋙ Lat.adicFunctor P p ≅ plant P ⋙ K.rev :=
  NatIso.ofComponents (fun X => K.calibration.iso X.out X.good)
    (fun f => K.calibration.naturality ((plant P).map f))

lemma calib_unit {p : Nat.Primes} (K : Fleet P p .H) (X : Seed P) :
    imageSubobject (X.out.unitι p ≫ (calib K).hom.app X) = K.wt ((plant P).obj X) :=
  (K.calibration.tie X.out X.good).wt_eq

/-! ## Tameness

The `out` objects are controlled. Arrows coming from depth estimates
are tame on forgetting.
-/

variable {I : Type} {u : I → ℝ} {X Y : I → Seed P} {l : I → Label}

lemma controlled (h : RTame (Lat.tameSys P).integral u (fun i => (X i).under.seq)) :
    Lat.Controlled u (fun i => (X i).out) :=
  h.of_integral.get (fun _ => ()) (.const _ (0:ℤ))

lemma isControlled (x : Seed P) : x.out.IsControlled :=
  controlled (X := fun _ => x) x.good

abbrev ofControlled (Z : Lat P) (h : Z.IsControlled) : Seed P where
  out := Z
  good := RTame.core ⟨h, fun _ => Lat.intObj _⟩

lemma tame {f : ∀ i, X i ⟶ Y i}
    (h : SRWt (Lat.tameSys P) .H u l (fun i => ((plant P).map (f i)).mat)) :
    Lat.Tame u (fun i => (forget P).map (f i)) := by
  refine (h.entries.reindex (fun i => ⟨i, (), ()⟩)).mono ?_
  change Bound.Poly u (fun i => |u i| + Bound.ell (0:ℤ) + Bound.ell (0:ℤ) + max (-(0:ℤ) : ℝ) 0)
  exact (((Bound.Poly.refl u).abs.add (.const ..)).add (.const ..)).add (.const ..)


/-! ## Binary sums of seeds -/

local notation "T" => TameSys.integral (Lat.tameSys P)
local notation "B" => Lat.pack P

@[instance_reducible]
def pick (x y : Seed P) : Bool → Seed P
  | true => x
  | false => y

abbrev vals (x y : Seed P) := fun b => (pick x y b).out

def Smooth (u : I → ℝ) (X : I → Seed P) : Prop :=
  (T).GoodObj u (fun i => (X i).out)

lemma smooth (x : Seed P) : Smooth (fun _ : Unit => 0) (fun _ => x) :=
  ⟨x.isControlled, fun _ => Lat.intObj _⟩

lemma smooth_iff : Smooth u X ↔ RTame T u (fun i => (X i).under.seq) :=
  ⟨fun h => RTame.core h, fun h => h.get (fun _ => ()) (.const _ (0:ℤ))⟩

lemma Smooth.pick (h : Smooth u X) (k : Smooth u Y) :
    (T).GoodObj (fun p : Σ _ : I, Bool => u p.1) (fun p => vals (X p.1) (Y p.1) p.2) := by
  refine TameSys.Law.obj_glue (fun p => p.2 = true) ?_ ?_
  · refine TameSys.GoodObj.congr (TameSys.Law.obj_reindex h (Sigma.fst ∘ Subtype.val)) ?_
    intro p
    rw [p.property]
    rfl
  · refine TameSys.GoodObj.congr (TameSys.Law.obj_reindex k (Sigma.fst ∘ Subtype.val)) ?_
    intro p
    rw [Bool.eq_false_iff.mpr p.property]
    rfl

lemma Smooth.vals_sum (h : Smooth u X) (k : Smooth u Y) :
    (T).GoodObj u (fun i => (B).sum (vals (X i) (Y i))) :=
  TameSys.Packs.sum (.const _ _) (h.pick k)

/-- Lattice binary sum as a seed. -/
@[instance_reducible]
def sum (x y : Seed P) : Seed P where
  out := (B).sum (vals x y)
  good := RTame.core (x.smooth.vals_sum y.smooth)

lemma Smooth.sum (h : Smooth u X) (k : Smooth u Y) :
    Smooth u (fun i => sum (X i) (Y i)) :=
  h.vals_sum k

lemma Smooth.side (h : Smooth u X) (k : Smooth u Y) (b : Bool) :
    Smooth u (fun i => Seed.pick (X i) (Y i) b) := by
  cases b
  · exact k
  · exact h

lemma iota₀ (h : Smooth u X) (k : Smooth u Y) (l : I → Label) (b : Bool) :
    RWt T .H u l (fun i => Mat.core ((B).ι (vals (X i) (Y i)) b)) :=
  RWt.core (h.side k b) (h.vals_sum k) <|
    (TameSys.Packs.ι (P := B) (X := fun i => vals (X i) (Y i))
      (.const u _) (h.pick k)).reindex (fun i => ⟨i,b⟩)

lemma pi₀ (h : Smooth u X) (k : Smooth u Y) (l : I → Label) (b : Bool) :
    RWt T .H u l (fun i => Mat.core ((B).π (vals (X i) (Y i)) b)) :=
  RWt.core (h.vals_sum k) (h.side k b) <|
    (TameSys.Packs.π (P := B) (X := fun i => vals (X i) (Y i))
      (.const u _) (h.pick k)).reindex (fun i => ⟨i,b⟩)

def ι (x y : Seed P) (b : Bool) : pick x y b ⟶ sum x y :=
  ⟨_, (iota₀ x.smooth y.smooth (fun _ => Label.basic) b).strong.isSRMap⟩

def π (x y : Seed P) (b : Bool) : sum x y ⟶ pick x y b :=
  ⟨_, (pi₀ x.smooth y.smooth (fun _ => Label.basic) b).strong.isSRMap⟩

lemma forget_ι (x y : Seed P) (b : Bool) :
    (forget P).map (ι x y b) = (B).ι (vals x y) b := rfl

lemma forget_π (x y : Seed P) (b : Bool) :
    (forget P).map (π x y b) = (B).π (vals x y) b := rfl

lemma Smooth.iota (h : Smooth u X) (k : Smooth u Y) (l : I → Label) (b : Bool) :
    RWt T .H u l (fun i => ((plant P).map (ι (X i) (Y i) b)).mat) :=
  iota₀ h k l b

lemma Smooth.pi (h : Smooth u X) (k : Smooth u Y) (l : I → Label) (b : Bool) :
    RWt T .H u l (fun i => ((plant P).map (π (X i) (Y i) b)).mat) :=
  pi₀ h k l b

variable (x y : Seed P)

lemma ι_π_self (b : Bool) : ι x y b ≫ π x y b = 𝟙 _ := by
  apply (forget P).map_injective
  rw [Functor.map_comp, (forget P).map_id]
  exact (B).ι_π_self (vals x y) b

lemma ι_π_ne {b c : Bool} (h : b ≠ c) : ι x y b ≫ π x y c = 0 := by
  apply (forget P).map_injective
  rw [Functor.map_comp, Functor.map_zero]
  exact (B).ι_π_ne (vals x y) h

@[instance_reducible]
def bin : BinSum x y where
  pt := sum x y
  fst := π x y true
  snd := π x y false
  inl := ι x y true
  inr := ι x y false
  inl_fst := ι_π_self x y true
  inl_snd := ι_π_ne x y (by decide)
  inr_fst := ι_π_ne x y (by decide)
  inr_snd := ι_π_self x y false
  total := by
    apply (forget P).map_injective
    rw [Functor.map_add, Functor.map_comp, Functor.map_comp, (forget P).map_id]
    have h := (B).total (vals x y)
    rw [Fintype.sum_bool] at h
    exact h

/-! ## Pairs

A differential in strong on a sequence of seeds makes a pair in seeds. -/

open P3.Paired

variable {z : Rec.Slots (Seed P)}

abbrev raised (z : Rec.Slots (Seed P)) := z.image (plant P)

/-- Lift blocks, arrow is unchanged. -/
def root (b : Blocks (raised z).lane) : Blocks z.lane where
  a := b.a
  c := b.c
  p := b.p
  b := b.b

@[instance_reducible]
def rootPair (b : Blocks (raised z).lane) (hb : IsDiff b) : Pair (Seed P) ℤ where
  R := z.lane
  blocks := root b
  isDiff :=
    { aa := hb.aa
      ab := hb.ab
      pa := hb.pa
      pb := hb.pb }

lemma plant_root (b : Blocks (raised z).lane) :
    (root b).map (plant P) = b := rfl

lemma plant_root_d (b : Blocks (raised z).lane) (i : ℤ) :
    (plant P).map ((root b).d z.sum i) = b.d (raised z).sum i := by
  rw [Blocks.map_d]
  rfl

end Seed

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Graph
