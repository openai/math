module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Jazz.Grid
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Shaft

/-!
# Cabinet

Sampling a ray test from the grid to the cabinet. How to check the
region edge test here (using hard/smoke comparisons). And
bookkeeping about the comparisons under tensor.
-/

@[expose] public noncomputable section

set_option maxHeartbeats 20000

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Jazz

open P2 P3.Vol P4 BSD.Bound Log Motion SharedCat _root_.CategoryTheory CategoryTheory

namespace Grid
variable (R : Lens)

@[instance_reducible]
def here (j : ℕ × Cab R.t) : Grid := (j.2.val, .mono (R.depth j.1))


lemma here_lin : Lin (mag lamp R.t) (u ∘ here R) :=
  R.sample_lin

lemma here_proper : Lin (u ∘ here R) (mag lamp R.t) := by
  refine (Lin.refl (u ∘ here R)).of_le' fun i => ?_
  change |ell i.1| ≤ |i.2.val.cost| + ell (R.depth i.1)
  rw [abs_of_nonneg (ell_nonneg _)]
  apply le_add_of_nonneg_of_le (abs_nonneg _)
  rw [ell_le_iff,abs_of_nonneg (Nat.cast_nonneg _),abs_of_nonneg (Nat.cast_nonneg _)]
  exact Nat.cast_le.mpr (R.depth_ge _)

lemma pass : rail.Pass (R.shaft false) (here R) :=
  rail.pass_pullTo (here R) (here_lin R)

end Grid


namespace Cabinet

variable {C : Context} {s t z : Finset ℝ} {R : Ray C.R.W.arch}
  (h : C.Covers R.G s)

/-- Measuring from the grid in the chamber. -/
abbrev spy (_h : C.Covers R.G s) :=
  (Grid.pass R.toLens).pull C s


lemma measure {x y} (f : x ⟶ y) :
    (h.softSample false).map ((Grid.walk (C.region s)).map f) =
      (spy h).map f :=
  (Grid.changeWalk _).re.map_map ((R.samplePass false).re C s) f


abbrev steam (_h : C.Covers R.G s) :=
  ((R.shaft false).pm C s).static.functor


/-- A chamber-hard placement of this grid coefficient. -/
abbrev Entry (x : Grid.rail.Cat C s) (A : h.meterBase.Cat) :=
  (steam h).obj A ≅ (spy h).obj x



variable {x : Grid.rail.Cat C s} {A : h.meterBase.Cat}

/-- The label at a grid coefficient seen in this cabinet. -/
def signal (i : Entry h x A) (a : h.meter.Hom A A) :
    (h.jet false).Hom ((spy h).obj x) ((spy h).obj x) :=
  (h.jet false).relabel i i ((h.fire false).edge a)


lemma entry_signal (i : Entry h x A) (a : h.meter.Hom A A) :
    (h.jet false).Equivar i.hom ((h.fire false).edge a) (signal h i a) :=
  (h.jet false).square_relabel i i _


def feed {B} (i : Entry h x A) (k : B ⟶ A) :
    (steam h).obj B ⟶ (spy h).obj x :=
  (steam h).map k ≫ i.hom

lemma feed_signal (i : Entry h x A) {B} {a b} {k : B ⟶ A}
    (q : h.meter.Equivar k b a) :
    (h.jet false).Equivar (feed h i k)
      ((h.fire false).edge b) (signal h i a) :=
  ((h.fire false).square q).comp (entry_signal _ _ _)


/-- Response criterion on f. -/
def Response {B y} (i : Entry h x A) (a : h.meter.Hom A A)
    (j : Entry h y B) (b : h.meter.Hom B B) (f : x ⟶ y) :=
  (h.jet false).Equivar ((spy h).map f)
    (signal h i a) (signal h j b)



lemma response_test
    {X Y : (C.region s).arch.Cat}
    {a : R.Act (C.region s) X} {b : R.Act (C.region s) Y}
    {y : Grid.rail.Cat C s} {i : Entry h x (h.hardSample.obj X)}
    {j : Entry h y (h.hardSample.obj Y)} {f : x ⟶ y}
    (r : Response h i (h.meterSample.edge a) j (h.meterSample.edge b) f)
    (g : ((C.region s).static false).obj X ⟶ ((C.region s).static false).obj Y)
    (e : (h.softSample false).map g ≫ j.hom = i.hom ≫ (spy h).map f) :
    R.Test (C.region s) false a b g := by
  apply (h.fire_test_iff false a b g).mp
  apply (entry_signal h j (h.meterSample.edge b)).cancel_right.mp
  erw [e]
  exact (entry_signal h i (h.meterSample.edge a)).comp r


variable (hz : C.Covers R.G z) (d : SplitZone s t z)

abbrev fieldTensor (_hz : C.Covers R.G z) (d : SplitZone s t z) :=
  (R.shaft false).tensor _hz.zone d

abbrev outer (hz : C.Covers R.G z) (d : SplitZone s t z) :=
  Grid.rail.tensor hz.zone d

/-- Hard to soft tensor comparison. -/
@[instance_reducible]
def hiss (A B) :
    (steam hz).obj ((hz.meterTensor d).obj A B) ≅
      (fieldTensor hz d).obj ((steam (hz.left d)).obj A)
        ((steam (hz.right d)).obj B) :=
  (PMBase.staticKron ((R.shaft false).kron hz.zone d)
    ((R.shaft false).hardKron hz.zone d) A B).iso



variable {A : (hz.left d).meterBase.Cat} {B : (hz.right d).meterBase.Cat}
  {y : Grid.rail.Cat C t}

def Coupled (i : Entry (hz.left d) x A) (j : Entry (hz.right d) y B)
    (k : Entry hz ((outer hz d).obj x y) ((hz.meterTensor d).obj A B)) :=
  k.hom = (hiss hz d A B).hom ≫ (fieldTensor hz d).map i.hom j.hom


lemma couple_feed {i : Entry (hz.left d) x A} {j : Entry (hz.right d) y B} {k}
    (h : Coupled hz d i j k)
    {A₀ B₀} (m : A₀ ⟶ A) (n : B₀ ⟶ B) :
    (hiss hz d A₀ B₀).inv ≫ feed hz k ((hz.meterTensor d).map m n) =
      (fieldTensor hz d).map (feed (hz.left d) i m) (feed (hz.right d) j n) := by
  have b :
      (steam hz).map ((hz.meterTensor d).map m n) ≫ (hiss hz d A B).hom =
      (hiss hz d A₀ B₀).hom ≫ (fieldTensor hz d).map
        ((steam (hz.left d)).map m) ((steam (hz.right d)).map n) :=
    PMBase.staticKron_naturality _ _ m n
  erw [feed,h,← Category.assoc _ (hiss hz d A B).hom, b, Category.assoc,
    Iso.inv_hom_id_assoc,(fieldTensor hz d).comp_map]
  rfl



/-! ### Cut endpoints -/

variable (X : PCat (C.region s).stage) (Y : PCat (C.region t).stage)

/-- Meter at a hard-cut endpoint. -/
@[instance_reducible]
def cap := h.hardSample.obj ((C.region s).plain X)


def buzz (a : R.On (C.region s) X) :
    h.meter.Hom (cap h X) (cap h X) :=
  h.meterSample.edge a

@[instance_reducible]
def hiEntry : Entry h (Grid.upper (C.region s) X) (cap h X) :=
  Iso.refl _

@[instance_reducible]
def loEntry : Entry h (Grid.lower (C.region s) X) (cap h X) :=
  Iso.refl _

variable (V : (C.region z).Vacuum Place.cost)

abbrev vacuum := (Grid.forward _).obj V.softD

@[instance_reducible]
def vacEntry : Entry hz (vacuum V) (hz.hardSample.obj V.plainD) :=
  Iso.refl _


@[instance_reducible]
def coEntry :
    Entry hz ((outer hz d).obj (Grid.upper (C.region s) X) (Grid.lower (C.region t) Y))
      ((hz.meterTensor d).obj (cap (hz.left d) X) (cap (hz.right d) Y)) :=
  hiss hz d (cap (hz.left d) X) (cap (hz.right d) Y)

@[instance_reducible]
def evEntry :
    Entry hz ((outer hz d).obj (Grid.lower (C.region s) X) (Grid.upper (C.region t) Y))
      ((hz.meterTensor d).obj (cap (hz.left d) X) (cap (hz.right d) Y)) :=
  hiss hz d (cap (hz.left d) X) (cap (hz.right d) Y)



private lemma hiss_id :
    (hiss hz d A B).hom = (hiss hz d A B).hom ≫ (fieldTensor hz d).map (𝟙 _) (𝟙 _) := by
  rw [BiAdd.map_id,Category.comp_id]

lemma coupled_co :
    Coupled hz d (hiEntry (hz.left d) X) (loEntry (hz.right d) Y)
      (coEntry hz d X Y) :=
  hiss_id hz d (A := cap _ X) (B := cap _ Y)

lemma coupled_ev :
    Coupled hz d (loEntry (hz.left d) X) (hiEntry (hz.right d) Y)
      (evEntry hz d X Y) :=
  hiss_id hz d (A := cap _ X) (B := cap _ Y)


private lemma static_pair :
    (hz.softSample false).map ((d.joint hz.zone).staticSoft X Y).hom =
      (hiss hz d (cap (hz.left d) X) (cap (hz.right d) Y)).hom :=
  ((d.joint hz.zone).staticSoft X Y).pull_hom ((R.samplePass false).re C z)


variable {X Y V} (a : R.On (C.region s) X) (b : R.On (C.region t) Y) (v : R.Wire V)

lemma mobile_ev {f}
    (r : Response hz (evEntry hz d X Y)
      ((hz.meterPair d).edge (buzz (hz.left d) X a) (buzz (hz.right d) Y b))
      (vacEntry hz V) (hz.meterSample.edge v) f) :
    R.Ev (d.joint hz.zone) a b v ((Grid.walk (C.region z)).map f) := by
  unfold Ray.Ev
  refine response_test hz (i := evEntry hz d X Y) (j := vacEntry hz V) (f := f) ?_ _ ?_
  · erw [hz.meterSample_tensor]; exact r
  erw [Functor.map_comp,measure hz,static_pair hz d X Y,vacEntry,Iso.refl_hom,Category.comp_id]
  rfl


lemma mobile_co {f}
    (r : Response hz (vacEntry hz V) (hz.meterSample.edge v) (coEntry hz d X Y)
      ((hz.meterPair d).edge (buzz (hz.left d) X a) (buzz (hz.right d) Y b)) f) :
    R.Co (d.joint hz.zone) a b v ((Grid.walk (C.region z)).map f) := by
  unfold Ray.Co
  refine response_test hz (i := vacEntry hz V) (j := coEntry hz d X Y) (f := f) ?_ _ ?_
  · erw [hz.meterSample_tensor]; exact r
  let p := (d.joint hz.zone).staticSoft X Y
  have he : (hz.softSample false).map p.iso.hom = (coEntry hz d X Y).hom :=
    static_pair hz d X Y
  erw [← he, ← Functor.map_comp, Category.assoc, p.iso.inv_hom_id, Category.comp_id,
    measure hz, vacEntry, Iso.refl_hom, Category.id_comp]


end Cabinet
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Jazz
