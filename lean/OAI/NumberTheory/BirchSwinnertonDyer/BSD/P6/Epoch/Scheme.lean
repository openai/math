module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Epoch.EpochMark
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Stars.Timed

/-!
# Stellar transport

* `pointMap`: PCat point arrow, log cutoffs.
* `Good.flux`: family arrow, gathered from pointwise.
* `scheme`: family functor on all short stars, log cutoff assigned by root.
* `spark`: point functor.
* `plasma`: pure placements, families.

See `Atlas` (for flight budget), `OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Epoch.EpochMark` (for implementation route).
`Good` and object `y` via Prominence.

-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Epoch

open _root_.CategoryTheory CategoryTheory SharedCat P3.Stars

variable {s : Finset ℝ} {I J : Type}

section

variable (e : Epoch) (hs : e.Zone s)

/-- Point arrow at arbitrary cutoffs. -/
def pointMap (k : Docking) (q r : ℝ) {A B : Short s} (h : A ≤ B) :
    e.y hs k q A ⟶ e.y hs k r B :=
  (e.atlas hs).map k q r h

@[simp]
theorem pointMap_id (k : Docking) (q : ℝ) (A : Short s) :
    e.pointMap hs k q q (le_refl A) = 𝟙 _ :=
  (e.atlas hs).id ..

@[reassoc]
theorem pointMap_comp (k : Docking) (q r t : ℝ) {A B D : Short s}
    (h : A ≤ B) (g : B ≤ D) :
    e.pointMap hs k q r h ≫ e.pointMap hs k r t g = e.pointMap hs k q t (h.trans g) :=
  (e.atlas hs).comp ..

instance pointMap_iso (k : Docking) (q r : ℝ) (A : Short s) :
    IsIso (e.pointMap hs k q r (le_refl A)) :=
  ⟨e.pointMap hs k r q (le_refl A),
    by rw [pointMap_comp, pointMap_id], by rw [pointMap_comp, pointMap_id]⟩

end

namespace Good

variable {e : Epoch} {b : Bgt I} {k : I → Docking} {q r t : I → ℝ}
variable {A B D : I → Short s}
variable (hA : e.Good b k q A) (hB : e.Good b k r B)
variable (hs : e.Zone s)

theorem pointMap_hasDel (f : Flight b q A B)
    {a} (ha : ∀ i, (A i).val.Delay a (B i).val) :
    PCat.HasDel (hA.y hs) (hB.y hs) a
      (fun i => e.pointMap hs (k i) (q i) (r i) (f.le i)) :=
  (e.atlas hs).bound hA hB f ha

/-- Stellar arrow for a good family with clearance and a nominal delay bound. -/
@[instance_reducible]
def flux (f : Flight b q A B) : hA.y hs ⟶ hB.y hs :=
  (hA.pointMap_hasDel hB hs f f.bounded.choose_spec).gather

theorem point_flux (f : Flight b q A B) (i : I) :
    (PCat.point _ i).map (hA.flux hB hs f) =
      e.pointMap hs (k i) (q i) (r i) (f.le i) := rfl

theorem flux_del (f : Flight b q A B)
    {a} (ha : ∀ i, (A i).val.Delay a (B i).val) :
    Del a (hA.flux hB hs f) :=
  (hA.pointMap_hasDel hB hs f ha).del_gather

@[simp]
theorem flux_id (f : Flight b q A A) : hA.flux hA hs f = 𝟙 _ := by
  apply PCat.point_ext
  intro i
  rw [point_flux, pointMap_id, CategoryTheory.Functor.map_id]
  rfl

@[reassoc]
theorem flux_comp (hD : e.Good b k t D)
    (f : Flight b q A B) (g : Flight b r B D) (h : Flight b q A D) :
    hA.flux hB hs f ≫ hB.flux hD hs g = hA.flux hD hs h := by
  apply PCat.point_ext
  intro i
  rw [Functor.map_comp, point_flux, point_flux, point_flux]
  exact e.pointMap_comp hs _ _ _ _ (f.le i) (g.le i)

theorem reindex_flux (f : Flight b q A B)
    {c : Bgt J} {j : J → I} (hj : b.Change c j) :
    (PCat.reindex (hj.can e s)).map (hA.flux hB hs f) =
      (hA.reindex hj).flux (hB.reindex hj) hs (f.reindex hj) := rfl

instance flux_iso (hA' : e.Good b k r A) (f : Flight b q A A) :
    IsIso (hA.flux hA' hs f) :=
  ⟨hA'.flux hA hs (.refl hA'.cut),
    by rw [flux_comp _ _ _ _ _ _ f, flux_id],
    by rw [flux_comp _ _ _ _ _ _ (.refl hA'.cut), flux_id]⟩

end Good

variable (e : Epoch) (hs : e.Zone s)

/-- The short-star functor on a family at a fixed cutoff table. -/
@[instance_reducible]
def scheme {b : Bgt I} {k : I → Docking} (hk : b.Orb k) (q : ℝ → ℝ) :
    Short s ⥤ PCat (e.base s b) where
  obj A := (hk.good e (q A.val.root) A).y hs
  map {A B} f := (hk.good e (q A.val.root) A).flux
    (hk.good e (q B.val.root) B) hs (.fixed _ _ (leOfHom f))
  map_id _ := Good.flux_id ..
  map_comp _ _ := (Good.flux_comp ..).symm

abbrev spark (k : Docking) (q : ℝ → ℝ) : Short s ⥤ PCat (e.base s Bgt.spark) :=
  e.scheme hs (Bgt.orb_const _ k) q

abbrev plasma (q : ℝ → ℝ) : Short s ⥤ PCat (e.base s Bgt.plasma) :=
  e.scheme hs Bgt.orb_plasma q

section

variable {b : Bgt I} {k : I → Docking} (hk : b.Orb k) (q : ℝ → ℝ)

theorem scheme_obj (A : Short s) :
    (e.scheme hs hk q).obj A = (hk.good e (q A.val.root) A).y hs := rfl

theorem scheme_map {A B : Short s} (f : A ⟶ B) :
    (e.scheme hs hk q).map f =
      (hk.good e (q A.val.root) A).flux
        (hk.good e (q B.val.root) B) hs (.fixed _ _ (leOfHom f)) := rfl

theorem timed : Timed (e.scheme hs hk q) :=
  fun A B f _ hd =>
    (hk.good e _ A).flux_del (hk.good e _ B) hs (.fixed _ _ (leOfHom f)) fun _ => hd

theorem thin (A : Short s) (i : I) :
    (((e.scheme hs hk q).obj A).l i).Thin :=
  (hk.good e _ A).thin_y hs i

theorem reindex_scheme {c : Bgt J} {j : J → I} (hj : b.Change c j) :
    e.scheme hs hk q ⋙ PCat.reindex (hj.can e s) =
      e.scheme hs (hk.reindex hj) q := rfl

theorem point_scheme (i : I) :
    e.scheme hs hk q ⋙ PCat.point _ i = e.spark hs (k i) q := rfl

theorem point_scheme_map (i : I) {A B : Short s} (f : A ⟶ B) :
    (PCat.point _ i).map ((e.scheme hs hk q).map f) =
      e.pointMap hs (k i) (q A.val.root) (q B.val.root) (leOfHom f) := rfl

end

theorem spark_obj (k q) (A : Short s) :
    (e.spark hs k q).obj A = e.y hs k (q A.val.root) A := rfl

theorem spark_map (k q) {A B : Short s} (f : A ⟶ B) :
    (e.spark hs k q).map f =
      e.pointMap hs k (q A.val.root) (q B.val.root) (leOfHom f) := rfl

theorem point_plasma (q) (p : Motion.Place) :
    e.plasma hs q ⋙ PCat.point _ p = e.spark hs (Docking.plate p) q := rfl

theorem pointMap_del (k : Docking) (q r : ℝ) {A B : Short s}
    (h : A ≤ B) {a} (ha : A.val.Delay a B.val) :
    Del a (e.pointMap hs k q r h) :=
  (e.good_const Bgt.spark k q A).flux_del (e.good_const _ k r B) hs
    (.fixed _ _ h) (fun _ => ha)

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Epoch
