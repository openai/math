module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Transfer.Cards
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Atlantic.AtlanticSmooth

/-!
# Through fixed oceans

* A spot can be fused to a band arrow (its local realization
  matches on Laurent, then static to PM). Fusions compose;
  can read on bands.
* Smooth global arrows can light the linkers.
* Template cards from a copybook of smooth global arrows.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Transfer

open P4 OpenPort _root_.CategoryTheory CategoryTheory BSD.Bound Depth P3.Vol Log

variable {I J : Type} {P : Probe} [P.Saturated] {W : Lat P}


open Wide

section
variable {A B C : Ocean W} {v : Place ℚ}

@[reducible] def spill (W : Lat P) := lit W ⋙ PMCat.static _

/-- The spot arrow agrees with a band arrow. -/
def Fused (f : wetL A v ⟶ wetL B v) (m : A.band v ⟶ B.band v) : Prop :=
  ∃ g : A.LA v ⟶ B.LA v,
    g.mat = (m.laurent (A.coords.band v) (B.coords.band v)).mat ∧
    f = (spill W).map g

namespace Fused
variable {f f' : wetL A v ⟶ wetL B v} {g : wetL B v ⟶ wetL C v}
  {m m' : A.band v ⟶ B.band v} {n : B.band v ⟶ C.band v}

lemma eq (h : Fused f m) (k : Fused f' m') (e : m = m') : f = f' := by
  subst m'
  obtain ⟨_,j,rfl⟩ := h
  obtain ⟨_,l,rfl⟩ := k
  exact congrArg _ (MatSystem.hom_ext (j.trans l.symm))

lemma comp (h : Fused f m) (k : Fused g n) : Fused (f ≫ g) (m ≫ n) := by
  obtain ⟨a,i,rfl⟩ := h
  obtain ⟨b,j,rfl⟩ := k
  refine ⟨a ≫ b,?_,((spill W).map_comp ..).symm⟩
  rw [MatSystem.mat_comp,i,j,← m.laurent_comp _ (B.coords.band v)]
  rfl


lemma id : Fused (𝟙 (wetL A v)) (𝟙 _) :=
  ⟨𝟙 _, by rw [Band.Hom.laurent_id]; rfl, ((spill W).map_id _).symm⟩

lemma zero : Fused (0 : wetL A v ⟶ wetL B v) 0 :=
  ⟨0, by rw [Band.Hom.laurent_zero]; rfl, ((spill W).map_zero ..).symm⟩

lemma add (h : Fused f m) (k : Fused f' m') : Fused (f+f') (m+m') := by
  obtain ⟨a,i,rfl⟩ := h
  obtain ⟨b,j,rfl⟩ := k
  refine ⟨a + b,?_,((spill W).map_add ..).symm⟩
  rw [MatSystem.mat_add,i,j,Band.Hom.laurent_add]
  rfl

lemma sum (s : Finset I) {f : I → (wetL A v ⟶ wetL B v)} {m : I → (A.band v ⟶ B.band v)}
    (h : ∀ i, Fused (f i) (m i)) :
    Fused (∑ i ∈ s, f i) (∑ i ∈ s, m i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty,Finset.sum_empty]; exact zero
  | insert i s fresh ih => rw [Finset.sum_insert fresh,Finset.sum_insert fresh]; exact (h i).add ih

lemma compose {a : A.wide ⟶ B.wide} {b : B.wide ⟶ C.wide}
    (h : Fused f (a.localMap v)) (k : Fused g (b.localMap v)) :
    Fused (f ≫ g) ((a ≫ b).localMap v) :=
  h.comp k

lemma reads {d : Port} {f : Surf d A B} {m : A.band (huge d) ⟶ B.band (huge d)}
    {k l i j : ℤ}
    (h : Fused f m) (lo : m.Allows k i) (hi : m.Allows l j) :
    Reads (k:=k) (l:=l) (k':=i) (l':=j) f ((frost W).map (m.app lo hi)) := by
  obtain ⟨a,ha,rfl⟩ := h
  let v := huge d
  have sends {k i : ℤ} (e : m.Allows k i) :
      (A.gallery v).Sends (B.gallery v) a k i := by
    apply ((A.flush _).sends_iff (B.flush _)).mpr
    rw [ha]
    exact Band.Hom.Allows.laurent _ _ e
  have read : (A.gallery v).Reads (B.gallery v) a (i:=k) (j:=l) (k:=i) (l:=j)
      ((RCat.core _ _).map (m.app lo hi)) :=
    ⟨sends lo, sends hi, byLiteral
      (m.laurent_app (A.coords.band _) (B.coords.band _) lo hi)
      (by rw [MatSystem.mat_comp,MatSystem.mat_comp,ha]; rfl)⟩
  exact (read.map (lit W)).map (PMCat.static _)

end Fused

/-- A Betti calibration at the archimedean place, one row. -/
structure Badge (A B : Ocean W) where
  band : A.band arch ⟶ B.band arch
  fits : band.Fits 1
  arrow : A.LA arch ⟶ B.LA arch
  matches_band : arrow.mat =
    (band.laurent (A.coords.band arch) (B.coords.band arch)).mat

@[reducible] def Badge.wet {A B : Ocean W} (b : Badge A B) : wetL A arch ⟶ wetL B arch :=
  (PMCat.static _).map ((lit W).map b.arrow)


lemma Badge.fused (b : Badge A B) : Fused b.wet b.band :=
  ⟨_,b.matches_band,rfl⟩


variable {d : Port}

structure Sweet (d : Port) (a : A.wide ⟶ B.wide) : Prop where
  lifts : A.Lifts B a
  allows : a.AllowsOff (places d) 0 0

namespace Sweet
variable {a : A.wide ⟶ B.wide} (h : Sweet d a)

lemma of_one (ha : MapTame W.tameA Place.sizeR (fun _ : Unit => 0) (fun _ => a))
    (f : a.Fits 1) :
    Sweet d a :=
  ⟨.of_one ha f, fun _ _ => (f _).refl _⟩

@[reducible] def sail : A ⟶ B := A.ofSmooth B a h.lifts

lemma admits : h.sail.AllowsOff (places d) 0 0 :=
  A.ofSmooth_allows _ _ _ h.allows

@[reducible] def linker : Linker d A B :=
  .light _ h.admits

lemma fused (v) : Fused (h.linker.spot v) (a.localMap v) :=
  ⟨h.sail.localMap v,rfl,rfl⟩


@[reducible] def badge (f : a.Fits 1) : Badge A B :=
  ⟨_,f _,h.sail.localMap _,rfl⟩

end Sweet

@[reducible] def Badge.comp (f : Badge A B) (g : Badge B C) : Badge A C where
  band := f.band ≫ g.band
  fits := by simpa using f.fits.comp g.fits
  arrow := f.arrow ≫ g.arrow
  matches_band := by
    rw [MatSystem.mat_comp,f.matches_band,g.matches_band,
      ← f.band.laurent_comp _ (B.coords.band _)]
    rfl

lemma Badge.wet_comp (f : Badge A B) (g : Badge B C) :
    (f.comp g).wet = f.wet ≫ g.wet :=
  (spill W).map_comp ..

end


section

variable {K : Type} [Fintype K]

/-- A complete set of strict copies. -/
structure Copybook (d : Port) (K : Type) [Fintype K] (A S : Ocean W) where
  col (k : K) : S.wide ⟶ A.wide
  row (k : K) : A.wide ⟶ S.wide
  cf (k) : (col k).Fits 1
  rf (k) : (row k).Fits 1
  cs (k) : Sweet d (col k)
  rs (k) : Sweet d (row k)
  total : ∑ k, row k ≫ col k = 𝟙 _
  orth [DecidableEq K] (i j) : col i ≫ row j = if i = j then 𝟙 _ else 0

namespace Copybook
variable {d : Port} {A S : Ocean W} (m : Copybook d K A S)

@[reducible] def cards : Cards d K A S where
  col i := (m.cs i).linker
  row i := (m.rs i).linker
  complete v := (Fused.sum _ (fun i => ((m.rs i).fused v).compose ((m.cs i).fused v))).eq
    .id (by rw [← Hom.localMap_sum,m.total,Hom.localMap_id])
  orth v i j := by
    have h := ((m.cs i).fused v).compose ((m.rs j).fused v)
    rw [m.orth] at h
    split
    · next e => rw [ite_eq_left e] at h; exact h.eq .id rfl
    · next e => rw [ite_eq_right e] at h; exact h.eq .zero rfl


end Copybook
end

variable {d : I → Port} {A B : I → Ocean W}

lemma stations_height (d : I → Port) :
    ExpLin (scopes d) (fun x => x.2.val.sizeR) :=
  ((place_bound d).comp Sigma.fst).of_le' (fun x => abs_le_placeHeight _ x.2.property)


variable {a : ∀ i, (A i).wide ⟶ (B i).wide}

lemma Throb.sweet (x : Clear d A) (y : Clear d B)
    (h : ∀ i, Sweet (d i) (a i))
    (tame : MapTame W.tameA Place.sizeR (reach d) a)
    {m : stations d → ℝ} (hm : ExpLin (scopes d) m)
    (b : ∀ t, ((a t.1).localMap t.2).Sector .basic (m t)) :
    Throb 0 0 (fun i => (h i).linker) := by
  refine Throb.light x y (fun i => (h i).admits) ?_
  have hs := (stations_height d).moderate
  refine W.visibleA.dropRuns (.refl _)
    (((tame.reindex Sigma.fst).localMap hs).sector
      ((x.pull Sigma.fst).frame.coords.band hs)
      ((y.pull Sigma.fst).frame.coords.band hs)
      (.const ..) hm.moderate b)
    (hm.abs.add (.const _ 1)) ?_
  intro s i j h
  simpa using (b s).loss h


lemma Throb.strict (x : Clear d A) (y : Clear d B)
    (h : ∀ i, Sweet (d i) (a i))
    (tame : MapTame W.tameA Place.sizeR (reach d) a)
    (b : ∀ i, (a i).Fits 1) :
    Throb 0 0 (fun i => (h i).linker) :=
  .sweet x y h tame (.const _ 0) (fun t => (b t.1 t.2).sector_one)

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Transfer
