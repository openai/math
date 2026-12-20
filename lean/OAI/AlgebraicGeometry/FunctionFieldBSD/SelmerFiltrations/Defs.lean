module

public import OAI.AlgebraicGeometry.FunctionFieldBSD.SelmerFiltrations.Cell
public import OAI.AlgebraicGeometry.FunctionFieldBSD.CrystallineCohomology.TanBasis
public import OAI.AlgebraicGeometry.FunctionFieldBSD.DualAbelianFamily
public import OAI.AlgebraicGeometry.FunctionFieldBSD.GlobalFunctionFields.LineLocal
public import OAI.AlgebraicGeometry.FunctionFieldBSD.SelmerComplexes.Condition
public import OAI.AlgebraicGeometry.FunctionFieldBSD.LaurentSeries.Basic

/-!
# The deep Selmer condition

For a choice b of Lie basis over U, `Family.deep f b j` uses the
lattices at the ends given by uʲ times b. The definitions make
sense for all j and are meaningful for sufficiently large j.
-/

@[expose] public section
noncomputable section

open _root_.AlgebraicGeometry CategoryTheory OAI.NumberTheory.Transcendence

namespace OAI.AlgebraicGeometry.FunctionFieldBSD

open Depth La Sel

variable {p : ℕ} [Fact p.Prime] {I : Type}
  {R R' : Type} [CommRing R] [CommRing R']

namespace Depth

lemma Lmap_invU (g : R →+* R') :
    (Lmap g).comp (invU R) = (invU R').comp (PowerSeries.map g) :=
  RingHom.ext (Lmap_coe g)

/-- Base path at an end. -/
structure ProbeEnd (p : ℕ) [Fact p.Prime] (R : Type) [CommRing R] where
  s : (Line.B p).X.pt (O R)
  r : G p →+* K R
  comm : (Line.win p).j.pt (Sp.pt r) = s.map (invU R)

namespace ProbeEnd

structure Maps (P : ProbeEnd p R) (P' : ProbeEnd p R') (g : R →+* R') : Prop where
  s : P.s.map (PowerSeries.map g) = P'.s
  r : (Lmap g).comp P.r = P'.r

abbrev map (P : ProbeEnd p R) (g : R →+* R') : ProbeEnd p R' where
  s := P.s.map (PowerSeries.map g)
  r := (Lmap g).comp P.r
  comm := by
    rw [← Sp.pt_map, Scheme.pt.pt_map, P.comm, Scheme.pt.map_map,
      Scheme.pt.map_map, Lmap_invU]

lemma maps_map (P : ProbeEnd p R) (g : R →+* R') : P.Maps (P.map g) g := ⟨rfl,rfl⟩

variable {P : ProbeEnd p R} {P' : ProbeEnd p R'} {g : R →+* R'}

lemma Maps.pt (h : P.Maps P' g) :
    (Sp.pt P.r).map (Lmap g) = Sp.pt P'.r := by rw [Sp.pt_map,h.r]

lemma Maps.si (h : P.Maps P' g) :
    (P.s.map (invU R)).map (Lmap g) = P'.s.map (invU R') := by
  rw [Scheme.pt.map_map,Lmap_invU,← Scheme.pt.map_map,h.s]

end ProbeEnd

variable (p)

abbrev ar (v : Bool) : ProbeEnd p (ZMod p) where
  s := Line.seriesPt p v
  r := ι v
  comm := by
    apply Scheme.pt.ext
    change Sp.map (ι v) ≫ _ = _ ≫ (Line.seriesPt p v).hom
    have e := Line.chart_j (ZMod p) v
    change _ = (Line.win p).j at e
    rw [← e, Line.seriesPt_chart, ← Category.assoc, ← Sp.map_comp, Line.iota_toLaur,
      Sp.map_comp, Category.assoc]


abbrev path (v : Bool) (c : ZMod p →+* R) : ProbeEnd p R :=
  (ar p v).map c

abbrev geo (v : Bool) : ProbeEnd p (k p) := path p v (ck p)

lemma maps_geo (v : Bool) : (ar p v).Maps (geo p v) (ck p) := ProbeEnd.maps_map ..

lemma maps_path (v : Bool) (c : ZMod p →+* R) (c' : ZMod p →+* R')
    (g : R →+* R') : (path p v c).Maps (path p v c') g := by
  obtain rfl : c' = g.comp c := Subsingleton.elim ..
  unfold path ProbeEnd.map
  constructor <;> dsimp only
  · rw [Scheme.pt.map_map, PowerSeries.map_comp]
  · apply RingHom.ext; intro; ext; simp [coeff_Lmap]

lemma geo_φ (v : Bool) : (geo p v).Maps (geo p v) (φk p) := maps_path ..

end Depth

namespace Family

variable (f : Family (Line.win p)) (b : f.A.TanBasis I)

abbrev grid (P : ProbeEnd p R) : Grid f.N.G I R where
  s := P.s
  e := (f.aU.tanPt P.comm).symm.trans (b.coord P.r)

def along (P : ProbeEnd p R) : f.N.G.pt P.s →+ f.A.pt (Sp.pt P.r) :=
  (f.aU.pt P.comm).symm.toAddMonoidHom.comp
    (f.N.G.map (invU R) (show P.s.map (invU R) = _ from rfl))

lemma pt_along (P : ProbeEnd p R) (x : f.N.G.pt P.s) :
    f.aU.pt P.comm (f.along P x) = f.N.G.map (invU R) rfl x :=
  AddEquiv.apply_symm_apply ..

variable {P : ProbeEnd p R} {P' : ProbeEnd p R'} {g : R →+* R'}

lemma along_map (h : P.Maps P' g) (x : f.N.G.pt P.s) :
    f.along P' (f.N.G.map _ h.s x) = f.A.map _ h.pt (f.along P x) := by
  apply (f.aU.pt P'.comm).injective
  rw [pt_along, f.aU.pt_map P.comm P'.comm (Lmap g) h.pt h.si, pt_along,
    AGp.map_map, AGp.map_map]
  exact DFunLike.congr_fun (AGp.map_congr (Lmap_invU g).symm) _

lemma e_tanMap (h : P.Maps P' g) (t : f.N.G.Tan (P.s.map (invU R))) :
    (f.grid b P').e (f.N.G.tanMap _ h.si t) =
      Lmap g ∘ (f.grid b P).e t := by
  obtain ⟨v,rfl⟩ := (f.aU.tanPt P.comm).surjective t
  simp only [grid, LinearEquiv.trans_apply]
  rw [← f.aU.tan_tanMap P.comm P'.comm (Lmap g) h.pt h.si,
    LinearEquiv.symm_apply_apply, LinearEquiv.symm_apply_apply,
    b.coord_tanMap]

lemma coord_tanMap (h : P.Maps P' g) (t : f.N.G.Tan P.s) :
    (f.grid b P').coord (f.N.G.tanMap _ h.s t) =
      Lmap g ∘ (f.grid b P).coord t := by
  change (f.grid b P').e (f.N.G.tanMap (invU R') rfl (f.N.G.tanMap _ h.s t)) =
    Lmap g ∘ (f.grid b P).e (f.N.G.tanMap (invU R) rfl t)
  rw [← e_tanMap f b h, AGp.tanMap_tanMap, AGp.tanMap_tanMap]
  exact congrArg _ (AGp.tanMap_congr (Lmap_invU g).symm _)

lemma at_map (h : P.Maps P' g) {t : f.N.G.Tan P.s} {c v}
    (ht : (f.grid b P).At c t v) :
    (f.grid b P').At c (f.N.G.tanMap _ h.s t) (PowerSeries.map g ∘ v) := by
  intro i
  rw [coord_tanMap f b h, Function.comp_apply, ht, ← RingHom.comp_apply, Lmap_invU]
  simp [u]

lemma hits_map (h : P.Maps P' g) {x : f.N.G.pt P.s} {c j v}
    (hx : (f.grid b P).Hits c j x v) :
    (f.grid b P').Hits c j (f.N.G.map _ h.s x) (PowerSeries.map g ∘ v) := by
  obtain ⟨t, m, ht⟩ := hx
  exact ⟨_, m.map _ (by simp [u]) h.s, f.at_map b h ht⟩

def BothGaps (v : Bool) (c : ℕ) : Prop :=
  (f.grid b (ar p v)).Gap c ∧ (f.grid b (geo p v)).Gap c

def slack (v : Bool) : ℕ := Classical.epsilon (f.BothGaps b v)

def disk (P : ProbeEnd p R) (c j : ℕ) : AddSubgroup (f.A.pt (Sp.pt P.r)) :=
  ((f.grid b P).cell c j).map (f.along P)

lemma disk_map (h : P.Maps P' g) {c j} {x} (hx : x ∈ f.disk b P c j) :
    f.A.map _ h.pt x ∈ f.disk b P' c j := by
  obtain ⟨x, ⟨_, hx⟩, rfl⟩ := hx
  exact ⟨_, ⟨_, f.hits_map b h hx⟩, f.along_map h x⟩

lemma tipg_full (p : ℕ) [Fact p.Prime] (v : Bool) :
    (tipg p v).map (lg p).subtype = Sp.pt (geo p v).r :=
  Sp.pt_map ..

def expandDisk (v : Bool) :
    f.A.pt (tipg p v) →+ f.A.pt (Sp.pt (geo p v).r) :=
  f.A.map _ (tipg_full p v)
lemma expandDisk_base (v : Bool) (x : f.A.pt (tip p v)) :
    f.expandDisk v (f.A.map _ (tip_map_cL p v) x) =
      f.A.map _ (maps_geo p v).pt x := by
  rw [expandDisk, AGp.map_map]
  rfl

lemma expandDisk_frob (v : Bool) (x : f.A.pt (tipg p v)) :
    f.expandDisk v (f.A.map _ (tipg_map_φL p v) x) =
      f.A.map _ (geo_φ p v).pt (f.expandDisk v x) := by
  rw [expandDisk, AGp.map_map, AGp.map_map]
  rfl

/-- The deep local condition, using the image of the deep cells of
the integral points. Geometrically we preimage along the inclusion of
the periodic Laurent series in all series. -/
def deep (j : ℕ) : Condition f.A where
  ar v := f.disk b (ar p v) (f.slack b v) j
  geo v := (f.disk b (geo p v) (f.slack b v) j).comap (f.expandDisk v)
  base_mem v _ hx := by
    rw [AddSubgroup.mem_comap, expandDisk_base]
    exact f.disk_map b (maps_geo p v) hx
  frob_mem v _ hx := by
    rw [AddSubgroup.mem_comap, expandDisk_frob]
    exact f.disk_map b (geo_φ p v) hx

end OAI.AlgebraicGeometry.FunctionFieldBSD.Family
