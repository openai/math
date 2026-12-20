module
import OAI.NumberTheory.BSD.Cat.Xfer
public import OAI.NumberTheory.BSD.C03.Place.Defs
public import OAI.NumberTheory.BSD.C03.Place.Local
public import OAI.NumberTheory.BSD.C03.Transport.Link
public import OAI.NumberTheory.BSD.C03.Transport.Torsion

@[expose] public section
noncomputable section

open OAI.NumberTheory.ShaFiniteness Stage Stage.Obj OAI.NumberTheory.HeckeWeil.AR Function Filter
open scoped Topology

namespace OAI.NumberTheory.BSD.AC

namespace Transport

variable {ι : Type*} {u : Ultrafilter ι}
variable {A : ι → AC} {B : AC} [∀ i, (A i).Tensor] [B.Tensor]
variable (P : Transport u A B)

/-- Places with compatible twists. -/
structure BarePlaceLink (v : ∀ i, (A i).BarePlace) (w : B.BarePlace) : Prop where
  tendsto_n : Tendsto (fun i => (v i).n) u (𝓝 w.n)
  twist (t : ℝ) {X x} (l : P.Link X x) :
    ∃ l' : P.Link (fun i => (v i).tw t (X i)) (w.tw t x), l'.fiber = l.fiber

namespace Link
variable {P} {v : ∀ i, (A i).BarePlace} {w : B.BarePlace}
variable {X Y Z : ∀ i, (A i).Bundle} {x y z : B.Bundle}
variable (l : P.Link X x) (m : P.Link Y y)
variable (hv : P.BarePlaceLink v w) (t : ℝ)

/-- Link for the twisted bundles, preserving the fiber link. -/
@[implicit_reducible, xfer]
def tw : P.Link (fun i => (v i).tw t (X i)) (w.tw t x) :=
  (hv.twist t l).choose.copy _ (hv.twist t l).choose_spec

@[acproj] theorem tw_fiber : (l.tw hv t).fiber = l.fiber := rfl

variable {l m}
@[xfer]
theorem relHom.tw {f : ∀ i, X i ⟶ᵦ Y i} {g : x ⟶ᵦ y} (h : l.relHom m f g) :
    (l.tw hv t).relHom (m.tw hv t) (fun i => (v i).twHom t (f i)) (w.twHom t g) :=
  relHom_iff_fiber.mpr h.fiber

@[xfer]
theorem relIso.tw {e : ∀ i, X i ≅ᵦ Y i} {d : x ≅ᵦ y} (h : l.relIso m e d) :
    (l.tw hv t).relIso (m.tw hv t) (fun i => (v i).twIso t (e i)) (w.twIso t d) :=
  relIso_iff_fiber.mpr h.fiber

variable (l m)

@[xfer]
theorem rel_enterHom {t : ℝ} (ht : t ≤ 0) :
    (l.tw hv t).relHom l (fun i => (v i).enterHom ht (X i)) (w.enterHom ht x) :=
  relHom_iff_fiber.mpr l.fiber.rel_id

@[xfer]
theorem rel_enter {t : ℝ} (ht : t ≤ 0) :
    (l.tw hv t).obj.relHom l.obj (fun i => (v i).enter ht (X i).obj) (w.enter ht x.obj) :=
  (l.rel_enterHom hv ht).obj

include hv in
theorem exists_red :
    ∃ r : P.T.Link (fun i => (v i).R t (X i)) (w.R t x),
      l.obj.relHom (P.up r) (fun i => (v i).proj t (X i).obj) (w.proj t x.obj) := by
  have ht := neg_nonpos.mpr (le_max_right t 0)
  obtain ⟨n, hn⟩ := P.exists_link_coker (l.tw hv _).obj l.obj
    (fun i => (v i).enter ht (X i).obj) (fun i => (v i).proj t (X i).obj) (w.proj t x.obj)
    (fun i => ⟨(v i).enter_injective _ (X i).free, ((v i).ker_proj _ _).symm,
      (v i).proj_surjective _ _⟩)
    (by rw [(l.rel_enter hv ht).eq]; exact ⟨(w.ker_proj _ _).symm, w.proj_surjective _ _⟩)
  exact ⟨P.down n (fun i => (v i).vol_R t (X i)), hn⟩

/-- The induced T-link of reductions. -/
@[xfer, no_expose]
def red : P.T.Link (fun i => (v i).R t (X i)) (w.R t x) :=
  (l.exists_red hv t).choose

@[xfer]
theorem rel_red_proj :
    l.obj.relHom (P.up (l.red hv t)) (fun i => (v i).proj t (X i).obj) (w.proj t x.obj) :=
  (l.exists_red hv t).choose_spec

theorem eq_up_red {r : P.C.Link (fun i => (v i).R t (X i)) (w.R t x)}
    (h : l.obj.relHom r (fun i => (v i).proj t (X i).obj) (w.proj t x.obj)) :
    r = P.up (l.red hv t) := by
  apply Stage.Transport.Link.eq_of_rel_id
  exact h.of_comp_surjective (w.proj_surjective _ _) (l.rel_red_proj hv t)

theorem eq_red {r : P.T.Link (fun i => (v i).R t (X i)) (w.R t x)}
    (h : l.obj.relHom (P.up r) (fun i => (v i).proj t (X i).obj) (w.proj t x.obj)) :
    r = l.red hv t :=
  congrArg (fun q => P.down q r.adm.2) (l.eq_up_red hv t h)

@[xfer]
theorem rel_shorter {s t : ℝ} (hst : s ≤ t) :
    (l.red hv t).relHom (l.red hv s)
      (fun i => (v i).shorter hst (X i).obj) (w.shorter hst x.obj) :=
  P.up_relHom.mp <| (l.rel_red_proj hv t).of_comp_surjective
    (w.proj_surjective _ _) (l.rel_red_proj hv s)

theorem rel_red_map {f : ∀ i, (X i).obj ⟶ₒ (Y i).obj} {g : x.obj ⟶ₒ y.obj}
    (h : l.obj.relHom m.obj f g) :
    (l.red hv t).relHom (m.red hv t)
      (fun i => ((v i).red t).map (f i)) ((w.red t).map g) :=
  P.up_relHom.mp <| (l.rel_red_proj hv t).of_comp_surjective
    (w.proj_surjective _ _) ((m.rel_red_proj hv t).comp h)

theorem rel_red_mapIso {e : ∀ i, (X i).obj ≅ₒ (Y i).obj} {d : x.obj ≅ₒ y.obj}
    (h : l.obj.relIso m.obj e d) :
    (l.red hv t).relIso (m.red hv t)
      (fun i => ((v i).red t).mapIso (e i)) ((w.red t).mapIso d) :=
  l.rel_red_map m hv t h.hom

variable {l m}

@[xfer]
theorem relHom.red {f : ∀ i, X i ⟶ᵦ Y i} {g : x ⟶ᵦ y} (h : l.relHom m f g) :
    (l.red hv t).relHom (m.red hv t)
      (fun i => ((v i).red t).map (f i).obj) ((w.red t).map g.obj) :=
  l.rel_red_map m hv t h.obj

@[xfer]
theorem relIso.red {e : ∀ i, X i ≅ᵦ Y i} {d : x ≅ᵦ y} (h : l.relIso m e d) :
    (l.red hv t).relIso (m.red hv t)
      (fun i => ((v i).red t).mapIso (e i).obj) ((w.red t).mapIso d.obj) :=
  l.rel_red_mapIso m hv t h.obj

end Link

/-- Places compatible also with extended specialization. -/
structure PlaceLink (v : ∀ i, (A i).Place) (w : B.Place) : Prop
    extends P.BarePlaceLink (fun i => v i) w where
  spec (t : ℝ) {X x} (l : P.Link X x) {U u₀} :
    l.fiber.relCut U u₀ →
    (l.red toBarePlaceLink t).relCut (fun i => (v i).spec t (X i) (U i)) (w.spec t x u₀)

variable {P} {v : ∀ i, (A i).Place} {w : B.Place}

attribute [xfer_relation] PlaceLink
attribute [xfer] PlaceLink.spec

@[xfer]
theorem PlaceLink.bare (hv : P.PlaceLink v w) : P.BarePlaceLink (fun i => v i) w :=
  hv.toBarePlaceLink

end Transport
end OAI.NumberTheory.BSD.AC
