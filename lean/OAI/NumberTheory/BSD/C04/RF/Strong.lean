module
public import OAI.NumberTheory.BSD.C04.RF.Action
public import OAI.NumberTheory.BSD.C04.Slot.API
public import OAI.NumberTheory.BSD.C04.BDiag.Tensor
public import OAI.NumberTheory.BSD.C03.Strong.Defs
public import OAI.NumberTheory.BSD.C03.Strong.Amp
public import OAI.NumberTheory.BSD.C03.Strong.Tens
public import OAI.NumberTheory.BSD.Cat.Neutral.Closure
import OAI.NumberTheory.BSD.C03.Place.Cylinder
import OAI.NumberTheory.BSD.C03.Strong.Pressure
import OAI.NumberTheory.BSD.C03.Strong.Sat
import OAI.NumberTheory.BSD.Cat.Neutral.Semistable

/-!
# Restriction families under extension and amplification

* `AC.Map.RFProps` for strong extensions respecting places, identity,
  composition, and tensor with neutral bundles.
* `BDiag.Pre`, `BDiag.Full`: reflection along appropriate maps;
  stability under isomorphism; stability under right/left amplification.
* `N.rfRten V hN` action on the restriction stage (`N` a neutral bundle).
  Its exact functor `(N.rfRten V hN).rf` sends diagrams to right tensor
  products by definition. Similarly `rfLten`.
* `DLink.rel_cross` for any arithmetic map (matching just a bare place;
  in the target require a pre-family in order to have uniqueness).
* `DLink.rten`, `DLink.lten` for monoidal maps.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

open OAI.NumberTheory.ShaFiniteness Stage Obj
namespace OAI.NumberTheory.BSD
open AC

variable {A A' A'' : AC} {pr : Set Nat.Primes} {F : Map A A'} {H : Map A' A''}
variable {k j : ℝ}
variable {X Y : RDiag A pr} {X' : RDiag A' pr}

section Cross

variable [SlotAPI] {B C : Box} {p : pr} {s : ℝ}

theorem AC.Map.DLink.rel_cross [A'.Tensor] {V' : PlaceEnv A' pr} {v : A.BarePlace}
    (l : F.DLink X X') (hv : F.BarePlaceLink v (V'.place p)) (hx' : X'.Pre V')
    (hc : X.HasCross v s B C) (w : ℝ) :
    ((l.slot B w).red hv s).relHom ((l.slot C w).red hv s)
      (X.cross v s B C w) (X'.cross (V'.place p) s B C w) :=
  (hx'.cross_eq (BDiag.IsCross.map hc l hv) w).symm

theorem BDiag.HasCross.reflect [A.Tensor] {V : PlaceEnv A pr} {v' : A'.BarePlace}
    [F.C.Faithful] (hc : X'.HasCross v' s B C) (l : F.DLink X X')
    (hv : F.BarePlaceLink (V.place p) v') (hx : X.Pre V) :
    X.HasCross (V.place p) s B C := by
  rw [hx.hasCross_iff]
  filter_upwards with w
  apply CanCross.reflect _ l hv
  unfold CanCross
  rw [← hc.eval w]
  exact Obj.Hom.ker_le_comap _ (X'.cross v' s B C w).ker

end Cross

variable [A.Tensor] [A'.Tensor] [A''.Tensor]
variable {V : PlaceEnv A pr} {V' : PlaceEnv A' pr} {V'' : PlaceEnv A'' pr}

namespace AC.Map

theorem RFProps.faithfulC (hp : F.RFProps V V' k) (hk : k ≠ 0) : F.C.Faithful := by
  have : F.G.Faithful := hp.scales.faithful hk
  exact hp.degree.faithful hk

theorem RFProps.comp (hq : H.RFProps V' V'' j) (hp : F.RFProps V V' k) :
    (H.comp F).RFProps V V'' (j * k) where
  scales := hq.scales.comp hp.scales
  degree := ⟨fun Z => by
    change A''.degree (H.C.obj (F.C.obj Z)) = _
    simp only [hq.degree.degree_obj, hp.degree.degree_obj, zero_mul, add_zero, mul_assoc]⟩
  neutral {B B''} l h :=
    (hq.neutral (H.root _) (hp.neutral (F.root B) h)).iso
      (((H.root _).comp (F.root B)).change l)
  place p := (hq.place p).comp (hp.place p)

theorem rfProps (F : Map A A') [F.G.Vol] [F.PresDegree] [F.PresTilt]
    (h : ∀ p, F.BarePlaceLink (V.place p) (V'.place p)) :
    F.RFProps V V' 1 where
  scales := F.G.scales_one
  degree := F.degree
  neutral l := l.neutral_iff.mpr
  place := h

end AC.Map

theorem AC.Strong.rfProps (s : Strong A A')
    (h : ∀ p, s.BarePlaceLink (V.place p) (V'.place p)) :
    s.RFProps V V' 1 :=
  s.toMap.rfProps h

namespace BDiag

theorem Pre.reflect (h : X'.Pre V') (l : F.DLink X X') (hs : F.G.Scales k)
    (hd : F.Degree k 0) (hp : ∀ p, F.BarePlaceLink (V.place p) (V'.place p)) (hk : 0 < k) :
    X.Pre V := by
  have : F.G.Faithful := hs.faithful hk.ne'
  have : F.C.Faithful := hd.faithful hk.ne'
  exact h.reflect_aux l hs hd hp hk
    (fun w => (l.tape w).reflect_neutral hd hk (h.tape_neutral w))

theorem Full.reflect (h : X'.Full V') (l : F.DLink X X') (hs : F.G.Scales k)
    (hd : F.Degree k 0) (hp : ∀ p, F.BarePlaceLink (V.place p) (V'.place p)) (hk : 0 < k) :
    X.Full V := by
  have : F.G.Faithful := hs.faithful hk.ne'
  have : F.C.Faithful := hd.faithful hk.ne'
  exact h.reflect_aux l hs hd hp hk
    (fun w => (l.tape w).reflect_neutral hd hk (h.tape_neutral w))

end BDiag

namespace AC.Map.DLink

theorem pre_iff (l : F.DLink X X') (hp : F.RFProps V V' k) (hk : k ≠ 0) :
    X'.Pre V' ↔ X.Pre V :=
  ⟨fun h => h.reflect l hp.scales hp.degree hp.place (hp.scales.nonneg.lt_of_ne hk.symm),
    fun h => h.map l hp⟩

theorem full_iff (l : F.DLink X X') (hp : F.RFProps V V' k) (hk : k ≠ 0) :
    X'.Full V' ↔ X.Full V :=
  ⟨fun h => h.reflect l hp.scales hp.degree hp.place (hp.scales.nonneg.lt_of_ne hk.symm),
    fun h => h.map l hp⟩

end AC.Map.DLink

theorem AC.Map.RFProps.id (V : PlaceEnv A pr) : (Map.id A).RFProps V V 1 :=
  (Map.id A).rfProps (fun _ => .id _)

theorem BDiag.Pre.of_iso (h : X.Pre V) (e : X ≅ᴰ Y) : Y.Pre V :=
  h.map ((Map.DLink.id X).relink e) (.id V)

theorem BDiag.Full.of_iso (h : X.Full V) (e : X ≅ᴰ Y) : Y.Full V :=
  h.map ((Map.DLink.id X).relink e) (.id V)

/-! ## Right amplification -/

variable {I : Type} {E : I → I → Type}

namespace AC.Bundle

variable (N : A.Bundle) {B D : A.Bundle}

theorem rel_tensRight_id (f : B ⟶ᵦ D) :
    (N.tensRightLink B).relHom (N.tensRightLink D) f (f.tens N.id) :=
  N.obj.tensRight.root_rel_map f.obj

@[implicit_reducible]
def tensRightDLink (D : BDiag A E) :
    N.tensRight.DLink D (D.rten N) where
  app i := N.tensRightLink (D.obj i)
  arrow e := N.rel_tensRight_id (D.map e)

@[acproj] theorem tensRightDLink_app (D : BDiag A E) (i) :
    (N.tensRightDLink D).app i = N.tensRightLink (D.obj i) := rfl

theorem tensRightDLink_relHom {D D' : BDiag A E} (f : D ⟶ᴰ D') :
    (N.tensRightDLink D).relHom (N.tensRightDLink D') f (f.rten N.id) :=
  fun i => N.rel_tensRight_id (f.app i)

theorem tensRightDLink_relIso {D D' : BDiag A E} (e : D ≅ᴰ D') :
    (N.tensRightDLink D).relIso (N.tensRightDLink D') e (e.rten (.refl N)) :=
  N.tensRightDLink_relHom e.hom

end AC.Bundle

namespace AC.Bundle

variable (N : A.Bundle) {B D : A.Bundle}
variable {v : A.BarePlace} [v.IsMonoidal] {f : B ⟶ᵦ D}

theorem Hom.Sharp.tens_right (hf : f.Sharp v) : (f.tens N.id).Sharp v :=
  hf.map (N.rel_tensRight_id f) (BarePlace.barePlaceLink_tensRight v N) N.tensRight_degree

theorem Hom.Depth.tens_right {lo hi} (hf : f.Depth v lo hi) :
    (f.tens N.id).Depth v lo hi :=
  hf.map (N.rel_tensRight_id f) (BarePlace.barePlaceLink_tensRight v N) N.tensRight_degree

variable [A.Ntensor]

theorem tensRight_rfProps (V : PlaceEnv A pr) (hN : N.Neutral) :
    N.tensRight.RFProps V V N.rank where
  scales := N.tensRight_scales
  degree := by simpa [hN.mass_zero] using N.tensRight_degree
  neutral {B _} l h := (h.tens hN).iso ((N.tensRightLink B).change l)
  place p := BarePlace.barePlaceLink_tensRight (V.place p) N

end AC.Bundle

section
variable [A.Ntensor]

theorem BDiag.Pre.rten (h : X.Pre V) {N : A.Bundle} (hN : N.Neutral) :
    (X.rten N).Pre V :=
  h.map (N.tensRightDLink X) (N.tensRight_rfProps V hN)

theorem BDiag.Full.rten (h : X.Full V) {N : A.Bundle} (hN : N.Neutral) :
    (X.rten N).Full V :=
  h.map (N.tensRightDLink X) (N.tensRight_rfProps V hN)

namespace AC.Bundle

variable [A.RFExact]
variable (N : A.Bundle) (V : PlaceEnv A pr) (hN : N.Neutral)

/-- Preferred action of right amplification (vertices defeq tensor). -/
@[implicit_reducible]
def rfRten (hN : N.Neutral) : N.tensRight.RFAction V V :=
  .ofObj (fun X => (X.rf.rten N).rfObj (X.rfFull.rten hN))
    (fun X => N.tensRightDLink X.rf)

@[acproj] theorem rfRten_obj_rf (Z) :
    ((N.rfRten V hN).rf.obj Z).rf = Z.rf.rten N := rfl

@[acproj] theorem rfRten_droot (Z) :
    (N.rfRten V hN).droot Z = N.tensRightDLink Z.rf := rfl

theorem rfRten_map_rf {Z Z'} (g : Z ⟶ₒ Z') :
    ((N.rfRten V hN).rf.map g).rf = g.rf.rten N.id :=
  ((N.rfRten V hN).rel_map g).unique (N.tensRightDLink_relHom _)

theorem rfRten_mapIso_rf {Z Z'} (e : Z ≅ₒ Z') :
    ((N.rfRten V hN).rf.mapIso e).rf = e.rf.rten (.refl N) :=
  ((N.rfRten V hN).rel_mapIso e).unique (N.tensRightDLink_relIso _)

theorem rfRten_scales : (N.rfRten V hN).rf.Scales N.rank :=
  (N.rfRten V hN).scales N.tensRight_scales

end AC.Bundle
end

/-! ## Left amplification -/

namespace AC.Bundle

variable (N : A.Bundle) {B D : A.Bundle}

theorem rel_tensLeft_id (f : B ⟶ᵦ D) :
    (N.tensLeftLink B).relHom (N.tensLeftLink D) f (N.id.tens f) :=
  N.obj.tensLeft.root_rel_map f.obj

@[implicit_reducible]
def tensLeftDLink (D : BDiag A E) :
    N.tensLeft.DLink D (D.lten N) where
  app i := N.tensLeftLink (D.obj i)
  arrow e := N.rel_tensLeft_id (D.map e)

@[acproj] theorem tensLeftDLink_app (D : BDiag A E) (i) :
    (N.tensLeftDLink D).app i = N.tensLeftLink (D.obj i) := rfl

theorem tensLeftDLink_relHom {D D' : BDiag A E} (f : D ⟶ᴰ D') :
    (N.tensLeftDLink D).relHom (N.tensLeftDLink D') f (f.lten N.id) :=
  fun i => N.rel_tensLeft_id (f.app i)

theorem tensLeftDLink_relIso {D D' : BDiag A E} (e : D ≅ᴰ D') :
    (N.tensLeftDLink D).relIso (N.tensLeftDLink D') e (e.lten (.refl N)) :=
  N.tensLeftDLink_relHom e.hom

end AC.Bundle

namespace AC.Bundle

variable (N : A.Bundle) {B D : A.Bundle}
variable {v : A.BarePlace} [v.IsMonoidal] {f : B ⟶ᵦ D}

theorem Hom.Sharp.tens_left (hf : f.Sharp v) : (N.id.tens f).Sharp v :=
  hf.map (N.rel_tensLeft_id f) (BarePlace.barePlaceLink_tensLeft v N) N.tensLeft_degree

theorem Hom.Depth.tens_left {lo hi} (hf : f.Depth v lo hi) :
    (N.id.tens f).Depth v lo hi :=
  hf.map (N.rel_tensLeft_id f) (BarePlace.barePlaceLink_tensLeft v N) N.tensLeft_degree

variable [A.Ntensor]

theorem tensLeft_rfProps (V : PlaceEnv A pr) (hN : N.Neutral) :
    N.tensLeft.RFProps V V N.rank where
  scales := N.tensLeft_scales
  degree := by simpa [hN.mass_zero] using N.tensLeft_degree
  neutral {B _} l h := (hN.tens h).iso ((N.tensLeftLink B).change l)
  place p := BarePlace.barePlaceLink_tensLeft (V.place p) N

end AC.Bundle

section
variable [A.Ntensor]

theorem BDiag.Pre.lten (h : X.Pre V) {N : A.Bundle} (hN : N.Neutral) :
    (X.lten N).Pre V :=
  h.map (N.tensLeftDLink X) (N.tensLeft_rfProps V hN)

theorem BDiag.Full.lten (h : X.Full V) {N : A.Bundle} (hN : N.Neutral) :
    (X.lten N).Full V :=
  h.map (N.tensLeftDLink X) (N.tensLeft_rfProps V hN)

namespace AC.Bundle

variable [A.RFExact]
variable (N : A.Bundle) (V : PlaceEnv A pr) (hN : N.Neutral)

/-- Preferred action of left amplification (vertices defeq tensor). -/
@[implicit_reducible]
def rfLten (hN : N.Neutral) : N.tensLeft.RFAction V V :=
  .ofObj (fun X => (X.rf.lten N).rfObj (X.rfFull.lten hN))
    (fun X => N.tensLeftDLink X.rf)

@[acproj] theorem rfLten_obj_rf (Z) :
    ((N.rfLten V hN).rf.obj Z).rf = Z.rf.lten N := rfl

@[acproj] theorem rfLten_droot (Z) :
    (N.rfLten V hN).droot Z = N.tensLeftDLink Z.rf := rfl

theorem rfLten_map_rf {Z Z'} (g : Z ⟶ₒ Z') :
    ((N.rfLten V hN).rf.map g).rf = g.rf.lten N.id :=
  ((N.rfLten V hN).rel_map g).unique (N.tensLeftDLink_relHom _)

theorem rfLten_mapIso_rf {Z Z'} (e : Z ≅ₒ Z') :
    ((N.rfLten V hN).rf.mapIso e).rf = e.rf.lten (.refl N) :=
  ((N.rfLten V hN).rel_mapIso e).unique (N.tensLeftDLink_relIso _)

theorem rfLten_scales : (N.rfLten V hN).rf.Scales N.rank :=
  (N.rfLten V hN).scales N.tensLeft_scales

end AC.Bundle
end

end OAI.NumberTheory.BSD

/-! ## Monoidal maps -/

namespace OAI.NumberTheory.BSD.AC.Map.DLink

variable {I : Type} {E : I → I → Type}
variable {A A' : AC} [A.Tensor] [A'.Tensor]
variable {F : Map A A'} [F.Monoidal]
variable {X Y : BDiag A E} {x y : BDiag A' E} (l : F.DLink X x) (m : F.DLink Y y)
variable {M N : A.Bundle} {c d : A'.Bundle}

@[implicit_reducible]
def rten (s : F.Link M c) : F.DLink (X.rten M) (x.rten c) where
  app i := (l.app i).tens s
  arrow r := (l.arrow r).obj.tens s.obj.rel_id

@[acproj] theorem rten_app (s : F.Link M c) (i) :
    (l.rten s).app i = (l.app i).tens s := rfl

section
variable {l m} {s : F.Link M c} {t : F.Link N d}

theorem relHom.rten {f : X ⟶ᴰ Y} {f' : x ⟶ᴰ y}
    {g : M ⟶ᵦ N} {g' : c ⟶ᵦ d}
    (h : l.relHom m f f') (k : s.relHom t g g') :
    (l.rten s).relHom (m.rten t) (f.rten g) (f'.rten g') :=
  fun i => (h i).obj.tens k.obj

theorem relIso.rten {f : X ≅ᴰ Y} {f' : x ≅ᴰ y}
    {g : M ≅ᵦ N} {g' : c ≅ᵦ d}
    (h : l.relIso m f f') (k : s.relIso t g g') :
    (l.rten s).relIso (m.rten t) (f.rten g) (f'.rten g') :=
  h.hom.rten k.hom

end

@[implicit_reducible]
def lten (s : F.Link M c) : F.DLink (X.lten M) (x.lten c) where
  app i := s.tens (l.app i)
  arrow r := s.obj.rel_id.tens (l.arrow r).obj

@[acproj] theorem lten_app (s : F.Link M c) (i) :
    (l.lten s).app i = s.tens (l.app i) := rfl

section
variable {l m} {s : F.Link M c} {t : F.Link N d}

theorem relHom.lten {f : X ⟶ᴰ Y} {f' : x ⟶ᴰ y}
    {g : M ⟶ᵦ N} {g' : c ⟶ᵦ d}
    (h : l.relHom m f f') (k : s.relHom t g g') :
    (l.lten s).relHom (m.lten t) (f.lten g) (f'.lten g') :=
  fun i => k.obj.tens (h i).obj

theorem relIso.lten {f : X ≅ᴰ Y} {f' : x ≅ᴰ y}
    {g : M ≅ᵦ N} {g' : c ≅ᵦ d}
    (h : l.relIso m f f') (k : s.relIso t g g') :
    (l.lten s).relIso (m.lten t) (f.lten g) (f'.lten g') :=
  h.hom.lten k.hom

end

end OAI.NumberTheory.BSD.AC.Map.DLink

/-! ## Amplification and crossings -/

namespace OAI.NumberTheory.BSD.BDiag.Pre

open AC

variable {A : AC} [A.Tensor] [A.Ntensor] [SlotAPI] {pr : Set Nat.Primes}
variable {V : PlaceEnv A pr} {p : pr} {B C : Box} {s : ℝ}
variable {X : RDiag A pr} {N : A.Bundle}
variable (hx : X.Pre V) (hc : X.HasCross (V.place p) s B C) (hN : N.Neutral)
include hx hc hN

theorem cross_rten_map_cyl (w : ℝ)
    (U : ((V.place p).R s (X.slot B w)).Cut) :
    ((X.rten N).cross (V.place p) s B C w).map
        ((V.place p).cyl s (X.slot B w) N U) =
    (V.place p).cyl s (X.slot C w) N ((X.cross (V.place p) s B C w).map U) :=
  (((N.tensRightDLink X).rel_cross ((V.place p).barePlaceLink_tensRight N)
    (hx.rten hN) hc w).map ((V.place p).rel_cyl s (X.slot B w) N U)).unique
      ((V.place p).rel_cyl s (X.slot C w) N _)

theorem cross_rten_comap_cyl (w : ℝ)
    (U : ((V.place p).R s (X.slot C w)).Cut) :
    ((X.rten N).cross (V.place p) s B C w).comap
        ((V.place p).cyl s (X.slot C w) N U) =
    (V.place p).cyl s (X.slot B w) N ((X.cross (V.place p) s B C w).comap U) :=
  (((N.tensRightDLink X).rel_cross ((V.place p).barePlaceLink_tensRight N)
    (hx.rten hN) hc w).comap ((V.place p).rel_cyl s (X.slot C w) N U)).unique
      ((V.place p).rel_cyl s (X.slot B w) N _)

end OAI.NumberTheory.BSD.BDiag.Pre
