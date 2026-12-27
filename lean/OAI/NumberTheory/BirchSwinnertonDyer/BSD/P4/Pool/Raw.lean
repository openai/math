module
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Pool.SeriesImpl.SeriesImpl
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Pool.Series
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Wide.Frame


public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Pool
open Log _root_.CategoryTheory CategoryTheory

/-- Packed series (implementation via horizontal trials). -/
noncomputable def series (C : Context) : Series C := by
  exact SeriesImpl.bundle C

@[expose] section

variable {C : Context} (P : Pool C) (V W : Primary)

/-- Full realization. -/
def D : Raw C.R.A := (series C).D P V
/-- Filtration (step zero). -/
def F : Raw C.R.A := (series C).F P V
/-- Lie quotient. -/
def J : Raw C.R.A := (series C).J P V
/-- Negative realization. -/
def N : Raw C.R.A := (series C).N P V

def incF : P.F V ⟶ P.D V := (series C).incF P V
def projJ : P.D V ⟶ P.J V := (series C).projJ P V

def split : Wide.Splitting (P.incF V) (P.projJ V) :=
  (series C).split P V

def projF : P.D V ⟶ P.F V := (P.split V).r
def incJ : P.J V ⟶ P.D V := (P.split V).s

@[simp] theorem split_r : (P.split V).r = P.projF V := rfl
@[simp] theorem split_s : (P.split V).s = P.incJ V := rfl

@[reassoc (attr := simp)] theorem incF_projJ : P.incF V ≫ P.projJ V = 0 :=
  (P.split V).zero

@[reassoc (attr := simp)] theorem incJ_projF : P.incJ V ≫ P.projF V = 0 :=
  (P.split V).s_r

@[reassoc (attr := simp)] theorem incF_projF : P.incF V ≫ P.projF V = 𝟙 _ :=
  (P.split V).i_r

@[reassoc (attr := simp)] theorem incJ_projJ : P.incJ V ≫ P.projJ V = 𝟙 _ :=
  (P.split V).s_p

theorem total : P.projF V ≫ P.incF V + P.projJ V ≫ P.incJ V = 𝟙 _ :=
  (P.split V).total

instance : Mono (P.incF V) := (P.split V).ses.mono
instance : Epi (P.projJ V) := (P.split V).ses.epi

/-- Full geometric action. -/
def dmap : Coeff.GeoMap V.obj W.obj →+ (P.D V ⟶ P.D W) :=
  (series C).dmap P V W

def fmap : Coeff.GeoMap V.obj W.obj →+ (P.F V ⟶ P.F W) where
  toFun f := P.incF V ≫ P.dmap V W f ≫ P.projF W
  map_zero' := by simp
  map_add' _ _ := by rw [map_add, Preadditive.add_comp, Preadditive.comp_add]

def jmap : Coeff.GeoMap V.obj W.obj →+ (P.J V ⟶ P.J W) where
  toFun f := P.incJ V ≫ P.dmap V W f ≫ P.projJ W
  map_zero' := by simp
  map_add' _ _ := by rw [map_add, Preadditive.add_comp, Preadditive.comp_add]

@[simp] theorem dmap_id : P.dmap V V (.id _) = 𝟙 _ :=
  (series C).d_id ..

theorem dmap_comp (T : Primary) f g :
    P.dmap V T (Coeff.GeoMap.comp g f) = P.dmap V W f ≫ P.dmap W T g :=
  (series C).d_comp ..

variable (f : Coeff.GeoMap V.obj W.obj)

@[reassoc] theorem dmap_filtered :
    P.incF V ≫ P.dmap V W f ≫ P.projJ W = 0 :=
  (series C).filtered ..

theorem fmap_def :
    P.fmap V W f = P.incF V ≫ P.dmap V W f ≫ P.projF W := rfl

theorem jmap_def :
    P.jmap V W f = P.incJ V ≫ P.dmap V W f ≫ P.projJ W := rfl

@[reassoc] theorem fmap_incF :
    P.fmap V W f ≫ P.incF W = P.incF V ≫ P.dmap V W f := by
  have h := congrArg (fun e => (P.incF V ≫ P.dmap V W f) ≫ e) (P.total W)
  simpa only [Preadditive.comp_add, Category.assoc, dmap_filtered_assoc,
    Limits.zero_comp, add_zero, Category.comp_id, fmap_def] using h

@[reassoc] theorem projJ_jmap :
    P.projJ V ≫ P.jmap V W f = P.dmap V W f ≫ P.projJ W := by
  have h := congrArg (fun e => e ≫ P.dmap V W f ≫ P.projJ W) (P.total V)
  simpa only [Preadditive.add_comp, Category.assoc, dmap_filtered, Limits.comp_zero,
    zero_add, Category.id_comp, jmap_def] using h

@[simp] theorem fmap_id : P.fmap V V (.id _) = 𝟙 _ := by simp [fmap_def]
@[simp] theorem jmap_id : P.jmap V V (.id _) = 𝟙 _ := by simp [jmap_def]

theorem fmap_comp (T : Primary) f g :
    P.fmap V T (Coeff.GeoMap.comp g f) = P.fmap V W f ≫ P.fmap W T g := by
  rw [← cancel_mono (P.incF T), fmap_incF, Category.assoc, fmap_incF, fmap_incF_assoc,
    dmap_comp P _ W]

theorem jmap_comp (T : Primary) f g :
    P.jmap V T (Coeff.GeoMap.comp g f) = P.jmap V W f ≫ P.jmap W T g := by
  rw [← cancel_epi (P.projJ V), projJ_jmap, projJ_jmap_assoc, projJ_jmap,
    dmap_comp P _ W, Category.assoc]

section Primary
variable {V W}

def mapD (g : V ⟶ W) : P.D V ⟶ P.D W :=
  P.dmap V W g.hom.geo

@[simp] theorem mapD_id : P.mapD (𝟙 V) = 𝟙 _ :=
  P.dmap_id V

theorem mapD_comp {T} (g : V ⟶ W) (h : W ⟶ T) :
    P.mapD (g ≫ h) = P.mapD g ≫ P.mapD h :=
  P.dmap_comp V W T g.hom.geo h.hom.geo

@[instance_reducible]
def funD : Primary ⥤ Raw C.R.A where
  obj := P.D
  map := P.mapD
  map_id _ := P.mapD_id
  map_comp := P.mapD_comp

@[simp] theorem funD_obj : P.funD.obj V = P.D V := rfl
@[simp] theorem funD_map (g : V ⟶ W) : P.funD.map g = P.mapD g := rfl

instance : P.funD.Additive where
  map_add := by
    intro V W g h
    exact map_add (P.dmap V W) g.hom.geo h.hom.geo

def mapF (g : V ⟶ W) : P.F V ⟶ P.F W :=
  P.fmap V W g.hom.geo

@[simp] theorem mapF_id : P.mapF (𝟙 V) = 𝟙 _ :=
  P.fmap_id V

theorem mapF_comp {T} (g : V ⟶ W) (h : W ⟶ T) :
    P.mapF (g ≫ h) = P.mapF g ≫ P.mapF h :=
  P.fmap_comp V W T g.hom.geo h.hom.geo

@[instance_reducible]
def funF : Primary ⥤ Raw C.R.A where
  obj := P.F
  map := P.mapF
  map_id _ := P.mapF_id
  map_comp := P.mapF_comp

@[simp] theorem funF_obj : P.funF.obj V = P.F V := rfl
@[simp] theorem funF_map (g : V ⟶ W) : P.funF.map g = P.mapF g := rfl

instance : P.funF.Additive where
  map_add := by
    intro V W g h
    exact map_add (P.fmap V W) g.hom.geo h.hom.geo

def mapJ (g : V ⟶ W) : P.J V ⟶ P.J W :=
  P.jmap V W g.hom.geo

@[simp] theorem mapJ_id : P.mapJ (𝟙 V) = 𝟙 _ :=
  P.jmap_id V

theorem mapJ_comp {T} (g : V ⟶ W) (h : W ⟶ T) :
    P.mapJ (g ≫ h) = P.mapJ g ≫ P.mapJ h :=
  P.jmap_comp V W T g.hom.geo h.hom.geo

@[instance_reducible]
def funJ : Primary ⥤ Raw C.R.A where
  obj := P.J
  map := P.mapJ
  map_id _ := P.mapJ_id
  map_comp := P.mapJ_comp

@[simp] theorem funJ_obj : P.funJ.obj V = P.J V := rfl
@[simp] theorem funJ_map (g : V ⟶ W) : P.funJ.map g = P.mapJ g := rfl

instance : P.funJ.Additive where
  map_add := by
    intro V W g h
    exact map_add (P.jmap V W) g.hom.geo h.hom.geo

@[reassoc] theorem mapF_incF (g : V ⟶ W) :
    P.mapF g ≫ P.incF W = P.incF V ≫ P.mapD g :=
  P.fmap_incF _ _ _

@[reassoc] theorem projJ_mapJ (g : V ⟶ W) :
    P.projJ V ≫ P.mapJ g = P.mapD g ≫ P.projJ W :=
  P.projJ_jmap _ _ _

end Primary

/-! Joint tameness and support -/

variable (C)

theorem showsD : ShowsObj C (fun P => P.D V) :=
  (series C).showsD V

theorem showsF : ShowsObj C (fun P => P.F V) :=
  (series C).showsF V

theorem showsJ : ShowsObj C (fun P => P.J V) :=
  (series C).showsJ V

theorem showsN : ShowsObj C (fun P => P.N V) :=
  (series C).showsN V

theorem shows_incF : Shows C (fun P => P.incF V) :=
  (series C).shows_incF V

theorem shows_projF : Shows C (fun P => P.projF V) :=
  (series C).shows_projF V

theorem shows_incJ : Shows C (fun P => P.incJ V) :=
  (series C).shows_incJ V

theorem shows_projJ : Shows C (fun P => P.projJ V) :=
  (series C).shows_projJ V

theorem shows_dmap : Shows C (fun P => P.dmap V W f) :=
  (series C).shows_dmap V W f

theorem shows_fmap : Shows C (fun P => P.fmap V W f) :=
  (shows_incF C V).comp ((shows_dmap C V W f).comp (shows_projF C W))

theorem shows_jmap : Shows C (fun P => P.jmap V W f) :=
  (shows_incJ C V).comp ((shows_dmap C V W f).comp (shows_projJ C W))

variable {V W}

theorem shows_mapD (g : V ⟶ W) : Shows C (fun P => P.mapD g) :=
  shows_dmap C V W _

theorem shows_mapF (g : V ⟶ W) : Shows C (fun P => P.mapF g) :=
  shows_fmap C V W _

theorem shows_mapJ (g : V ⟶ W) : Shows C (fun P => P.mapJ g) :=
  shows_jmap C V W _

variable {C} (V W)

theorem overD : (P.D V).over P.support := (showsD C V).over P

theorem overF : (P.F V).over P.support := (showsF C V).over P

theorem overJ : (P.J V).over P.support := (showsJ C V).over P

theorem overN : (P.N V).over P.support := (showsN C V).over P

end

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Pool
