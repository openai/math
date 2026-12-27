module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.PoGeo.Y

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

namespace BSD.P6.PoGeo.Specimen.YPoint

open Common MvPolynomial

variable {R S T : Type} [CommRing R] [CommRing S] [CommRing T] {d : ℕ}
variable {p : Specimen d R}

abbrev base (z : p.YPoint) : PS.Point (Fin (d+1)) R := z.point

def rootVec (z : p.YPoint) : (z.base.line ^ (d+1)).carrier := z.root.val

/-- Homogeneous coordinates for a double-cover point. -/
def Coords (z : p.YPoint) (x : Fin (d+1) → R) (w : R) : Prop :=
  ∃ e : z.base.line.Frame, (∀ i, e.coord (z.base.coord i) = x i) ∧
    (e.pow (d+1)).coord z.rootVec = w

variable {z z' : p.YPoint} {x x' : Fin (d+1) → R} {w w' : R}

theorem Coords.base (h : z.Coords x w) : z.base.Coords x := by
  obtain ⟨e, hx, _⟩ := h
  exact ⟨e.coord,hx⟩

theorem coord_branch' (a : PS.Point (Fin (d+1)) R)
    (e : a.line.Frame) (hx : ∀ i, e.coord (a.coord i) = x i) :
    ((e.pow (d+1)).mul (e.pow (d+1))).coord (p.branch.app (f := .id R) a) = eval x p.Q := by
  rw [← funext hx]
  exact p.coord_branch (f := .id R) ⟨a,e⟩

theorem Coords.sq (h : z.Coords x w) : w ^ 2 = eval x p.Q := by
  obtain ⟨e,hx,rfl⟩ := h
  rw [pow_two, ← LineMod.Frame.coord_mul,
    show LineMod.tmul z.rootVec z.rootVec = _ from z.root.sq]
  exact coord_branch' _ e hx

theorem exists_coords (p : Specimen d R) (x : Fin (d+1) → R) (w : R)
    (hx : Ideal.span (Set.range x) = ⊤) (hw : w ^ 2 = eval x p.Q) :
    ∃ z : p.YPoint, z.Coords x w := by
  let a := PS.Point.mkPts x hx
  have ha : a.Coords x := PS.Point.coords_mkPts ..
  let v := ha.frame.pow (d+1)
  refine ⟨⟨a,v.coord.symm w, ?_⟩,ha.frame,ha.frame_coord,v.coord.apply_symm_apply _⟩
  apply (v.mul v).coord.injective
  rw [LineMod.Frame.coord_mul, LinearEquiv.apply_symm_apply, ← pow_two, hw]
  exact (coord_branch' _ _ ha.frame_coord).symm

def ofCoords (p : Specimen d R) (x : Fin (d+1) → R) (w : R)
    (hx : Ideal.span (Set.range x) = ⊤) (hw : w ^ 2 = eval x p.Q) : p.YPoint :=
  (exists_coords p x w hx hw).choose

theorem coords_of (p : Specimen d R) (x : Fin (d+1) → R) (w : R)
    (hx : Ideal.span (Set.range x) = ⊤) (hw : w ^ 2 = eval x p.Q) :
    (ofCoords p x w hx hw).Coords x w := (exists_coords p x w hx hw).choose_spec

theorem Coords.coord (h : z.Coords x w) (e : z.base.line.Frame)
    (he : ∀ i, e.coord (z.base.coord i) = x i) :
    (e.pow (d+1)).coord z.rootVec = w := by
  obtain ⟨e',he',hw⟩ := h
  have a : (⟨z.base,e⟩ : (canopyH d R).Total (.id R)) = ⟨z.base,e'⟩ :=
    PS.total_ext fun i => (he i).trans (he' i).symm
  rwa [eq_of_heq (LineBundle.TotalRaw.mk.inj a).2]

theorem Coords.w_unique (h : z.Coords x w) (h' : z.Coords x w') : w = w' := by
  obtain ⟨e,he,rfl⟩ := h
  exact h'.coord _ he

theorem Coords.unique (h : z.Coords x w) (h' : z'.Coords x w) : z = z' := by
  have q := h.base.unique h'.base
  obtain ⟨a,r⟩ := z
  obtain ⟨a',r'⟩ := z'
  change a = a' at q
  subst a'
  obtain ⟨e,he,hw⟩ := h
  exact congrArg (LineMod.Double.mk _) (LineMod.Root.ext
    ((e.pow (d+1)).coord.injective (hw.trans (h'.coord e he).symm)))

theorem Coords.turn (h : z.Coords x w) : z.turn.Coords x (-w) := by
  obtain ⟨e,hx,rfl⟩ := h
  exact ⟨e,hx,map_neg (e.pow (d+1)).coord z.rootVec⟩

theorem Coords.map (h : z.Coords x w) {q : Specimen d S}
    (i : R →+* S) (hi : p.bc i = q) : (z.map i hi).Coords (fun j => i (x j)) (i w) := by
  obtain ⟨e,hx,rfl⟩ := h
  have g : z.base.Maps i (z.map i hi).base := z.base.maps_map i
  refine ⟨g.trans.frame e,fun j => ?_,?_⟩
  · rw [← g.trans_coord, ← g.trans.coord, hx]
  · rw [← g.trans.frame_pow]
    exact ((g.trans.pow (d+1)).coord _ _).symm

theorem Coords.map_Y {f : R →+* S} {g : R →+* T}
    {z : p.Y.pt f} {x : Fin (d+1) → S} {w : S} (h : z.Coords x w)
    (i : S →+* T) (hi : i.comp f = g) :
    (p.Y.map i hi z).Coords (fun j => i (x j)) (i w) :=
  h.map _ (by rw [bc_bc,hi])

theorem Coords.scale (h : z.Coords x w) (a : Rˣ) :
    z.Coords ((a : R) • x) ((a : R)^(d+1)*w) := by
  obtain ⟨e,hx,rfl⟩ := h
  refine ⟨a⁻¹ • e,fun i => ?_,?_⟩ <;> simp [LineMod.Frame.coord_smul,hx]

theorem Coords.exists_scale (h : z.Coords x w) (h' : z.Coords x' w') :
    ∃ a : Rˣ, (a : R) • x = x' ∧ (a : R)^(d+1)*w = w' := by
  obtain ⟨e,he,_⟩ := id h
  obtain ⟨e',he',_⟩ := id h'
  let a := e'.ratio e
  have ha : (↑(a⁻¹) : R) • x = x' := by
    funext i
    rw [Pi.smul_apply, smul_eq_mul, ← he, ← he', ← LineMod.Frame.coord_smul]
    rw [show a • e = e' from e'.ratio_smul e]
  exact ⟨a⁻¹,ha,(h.scale _).w_unique (by rw [ha]; exact h')⟩

theorem has_coords [IsLocalRing R] (z : p.YPoint) : ∃ x w, z.Coords x w :=
  let e : z.base.line.Frame := Classical.ofNonempty
  ⟨_,_,e,fun _ => rfl,rfl⟩

def InChart (z : p.YPoint) (i : Fin (d+1)) : Prop := z.base.InChart i

theorem Coords.inChart (h : z.Coords x w) (i : Fin (d+1)) :
    z.InChart i ↔ IsUnit (x i) := h.base.inChart_iff i

theorem exists_chart [IsLocalRing R] (z : p.YPoint) : ∃ i, z.InChart i :=
  z.base.exists_inChart

namespace InChart

variable {i : Fin (d+1)} (h : z.InChart i)
include h

theorem base : z.base.InChart i := h

def X : Fin d → R := h.base.normed ∘ i.succAbove

def W : R := (h.base.frame.pow (d+1)).coord z.rootVec

theorem full : i.insertNth 1 h.X = h.base.normed := by
  funext j
  induction j using Fin.succAboveCases i <;> simp [X]

theorem coords : z.Coords (i.insertNth 1 h.X) h.W := by
  rw [h.full]; exact ⟨h.base.frame,fun _ => rfl,rfl⟩

theorem sq : h.W ^ 2 = eval h.X (p.chart i) := by rw [h.coords.sq, eval_chart]

theorem eq_of_coords {x : Fin d → R}
    (hx : z.Coords (i.insertNth 1 x) w) : h.X = x ∧ h.W = w := by
  have e := (h.base.coords_iff _ (by simp)).mp hx.base
  rw [← h.full] at e
  exact ⟨by funext j; simpa using congrFun e (i.succAbove j), h.coords.w_unique (e.symm ▸ hx)⟩

/-- Homogeneous-to-normalized scaling, multiplication rather than division. -/
theorem normalized (hx : z.Coords x w) :
    x i • i.insertNth 1 h.X = x ∧ (x i)^(d+1) * h.W = w := by
  obtain ⟨a,ha,hw⟩ := h.coords.exists_scale hx
  have hai : (a : R) = x i := by simpa using congrFun ha i
  rw [← hai]; exact ⟨ha,hw⟩

theorem ext (h' : z'.InChart i) (hx : h.X = h'.X) (hw : h.W = h'.W) : z = z' :=
  h.coords.unique (by rw [hx,hw]; exact h'.coords)

theorem turn : z.turn.InChart i := h

@[simp] theorem turn_X : h.turn.X = h.X := rfl

@[simp] theorem turn_W : h.turn.W = -h.W := (h.turn.eq_of_coords h.coords.turn).2

variable {q : Specimen d S} (f : R →+* S) (hf : p.bc f = q)

theorem map : (z.map f hf).InChart i := h.base.map f

theorem map_coords :
    (z.map f hf).Coords (i.insertNth 1 (fun j => f (h.X j))) (f h.W) := by
  convert h.coords.map f hf using 1
  funext j
  induction j using Fin.succAboveCases i <;> simp

@[simp] theorem map_X : (h.map f hf).X = fun j => f (h.X j) :=
  ((h.map f hf).eq_of_coords (h.map_coords f hf)).1

@[simp] theorem map_W : (h.map f hf).W = f h.W :=
  ((h.map f hf).eq_of_coords (h.map_coords f hf)).2

end InChart

end BSD.P6.PoGeo.Specimen.YPoint

namespace BSD.P6.PoGeo.Specimen

open Common MvPolynomial

variable {R : Type} [CommRing R] {d : ℕ}

theorem patch_span (i : Fin (d+1)) (x : Fin d → R) :
    Ideal.span (Set.range (i.insertNth 1 x)) = ⊤ := by
  rw [Ideal.eq_top_iff_one]
  exact Ideal.subset_span ⟨i, by simp⟩

def place (p : Specimen d R) (i : Fin (d+1)) (x : Fin d → R) (w : R)
    (hw : w^2 = eval x (p.chart i)) : p.YPoint :=
  YPoint.ofCoords p _ w (patch_span i x) (by rw [hw, eval_chart])

theorem coords_place (p : Specimen d R) (i : Fin (d+1)) (x : Fin d → R) (w : R)
    (hw : w^2 = eval x (p.chart i)) :
    (p.place i x w hw).Coords (i.insertNth 1 x) w :=
  YPoint.coords_of p _ w (patch_span i x) (by rw [hw, eval_chart])

theorem inChart_place (p : Specimen d R) (i : Fin (d+1)) (x : Fin d → R) (w : R)
    (hw : w^2 = eval x (p.chart i)) : (p.place i x w hw).InChart i :=
  ((p.coords_place i x w hw).inChart i).mpr (by simp)

@[simp] theorem YPoint.InChart.place {p : Specimen d R} {z : p.YPoint}
    {i : Fin (d+1)} (h : z.InChart i) : p.place i h.X h.W h.sq = z :=
  (p.coords_place _ _ _ _).unique h.coords

@[simp] theorem place_X (p : Specimen d R) (i : Fin (d+1)) (x : Fin d → R) (w : R)
    (hw : w^2 = eval x (p.chart i)) :
    (p.inChart_place i x w hw).X = x :=
  ((p.inChart_place i x w hw).eq_of_coords (p.coords_place _ _ _ _)).1

@[simp] theorem place_W (p : Specimen d R) (i : Fin (d+1)) (x : Fin d → R) (w : R)
    (hw : w^2 = eval x (p.chart i)) :
    (p.inChart_place i x w hw).W = w :=
  ((p.inChart_place i x w hw).eq_of_coords (p.coords_place _ _ _ _)).2

end BSD.P6.PoGeo.Specimen

end OAI.NumberTheory.BirchSwinnertonDyer
