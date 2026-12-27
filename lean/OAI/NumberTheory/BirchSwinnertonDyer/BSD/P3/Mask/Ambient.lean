module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Mask.Test
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Mask.Split
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Mask.Contact
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Realization.Presentation

/-!
# Ambient class calculations for integral masks
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Mask

open _root_.OAI.NumberTheory.BirchSwinnertonDyer
open _root_.CategoryTheory CategoryTheory BSD.P2 Probe

/-! Gluing calculations -/

section

universe u
variable {P : Probe.{u}} {X Y : P.RAb}

/-- Build a slice map via a functional relation on ambient sections
defined locally. -/
structure Chart (U : P.C) (A : Subobject X) (B : Subobject Y) where
  graph : ∀ {V}, (V ⟶ U) → X V → Y V → Prop
  res {V W} {a : V ⟶ U} {x y} : graph a x y → ∀ b : W ⟶ V,
    graph (b ≫ a) (X.res b x) (Y.res b y)
  uniq {V} {a : V ⟶ U} {x y z} : graph a x y → graph a x z → y = z
  add {V} {a : V ⟶ U} {x x' y y'} : graph a x y → graph a x' y' →
    graph a (x+x') (y+y')
  src {V} {a : V ⟶ U} {x y} : graph a x y → A.part x
  tgt {V} {a : V ⟶ U} {x y} : graph a x y → B.part y
  loc {V} (a : V ⟶ U) {x} : A.part x →
    Loc fun b => ∃ y, graph (b ≫ a) (X.res b x) y

namespace Chart

variable {U V : P.C} {A : Subobject X} {B : Subobject Y}
  (c : Chart U A B)

theorem glue (a : V ⟶ U) (x : X V) :
    ∃ y : Y V, A.part x → ∀ {W} (b : W ⟶ V) z,
      c.graph (b ≫ a) (X.res b x) z → Y.res b y = z := by
  by_cases h : A.part x
  · simp only [h,true_implies]
    exact Y.sheaf.glue (fun b => c.graph (b ≫ a) (X.res b x))
      (fun _ _ hz _ d => by simpa using c.res hz d)
      (fun _ _ _ => c.uniq) (c.loc a h)
  · exact ⟨0, fun hx => (h hx).elim⟩

def hom : SliceHom U A B :=
  ofRun (fun a x => (c.glue a x).choose)
    (fun a x hx =>
      B.part.of_loc <| (c.loc a hx).mono fun b ⟨_,hz⟩ => by
        rw [(c.glue a x).choose_spec hx b _ hz]
        exact c.tgt hz)
    (fun a b x hx => by
      apply Y.sheaf.sep
      have hy := A.part.res b hx
      refine (c.loc (b ≫ a) hy).mono fun d ⟨_,hz⟩ => ?_
      rw [(c.glue ..).choose_spec hy d _ hz,← Y.res_comp]
      exact (c.glue a x).choose_spec hx _ _ (by simpa using hz))
    (fun a x y hx hy => by
      apply Y.sheaf.sep
      refine ((c.loc a hx).and (c.loc a hy)).mono fun b ⟨⟨_,hp⟩,_,hq⟩ => ?_
      rw [Y.res_add,(c.glue ..).choose_spec hx b _ hp,(c.glue ..).choose_spec hy b _ hq]
      exact (c.glue ..).choose_spec (A.isGroup_part.add hx hy) _ _
        (by rw [X.res_add]; exact c.add hp hq))

theorem run_hom {a : V ⟶ U} {x y} (h : c.graph a x y) :
    run c.hom a x = y := by
  rw [hom,run_ofRun _ _ _ _ _ (c.src h)]
  simpa using (c.glue a x).choose_spec (c.src h) (𝟙 _) y (by simpa using h)

end Chart
end

/-! Ambient classes -/

variable (R : Realization) (M : Type) [AddCommGroup M]

abbrev blocks (D : R.Rect) := R.labels D M

theorem blocks_split : Splits (blocks R M) :=
  splits_of_IsSum _ (fun _ _ => R.labels_mono) fun s =>
    Box.Binary.split (V := R.labelDiagram (ModuleCat.of ℤ M)) s

theorem blocks_inf (D E : R.Rect) :
    blocks R M (D ⊓ E) = blocks R M D ⊓ blocks R M E := by
  unfold blocks Realization.labels
  rw [R.field_inf,Stone.Privacy.group_inf (R.q_le_field E)]

variable {M}

abbrev G := R.q.up.W ℤ
abbrev L (U : R.sat.C) := R.B.up.L U ℤ
abbrev Z := blocks R ℤ

variable {R} {A : Finset ℝ} {U V : R.sat.C} {X Y D E : R.Rect}
abbrev cls : L R U →+ G R U := R.q.up.cls
abbrev through (D : R.Rect) (x : G R U) := (Z R D).part x

abbrev pull (a : V ⟶ U) : L R U →+ L R V := (R.B.up.labels ℤ).resAdd a

@[simp] theorem pull_mul (a : V ⟶ U) (x y) : pull a (x*y) = pull a x * pull a y := rfl

@[simp] theorem pull_comp {W} (a : V ⟶ U) (b : U ⟶ W) (x) :
    pull (a ≫ b) x = pull a (pull b x) := R.B.up.pull_comp ..

@[simp] theorem pull_id (x : L R U) : pull (𝟙 U) x = x := R.B.up.pull_id _

theorem res_cls (a : V ⟶ U) (x) : (G R).res a (cls x) = cls (pull a x) :=
  R.q.up.res_cls ..

theorem through_cls (x : L R U) :
    through D (cls x) ↔ (R.field D).read x :=
  Stone.Privacy.cls_group_iff (R.q_le_field D) x

variable {x y : G R U}

theorem through.mono (h : through D x) (k : D ≤ E) : through E x :=
  Subobject.part_mono (R.labels_mono k) h

theorem through.add (h : through D x) (k : through D y) : through D (x+y) :=
  (Z R D).isGroup_part.add h k

theorem through.res (h : through D x) (a : V ⟶ U) : through D ((G R).res a x) :=
  (Z R D).part.res a h

theorem through.pull {x} (h : through D (cls x)) (a : V ⟶ U) :
    through D (cls (Mask.pull a x)) := res_cls a x ▸ h.res a

theorem through.mul {x y : L R U} (h : through D (cls x)) (k : through D (cls y)) :
    through D (cls (x*y)) := by
  rw [through_cls] at *
  exact h.zipWith k (· * ·)

theorem through.area (h : through D x) (k : On A X D) : (Area R A X).part x :=
  Subobject.part_mono (le_area _ k) h

theorem loc_area (hx : (Area R A X).part x) :
    Loc fun a => ∃ D, On A X D ∧ through D ((G R).res a x) := by
  have : Nonempty {D // On A X D} := ⟨X,.refl _ _⟩
  rw [Area,Subobject.part_iSup,RAb.Part.iSup_apply] at hx
  · exact hx.mono fun _ ⟨⟨D,h⟩,e⟩ => ⟨D,h,e⟩
  · exact fun d e => ⟨⟨_,d.2.sup e.2⟩,R.labels_mono le_sup_left,R.labels_mono le_sup_right⟩

theorem loc_cls (x : G R U) :
    Loc fun a => ∃ y, cls y = (G R).res a x := R.q.up.loc_cls x

theorem loc_area_cls (hx : (Area R A X).part x) :
    Loc fun a => ∃ D, On A X D ∧ ∃ y, through D (cls y) ∧ cls y = (G R).res a x :=
  ((loc_area hx).and (loc_cls x)).mono fun _ ⟨⟨D,h,k⟩,y,e⟩ =>
    ⟨D,h,y,e.symm ▸ k,e⟩

theorem op_ext {f g : Op R A U X Y}
    (h : ∀ {V} (a : V ⟶ U) {D}, On A X D → ∀ x, through D (cls x) →
      run f a (cls x) = run g a (cls x)) :
    f = g := by
  refine run_ext fun a x hx => (G R).sheaf.sep <|
    (loc_area_cls hx).mono fun _ ⟨D,d,y,k,e⟩ => ?_
  rw [run_res _ _ _ hx,run_res _ _ _ hx,← e]
  exact h _ d y k

/-- Inactive desk fits the scene background. -/
structure Scene (R : Realization) (d : Desk) (A : Finset ℝ) (X : R.Rect) : Prop where
  inactive : d.i ∉ A
  atDesk : X d.i = d.p
  ref : ∀ i ∈ A, X i = R.ref

variable {d : Desk}

abbrev sp (R : Realization) : Splits (Z R) := blocks_split R ℤ
abbrev pr (d : Desk) (I : Arc) (x : G R U) : G R U := project (Z R) d I x

theorem through.pr (h : through (d.full D) x) (I : Arc) :
    through (d.arc D I) (Mask.pr d I x) :=
  (sp R).project_mem I (blocks_inf R ℤ) h

namespace Scene

variable (s : Scene R d A X)
include s

theorem ne {i} (hi : i ∈ A) : i ≠ d.i := ne_of_mem_of_not_mem hi s.inactive

theorem full (h : On A X D) : d.full D = D :=
  d.full_self ((h _ s.inactive).trans s.atDesk)

theorem here : d.full X = X := s.full (.refl _ _)

theorem fits (h : On A X D) (hx : through D x) : through (d.full D) x := by
  rwa [s.full h]

theorem project_fits (h : On A X D) (hx : through D x) (I : Arc) :
    through D (pr d I x) :=
  ((s.fits h hx).pr I).mono ((d.arc_le D I).trans_eq (s.full h))

/-- Interval projection as a slice morphism. -/
def pc (U : R.sat.C) (I : Arc) : Chart U (Area R A X) (Area R A X) where
  graph _ x y := ∃ D, On A X D ∧ through D x ∧ y = pr d I x
  res := by
    rintro _ _ _ x _ ⟨D,h,hx,rfl⟩ b
    exact ⟨D,h,hx.res b, ((sp R).project_res I b (s.fits h hx)).symm⟩
  uniq := by rintro _ _ _ _ _ ⟨_,_,_,rfl⟩ ⟨_,_,_,rfl⟩; rfl
  add := by
    rintro _ _ _ _ _ _ ⟨D,h,hx,rfl⟩ ⟨E,k,hy,rfl⟩
    have l := h.sup k
    exact ⟨D ⊔ E,l,(hx.mono le_sup_left).add (hy.mono le_sup_right),
      ((sp R).project_add I (s.fits l (hx.mono le_sup_left))
        (s.fits l (hy.mono le_sup_right))).symm⟩
  src := by rintro _ _ _ _ ⟨_,h,hx,_⟩; exact hx.area h
  tgt := by rintro _ _ _ _ ⟨_,h,hx,rfl⟩; exact (s.project_fits h hx I).area h
  loc _ _ hx := (loc_area hx).mono fun _ ⟨_,h,k⟩ => ⟨_,_,h,k,rfl⟩

def P (U : R.sat.C) (I : Arc) : Op R A U X X := (s.pc U I).hom

theorem run_P (I : Arc) (a : U ⟶ V) (h : On A X D) (hx : through D x) :
    run (s.P V I) a x = pr d I x :=
  (s.pc V I).run_hom ⟨D,h,hx,rfl⟩

@[simp] theorem res_P (I : Arc) (a : V ⟶ U) :
    (overMap a).map (s.P U I) = s.P V I :=
  op_ext fun _ _ h _ hx => by rw [run_overMap,s.run_P _ _ h hx,s.run_P _ _ h hx]

theorem sum_P_mesh (I : Arc) {n : ℕ} (hn : 0 < n) :
    ∑ i : Fin n, s.P U (I.mesh i) = s.P U I :=
  op_ext fun a _ h _ hx => by
    simp only [run_sum,s.run_P _ a h hx]
    exact sum_project _ _ hn _ _

/-! Multiplier action -/

section
variable {I : Arc} {z w : L R U} (hz : through (d.high X I.r) (cls z))
include hz

theorem broad : through X (cls z) :=
  hz.mono ((d.high_le X I.r_nonneg).trans_eq s.here)

theorem prod (hw : through D (cls w)) :
    through (X ⊔ D) (cls (z*w)) :=
  ((s.broad hz).mono le_sup_left).mul (hw.mono le_sup_right)

theorem prod_add (h : On A X D) {w w' : L R U}
    (hw : through D (cls w)) (hw' : through D (cls w')) :
    pr d I (cls (z*(w+w'))) = pr d I (cls (z*w)) + pr d I (cls (z*w')) := by
  have k := (On.refl A X).sup h
  rw [mul_add,map_add]
  exact (sp R).project_add I (s.fits k (s.prod hz hw)) (s.fits k (s.prod hz hw'))

omit s in
theorem prod_kill (hw : through (d.high D I.r) (cls w)) :
    pr d I (cls (z*w)) = 0 :=
  (sp R).project_kill_high I (D := X ⊔ D) <|
    (hz.mono (d.high_mono le_sup_left le_rfl)).mul
      (hw.mono (d.high_mono le_sup_right le_rfl))

theorem prod_unique (h : On A X D) (hw : through D (cls w)) {w'}
    (e : cls w = cls w') :
    pr d I (cls (z*w)) = pr d I (cls (z*w')) := by
  have k (F) : through F (cls (w'-w)) := by
    rw [map_sub,e,sub_self]
    exact (Z R F).part.zero
  simpa [prod_kill hz (D:=D) (k _)] using (s.prod_add hz h hw (k _)).symm

def sc : Chart U (Area R A X) (Area R A X) where
  graph a x y := ∃ D, On A X D ∧ ∃ w, through D (cls w) ∧ cls w = x ∧
    y = pr d I (cls (pull a z * w))
  res := by
    rintro _ _ a _ _ ⟨D,h,w,hw,rfl,rfl⟩ b
    refine ⟨D,h,_,hw.pull b,(res_cls ..).symm,?_⟩
    have k := s.fits ((On.refl A X).sup h) (s.prod (hz.pull a) hw)
    rw [pull_comp,← pull_mul,← res_cls]
    exact ((sp R).project_res I b k).symm
  uniq := by
    rintro _ a _ _ _ ⟨_,h,_,hw,rfl,rfl⟩ ⟨_,_,_,_,e,rfl⟩
    exact s.prod_unique (hz.pull a) h hw e.symm
  add := by
    rintro _ a _ _ _ _ ⟨D,h,v,hv,rfl,rfl⟩ ⟨E,k,w,hw,rfl,rfl⟩
    refine ⟨D ⊔ E,h.sup k,v+w,?_,map_add ..,?_⟩
    · rw [map_add]
      exact (hv.mono le_sup_left).add (hw.mono le_sup_right)
    · exact (s.prod_add (hz.pull a) (h.sup k)
        (hv.mono le_sup_left) (hw.mono le_sup_right)).symm
  src := by rintro _ _ _ _ ⟨_,h,_,hw,rfl,_⟩; exact hw.area h
  tgt := by
    rintro _ a _ _ ⟨_,h,_,hw,_,rfl⟩
    have k := (On.refl A X).sup h
    exact (s.project_fits k (s.prod (hz.pull a) hw) I).area k
  loc _ _ hx := (loc_area_cls hx).mono fun _ ⟨_,h,_,hw,e⟩ => ⟨_,_,h,_,hw,e,rfl⟩

end

open Classical in
def S (I : Arc) (z : L R U) : Op R A U X X :=
  if hz : through (d.high X I.r) (cls z) then (s.sc hz).hom else 0

section
variable {I : Arc} {z : L R U} (hz : through (d.high X I.r) (cls z))
include hz

theorem run_S (a : V ⟶ U) (h : On A X D) {w} (hw : through D (cls w)) :
    run (s.S I z) a (cls w) = pr d I (cls (pull a z * w)) := by
  rw [S,_root_.dite_eq_left hz]
  exact (s.sc hz).run_hom ⟨D,h,w,hw,rfl,rfl⟩

theorem res_S (a : V ⟶ U) :
    (overMap a).map (s.S I z) = s.S I (pull a z) :=
  op_ext fun _ _ h _ hw => by
    rw [run_overMap, s.run_S hz _ h hw, s.run_S (hz.pull a) _ h hw, pull_comp]

theorem sum_S_mesh {n : ℕ} (hn : 0 < n) :
    ∑ i : Fin n, s.S (I.mesh i) z = s.S I z :=
  op_ext fun a _ h _ hw => by
    have hmesh (i : Fin n) : through (d.high X (I.mesh i).r) (cls z) :=
      hz.mono (d.high_mono le_rfl (I.mesh_le i).2)
    rw [run_sum,s.run_S hz a h hw]
    simp_rw [s.run_S (hmesh _) a h hw]
    exact sum_project _ _ hn _ _

theorem kill_S (a : V ⟶ U) (h : On A X D) {x}
    (hx : through (d.high D I.r) x) : run (s.S I z) a x = 0 := by
  have k := hx.mono ((d.high_le D I.r_nonneg).trans_eq (s.full h))
  refine (G R).sheaf.sep ((loc_cls x).mono fun b ⟨w,e⟩ => ?_)
  rw [(G R).res_zero,run_res _ _ _ (k.area h),← e,
    s.run_S hz _ h (e.symm ▸ k.res b : through D (cls w))]
  exact prod_kill (D := D) (hz.pull _) (by rw [e]; exact hx.res b)

theorem low_S (hI : I.l = 0) :
    s.P U I ≫ s.S I z = s.S I z := by
  refine op_ext fun a D h x hx => ?_
  rw [run_comp,s.run_P I a h hx]
  have k : through (d.high D I.r) (cls x - pr d I (cls x)) := by
    rw [pr,project,hI,(sp R).lowCut_zero (s.fits h hx),sub_zero]
    exact ((sp R).lowCut_spec I.r_nonneg I.le_one (s.fits h hx)).2
  have e := run_map_add (s.S I z) a
    ((k.mono ((d.high_le D I.r_nonneg).trans_eq (s.full h))).area h)
    ((s.project_fits h hx I).area h)
  rw [sub_add_cancel,s.kill_S hz a h k,zero_add] at e
  exact e.symm

end

omit s in
theorem through_sum {ι : Type*} [Fintype ι] {z : ι → L R U}
    (hz : ∀ i, through D (cls (z i))) :
    through D (cls (∑ i, z i)) := by
  rw [map_sum]
  exact ((Z R D).isGroup_part.subgroup U).sum_mem fun i _ => hz i

theorem S_sum {ι : Type*} [Fintype ι] {I : Arc} {z : ι → L R U}
    (hz : ∀ i, through (d.high X I.r) (cls (z i))) :
    s.S I (∑ i, z i) = ∑ i, s.S I (z i) :=
  op_ext fun a D h x hx => by
    rw [s.run_S (through_sum hz) a h hx,run_sum,map_sum,Finset.sum_mul,map_sum]
    simp_rw [s.run_S (hz _) a h hx]
    exact (sp R).project_sum I _ _ fun i _ =>
      s.fits ((On.refl A X).sup h) (s.prod ((hz i).pull _) hx)

/-- Two-sided contact action. -/
def H (c : Contact) (z : L R U) : Op R A U X X :=
  s.P U c.input ≫ s.S c.output z

variable {c : Contact} {z : L R U}

omit s in
theorem separated (hz : through (d.arc X c.mult) (cls z)) :
    through (d.high X c.output.r) (cls z) :=
  hz.mono (d.arc_le_high _ _ c.output_lt.le)

theorem res_H (hz : through (d.arc X c.mult) (cls z)) (a : V ⟶ U) :
    (overMap a).map (s.H c z) = s.H c (pull a z) := by
  rw [H,H,Functor.map_comp,s.res_P,s.res_S (separated hz)]

theorem H_strict {v u : ℝ} (hp : 0 < v) (hs : v < u) (hq : u < 1)
    (hz : through (d.high X u) (cls z)) :
    s.H (.strictPair hp hs hq) z = s.S (.low hp (hs.trans hq).le) z :=
  s.low_S (hz.mono (d.high_mono le_rfl hs.le)) rfl

theorem H_mesh {n : ℕ} (hn : 0 < n)
    {ι : Type*} [Fintype ι] (idx : ι → Fin n) (y : ι → L R U)
    (hy : ∀ i, through (d.arc X c.mult) (cls (y i))) :
    s.H c (∑ i, y i) = ∑ a : ι × Fin n × Fin n,
      s.H (c.mesh (idx a.1) a.2.1 a.2.2) (y a.1) := by
  have hz i := separated (hy i)
  rw [H,s.S_sum hz,Preadditive.comp_sum,Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← s.sum_P_mesh c.input hn, ← s.sum_S_mesh (hz i) hn,
    Preadditive.sum_comp,Fintype.sum_prod_type]
  simp_rw [Preadditive.comp_sum]
  rfl

end Scene
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Mask
