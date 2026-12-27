module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Rect.TailMap
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Rect.Panel.GermSequence

/-!
# Step tail and residue systems on stars

Given the transfers along flows, the induced maps both on finite-support
germs and on residues are independent of the initial points, giving
systems `k` and `z` functorially.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Rect

open _root_.CategoryTheory CategoryTheory Limits Category
open SharedCat P3.Stars

attribute [local instance_reducible] Tunnel.id
  IP.const PIP.const PIP.ofPro

universe v
variable {p : Cfg}
  {C D D' : Type*} [Category.{v} C] [Category.{v} D] [Category.{v} D']
  [Abelian C] [Abelian D] [Abelian D']
  {X : Raw p C} {Y : Raw p D} {W : Raw p D'}
  {x : Valid X} {y : Valid Y} {w : Valid W}
  {s t u : p.Plays} {a b c : ℝ}

section
variable {A : Type*} [Category* A]

/-- A flow transfer that factors through stars. -/
structure Orbit (U : p.Plays → A) where
  move {s t : p.Plays} {a b} (h : Flow s t a b) : U s ⟶ U t
  self {s : p.Plays} {a b} (h : a ≤ b) : move (Flow.self s h) = 𝟙 _
  comp {s t u : p.Plays} {a b c} (h : Flow s t a b) (k : Flow t u b c) (l : Flow s u a c) :
    move h ≫ move k = move l


namespace Orbit

lemma flow (f : s ⟶ t) : ∃ a b, Flow s t a b := by
  obtain ⟨a, ha⟩ := (eventually_thin s).exists
  exact ⟨a, (eventually_flow f.le ha).exists⟩

variable {U : p.Plays → A} (d : Orbit U)

lemma later (h : Flow s t a b) (bc : b ≤ c) :
    d.move h = d.move (h.later bc) := by
  rw [← d.comp h (.self t bc) (h.later bc), d.self bc, comp_id]

lemma eq {a' b'} (h : Flow s t a b) (h' : Flow s t a' b') :
    d.move h = d.move h' := by
  rw [d.later h (le_max_left b b'), d.later h' (le_max_right b b')]
  rcases le_total a a' with e|e
  · rw [← d.comp (.self s e) (h'.later (le_max_right ..)) (h.later (le_max_left ..)),
      d.self e, id_comp]
  · rw [← d.comp (.self s e) (h.later (le_max_left ..)) (h'.later (le_max_right ..)),
      d.self e, id_comp]

def step (f : s ⟶ t) : U s ⟶ U t :=
  d.move (flow f).choose_spec.choose_spec

lemma step_eq (f : s ⟶ t) (h : Flow s t a b) : d.step f = d.move h :=
  d.eq _ _


@[instance_reducible]
def system : p.Plays ⥤ A where
  obj := U
  map := d.step
  map_id _ := (d.step_eq _ (.self _ (le_refl 0))).trans (d.self le_rfl)
  map_comp {s t u} f g := by
    obtain ⟨a, ha⟩ := (eventually_thin s).exists
    obtain ⟨b, h, hb⟩ := ((eventually_flow f.le ha).and (eventually_thin t)).exists
    obtain ⟨c, k, l⟩ := ((eventually_flow g.le hb).and (eventually_flow (f ≫ g).le ha)).exists
    rw [d.step_eq f h, d.step_eq g k, d.comp h k l, d.step_eq _ l]

lemma map_eq (f : s ⟶ t) (h : Flow s t a b) :
    d.system.map f = d.move h := d.step_eq f h

end Orbit
end

namespace Valid

variable (x)

/-! ## Finite-support germs -/

lemma exists_kMove (h : Flow s t a b) :
    ∃ q : (x.panel s).Germ ⟶ (x.panel t).Germ,
      q ≫ (x.panel t).inc b = (x.panel s).inc a ≫ x.EvGo h := by
  refine ⟨_, (x.panel t).lift_inc _ ((Panel.reduce_zero_iff ..).mpr ?_)⟩
  intro J j
  obtain ⟨I,i,g⟩ := h.lift j
  change (_ ≫ _) ≫ x.EvGet t j = _
  rw [assoc, x.EvGo_get h j i g, ← assoc, Panel.inc_get, zero_comp]

def kMove (h : Flow s t a b) := (x.exists_kMove h).choose

@[reassoc]
lemma kMove_inc (h : Flow s t a b) :
    x.kMove h ≫ (x.panel t).inc b = (x.panel s).inc a ≫ x.EvGo h :=
  (x.exists_kMove h).choose_spec


@[instance_reducible]
def kOrbit : Orbit (fun s => (x.panel s).Germ) where
  move := x.kMove
  self {s a b} h := by
    rw [← cancel_mono ((x.panel s).inc b), id_comp, kMove_inc, x.EvGo_self h, Panel.inc_jump]
  comp {s t u a b c} h k l := by
    rw [← cancel_mono ((x.panel u).inc c), assoc, kMove_inc, kMove_inc, kMove_inc_assoc,
      x.EvGo_comp h k l]

@[instance_reducible]
def k : p.Plays ⥤ PIP C := x.kOrbit.system

@[reassoc]
lemma k_map_inc (f : s ⟶ t) (h : Flow s t a b) :
    x.k.map f ≫ (x.panel t).inc b = (x.panel s).inc a ≫ x.EvGo h := by
  change x.kOrbit.system.map f ≫ _ = _
  rw [x.kOrbit.map_eq f h]
  exact x.kMove_inc h

/-! ## Residues -/

lemma exists_zMove (h : Flow s t a b) :
    ∃ q : (x.panel s).residue ⟶ (x.panel t).residue,
      (x.panel s).residueπ a ≫ q =
        Ind.yoneda.map (x.hatMove.go h) ≫ (x.panel t).residueπ b := by
  refine ⟨_, ((x.panel s).residue_ses a).g_desc _ ?_⟩
  rw [← x.go_toHat_assoc, ((x.panel t).residue_ses b).zero, comp_zero]

def zMove (h : Flow s t a b) := (x.exists_zMove h).choose

@[reassoc]
lemma residueπ_zMove (h : Flow s t a b) :
    (x.panel s).residueπ a ≫ x.zMove h =
      Ind.yoneda.map (x.hatMove.go h) ≫ (x.panel t).residueπ b :=
  (x.exists_zMove h).choose_spec


@[instance_reducible]
def zOrbit : Orbit (fun s => (x.panel s).residue) where
  move := x.zMove
  self {s a b} h := by
    rw [← cancel_epi ((x.panel s).residueπ a), comp_id, residueπ_zMove, x.hatMove.self h,
      Panel.jump_residueπ]
  comp {s t u a b c} h k l := by
    rw [← cancel_epi ((x.panel s).residueπ a), residueπ_zMove_assoc, residueπ_zMove,
      residueπ_zMove, ← Ind.yoneda.map_comp_assoc, x.hatMove.comp h k l]

@[instance_reducible]
def z : p.Plays ⥤ IP C := x.zOrbit.system

@[reassoc]
lemma residueπ_z_map (f : s ⟶ t) (h : Flow s t a b) :
    (x.panel s).residueπ a ≫ x.z.map f =
      Ind.yoneda.map (x.hatMove.go h) ≫ (x.panel t).residueπ b := by
  change _ ≫ x.zOrbit.system.map f = _
  rw [x.zOrbit.map_eq f h]
  exact x.residueπ_zMove h

end Valid

/-! ## Maps -/

namespace Between

variable (f : Between x y)

def downMap (s) :
    (x.panel s).E.down ⋙ Pro.const ⋙ f.t.pip ⟶ (y.panel s).E.down ⋙ Pro.const where
  app a := f.EvMap s a.unop
  naturality a b _ := f.t.ipPIP.up_square (f.eMap_jump s a.unop b.unop)

def kComponent (s) : f.t.pip.obj (x.k.obj s) ⟶ y.k.obj s :=
  (y.panel s).germLimit.map
    (f.t.pip.mapCone (x.panel s).germCone) (f.downMap s)


@[reassoc]
lemma kComponent_inc (s a) :
    f.kComponent s ≫ (y.panel s).inc a =
      f.t.pip.map ((x.panel s).inc a) ≫ f.EvMap s a :=
  (y.panel s).germLimit.map_π (f.t.pip.mapCone (x.panel s).germCone)
    (f.downMap s) (.op a)

def kMap : x.k ⋙ f.t.pip ⟶ y.k where
  app := f.kComponent
  naturality s t e := by
    change f.t.pip.map (x.k.map e) ≫ _ = _
    obtain ⟨a,b,h⟩ := Orbit.flow e
    rw [← cancel_mono ((y.panel t).inc b), assoc, kComponent_inc, assoc,
      y.k_map_inc e h, kComponent_inc_assoc, ← Functor.map_comp_assoc,
      x.k_map_inc e h, Functor.map_comp_assoc, f.EvMap_go h]

@[reassoc]
lemma kMap_inc (s a) :
    f.kMap.app s ≫ (y.panel s).inc a =
      f.t.pip.map ((x.panel s).inc a) ≫ f.EvMap s a :=
  f.kComponent_inc s a

lemma kMap_iso (s) (h : f.IsoOn s.val.face) : IsIso (f.kMap.app s) :=
  iso_via_lim (isLimitOfPreserves f.t.pip (x.panel s).germLimit)
    (y.panel s).germLimit (f.downMap s)
    (fun _ => f.EvMap_iso s h _)
    (fun _ => f.kMap_inc ..)

lemma Tri.kMap {f : Between x y} {g : Between y w} {j : Between x w}
    (r : Tri f g j) (s) :
    Arc r.η.pip (f.kMap.app s) (g.kMap.app s) (j.kMap.app s) := by
  unfold Arc
  apply (cancel_mono ((w.panel s).inc 0)).mp
  exact Arc.post
    (a := (x.panel s).inc 0) (b := (y.panel s).inc 0) (c := (w.panel s).inc 0)
    (f := f.kMap.app s) (g := g.kMap.app s) (h := j.kMap.app s)
    (f' := f.EvMap s 0) (g' := g.EvMap s 0) (h' := j.EvMap s 0)
    (η := r.η.pip)
    (f.kMap_inc s 0).symm (g.kMap_inc s 0).symm (j.kMap_inc s 0).symm (r.EvMap s 0)


def upMap (s) :
    (x.panel s).hat.up ⋙ Ind.yoneda ⋙ f.t.ip ⟶ (y.panel s).hat.up ⋙ Ind.yoneda where
  app a := f.t.proIP.up (f.hatMap s a)
  naturality a b _ := f.t.proIP.up_square (f.hatMap_jump s a b)

def zComponent (s) : f.t.ip.obj (x.z.obj s) ⟶ y.z.obj s :=
  (isColimitOfPreserves f.t.ip (x.panel s).residueColimit).map
    (y.panel s).residueCocone (f.upMap s)

@[reassoc]
lemma residueπ_zComponent (s a) :
    f.t.ip.map ((x.panel s).residueπ a) ≫ f.zComponent s =
      f.t.proIP.up (f.hatMap s a) ≫ (y.panel s).residueπ a :=
  (isColimitOfPreserves f.t.ip (x.panel s).residueColimit).ι_map
    (y.panel s).residueCocone (f.upMap s) a

def zMap : x.z ⋙ f.t.ip ⟶ y.z where
  app := f.zComponent
  naturality s t e := by
    change f.t.ip.map (x.z.map e) ≫ _ = _
    obtain ⟨a,b,h⟩ := Orbit.flow e
    rw [← cancel_epi (f.t.ip.map ((x.panel s).residueπ a)),
      ← Functor.map_comp_assoc, x.residueπ_z_map e h, Functor.map_comp_assoc,
      residueπ_zComponent, residueπ_zComponent_assoc, y.residueπ_z_map e h]
    exact f.t.proIP.up_square_assoc (f.hatMap_go h) _

@[reassoc]
lemma residueπ_zMap (s a) :
    f.t.ip.map ((x.panel s).residueπ a) ≫ f.zMap.app s =
      f.t.proIP.up (f.hatMap s a) ≫ (y.panel s).residueπ a :=
  f.residueπ_zComponent s a


lemma Tri.zMap {f : Between x y} {g : Between y w} {j : Between x w}
    (r : Tri f g j) (s) :
    Arc r.η.ip (f.zMap.app s) (g.zMap.app s) (j.zMap.app s) := by
  unfold Arc
  apply (cancel_epi (g.t.ip.map (f.t.ip.map ((x.panel s).residueπ 0)))).mp
  exact Arc.pre
    (a := (x.panel s).residueπ 0) (b := (y.panel s).residueπ 0)
    (c := (w.panel s).residueπ 0)
    (f' := f.zMap.app s) (g' := g.zMap.app s) (h' := j.zMap.app s)
    (η := r.η.ip)
    (f.residueπ_zMap s 0) (g.residueπ_zMap s 0) (j.residueπ_zMap s 0)
    (Tunnel.arc_proIP _ (r.hatMap s 0))

end Between

variable {Y W : Raw p C} {y : Valid Y} {w : Valid W}

namespace Valid

abbrev khom (x : Valid X) (y : Valid Y) (f : X ⟶ Y) : x.k ⟶ y.k :=
  (x.hom y f).kMap

abbrev zhom (x : Valid X) (y : Valid Y) (f : X ⟶ Y) : x.z ⟶ y.z :=
  (x.hom y f).zMap

@[reassoc]
lemma residueπ_zhom (x : Valid X) (y : Valid Y) (f : X ⟶ Y) (s a) :
    (x.panel s).residueπ a ≫ (x.zhom y f).app s =
      Ind.yoneda.map ((x.hom y f).hatMap s a) ≫ (y.panel s).residueπ a :=
  ((x.hom y f).residueπ_zMap s a).trans ((Tunnel.id_up_proIP _) =≫ _)

end Valid


lemma RawSeq.kMap (r : RawSeq x y w) :
    IsSES (x.khom y r.f) (y.khom w r.g) :=
  .of_app fun s =>
    IsSES.of_isLimit (x.panel s).germLimit (y.panel s).germLimit (w.panel s).germLimit
      (r.a.downMap s) (r.b.downMap s)
      (fun a => r.EvMap s a.unop)
      (fun a => r.a.kMap_inc s a.unop)
      (fun a => r.b.kMap_inc s a.unop)

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Rect
