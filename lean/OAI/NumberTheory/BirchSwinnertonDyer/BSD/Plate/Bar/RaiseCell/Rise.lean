module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Bar.RaiseCell.Gate
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Bar.RaiseCell.Environment
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Lease.Hinge

/-!
Geometric step and its functoriality.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Bar.RaiseCell
open CategoryTheory
open Common AlgebraicGeometry
open QP Lease Resolve Resolve.Deformation

variable {k : Type} [Field k] {X X' Y Y' D D' B B' : QP k}

/-- Graph is closed. -/
lemma wall_closed (z : B ⟶ X) : IsClosedImmersion (wall z).hom.scheme.left := by
  have : IsClosedImmersion ((wall z).hom.scheme.left ≫ (prodFst B X).hom.scheme.left) := by
    rw [← Over.comp_left, ← Sch.scheme_comp, ← comp_hom]
    change IsClosedImmersion (QP.Hom.hom (𝟙 B)).scheme.left
    simp
    infer_instance
  exact IsClosedImmersion.of_comp _ (prodFst B X).hom.scheme.left

lemma pull_family {p : D ⟶ X} {t : D ⟶ ga k} {I : Idl X.space}
    (H : Family I p t) {x : X' ⟶ X} {g : D' ⟶ D} {p' : D' ⟶ X'}
    (pb : PB g p' p x)
    [Smooth (g ≫ t).hom.scheme.left] :
    Family (I.pull x.hom) p' (g ≫ t) where
  le := by
    rw [← Idl.pull_comp, ← pb.w]
    exact Idl.pull_mono H.le _
  cart := time_cart _
  factor v s le c := by
    obtain ⟨f,⟨fp,ft⟩,eq⟩ := H.factor (v ≫ x.hom) s le c
    obtain ⟨f',e,a⟩ := pb.pb.exists_lift f v fp
    refine ⟨f', ⟨a, ?_⟩, fun u hu => pb.pb.hom_ext ?_ (hu.1.trans a.symm)⟩
    · rw [comp_hom, ← Category.assoc,e,ft]
    · rw [e]
      exact eq _ ⟨by rw [Category.assoc,pb.w,← Category.assoc,hu.1], hu.2⟩

/-- Forgetful incidence. -/
abbrev face (F : Hat ⥤ QP k) : F ⟶ freshen ⋙ F :=
  Functor.whiskerRight feed F

structure Rise (F G : Hat ⥤ QP k) where
  p : G ⟶ freshen ⋙ F
  t : G ⟶ (Functor.const _).obj (ga k)
  hinge (q) : Hinge ((face F).app q) (p.app q) (t.app q)

@[instance_reducible] def Rise.step {F G : Hat ⥤ QP k} (r : Rise F G) : Step Hat k where
  Y := F
  X := freshen ⋙ F
  Z := G
  i := face F
  p := r.p
  t := r.t
  hinge := r.hinge

section

variable {a : QP.trivial k ⟶ X} {z : B ⟶ X} {I : Idl (B.prod X).space}
  {c : B' ⟶ B} {y : B' ⟶ X} {t : B' ⟶ ga k}

def Gate.env (h : Gate a z) : Env a z where
  reader := Reader.std _ _
  start := rfl
  stop := rfl
  foot := fiberProd z a h.fiber
  i := fiberFst _
  pb := fiberSquare h.fiber

def Env.tick (F : Env a z) (t : B ⟶ ga k) :
    F.read ⟶ (Functor.const _).obj (ga k) where
  app q := F.param q ≫ t
  naturality _ _ _ := by rw [← Category.assoc,F.map_param]; rfl

def expand_wall (h : Gate a z) (d : Defines I (wall z).hom)
    (H : Family I (prodLift c y) t)
    (F : Env a z) (G : Env a y) : Rise F.read G.read where
  p := F.advance G c
  t := G.tick t
  hinge q := by
    have : Smooth (G.param q ≫ t).hom.scheme.left := by
      cases q with
      | root => exact fiber_time h d H G.pb
      | inc n =>
        have := G.smooth_param n
        have := H.smooth (d.smooth.mp B.smooth)
        rw [comp_hom,Sch.scheme_comp,Over.comp_left]
        infer_instance
    exact ⟨_, d.pull (F.feed_pb q).flip,
      pull_family H (F.advance_pb G c q).flip⟩

lemma Gate.rise [CharZero k] (h : Gate a z) (F : Env a z) :
    ∃ (B' : QP k) (y : B' ⟶ X) (G : Env a y),
      Gate a y ∧ Nonempty (Rise F.read G.read) := by
  have := wall_closed z
  obtain ⟨I,d⟩ := exists_defines (wall z).hom
  obtain ⟨B',p,t,H⟩ := exists_family d
  let c := p ≫ prodFst B X
  let y := p ≫ prodSnd B X
  change Family _ (prodLift c y) t at H
  let hy := gate_step h d H
  exact ⟨_, _, hy.env, hy, ⟨expand_wall h d H F hy.env⟩⟩

end

/-! ### Functoriality for carrying along existing resets -/

section

variable {i : Y ⟶ X} {p : D ⟶ X} {t : D ⟶ ga k}
  {i' : Y' ⟶ X'} {p' : D' ⟶ X'} {t' : D' ⟶ ga k}

lemma up_hinge (h : Hinge i p t) (h' : Hinge i' p' t')
    {f : Y ⟶ Y'} {g : X ⟶ X'} (e : i ≫ g = f ≫ i') :
    ∃ w : D ⟶ D', w ≫ p' = p ≫ g ∧ w ≫ t' = t := by
  obtain ⟨I,d,H⟩ := h
  obtain ⟨I',d',H'⟩ := h'
  apply H'.lift _ _ _ H.cart
  have le : I'.pull g.hom ≤ I := by
    rw [d.le, ← Idl.pull_comp, ← comp_hom, e, comp_hom, Idl.pull_comp, d'.zero, Idl.pull_bot]
  exact (Idl.pull_mono le p.hom).trans H.le

lemma up_unique (h : Hinge i p t) (h' : Hinge i' p' t')
    {v w : D ⟶ D'}
    (e : v ≫ p' = w ≫ p') (vt : v ≫ t' = t) (wt : w ≫ t' = t) :
    v = w :=
  h'.choose_spec.2.unique e (vt.trans wt.symm) (by rw [vt]; exact h.choose_spec.2.cart)

end

namespace Rise

variable {F G : Hat ⥤ QP k} (r : Rise F G)

abbrev ahead (s : F ⟶ F) := Functor.whiskerLeft freshen s

lemma face_ahead (s : F ⟶ F) : face F ≫ ahead s = s ≫ face F :=
  NatTrans.ext (funext fun q => s.naturality (feed.app q))

lemma up_exists (s : F ⟶ F) :
    ∃ g : G ⟶ G, g ≫ r.p = r.p ≫ ahead s ∧ g ≫ r.t = r.t := by
  choose g gp gt using fun q => up_hinge (r.hinge q) (r.hinge q)
    (show (face F).app q ≫ (ahead s).app q = s.app q ≫ (face F).app q
     from s.naturality (feed.app q))
  refine ⟨⟨g, ?_⟩, NatTrans.ext (funext gp), NatTrans.ext (funext gt)⟩
  intro i j f
  have time : G.map f ≫ r.t.app j = r.t.app i :=
    (r.t.naturality f).trans (Category.comp_id _)
  apply up_unique (r.hinge i) (r.hinge j)
  · rw [Category.assoc, Category.assoc, gp, r.p.naturality,
      ← Category.assoc, ← Category.assoc, gp, r.p.naturality]
    rw [Category.assoc, Category.assoc, (ahead s).naturality]
  · erw [Category.assoc, gt, time]
  · erw [Category.assoc, time, gt]

/-- Apply an endomorphism also after suspending. -/
def up (s : F ⟶ F) : G ⟶ G := (r.up_exists s).choose

lemma up_p (s : F ⟶ F) : r.up s ≫ r.p = r.p ≫ ahead s :=
  (r.up_exists s).choose_spec.1

lemma up_t (s : F ⟶ F) : r.up s ≫ r.t = r.t :=
  (r.up_exists s).choose_spec.2

@[instance_reducible] def pass (s : F ⟶ F) : r.step.Pass r.step where
  y := s
  x := ahead s
  z := r.up s
  ix := face_ahead s
  zp := r.up_p s
  zt := r.up_t s

lemma up_e (s : F ⟶ F) :
    r.step.e ≫ r.up s = r.up s ≫ r.step.e := by
  change _ ≫ (r.pass s).z = (r.pass s).z ≫ _
  rw [Step.e, Category.assoc, Category.assoc, (r.pass s).fz,
    ← Category.assoc (r.pass s).z, (r.pass s).zp]
  rfl

lemma up_eq (s : F ⟶ F) (g : G ⟶ G)
    (gp : g ≫ r.p = r.p ≫ ahead s) (gt : g ≫ r.t = r.t) :
    r.up s = g := by
  have e : r.up s ≫ r.p = g ≫ r.p := (r.up_p s).trans gp.symm
  apply NatTrans.ext
  funext q
  exact up_unique (r.hinge q) (r.hinge q)
    (congr(($(e)).app q)) (congr(($(r.up_t s)).app q)) (congr(($(gt)).app q))

lemma up_comp (s t : F ⟶ F) : r.up (s ≫ t) = r.up s ≫ r.up t := by
  apply r.up_eq
  · rw [Category.assoc, up_p, ← Category.assoc, up_p, Category.assoc]
    rfl
  · rw [Category.assoc, up_t, up_t]

end Rise

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Bar.RaiseCell
