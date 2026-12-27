module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Pitch
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Clean

/-!
# Exactness in insertion

In a Kit with a square-zero brush as below, at any wide D, consider the
split exact sequence

    P(D) → P(D+π) → marker.

The marker is identified with the marker with the insertion popped;
the brush there rinses (contracts), either by induction or by Betti
exactness. On the other hand the injection factors (in near) through
an object with rinsing operator (again by induction or by
contractibility provided in the vest). The factorization intertwines
the operators since the brush is the δ-operation of the insertion
or acts on the background. Thus rinsing in near, so rinsing in the
resulting model at ordinary level by reflection.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Factor

open _root_.OAI.NumberTheory.BirchSwinnertonDyer
open _root_.CategoryTheory CategoryTheory SharedCat P2 Log Filter Short ShelfSpot

variable {R : Realization} [R.World] {M : ModelPlan} {n : ℕ∞}
    {α I : Type} [Finite I] [LinearOrder I] {b : Budget α}
    (j : Job R M n b I (.ordinary R)) {D : OTb b I}

def Job.actq (p : BrushAll ∅ j.P j.P) : j.pq.Hom j.pq :=
  (j.actP p).map ((Drapery.ordinary R).mist b j.B)

variable {j} {v : Sail j}

abbrev Sail.Ends (v : Sail j) := ∀ D, v.wq (wire D) ⟶ v.wq (wire D)

def Sail.bg (v : Sail j) (a : BrushAll ∅ j.O j.O) : v.Ends :=
  fun D => v.ferry.map ((j.actO a).app (wire D))

def Vest.dwq (w : Vest j.bump) : w.sail.Ends :=
  fun D => w.dwQ.app (wire D)

structure Sync {C : Type*} [Category* C]
    {s : Type} {P W : s → C} {next : s → s}
    {wide : s → Prop}
    (f : ∀ {i}, wide i → (P i ⟶ W i)) (g : ∀ {i}, wide i → (W i ⟶ P (next i)))
    (a : ∀ i, P i ⟶ P i) (m : ∀ i, W i ⟶ W i) : Prop where
  left {i} (h : wide i) : a i ≫ f h = f h ≫ m i
  right {i} (h : wide i) : m i ≫ g h = g h ≫ a (next i)

lemma Wing.Comm.sync {u : Wing v} {a m} (h : u.Comm a m) :
    Sync (P := fun D => j.pQ (wire D)) (W := fun D => v.wQ (wire D))
      (next := j.up) u.F u.G (fun D => a.app (wire D)) (fun D => m.app (wire D)) :=
  ⟨h.commF,h.commG⟩

namespace Job
open scoped Kronecker

def bg₀ (j : Job R M n b I (.ordinary R)) (a : BrushAll ∅ j.O j.O) : BrushAll ∅ j.P₀ j.P₀ :=
  fun i => (a i).left _

def cell (j : Job R M n b I (.ordinary R)) (h : Matrix j.a.ι j.a.ι ℤ) : BrushAll ∅ j.P₀ j.P₀ :=
  fun i => .uniform _ _ ((WW.Uniform.base _ _ h).prod (.one (j.O i)))

section
omit [Finite I] [LinearOrder I]

lemma bg_pop (a : BrushAll ∅ j.O j.O) (i p g) :
    (j.pop i).hom.op.mat p g * (j.bgP a i).op.mat p g =
      (j.bg₀ a i).op.mat p g * (j.pop i).hom.op.mat p g := by
  rw [pop,Wash.pop_hom_mat,bgP,bg₀,Brush.left_op,Brush.left_op,WOp.mat_left,WOp.mat_left,
    ← Matrix.mul_kronecker_mul,← Matrix.mul_kronecker_mul,
    Matrix.one_mul,Matrix.one_mul,Matrix.mul_one,Matrix.mul_one]

lemma cell_mat (h) (i p g) :
    (j.cell h i).op.mat p g =
      h.castInt _ ⊗ₖ (1 : Matrix (j.O i).ι (j.O i).ι _) := by
  change (_ ⊗ₖ 1).castInt _ = _
  rw [Matrix.castInt_kronecker,Matrix.castInt_one]

lemma d_pop (i p g) :
    (j.pop i).hom.op.mat p g * (j.dP i).op.mat p g =
      (j.cell j.δ i).op.mat p g * (j.pop i).hom.op.mat p g := by
  rw [cell_mat,pop,Wash.pop_hom_mat,dP,Brush.right_op,WOp.mat_right,
    ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, ← (j.commute p _).eq]
  rfl

lemma cell_sq (i p g) :
    (j.cell j.δ i).op.mat p g * (j.cell j.δ i).op.mat p g = 0 := by
  rw [cell_mat,← Matrix.mul_kronecker_mul,← Matrix.castInt_mul,j.sq,
    Matrix.castInt_zero,Matrix.zero_kronecker]

lemma cell_split (h) (m : j.δ * h + h * j.δ = 1) (i p g) :
    (j.cell h i).op.mat p g * (j.cell j.δ i).op.mat p g +
      (j.cell j.δ i).op.mat p g * (j.cell h i).op.mat p g = 1 := by
  rw [cell_mat,cell_mat,← Matrix.mul_kronecker_mul,← Matrix.mul_kronecker_mul,
    ← Matrix.add_kronecker,← Matrix.castInt_mul,← Matrix.castInt_mul,
    ← Matrix.castInt_add,add_comm,m,Matrix.castInt_one,Matrix.mul_one,
    Matrix.one_kronecker_one]

end

lemma Contractible.melt (C : Catalog R M n) (hc : j.Contractible) (x) :
    ((j.pale C).rig (j.safe j.H) x).Rinse ((openOn_empty _ _ _).arrow (j.cell j.δ) x) := by
  obtain ⟨h,m⟩ := hc
  let a := openOn_empty R j.B (j.panel j.H)
  have l z := C.lift_uniform a (j.slot₀ C j.H) (j.slot₀ C j.H) _
    (fun i => (WW.Uniform.base _ _ z).prod (.one (j.O i)))
    ((BoxMat.const z).kron .one) x
  have e z := a.evidence (j.cell z) x
  exact ⟨l _,((e _).comp (e _)).eq_zero a.accurate (fun _ _ _ => cell_sq ..),
    _,l h,(((e _).comp (e h)).add ((e h).comp (e _))).eq_id a.accurate
      (fun _ _ _ => cell_split _ m ..)⟩

end Job

variable {C : Catalog R M n}

namespace Kit

variable (z : Kit (sunrise R) C j)

def Ice (p : BrushAll ∅ j.P j.P) : Prop :=
  ∀ ⦃D⦄ (d : j.Wide D),
    (z.near.tie d).Rinse ((j.actq p).app (wire D))

abbrev Aligned (p : BrushAll ∅ j.P j.P) (m : z.v.Ends) :=
  Sync (P := fun D => j.pq (wire D)) (W := fun D => z.v.wq (wire D)) (next := j.up)
    z.u.f z.u.g (fun D => (j.actq p).app (wire D)) m

lemma iced {p : BrushAll ∅ j.P j.P} {a : BrushAll ∅ j.P₀ j.P₀}
    {m : z.v.Ends}
    (sync : z.Aligned p m)
    (h : ∀ ⦃D⦄ (e : j.Early D), (z.r.ww (sunrise R) C e).Rinse (m D))
    (l : ∀ ⦃D⦄, j.Wide D →
      ((j.pale C).rig (j.safe j.H) (j.up D)).Rinse ((openOn_empty _ _ _).arrow a (j.up D)))
    (sq : ∀ i q g, (j.pop i).hom.op.mat q g * (p i).op.mat q g =
      (a i).op.mat q g * (j.pop i).hom.op.mat q g) :
    z.Ice p := by
  intro D d
  have t : (j.pm C (j.up D) j.H).Rinse ((j.actP p).app _) :=
    Urn.rinse_of_wash (t := j.pale C) (hp := j.safe j.H) (e := j.pop) (j.reads j.H)
      (Rig.lIso_trans
        ((j.pale C).rig (j.safe j.H) (j.up D)) ((j.reads j.H).iso j.pop (j.up D)).symm).symm sq (l d)
  have g := d.shift.pm_repr C j.H
  have q {E} (e : j.Wide E) :
      (z.near.tie e).LSM (z.r.ww (sunrise R) C e.early) (z.u.f e) := z.good e
  exact (z.fg_ses d).factor ((j.actq p).nat _).symm rfl
    (q d).lift (z.g d) (sync.left _) (sync.right _) (h d.early)
    ((q d.shift).of_rinse (h d.shift.early) (sync.left _))
    (without_expected_type t.map _ (j.kp_paint (sunrise R) g g).lift)

end Kit

namespace Case

variable (c : Case (sunrise R) C j)

lemma sync_bg (a) :
    c.kit.Aligned (j.bgP a) (c.w.sail.bg a) :=
  (c.bg a).sync

lemma sync_d :
    c.kit.Aligned j.dP c.w.dwq :=
  c.comm.sync

lemma ice_bg {a : BrushAll ∅ j.O j.O}
    (h : (j.original C).Clean j.ok.margin a)
    (h₀ : (j.pale C).Clean j.ok₀.margin (j.bg₀ a)) :
    c.kit.Ice (j.bgP a) := by
  refine c.kit.iced (c.sync_bg a) ?_ ?_ (Job.bg_pop a)
  · intro D d
    have g : (j.ow C D).Rinse ((j.actO a).app (wire D)) := h d.background
    have r := d.ow_repr C
    exact without_expected_type g.map _ (c.kit.r.paint (sunrise R) r r).lift
  · intro D d
    rw [j.margin₀] at h₀
    refine h₀.marker (j.pale_frame C) j.x j.H (d.shift.wideWith.mono j.le_margin) ?_
    simpa [Job.up,Job.π] using d.wideWith.mono j.le_margin

lemma ice_d (h : j.Contractible) : c.kit.Ice j.dP := by
  refine c.kit.iced c.sync_d ?_ (fun _ _ => h.melt C _) Job.d_pop
  intro D d
  let w := c.w
  have g : w.rig.Rinse w.d := ⟨w.lift,w.sq,w.contract h⟩
  have r := (d.ow_repr C).boat c.kit.r.coat c.kit.r.repr
  exact without_expected_type g.map (((Seen.tensor j.bump.fork).right
      ((Seen.pull b.bump Prod.fst).obj (j.o (wire D)))) ⋙
        (Drapery.ordinary R).haze b j.bump.B)
    (fun p => (sunrise R).lift_glass r r
      (p.tensor (tensorSquare j.bump.fork) (j.ow C D).rise.lift_id))

end Case

namespace Job.Snow

variable {X : j.Disc} (k : Snow C X)
include k

lemma exists_case : Nonempty (Case (sunrise R) C j) :=
  let ⟨c,_⟩ := k.course.cases (sunrise_fits R) j.slate_H
  ⟨c⟩

lemma clean {p : BrushAll ∅ j.P j.P}
    {z : Kit (sunrise R) C j} (h : z.Ice p) :
    X.Clean j.margin p := by
  intro D d
  have r := k.repr d
  have l := (h d).replace ((k.sharp d).chime r z).symm
  obtain ⟨_,lift,w⟩ := l.contract
  have a := r.pull Prod.fst b.linLe_bump.le
  exact Rig.descend_rinse r
    ⟨Rig.dull a a l.lift,l.sq,_,Rig.dull a a lift,w⟩

theorem clean_bg {a : BrushAll ∅ j.O j.O}
    (h : (j.original C).Clean j.ok.margin a)
    (h₀ : (j.pale C).Clean j.ok₀.margin (j.bg₀ a)) :
    X.Clean j.margin (j.bgP a) :=
  let ⟨c⟩ := k.exists_case
  k.clean (c.ice_bg h h₀)

theorem clean_d (h : j.Contractible) :
    X.Clean j.margin j.dP :=
  let ⟨c⟩ := k.exists_case
  k.clean (c.ice_d h)

end Job.Snow
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Factor
