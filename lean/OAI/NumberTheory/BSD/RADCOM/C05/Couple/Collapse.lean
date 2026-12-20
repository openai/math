module
public import OAI.NumberTheory.BSD.RADCOM.C05.Couple.Final
public import OAI.NumberTheory.BSD.RADCOM.C05.Grid.Approximation
import OAI.NumberTheory.BSD.RADCOM.C05.Couple.Binary
import OAI.NumberTheory.BSD.RADCOM.C05.Post.WorldTail
import OAI.NumberTheory.BSD.RADCOM.C05.Coupling.PairsBasic
import OAI.NumberTheory.BSD.RADCOM.C05.Grid.Cat.Join

/-!
# Collapsing empty sections

Use binary splitting to get the action. Verify associativity at
split large points. Unitality by cancellation.
-/

noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.C05.Couple

open Sheet Grid
open scoped Classical

variable {T : Tower} {C : Sheet} [Ambient C]
  {a b c p : Finset ℕ} {A B D H : HMat ℕ} {P Q : Face} {pencil : Wall ℤ}

variable {Y : World T C} [Y.Good]

namespace Roof

theorem allGrid (ha : Y.Has a) : (Y.grid a).IsAllGrid (Y.k.coord a) false 1 where
  toRegular := (Y.regular ha).restrict (Y.all_coord_le false)
  cuts := (Y.cuts ha).restrict (Y.all_coord_le false)
  rk f v := (Y.rk (Y.coord_at false ha f v)).trans (one_mul _).symm

local notation "t" => Y.k.coord

theorem world_sq (ha : Y.Has a) (hb : Y.Has b) (d : Disjoint a b)
    (p : (t a).Point P) (q : (t b).Point Q)
    (u : (t a).Valid false A) (v : (Y.k.coord b).Valid false B) :
    Sq ((Y.grid a).res ∅ P A * (Y.grid b).res ∅ Q B)
      ((Y.grid (a∪b)).res ∅ (P∪Q) (A+B)) (Y.mul a b ∅ ∅ A B) (Y.mul a b P Q A B) := by
  have x := (allGrid ha).eval_on p.face u
  have y := (allGrid hb).eval_on q.face v
  have g := (allGrid (ha.union hb)).toLaws
  rw [Y.k.coord_union d] at g
  have pq := ((Y.k.apart_coord d).point p q).face
  have ap := Y.coord_at false ha p.face u
  have bq := Y.coord_at false hb q.face v
  have ae := Y.coord_at false ha (t a).face_empty u
  have be := Y.coord_at false hb (t b).face_empty v
  refine .of_on (x.mul y) (g.eval_on pq (u.add_add v))
    (by simpa using Y.action.on ae be d) (Y.action.on ap bq d) ?_
  have l := (Y.action.left ap hb d).res be.face bq.face (Face.refines_empty _) be.valid
  have r := (Y.action.right ha be d).res ae.face ap.face (Face.refines_empty _) ae.valid
  rw [freeze_res, tensorLeft_res, Finset.union_empty] at l
  rw [freeze_res, tensorRight_res, Finset.empty_union, Finset.empty_union, add_comm B] at r
  have step := g.res_trans (Shape.face_empty _) (p.face.mono ((Shape.fits_add_left ..).wall_le _)) pq
    (Face.refines_empty _) (by simpa using (Face.Refines.refl P).union (Face.refines_empty Q)) (u.add_add v)
  rw [← step, Arr.comp_assoc, ← r, ← Arr.comp_assoc, ← l, Arr.comp_assoc,
    ← Arr.comp_mul_comp x.tgt y.src.symm, Arr.id_comp x.tgt, Arr.comp_id y.src]

end Roof

/-- A padded running grid and chosen presentation of level shapes. -/
structure Roof (Y : World T C) where
  p : Finset ℕ
  W : PadGrid T C
  L : Slot Y.k
  s : Finset ℕ → Shape Y.k
  has : Y.Has p
  runs : W.Runs p Y.toPadGrid L
  shape {a : Finset ℕ} : a ⊆ p → s a = L.shape + Y.k.coord a

namespace Roof

local notation "t" => Y.k.coord

variable (r : Roof Y)

def V (a : Finset ℕ) : Grid T C := (r.W.grid a).sections (r.s a)

def Act (a b : Finset ℕ) (A B : HMat ℕ) (f : C.Arr) : Prop :=
  (r.W.grid (a∪b)).Acts (r.W.grid a) (Y.grid b) (r.s a) (t b) (r.W.mul a b) A B f

def mul (a b : Finset ℕ) (A B : HMat ℕ) : C.Arr :=
  @Classical.epsilon _ ⟨(0 : C.Ob).id⟩ (r.Act a b A B)

/-- Collapsed system on empty sections. -/
def padded : Padded T C where
  wall a := (r.V a).wall ∅
  mark a := (r.V a).mark ∅
  mul := r.mul

omit [Y.Good] in
theorem grid (ha : a ⊆ r.p) :
    (r.W.grid a).IsGrid (r.s a) false (r.W.ground.massAt r.L) := by
  rw [r.shape ha]
  exact (r.runs.good ha).toIsGrid

section binary

variable (ha : a ⊆ r.p) (hb : b ⊆ r.p) (d : Disjoint a b)
include ha hb d

omit [Y.Good] in
theorem apart : (r.s a).Apart (t b) := by
  rw [r.shape ha]
  exact r.runs.apart.padding ha hb d

omit [Y.Good] in
theorem union : r.s (a∪b) = r.s a + t b := by
  rw [r.shape (Finset.union_subset ha hb), r.shape ha, Y.k.coord_union d, add_assoc]

variable [HMat.RegionTheory]

theorem factors :
    ∃ L R : Slot Y.k, r.s a = L.shape ∧ t b = R.shape ∧
      (r.W.grid (a∪b)).Factors (r.W.grid a) (Y.grid b) L R (r.W.mul a b) :=
  ⟨_,_,by simp [r.shape ha], (Slot.shape_bare _).symm,
    r.runs.factors ha hb d (allGrid (r.has.subset hb))⟩

variable [T.Laws] [SectionsTheory] [VolumeTheory]

theorem acts : ∀ {A B}, (r.s a).Valid false A → (t b).Valid false B →
    (r.W.grid (a∪b)).Acts (r.W.grid a) (Y.grid b) (r.s a) (t b) (r.W.mul a b) A B
      (r.mul a b A B) := by
  intro A B u v
  change r.Act a b A B _
  apply Classical.epsilon_spec
  obtain ⟨L,R,l,h,g⟩ := r.factors ha hb d
  unfold Act
  rw [l,h]
  exact g.acts (l ▸ u) (h ▸ v)

variable (u : (r.s a).Valid false A) (v : (Y.k.coord b).Valid false B)
include u v

theorem on : r.mul a b A B :ₒ (r.V a).X ∅ A * Y.X b ∅ B ⟶ (r.V (a∪b)).X ∅ (A+B) := by
  unfold V
  rw [r.union ha hb d]
  exact (r.acts ha hb d u v).on

theorem sq (p : (r.s a).Point P) (q : (t b).Point Q) :
    Sq ((r.V a).res ∅ P A * (Y.grid b).res ∅ Q B)
      ((r.V (a∪b)).res ∅ (P∪Q) (A+B)) (r.mul a b A B) (r.W.mul a b P Q A B) := by
  have act := r.acts ha hb d u v
  obtain ⟨L,R,l,h,g⟩ := r.factors ha hb d
  unfold V
  rw [r.union ha hb d]
  simp only [l,h] at u v p q act ⊢
  exact g.sq u v act p q

theorem d_left (w : (r.s a).Step false pencil) :
    r.mul a b (A+pencil.wt) B ⊚ (r.V a).d ∅ pencil A * (Y.X b ∅ B).id =
      (r.V (a∪b)).d ∅ pencil (A+B) ⊚ r.mul a b A B := by
  have act := fun {A B} => r.acts ha hb d (A := A) (B := B)
  obtain ⟨L,R,l,h,g⟩ := r.factors ha hb d
  unfold V
  rw [r.union ha hb d]
  simp only [l,h] at u v w act ⊢
  exact g.d_left u v (act u v) w (act (u.add_wt w) v)

theorem d_right (w : (t b).Step false pencil) :
    r.mul a b A (B+pencil.wt) ⊚ ((r.V a).X ∅ A).id * (Y.grid b).d ∅ pencil B =
      (r.V (a∪b)).d ∅ pencil (A+B) ⊚ r.mul a b A B := by
  have act := fun {A B} => r.acts ha hb d (A := A) (B := B)
  obtain ⟨L,R,l,h,g⟩ := r.factors ha hb d
  unfold V
  rw [r.union ha hb d]
  simp only [l,h] at u v w act ⊢
  exact g.d_right u v (act u v) w (act u (v.add_wt w))

theorem mark_left (w : (r.s a).Allows H) {z} (hz : z ∈ T.H H) :
    r.mul a b (A+H) B ⊚ (r.V a).mark ∅ H A z * (Y.X b ∅ B).id =
      (r.V (a∪b)).mark ∅ H (A+B) z ⊚ r.mul a b A B := by
  have act := fun {A B} => r.acts ha hb d (A := A) (B := B)
  obtain ⟨L,R,l,h,g⟩ := r.factors ha hb d
  unfold V
  rw [r.union ha hb d]
  simp only [l,h] at u v w act ⊢
  exact g.mark_left u v (act u v) w hz (act (u.add_mark w) v)

end binary

variable [T.Laws] [SectionsTheory]

omit [Y.Good] in
theorem laws (ha : a ⊆ r.p) : (r.V a).Regular ((r.s a).all false) :=
  (r.grid ha).sections_regular

variable [VolumeTheory] [HMat.RegionTheory]

/-- Associativity on collapsed systems, detected at large points. -/
theorem assoc (ha : a ⊆ r.p) (hb : b ⊆ r.p) (hc : c ⊆ r.p)
    (ab : Disjoint a b) (ac : Disjoint a c) (bc : Disjoint b c)
    (u : (r.s a).Valid false A) (v : (t b).Valid false B) (w : (t c).Valid false D) :
    r.mul (a∪b) c (A+B) D ⊚ r.mul a b A B * (Y.X c ∅ D).id =
      r.mul a (b∪c) A (B+D) ⊚ ((r.V a).X ∅ A).id * Y.mul b c ∅ ∅ B D := by
  obtain ⟨P,p⟩ := (r.s a).face_empty.exists_large u
  obtain ⟨Q,q⟩ := (t b).face_empty.exists_large v
  obtain ⟨R,z⟩ := (t c).face_empty.exists_large w
  have e := r.union ha hb ab
  have f := Y.k.coord_union bc
  have hab := Finset.union_subset ha hb
  have hbc := Finset.union_subset hb hc
  have abc := Finset.disjoint_union_left.mpr ⟨ac,bc⟩
  have pq := (r.apart ha hb ab).large p q
  have qr := (Y.k.apart_coord bc).large q z
  rw [← e, Finset.empty_union] at pq
  rw [← f, Finset.empty_union] at qr
  have uv := u.add_add v
  rw [← e] at uv
  have l := (r.sq hab hc abc uv w pq.point z.point).comp
    ((r.sq ha hb ab u v p.point q.point).mul
      (.id ((allGrid (r.has.subset hc)).eval_on z.point.face w)))
  have right := (r.sq ha hbc (Finset.disjoint_union_right.mpr ⟨ab,ac⟩)
    u (f.symm ▸ v.add_add w) p.point qr.point).comp
      ((Sq.id ((r.grid ha).point_on p.point u)).mul
        (world_sq (r.has.subset hb) (r.has.subset hc) bc q.point z.point v w))
  have big := (r.apart hab hc abc).large pq z
  have valid := uv.add_add w
  rw [Finset.empty_union] at big
  rw [← r.union hab hc abc] at big valid
  -- Match verticals only
  conv at right =>
    arg 1; rw [← mul_assoc]
  conv at right =>
    arg 2; rw [← Finset.union_assoc, ← Finset.union_assoc, ← add_assoc]
  apply l.eq right ((r.grid (Finset.union_subset hab hc)).res_mono big valid)
  rw [r.shape ha] at p u
  exact r.runs.assoc ha hb hc ab ac bc p.point q.point z.point u v w

theorem unit (ha : a ⊆ r.p) (u : (r.s a).Valid false A) :
    r.mul a ∅ A 0 = ((r.V a).X ∅ A).id := by
  have h := Finset.empty_subset r.p
  have d := Finset.disjoint_empty_right a
  have v : (t ∅).Valid false 0 := .zero
  have e := r.assoc ha h h d d (Finset.disjoint_empty_right _) u v v
  have on := r.on ha h d u v
  have y := Y.action.mul_unit (Y.coord_at false World.has_empty (t ∅).face_empty v)
  rw [show (Y.grid ∅).X ∅ 0 = Y.X ∅ ∅ 0 by rfl] at y
  rw [y, Y.unit, Ob.id_one, mul_one, mul_one, Finset.union_empty, Finset.union_empty,
    add_zero, add_zero] at e
  rw [Y.unit, mul_one, Finset.union_empty, add_zero] at on
  exact (r.acts ha h d u v).iso.mono.cancel (on.tgt.trans on.src.symm)
    (by rw [Ob.tgt_id,on.src]) e

theorem lex :
    r.padded.LexLaws r.p (fun a => (r.s a).wall false)
      (fun b => (t b).wall false) (fun a => (r.s a).Allows)
      ⟨fun b => (Y.grid b).wall ∅, fun b c => Y.mul b c ∅ ∅⟩ where
  action := {
    on := fun ha hb d => r.on ha hb d
    iso := fun ha hb d u v => (r.acts ha hb d u v).iso
    mul_unit := r.unit
    assoc := r.assoc
    d_left := fun ha hb d => r.d_left ha hb d
    d_right := fun ha hb d => r.d_right ha hb d
  }
  compat := fun _ _ _ _ _ _ ha hb d u v h hz => r.mark_left ha hb d u v h hz
  laws ha := (r.laws ha).wall (Shape.face_empty _)
  markLaws ha := (r.laws ha).mark (Shape.face_empty _)
  linear ha := (r.laws ha).linear (Shape.face_empty _)
  lex ha := (r.laws ha).lex (Shape.face_empty _)
  markLex ha := (r.laws ha).markLex (Shape.face_empty _)

end Roof

public theorem collapse [AtomAPI] [HMat.RegionTheory]
    [SectionsTheory] [VolumeTheory] : Collapse where
  trail hp := ⟨World.tail _ _ hp.pad_sub,hp.pad_kind⟩
  padded {_} _ {_} _ {Y} _ {p} hp {n} {W} runs := by
    let r : Roof Y := {
      W := W
      p := p.pad
      has := hp.pad_sub
      L := p.run Y.k 0 n
      runs := runs
      s := fun a => Y.k.coord (p.axes n ∪ a)
      shape := fun ha => by
        rw [hp.run_shape, Y.k.coord_union ((hp.disjoint_axes_pad _).mono_right ha)]
    }
    have aeq (a) : (Y.k.coord a).Allows = Y.k.Allows a :=
      funext fun _ => propext Kinds.allows_coord
    refine ⟨r.padded, ?_, fun _ _ => rfl⟩
    simpa only [r, Padded.CoupledLaws, Kinds.wall_coord, aeq] using r.lex

end OAI.NumberTheory.BSD.RADCOM.C05.Couple
