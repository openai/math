module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Motion.Panel.Impression
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX.Macros
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Station.Derived


/-! ## Covariant changes of letter cutoffs

On a point panel, unrestricted words. Covariant cutoff change has an
inverse on the arch marker of the variable axis, using Betti arrows.
By detection with long such markers this gives monicity. Applies in an
arbitrary word context via horizontal stability of works.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Motion.Panel

open _root_.CategoryTheory CategoryTheory Limits P2 SharedCat Log

variable {C : Context} {d : Type} [Fintype d] [LinearOrder d] (p : Panel C d)
  {x y z : Wrd d}

abbrev keysOf (k : Gate budget d) := k.cuts p.W.dial

abbrev WorksOp (k : Gate budget d) (a : Local d) (m : p.W.α → WOp x y) :=
  p.W.station.Works k a m

structure Grip (k : Gate budget d) (x y : Wrd d) where
  m : p.W.α → WOp x y
  works : p.WorksOp k 0 m

namespace Grip

variable {p} {k : Gate budget d} (f : p.Grip k x y)

abbrev op := f.m ()
abbrev Z := p.W.station.eval (p.keysOf k) 0 f.m
abbrev Q : p.QOp x y (p.keysOf k) 0 := press f.Z
abbrev app (i : Local d) := f.Q.Γ.app i i (add_zero _).le

abbrev raw := p.W.station.eval0 (p.keysOf k) f.m

abbrev stamp (r : Nat.Primes) : p.Stamp r f.Q :=
  ⟨k.key (), f.Z, f.op, prints_press _, f.works.horizontal _⟩

abbrev BadgePair {x' y' : Wrd d} {l} (g : p.Grip l x' y') : Prop :=
  ∀ r z, HEq (f.op.mat r z) (g.op.mat r z)

lemma badge {x' y' : Wrd d} {l} (g : p.Grip l x' y')
    (hk : (k.key ()).Parallel (l.key ())) (h : f.BadgePair g) :
    p.Badge f.Q g.Q :=
  Badge.make (f.stamp default) (g.stamp _) hk (h _)

abbrev render (p : Panel C d) (i : Local d) :=
  (evaluation _ _).obj i ⋙ sections d _ ⋙ Glaze.Chg.change (Glass.rat C.R) p.W

abbrev lens (p : Panel C d) (i : Local d) (x : Wrd d) (k : Gate budget d) :
    (render p i).obj (p.ZL x (p.keysOf k)) ≅ (p.song x (p.keysOf k)).obj i :=
  (p.up x _).app i

lemma lens_comm (i : Local d) :
    CommSq ((render p i).map f.raw) (lens p i x k).hom (lens p i y k).hom (f.app i) :=
  ⟨(prints_press f.Z).comm i i (add_zero _).le⟩

section
variable {R S : Type*} [Category* R] [Category* S] {F : R ⥤ S}
  {X Y Z : R} {X' Y' Z' : S}
  {a : F.obj X ≅ X'} {b : F.obj Y ≅ Y'} {c : F.obj Z ≅ Z'}
  {i : X ⟶ Y} {j : Y ⟶ Z} {j' : Y' ⟶ Z'} {i' : X' ⟶ Y'}
  (u : CommSq (F.map i) a.hom b.hom i')

include u

lemma render_horiz (v : CommSq (F.map j) b.hom c.hom j') :
    CommSq (F.map (i ≫ j)) a.hom c.hom (i' ≫ j') := by
  rw [F.map_comp]; exact u.horiz_comp v

lemma render_unique {k : X ⟶ Y} {k' : X' ⟶ Y'}
    (v : CommSq (F.map k) a.hom b.hom k')
    (e : i = k) :
    i' = k' := by
  rw [← cancel_epi a.hom, ← u.w, ← v.w, e]

lemma render_iso (h : IsIso i) : IsIso i' := by
  have : i' = a.inv ≫ F.map i ≫ b.hom := by rw [u.w, Iso.inv_hom_id_assoc]
  rw [this]; infer_instance

end

lemma iso (h : IsIso f.raw) (i : Local d) : IsIso (f.app i) := render_iso (f.lens_comm i) h

abbrev chain (g : p.Grip k y z) : p.Grip k x z :=
  ⟨_, f.works.comp0 g.works⟩

lemma chain_app (g : p.Grip k y z) (i : Local d) :
    (f.chain g).app i = f.app i ≫ g.app i :=
  render_unique ((f.chain g).lens_comm i) (render_horiz (f.lens_comm i) (g.lens_comm i))
    (f.works.has.eval0_comp g.works.has)

abbrev on (f : p.Grip .glob x y) (hk : k.WF) : p.Grip k x y :=
  ⟨_, f.works.of_glob hk⟩

private lemma eq_res {T C : Type*} [AddCommGroup T] [Preorder T] [IsOrderedAddMonoid T]
    [Category* C] [Abelian C] (X : T ⥤ C) (ps : List (Cut T)) :
    QSlot.π X ps = QSlot.res X [] ps (by simp) :=
  (QSlot.π_res X [] ps (by simp)).symm.trans (Category.id_comp _)

lemma play_comm (p : Panel C d) (i : Local d) (x : Wrd d) (k) :
    CommSq ((render p i).map (QSlot.π (p.zX x) (p.keysOf k)))
      (lens p i x .glob).hom (lens p i x k).hom (p.play x (p.keysOf k) i) := by
  have h := (up_res (p := p) (x := x) (qs := p.keysOf k)
    (Thin.nil.restr _) (Thin.nil.restr _)).comm i
  rw [play, eq_res, eq_res]
  exact ⟨h⟩

lemma play_on (f : p.Grip .glob x y) (hk : k.WF) (i : Local d) :
    p.play x (p.keysOf k) i ≫ (f.on hk).app i = f.app i ≫ p.play y (p.keysOf k) i := by
  have ho := (f.on hk).works.has
  refine render_unique (render_horiz (play_comm p i x k) ((f.on hk).lens_comm i))
    (render_horiz (f.lens_comm i) (play_comm p i y k)) ?_
  exact (congrArg (_ ≫ ·) (f.works.has.evalX0_qslot ho.src ho.tgt).symm).trans (QSlot.π_map _ _)

abbrev left (z : Wrd d) : p.Grip k (z * x) (z * y) := ⟨_, f.works.left (p.valid z)⟩
abbrev right (z : Wrd d) : p.Grip k (x * z) (y * z) := ⟨_, f.works.right (p.valid z)⟩

/-- Acts by identity changing word to one with same layout. -/
structure Scalars : Prop where
  same : x.ι = y.ι
  one (r z) : HEq (f.op.mat r z) (1 : Matrix x.ι x.ι ℤ_[r])

namespace Scalars
open scoped Kronecker

variable {f : p.Grip k x y} {g : p.Grip k y z}

lemma chain (hf : f.Scalars) (hg : g.Scalars) : (f.chain g).Scalars where
  same := hf.same.trans hg.same
  one r i := by
    erw [WOp.mat_comp f.op g.op]
    exact (mat_I_mul hg.same (hg.one ..) _).trans (hf.one ..)

private lemma both {R : Type*} [Semiring R] {i j : Shape} (k : Shape)
    (h : i = j) (f : Matrix j i R) (g : HEq f (1 : Matrix i i R)) :
    HEq ((1 : Matrix k k R) ⊗ₖ f) (1 : Matrix (k.prod i) (k.prod i) R) ∧
      HEq (f ⊗ₖ (1 : Matrix k k R)) (1 : Matrix (i.prod k) (i.prod k) R) := by
  subst j; rw [eq_of_heq g, Matrix.one_kronecker_one, Matrix.one_kronecker_one]
  exact ⟨HEq.rfl, HEq.rfl⟩

lemma left (hf : f.Scalars) (z : Wrd d) : (f.left z).Scalars where
  same := congrArg (z.ι.prod ·) hf.same
  one r i := by erw [WOp.mat_left f.op]; exact (both z.ι hf.same _ (hf.one ..)).1

lemma right (hf : f.Scalars) (z : Wrd d) : (f.right z).Scalars where
  same := congrArg (·.prod z.ι) hf.same
  one r i := by erw [WOp.mat_right f.op]; exact (both z.ι hf.same _ (hf.one ..)).2

lemma on {f : p.Grip .glob x y} (hf : f.Scalars) (hk : k.WF) :
    (f.on hk).Scalars := ⟨hf.same, hf.one⟩

lemma iso {g : p.Grip k y x} (hf : f.Scalars) (hg : g.Scalars) (i : Local d) :
    IsIso (f.app i) := by
  apply f.iso
  refine f.works.isIso g.works ?_ ?_
  · rintro ⟨⟩ r z _
    erw [← WOp.mat_comp]
    exact eq_of_heq ((hf.chain hg).one ..)
  · rintro ⟨⟩ r z _
    erw [← WOp.mat_comp]
    exact eq_of_heq ((hg.chain hf).one ..)

def gain {f : p.Grip .glob x y} (hf : f.Scalars) : p.Gain f.Q :=
  ⟨hf.same, f.stamp, hf.one⟩

end Scalars

abbrev unit (p : Panel C d) (x : Wrd d) : p.Grip .glob x x :=
  ⟨_, p.W.station.id trivial (p.valid x)⟩

lemma unit_scalars (p : Panel C d) (x : Wrd d) : (unit p x).Scalars :=
  ⟨rfl, fun _ _ => heq_of_eq (WOp.mat_id ..)⟩

end Grip

abbrev self (x : Wrd d) : p.QOp x x [] 0 := Sat.id _

lemma self_eq (x : Wrd d) : p.self x = (Grip.unit p x).Q := by
  have s := (Grip.unit p x).works.has.src
  refine Prints.unique ?_ (prints_press (Grip.unit p x).Z) (p.pm x) (p.pm x)
  have e : (Grip.unit p x).Z = Sat.id _ := s.eval_id
  rw [e]
  exact Txn.Rel.id _

def selfGain (x : Wrd d) : p.Gain (p.self x) := by
  rw [p.self_eq x]
  exact (Grip.unit_scalars p x).gain

lemma self_app (x : Wrd d) (i k : Local d) (h : i + 0 ≤ k) :
    (p.self x).Γ.app i k h = (Γ (p.rX x)).map (homOfLE (by simpa using h)) := by
  rw [self, Sat.Γ_id, Sat.id_app]
  rfl

open LegTwist

abbrev arc (s : Cut ℝ) := (atlas Pole).cut false s

abbrev ray (i : d) (s : Cut ℝ) := beam i (arc s)

abbrev arch (i : d) (s : Cut ℝ) : Gate budget d :=
  .arch i ⟨Ctrl.const _ s.val, fun _ => s.2⟩

lemma arch_keys (i : d) (s : Cut ℝ) : p.keysOf (arch i s) = [ray i s] := rfl

lemma dark_ray (x : Wrd d) (D : TT d) (i : d) (s : Cut ℝ)
    (h : D.twist.width i + tax C x D i ≤ s.val) :
    IsZero ((Γ (p.rX x)).obj (seat d D - (ray i s).val)) := by
  rw [ray, seat_sub]
  refine p.dark x _ i ?_
  simp only [tax, Desk.tax] at h ⊢
  simp
  exact le_sub_iff_add_le'.mpr h

lemma detects (x : Wrd d) (D : TT d) (i : d) :
    ∃ s : Cut ℝ, Mono (p.play x (p.keysOf (arch i s)) (seat d D)) := by
  let s : Cut ℝ := ⟨_, le_max_left 0 (D.twist.width i + tax C x D i)⟩
  have z := p.dark_ray x D i s (le_max_right ..)
  exact ⟨s, (p.regular x (ray i s) rfl).mono_sections z⟩

def Slip (x y : Wrd d) : Prop :=
  ∃ i, (∃ f : p.Grip .glob x y, f.Scalars) ∧
    ∀ s, ∃ g : p.Grip (arch i s) y x, g.Scalars

def Rises (x y : Wrd d) : Prop :=
  ∃ f : p.Grip .glob x y, f.Scalars ∧ ∀ D, Mono (f.app (seat d D))

variable {p}

lemma Slip.left (h : p.Slip x y) (z : Wrd d) : p.Slip (z * x) (z * y) := by
  obtain ⟨i, ⟨f, hf⟩, k⟩ := h
  refine ⟨i, ⟨_, hf.left z⟩, fun s => ?_⟩
  obtain ⟨g, hg⟩ := k s
  exact ⟨_, hg.left z⟩

lemma Slip.right (h : p.Slip x y) (z : Wrd d) : p.Slip (x * z) (y * z) := by
  obtain ⟨i, ⟨f, hf⟩, k⟩ := h
  refine ⟨i, ⟨_, hf.right z⟩, fun s => ?_⟩
  obtain ⟨g, hg⟩ := k s
  exact ⟨_, hg.right z⟩

lemma Slip.rises (h : p.Slip x y) : p.Rises x y := by
  obtain ⟨i, ⟨f, hf⟩, k⟩ := h
  refine ⟨f, hf, fun D => ?_⟩
  obtain ⟨s, hs⟩ := p.detects x D i
  obtain ⟨g, hg⟩ := k s
  have hk : (arch i s).WF := trivial
  have := (hf.on hk).iso hg (seat d D)
  have := mono_comp (p.play x _ _) ((f.on hk).app (seat d D))
  exact @mono_of_mono_fac _ _ _ _ _ _ _ _ this (f.play_on hk (seat d D)).symm

lemma Rises.refl : p.Rises x x := by
  refine ⟨_, Grip.unit_scalars p x, fun D => ?_⟩
  have := (Grip.unit_scalars p x).iso (Grip.unit_scalars p x) (seat d D)
  infer_instance

lemma Rises.trans (h : p.Rises x y) (j : p.Rises y z) : p.Rises x z := by
  obtain ⟨f, hf, hf'⟩ := h
  obtain ⟨g, hg, hg'⟩ := j
  refine ⟨_, hf.chain hg, fun D => ?_⟩
  rw [Grip.chain_app]
  infer_instance

abbrev Walk (p : Panel C d) := Relation.ReflTransGen p.Slip

lemma Walk.rises (h : p.Walk x y) : p.Rises x y := by
  induction h with
  | refl => exact .refl
  | tail _ hk ih => exact ih.trans hk.rises

lemma Walk.mul {x' y' : Wrd d} (h : p.Walk x y) (k : p.Walk x' y') :
    p.Walk (x * x') (y * y') := by
  apply Relation.ReflTransGen.trans (b := y * x')
  · exact Relation.ReflTransGen.lift (· * x') (fun _ _ s => s.right _) _ _ h
  · exact Relation.ReflTransGen.lift (y * ·) (fun _ _ s => s.left _) _ _ k

variable (p)

abbrev insertOne (a : Letter) (i : d) (c : ℝ) := Wrd.ins a i c
abbrev target (d : Type) (a : Letter) : Wrd d := .base a.coeff.ι

abbrev high (s : Cut ℝ) : Cut (Ctrl budget.u ℝ) := ⟨Ctrl.const _ s.val, fun _ => s.2⟩

abbrev exitGrip (a : Letter) (i : d) (c : ℝ) (s : Cut ℝ) :
    p.Grip (arch i s) (insertOne a i c) (target d a) :=
  ⟨_, Station.Ports.bettiOut (S := p.W.station) a i (fun _ => c) (high s) (p.valid _)
    (fun _ => Bound.Poly.const _ (s.val / Real.exp c))⟩

abbrev entryGrip (a : Letter) (i : d) (c : ℝ) (s : Cut ℝ) :
    p.Grip (arch i s) (target d a) (insertOne a i c) :=
  ⟨_, Station.Ports.bettiIn (S := p.W.station) a i (fun _ => c) (high s) (p.valid _)
    (fun _ => Bound.Poly.const _ (s.val / Real.exp c))⟩

variable (a : Letter) (i : d) (c c' : ℝ) (s : Cut ℝ)

lemma exit_mat (r z) :
    (p.exitGrip a i c s).op.mat r z =
      a.coeff.act r (ArchSector.ofRep (z i)).gal := rfl

lemma entry_mat (r z) :
    (p.entryGrip a i c s).op.mat r z =
      a.coeff.act r (ArchSector.ofRep (z i)).gal⁻¹ := rfl

lemma exit_badge (t : Cut ℝ) :
    p.Badge (p.exitGrip a i c s).Q (p.exitGrip a i c' t).Q :=
  Grip.badge _ _ .pin (by intro r z; rw [exit_mat, exit_mat])

lemma exit_entry (r z) :
    (p.entryGrip a i c' s).op.mat r z * (p.exitGrip a i c s).op.mat r z =
      (1 : Matrix a.coeff.ι a.coeff.ι ℤ_[r]) := by
  erw [exit_mat, entry_mat, ← map_mul, inv_mul_cancel, map_one]

lemma entry_exit (r z) :
    (p.exitGrip a i c s).op.mat r z * (p.entryGrip a i c s).op.mat r z = 1 := by
  erw [exit_mat, entry_mat, ← map_mul, mul_inv_cancel, map_one]

lemma exit_iso (D : Local d) : IsIso ((p.exitGrip a i c s).app D) := by
  apply Grip.iso
  refine (p.exitGrip a i c s).works.isIso (p.entryGrip a i c s).works ?_ ?_
  · rintro ⟨⟩ _ _ _; exact p.exit_entry ..
  · rintro ⟨⟩ _ _ _; exact p.entry_exit ..

abbrev cutoffGrip (h : a.Before c c') :
    p.Grip .glob (insertOne a i c) (insertOne a i c') :=
  ⟨_, Station.Ports.cutoff (S := p.W.station) a i (fun _ => c) (fun _ => c') (fun _ => h)
    (p.valid _) (p.valid _)⟩

lemma slip (h : a.Before c c') : p.Slip (insertOne a i c) (insertOne a i c') := by
  refine ⟨i, ⟨p.cutoffGrip a i c c' h, rfl, ?_⟩, fun s => ?_⟩
  · intro r z; exact heq_of_eq (WOp.mat_cutoff ..)
  · refine ⟨(p.exitGrip a i c' s).chain (p.entryGrip a i c s), rfl, ?_⟩
    intro r z
    erw [WOp.mat_comp (p.exitGrip a i c' s).op (p.entryGrip a i c s).op]
    exact heq_of_eq (p.exit_entry ..)

lemma matchedWalk (h : WW.Matched 1 x y) : p.Walk x y := by
  induction h with
  | base => exact .refl
  | ins h =>
    refine Relation.ReflTransGen.single (p.slip _ _ _ _ ?_)
    unfold Letter.Before
    unfold Letter.Matched at h
    split_ifs at h ⊢ <;> simpa using h
  | mul _ _ ih₁ ih₂ => exact ih₁.mul ih₂

abbrev crest (h : WW.Matched 1 x y) := (p.matchedWalk h).rises.choose

abbrev surge (h : WW.Matched 1 x y) := (p.crest h).Q

def surgeGain (h : WW.Matched 1 x y) : p.Gain (p.surge h) :=
  (p.matchedWalk h).rises.choose_spec.1.gain

lemma surge_mono (h : WW.Matched 1 x y)
    {D E : TT d} (le : D ≤ E) (leg : D.leg = E.leg)
    (hs : seat d D + 0 ≤ seat d E) :
    Mono ((Obj.change p.dest).map ((p.surge h).Γ.app _ _ hs)) := by
  have hm : Mono ((p.crest h).app (seat d D)) :=
    (p.matchedWalk h).rises.choose_spec.2 D
  have hm' := p.show_mono y (homOfLE le) leg

  rw [← (p.surge h).Γ.post (add_zero (seat d D)).le
      (homOfLE (by simpa using hs) : seat d D ⟶ seat d E),
    (Obj.change p.dest).map_comp]
  exact @mono_comp _ _ _ _ _ _ ((Obj.change p.dest).map_mono ((p.crest h).app _)) _ hm'

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Motion.Panel
