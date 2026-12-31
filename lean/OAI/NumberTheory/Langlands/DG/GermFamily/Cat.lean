module

public import OAI.NumberTheory.Langlands.DG.GermFamily.Local

/-! Germ dg category and quotient projection. -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.DG.GermFamily

open Filter DGCat

variable (s : GermFamily)

def objRel : Setoid s.P.Obj where
  r x y := ∀ᶠ i in s.l, (s.p i).obj x = (s.p i).obj y
  iseqv := ⟨fun _ => .of_forall (fun _ => rfl), fun h => h.mono (fun _ => Eq.symm),
    fun h k => (h.and k).mono (fun _ a => a.1.trans a.2)⟩

-- Subtype with canonical representatives instead of quotient.
def norm (x : s.P.Obj) := (Quotient.mk s.objRel x).out

theorem fixed (x) : s.norm (s.norm x) = s.norm x :=
  congrArg Quotient.out (Quotient.out_eq _)

def cat : DGCat.{0} where
  Obj := {x : s.P.Obj // s.norm x = x}
  hom x y := s.localCat.hom x.1 y.1
  id _ := s.localCat.id _
  comp := s.localCat.comp
  id_deg _ := s.localCat.id_deg _
  d_id _ := s.localCat.d_id _
  comp_deg := s.localCat.comp_deg
  d_comp := s.localCat.d_comp
  id_comp := s.localCat.id_comp
  comp_id := s.localCat.comp_id
  assoc := s.localCat.assoc

theorem agrees (x) : ∀ᶠ i in s.l, (s.p i).obj x = (s.p i).obj (s.norm x) :=
  Quotient.exact (Quotient.out_eq (Quotient.mk s.objRel x)).symm

open Classical in
def pad {A B : Ch} : Chain A B :=
  if h : A=B then by subst B; exact .id A
  else ⟨0,fun _ => Deg.zero ..,fun _ => map_zero _⟩

theorem pad_eq {A B : Ch} (h : A=B) (x : A) : x ≍ @pad A B x := by
  subst B; rw [pad,dite_eq_left rfl]; rfl

variable {x y : s.P.Obj}

-- Use projections defined by (s.p i) explicitly (type matches for rewrites).
def patch (a b : s.P.Obj) : Chain (s.P.hom x y) (s.P.hom a b) :=
  Chain.pi (B := fun i => (s.C i).hom ((s.p i).obj a) ((s.p i).obj b))
    (fun i => pad.comp (s.p i).map)

theorem patch_agrees {a b} (i) (hx : (s.p i).obj x = (s.p i).obj a)
    (hy : (s.p i).obj y = (s.p i).obj b) (f : s.P.hom x y) :
    (s.p i).map f ≍ (s.p i).map (s.patch a b f) :=
  pad_eq (congrArg₂ (s.C i).hom hx hy) _

def move : Chain (s.P.hom x y) (s.P.hom (s.norm x) (s.norm y)) :=
  s.patch _ _

theorem move_ok (f : s.P.hom x y) :
    ∀ᶠ i in s.l, (s.p i).map f ≍ (s.p i).map (s.move f) :=
  ((s.agrees x).and (s.agrees y)).mono fun i e => s.patch_agrees i e.1 e.2 f

theorem comp_congr {C : DGCat} {x y z a b c : C.Obj} (hx : x=a) (hy : y=b) (hz : z=c)
    {g : C.hom y z} {f : C.hom x y} {g' : C.hom b c} {f' : C.hom a b}
    (hg : g ≍ g') (hf : f ≍ f') : C.comp g f ≍ C.comp g' f' := by
  subst a b c; cases hg; cases hf; rfl

def q : Strict s.P s.cat where
  obj x := ⟨s.norm x,s.fixed x⟩
  map := s.pr.comp s.move
  map_id x := by
    change s.π (s.move (s.P.id x)) = s.π (s.P.id (s.norm x))
    rw [s.eq]
    refine (s.agrees x).mono fun i h => ?_
    apply eq_of_heq
    refine (s.patch_agrees i h h _).symm.trans ?_
    rw [Strict.map_id,Strict.map_id,h]
  map_comp {x y z} g f := by
    change s.π (s.move (s.P.comp g f)) = s.π (s.P.comp (s.move g) (s.move f))
    rw [s.eq]
    refine (((s.agrees x).and (s.agrees y)).and (s.agrees z)).mono fun i ⟨⟨a,b⟩,c⟩ => ?_
    apply eq_of_heq
    refine (s.patch_agrees i a c _).symm.trans ?_
    rw [Strict.map_comp,Strict.map_comp]
    exact comp_congr a b c (s.patch_agrees i b c g) (s.patch_agrees i a b f)

theorem q_obj_eq : s.q.obj x = s.q.obj y ↔
    ∀ᶠ i in s.l, (s.p i).obj x = (s.p i).obj y := by
  constructor
  · intro h
    have e : s.norm x = s.norm y := congrArg (fun z => z.1) h
    refine ((s.agrees x).and (s.agrees y)).mono fun _ u => ?_
    rw [u.1,u.2,e]
  · intro h
    exact Subtype.ext (congrArg Quotient.out
      (Quotient.sound h : Quotient.mk s.objRel x = Quotient.mk s.objRel y))

theorem q_surj_obj : Function.Surjective s.q.obj :=
  fun z => ⟨z.1,Subtype.ext z.2⟩

theorem π_heq {a b} (ha : x=a) (hb : y=b) (f : s.P.hom x y) (g : s.P.hom a b) :
    s.π f ≍ s.π g ↔ ∀ᶠ i in s.l, (s.p i).map f ≍ (s.p i).map g := by
  subst a b
  simpa only [heq_iff_eq] using s.eq

theorem q_heq {a b} (ha : s.q.obj x = s.q.obj a) (hb : s.q.obj y = s.q.obj b)
    (f : s.P.hom x y) (g : s.P.hom a b) :
    s.q.map f ≍ s.q.map g ↔ ∀ᶠ i in s.l, (s.p i).map f ≍ (s.p i).map g := by
  refine (s.π_heq (congrArg (fun z => z.1) ha) (congrArg (fun z => z.1) hb)
    (s.move f) (s.move g)).trans ?_
  refine eventually_congr (((s.move_ok f).and (s.move_ok g)).mono fun _ ⟨u,v⟩ =>
    ⟨fun h => u.trans (h.trans v.symm),fun h => u.symm.trans (h.trans v)⟩)

theorem q_eq (f g : s.P.hom x y) :
    s.q.map f = s.q.map g ↔ ∀ᶠ i in s.l, (s.p i).map f = (s.p i).map g := by
  simpa only [heq_iff_eq] using s.q_heq rfl rfl f g

theorem q_surj_map (x y) : Function.Surjective (@s.q.map x y) := by
  intro w
  obtain ⟨f,rfl⟩ := s.surj (x := s.norm x) (y := s.norm y) w
  refine ⟨s.patch x y f, s.eq.mpr ?_⟩
  exact ((s.agrees x).and (s.agrees y)).mono fun i ⟨u,v⟩ =>
    eq_of_heq ((s.patch_agrees i u v _).symm.trans
      (s.patch_agrees i u.symm v.symm f).symm)

end OAI.NumberTheory.Langlands.DG.GermFamily
