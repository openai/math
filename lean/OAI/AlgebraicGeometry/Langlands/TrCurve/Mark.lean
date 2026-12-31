module

public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.LES
import Mathlib.Basic.Finite.Prod

/-!
Marked complexes.

To express an alternating trace via exact functors, we witness the last
cohomology group's generators by functorial cocycles from an exact functor
(the markings). Killing these cocycles gives a modified complex, concentrated
in a single cohomological degree. Its cohomology too is then an exact functor.
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.Langlands.TrCurve
open EtaleTheory Function

structure Mark where
  C : Cx
  M : Ab
  z : M →+ C.X 2
  dz : ∀ m, C.d 2 (z m) = 0

namespace Mark

variable (A B D : Mark)

@[ext] structure Hom where
  s : A.M →+ B.M
  f : A.C.Hom B.C
  comm : ∀ m, f.f 2 (A.z m) = B.z (s m)

def id : A.Hom A :=
  ⟨AddMonoidHom.id _, A.C.id, fun _ => rfl⟩

def X : ℕ → Ab
| 0 => A.C.X 0
| 1 => Ab.of (A.C.X 1 × A.M)
| i+2 => A.C.X (i+2)

def d : (i : ℕ) → A.X i →+ A.X (i+1)
| 0 => (A.C.d 0).prod 0
| 1 => ((A.C.d 1).comp (AddMonoidHom.fst ..)) - A.z.comp (AddMonoidHom.snd ..)
| i+2 => A.C.d (i+2)

/-- Adjoin relations killing the marked cocycles. -/
def modif : Cx where
  X := A.X
  d := A.d
  d_d
    | 0, x => by
      change A.C.d 1 (A.C.d 0 x) - A.z 0 = 0
      erw [A.C.d_d, map_zero, sub_self]
    | 1, (x,m) => by
      change A.C.d 2 (A.C.d 1 x - A.z m) = 0
      rw [map_sub, A.C.d_d, A.dz, sub_self]
    | i+2, x => A.C.d_d _ x

def into : A.C.Hom A.modif where
  f
    | 0 => AddMonoidHom.id _
    | 1 => (AddMonoidHom.id _).prod 0
    | _+2 => AddMonoidHom.id _
  comm
    | 0, _ => rfl
    | 1, x => by
      change A.C.d 1 x - A.z 0 = _
      rw [map_zero, sub_zero]; rfl
    | _+2, _ => rfl

/-- Modified cohomology group. -/
def E : Ab := Ab.of (A.modif.H 1)

def insert : A.C.H 1 →+ A.E :=
  A.into.H 1

def record : A.E →+ A.M :=
  A.modif.lift (.mk' (fun x => x.val.2) (fun _ _ => rfl)) (fun _ => rfl)

def mark : A.M →+ A.C.H 2 :=
  A.C.π 2 |>.comp (A.z.codRestrict _ A.dz)

variable {A} in
lemma cocycle {x : A.C.X 1} {m : A.M} (h : A.C.d 1 x = A.z m) :
    A.modif.d 1 (x,m) = 0 := sub_eq_zero.mpr h

lemma insert_cls (x : A.C.X 1) (hx : A.C.d 1 x = 0) :
    A.insert (A.C.cls x hx) =
      A.modif.cls (i := 1) (x,0) (cocycle (by rw [map_zero, hx])) :=
  A.into.H_cls ..

lemma record_cls (x : A.modif.X 1) (hx : A.modif.d 1 x = 0) :
    A.record (A.modif.cls x hx) = x.2 :=
  rfl

lemma injective_insert : Injective A.insert := by
  apply (injective_iff_map_eq_zero _).mpr
  intro x
  induction x using A.C.induction
  rename_i x hx
  intro h
  rw [insert_cls] at h
  obtain ⟨y,hy⟩ := A.modif.exact_of_cls h
  have : A.C.d 0 y = x := congrArg Prod.fst hy
  subst x
  exact A.C.cls_d _

lemma exact_insert : Function.Exact A.insert A.record := by
  intro x
  constructor
  · induction x using A.modif.induction
    rename_i p h
    obtain ⟨x,m⟩ := p
    intro e
    change m = 0 at e
    subst m
    have : A.C.d 1 x = A.z 0 := sub_eq_zero.mp h
    rw [map_zero] at this
    exact ⟨_, A.insert_cls _ this⟩
  · rintro ⟨x,rfl⟩
    induction x using A.C.induction
    rw [insert_cls]
    exact record_cls ..

lemma exact_record : Function.Exact A.record A.mark := by
  intro m
  constructor
  · intro h
    obtain ⟨x,hx⟩ := A.C.exact_of_cls (hx := A.dz m) h
    exact ⟨_, A.record_cls _ (cocycle hx)⟩
  · rintro ⟨x,rfl⟩
    induction x using A.modif.induction
    rename_i p h
    obtain ⟨x,m⟩ := p
    have h' : A.C.d 1 x = A.z m := sub_eq_zero.mp h
    exact Eq.trans (A.C.cls_congr h'.symm) (A.C.cls_d x)

structure Sharp : Prop where
  zero : Subsingleton (A.C.H 0)
  two : Surjective A.mark

variable {A B D}

lemma Sharp.vanish_zero (h : A.Sharp) (x : A.modif.H 0) : x = 0 := by
  induction x using A.modif.induction
  rename_i x hx
  have hx' : A.C.d 0 x = 0 := congrArg Prod.fst hx
  exact (A.modif.cls_congr (A.C.eq_zero_of_cls (h.zero.allEq (A.C.cls _ hx') _))).trans
    A.modif.cls_zero

lemma Sharp.vanish_two (h : A.Sharp) (x : A.modif.H 2) : x = 0 := by
  induction x using A.modif.induction
  rename_i x hx
  change A.C.d 2 x = 0 at hx
  obtain ⟨m,e⟩ := h.two (-A.C.cls _ hx)
  have ht : A.C.cls _ hx + A.C.cls _ (A.dz m) = 0 :=
    add_eq_zero_iff_neg_eq.mpr e.symm
  erw [← A.C.cls_add] at ht
  obtain ⟨y,hy⟩ := A.C.exact_of_cls ht
  have : A.modif.d 1 (y,m) = x := sub_eq_iff_eq_add.mpr hy
  exact (A.modif.cls_congr this.symm).trans (A.modif.cls_d _)

namespace Hom

def comp (g : B.Hom D) (f : A.Hom B) : A.Hom D :=
  ⟨g.s.comp f.s, g.f.comp f.f,
    fun x => (congrArg _ (f.comm x)).trans (g.comm _)⟩

instance : Add (A.Hom B) where
  add f g :=
    { s := f.s + g.s
      f := f.f + g.f
      comm := fun x => by
        change f.f.f 2 (A.z x) + g.f.f 2 (A.z x) = B.z (f.s x + g.s x)
        rw [f.comm, g.comm, map_add] }

def modif (f : A.Hom B) : A.modif.Hom B.modif where
  f
    | 0 => f.f.f 0
    | 1 => (f.f.f 1).prodMap f.s
    | i+2 => f.f.f (i+2)
  comm
    | 0, x => Prod.ext (f.f.comm 0 x) (map_zero f.s).symm
    | 1, (x,m) => by
      change B.C.d 1 (f.f.f 1 x) - B.z (f.s m) = f.f.f 2 (A.C.d 1 x - A.z m)
      rw [map_sub, f.comm, f.f.comm]
    | i+2, x => f.f.comm (i+2) x

def map (f : A.Hom B) : A.E →+ B.E :=
  f.modif.H 1

lemma insert (f : A.Hom B) (x) :
    f.map (A.insert x) = B.insert (f.f.H 1 x) := by
  have e : f.modif.comp A.into = B.into.comp f.f := by
    ext i x
    match i with
    | 0 | _+2 => rfl
    | 1 => exact Prod.ext rfl (map_zero f.s)
  have := congrArg (fun g => g.H 1) e
  rw [Cx.Hom.comp_H,Cx.Hom.comp_H] at this
  exact DFunLike.congr_fun this x

lemma record (f : A.Hom B) (x) : B.record (f.map x) = f.s (A.record x) := by
  induction x using A.modif.induction
  rfl

lemma mark (f : A.Hom B) (m) : f.f.H 2 (A.mark m) = B.mark (f.s m) :=
  (f.f.H_cls ..).trans (B.C.cls_congr (f.comm m))

lemma map_id (A : Mark) : A.id.map = AddMonoidHom.id _ := by
  have e : A.id.modif = A.modif.id := by
    ext i x; match i with | 0 | 1 | _+2 => rfl
  unfold map
  rw [e,Cx.Hom.id_H]
  rfl

lemma map_comp (g : B.Hom D) (f : A.Hom B) :
    (g.comp f).map = g.map.comp f.map := by
  have e : (g.comp f).modif = g.modif.comp f.modif := by
    ext i x; match i with | 0 | 1 | _+2 => rfl
  unfold map
  rw [e,Cx.Hom.comp_H]
  rfl

lemma map_add (f g : A.Hom B) : (f+g).map = f.map + g.map := by
  have e : (f+g).modif = f.modif + g.modif := by
    ext i x; match i with | 0 | 1 | _+2 => rfl
  unfold map
  rw [e,Cx.Hom.add_H]
  rfl

end Hom

theorem shortExact (ha : A.Sharp) (hd : D.Sharp) (f : A.Hom B) (g : B.Hom D)
    (hs : ShortExact f.s g.s) (hc : Cx.SES f.f g.f) : ShortExact f.map g.map := by
  have hm : Cx.SES f.modif g.modif := by
    intro i
    match i with
    | 0 | _+2 => exact hc _
    | 1 =>
      refine ⟨(hc 1).inj.prodMap hs.inj, ?_, (hc 1).surj.prodMap hs.surj⟩
      rintro ⟨x,m⟩
      constructor
      · intro h
        obtain ⟨y,hy⟩ := ((hc 1).exact x).mp (congrArg Prod.fst h)
        obtain ⟨n,hn⟩ := (hs.exact m).mp (congrArg Prod.snd h)
        exact ⟨(y,n), Prod.ext hy hn⟩
      · rintro ⟨⟨y,n⟩,h⟩
        exact Prod.ext (((hc 1).exact x).mpr ⟨_, congrArg Prod.fst h⟩)
          ((hs.exact m).mpr ⟨_, congrArg Prod.snd h⟩)
  refine ⟨(injective_iff_map_eq_zero f.map).mpr ?_, hm.exact_middle 1, ?_⟩
  · intro x hx
    obtain ⟨y,rfl⟩ := (hm.exact_left 0 x).mp hx
    rw [hd.vanish_zero y, map_zero]; rfl
  · exact fun x => (hm.exact_right 1 x).mp (ha.vanish_two _)

lemma finite (A : Mark) [Finite A.M] [Finite (A.C.H 1)] : Finite A.E := by
  let g (m : A.record.range) := (A.record.mem_range.mp m.property).choose
  have hg (m) : A.record (g m) = m := (A.record.mem_range.mp m.property).choose_spec
  refine Finite.of_surjective
    (fun x : A.record.range × A.C.H 1 => A.insert x.2 + g x.1) (fun x => ?_)
  let m : A.record.range := ⟨_,x,rfl⟩
  obtain ⟨y,hy⟩ := (A.exact_insert (x - g m)).mp (by rw [map_sub, hg]; exact sub_self _)
  exact ⟨(m,y), (eq_sub_iff_add_eq).mp hy⟩

end Mark
end OAI.AlgebraicGeometry.Langlands.TrCurve
