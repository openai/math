module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Stars.Thread
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Stars.Density
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.RailDiff
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Stars.Timed
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Stars.Realize

/-!
# Constructing readings via section density
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Stars

open _root_.CategoryTheory CategoryTheory Limits

universe v v' u u'
variable {ι G : Type} [Group G]
variable {p q : Aster ι G → Prop} {b b' : Base ι G} {C : Type u} [Category.{v} C]


open SharedCat
variable {X : Subtype p ⥤ C}

namespace Thread

/-- Sieve of direct receivers. -/
def direct (t : Thread p) (A : Subtype p) := ∃ i, t.piece i ≤ A

variable {t : Thread p} {A B : Subtype p}

lemma sends_of_direct (h : t.direct A) : t.Sends A.val :=
  .direct h.choose_spec

lemma direct_piece (t : Thread p) (i) : t.direct (t.piece i) := ⟨i,le_rfl⟩

lemma direct_between {i j k} (lo : i ≤ j) (hi : j ≤ k)
    (l : t.piece i ≤ A) (r : t.piece k ≤ A) : t.piece j ≤ A :=
  ⟨(t.weave.piece_face j).le.trans (sends_of_direct ⟨i,l⟩).face,
   fun _ hx => t.weave.consecutive lo hi ⟨l.2 hx,r.2 hx⟩⟩

lemma direct_adjacent {i : Fin t.len}
    (l : t.piece i.castSucc ≤ A) (r : t.piece i.succ ≤ A) : t.overlap i ≤ A :=
  ⟨(t.weave.overlap_face i).le.trans (sends_of_direct ⟨_,l⟩).face,
   fun _ hx => t.weave.inter i ⟨l.2 hx,r.2 hx⟩⟩

lemma direct_thick (t : Thread p) (b : Base ι G) : Thick b t.receivers t.direct where
  sub _ := sends_of_direct
  trim _ _ h k := Sends.trans h k.le
  short A a := by
    change Sends .. at a
    obtain ⟨d,pos,c⟩ := a.covers
    refine ⟨d/2, half_pos pos, fun B k g => ?_⟩
    have f := Aster.fine (half_pos pos) g.2
    obtain ⟨i,h⟩ := c B.val.mask k.le.2
      (f.weaken (by linarith) k.face.le le_rfl)
    exact ⟨i, (t.weave.piece_face i).le.trans (a.trans k.le).face,h⟩

variable {T : C} (d : (t.eval X).Legs T)

lemma legs_agree {i j} (l : t.piece i ≤ A) (r : t.piece j ≤ A) :
    d.π i ≫ X.map (homOfLE l) = d.π j ≫ X.map (homOfLE r) := by
  wlog w : i ≤ j
  · exact (this d r l (le_of_not_ge w)).symm
  induction j using Fin.induction with
  | zero =>
    have := le_antisymm w (Fin.zero_le _)
    subst i
    rfl
  | succ j ih =>
    obtain lt|eq := lt_or_eq_of_le w
    · have le : i ≤ j.castSucc := Nat.le_of_lt_succ lt
      have m := direct_between le (Nat.le_succ _) l r
      rw [ih m le]
      let g := homOfLE (direct_adjacent m r)
      rw [Subsingleton.elim (homOfLE m) (t.rail.left j ≫ g),
        Subsingleton.elim (homOfLE r) (t.rail.right j ≫ g), X.map_comp,X.map_comp]
      exact d.eq_assoc j _
    · subst i; rfl

def directSection : Section X t.direct T where
  proj _ a := d.π _ ≫ X.map (homOfLE a.choose_spec)
  w f a b := by
    erw [Category.assoc, ← X.map_comp]
    exact legs_agree d (a.choose_spec.trans (leOfHom f)) b.choose_spec

lemma directSection_piece (i) :
    (directSection d).proj _ (t.direct_piece i) = d.π i :=
  (legs_agree d (t.direct_piece i).choose_spec le_rfl).trans (by simp; exact Category.comp_id _)

variable (hp : Habitat b p) (hx : Subdivision X)
include hp hx

/-- Sections on the receiver sieve identify with compatible legs. -/
lemma legs_bijective (t : Thread p) (T : C) :
    Function.Bijective (legs : Section X t.receivers T → _) := by
  have k := (t.direct_thick b).bijective hp hx T
  constructor
  · intro x y e
    apply k.1
    ext A a
    obtain ⟨i,h⟩ := a
    let f := homOfLE h
    change x.proj _ _ = y.proj _ _
    rw [← x.w f (t.sends_piece i), ← y.w f (t.sends_piece i)]
    exact congrArg (fun d => d.π i ≫ X.map f) e
  · intro d
    obtain ⟨x,e⟩ := k.2 (directSection d)
    exact ⟨x, Rail.Legs.ext (funext fun i =>
      (congrArg (fun s => s.proj _ (t.direct_piece i)) e).trans (directSection_piece d i))⟩

lemma represents {x : Section X t.receivers T} (k : Rail.Core (legs x)) :
    x.Represents where
  hom_ext h := k.hom_ext (fun _ => h ..)
  liftExists y := by
    obtain ⟨f,g⟩ := k.lift_exists (legs y)
    have e : x.pre f = y := (legs_bijective hp hx t _).1 (Rail.Legs.ext (funext g))
    exact ⟨f,fun A a => congrArg (fun z => z.proj A a) e⟩

end Thread

namespace Reading

variable {T : C} {t u : Thread p} (hp : Habitat b p)

section
variable (hx : Subdivision X)
variable (d : (t.eval X).Legs T) (k : Rail.Core d)

/-- Promote any chosen kernel object to a reading. -/
def ofCore (k : Rail.Core d) : Reading X t :=
  let z := (Thread.legs_bijective hp hx t T).2 d
  have a : Rail.Core (Thread.legs z.choose) := z.choose_spec.symm ▸ k
  ⟨T,z.choose,Thread.represents hp hx a,a⟩

lemma ofCore_legs : (ofCore hp hx d k).legs = d :=
  ((Thread.legs_bijective hp hx t T).2 d).choose_spec

lemma ofCore_π (i) : (ofCore hp hx d k).π i = d.π i :=
  congrArg (fun z => z.π i) (ofCore_legs hp hx d k)

end

include hp

lemma nonempty [Abelian C] (hx : Subdivision X) (t : Thread p) :
    Nonempty (Reading X t) :=
  let ⟨_,d,k⟩ := (t.eval X).exists_core
  ⟨ofCore hp hx d k⟩

/-- To check a property of a reading, one can work on direct restrictions
from pieces, provided it reassembles along cut diagrams. All direct
tests need only be made at trims of the original receiver. -/
lemma propagation (r : Reading X t) (A : Subtype p) (h : t.Sends A.val)
    (P : ∀ B, (r.obj ⟶ X.obj B) → Prop)
    (direct : ∀ B, Trim A.val B.val → ∀ i (f : t.piece i ⟶ B), P B (r.π i ≫ X.map f))
    (cut : ∀ c : BinaryCut ι G, ∀ k : c.Within p, Trim A.val c.parent → ∀ g,
      P ⟨_,k.left⟩ (g ≫ arrow X c.toLeft k.parent k.left) →
      P ⟨_,k.right⟩ (g ≫ arrow X c.toRight k.parent k.right) →
      P ⟨_,k.parent⟩ g) :
    P A (r.proj A h) := by
  refine (t.direct_thick b).induction hp
    (fun B a => Trim A.val B.val → P B (r.proj B a)) ?_ ?_ A h (.refl _)
  · rintro B ⟨i,le⟩ v
    rw [← r.π_map i (homOfLE le)]
    exact direct B v i _
  · intro c k a l q _ v
    apply cut c k v
    · rw [arrow, proj_map]
      exact l (v.trans (.setWind c.u_le))
    · rw [arrow, proj_map]
      exact q (v.trans (.setWind c.v_le))

/-- Restrict to a smaller habitat. -/
def shrink {Y : Subtype q ⥤ C} (x : Subdivision Y) (h : p ≤ q)
    (r : Reading Y (t.relax h)) : Reading ((restrict h).obj Y) t where
  obj := r.obj
  sec := {
    proj := fun A a => r.proj (widen h A) ((t.relax_sends h).mpr a)
    w := fun f _ _ => r.proj_map ((widenFunctor h).map f) _
  }
  core := r.core
  represents := Thread.represents hp (x.restrict h) r.core

variable [Preadditive C] [FDel C]

/-- Precision of the leg system. -/
abbrev Precise (r : Reading X t) := Rail.Precise r.legs

omit hp in
lemma precise_adjust {r : Reading X t} (k : r.Precise) (h : t = u) :
    (r.adjust h).Precise := by cases h; exact k

omit hp in
lemma precise_const (n) (A) : (const X n A).Precise where
  fast i := by
    change Del 0 ((const X n A).π i)
    rw [const_π]
    exact Del.id _
  detect {a _ f} h := by
    have := h (0 : Fin (n+1))
    change Del a (f ≫ (const X n A).π _) at this
    erw [const_π,Category.comp_id] at this
    exact this

variable (x : FastPlacid X)

include x

lemma del_proj {r : Reading X t} (pr : r.Precise) {d : ℝ}
    (A : Subtype p) (a : t.Sends A.val)
    (h : ∀ z ∈ A.val.mask, d ≤ z.t t.root - z.t A.val.root) :
    Del d (r.proj A a) :=
  r.propagation hp A a (fun _ => Del d)
    (fun _ k i f => (pr.fast i).zero_comp (x.timed f (fun z hz => by
      rw [t.weave.piece_root, ← k.root]
      exact h z (k.le.2 hz))))
    (fun c k _ _ => x.delay c k)

lemma del_res {r : Reading X t} {s : Reading X u} (pr : r.Precise) (ps : s.Precise)
    (h : t ≤ u) {d} (hd : t.Delay d u) :
    Del d (r.res s h) := by
  refine ps.detect ?_
  intro i
  change Del d (_ ≫ s.π i)
  rw [res_π]
  apply del_proj hp x pr
  intro z hz
  rw [u.weave.piece_root]
  exact hd z ⟨i,hz⟩

lemma exists_precise [HasFastSums C] [HasFastSplitting C] (t : Thread p) :
    ∃ r : Reading X t, r.Precise := by
  have root i j := (t.weave.piece_root i).trans (t.weave.overlap_root j).symm
  obtain ⟨_,d,k,h⟩ := (t.eval X).exists_precise
    (fun _ => x.timed.fast _ (root _ _)) (fun _ => x.timed.fast _ (root _ _))
    (fun i => by
      obtain ⟨s,h,e⟩ := x.section (t.rail.right i)
        ((t.weave.piece_face _).trans (t.weave.overlap_face _).symm) (root _ _)
      exact ⟨s,e,h⟩)
  exact ⟨ofCore hp x.placid.toSubdivision d k, by rwa [Precise,ofCore_legs]⟩

end Reading

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Stars
