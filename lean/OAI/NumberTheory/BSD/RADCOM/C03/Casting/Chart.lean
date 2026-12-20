module
public import OAI.NumberTheory.BSD.RADCOM.C03.Casting.LedgerMap

/-!
# Homogeneous coordinates

Calculations on symbols with a single supporting grade, in
a chosen labelling of the slots. Equality of wires and cuts checked
in these coordinates. Used to verify the action and stacking laws
of panels while keeping the raw windows separate from the
graded bookkeeping.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.C03.Casting
open OAI.NumberTheory.HeckeWeil AR G C02

variable {c : Loom} {X Y Z : Shape c} {a b d : c.g.G}
variable {I J K L : Slots}

/-- Singleton slots. -/
abbrev Uno : Slots := Slots.of Unit

structure Chart (X : Shape c) (a : c.g.G) (I : Slots) where
  lab : I ≃ X.Slot a
  only {b : c.g.G} : X.Slot b → b = a

namespace Chart

def spot (a : c.g.G) : Chart (Shape.dot a) a Uno where
  lab :=
    { toFun := fun _ => Shape.spot _
      invFun := fun _ => ()
      left_inv := fun _ => rfl
      right_inv := fun _ => Shape.spot_eq _ }
  only := Shape.slot_dot

/-- A shape at grade `a` with `I` slots. -/
def column (a : c.g.G) (I : Slots) : Shape c where
  keys := Set.range (fun i : I => ([(Fintype.equivFin I i).val],a))
  fin := Set.finite_range _
  parse := by
    rintro _ ⟨i,rfl⟩ _ ⟨j,rfl⟩ l m h
    exact Prod.ext (congrArg (fun n => [n]) (List.cons.inj h).1) rfl

def spread (a : c.g.G) (I : Slots) : Chart (column a I) a I where
  lab := Equiv.ofBijective (fun i => ⟨_,⟨i,rfl⟩⟩) (by
    constructor
    · intro i j h
      exact (Fintype.equivFin I).injective
        (Fin.ext (List.cons.inj (congrArg Shape.Slot.val h)).1)
    · intro j
      obtain ⟨i,h⟩ := j.mem
      exact ⟨i,Shape.Slot.ext (congrArg Prod.fst h)⟩)
  only j := by
    obtain ⟨i,h⟩ := j.mem
    exact congrArg Prod.snd h.symm

lemma off (C : Chart X a I) (h : b ≠ a) : IsEmpty (X.Slot b) :=
  ⟨fun i => h (C.only i)⟩

def prod (C : Chart X a I) (D : Chart Y b J) (h : a*b=d) :
    Chart (X*Y) d (I.prod J) where
  lab := (C.lab.prodCongr D.lab).trans <|
    Equiv.ofBijective (X.cat Y h) ⟨X.cat_inj Y h,by
      intro k
      obtain ⟨a',b',_,i,j,rfl⟩ := X.cat_cover Y k
      obtain rfl := C.only i
      obtain rfl := D.only j
      exact ⟨(i,j),rfl⟩⟩
  only k := by
    obtain ⟨a',b',p,i,j,_⟩ := X.cat_cover Y k
    rw [← p,C.only i,D.only j,h]

lemma lab_prod (C : Chart X a I) (D : Chart Y b J) (h : a*b=d) (i j) :
    (C.prod D h).lab (i,j) = X.cat Y h (C.lab i,D.lab j) := rfl

def atGrade {M : c.g.G → Type*} (z : ∀ b, M b) (a) (x : M a) (b) : M b :=
  open Classical in if h : a = b then h ▸ x else z b

@[simp] lemma atGrade_self {M : c.g.G → Type*} (z : ∀ b, M b) (a) (x : M a) :
    atGrade z a x a = x := by simp [atGrade]

open Wire
variable (C : Chart X a I) (D : Chart Y a J)

def Shows (m : Wire (c.g.R a) I J) (f : Ribbon X Y) :=
  Section C.lab D.lab m (f a)

def wire (m : Wire (c.g.R a) I J) : Ribbon X Y :=
  .mk (atGrade (fun _ => 0) a (Matrix.of (fun j i => m (D.lab.symm j) (C.lab.symm i))))

lemma shows_iff (m : Wire (c.g.R a) I J) (f : Ribbon X Y) :
    C.Shows D m f ↔ ∀ j i, f a (D.lab j) (C.lab i) = m j i :=
  section_equiv ..

lemma shows (m : Wire (c.g.R a) I J) : C.Shows D m (C.wire D m) := by
  rw [shows_iff]
  intro j i
  simp [wire, Ribbon.mk]

lemma shows_unit [DecidableEq I] : C.Shows C 1 (.unit X) :=
  Section.one

lemma shows_scal [DecidableEq I] (q : ℚ) :
    C.Shows C (q • 1) (.scal X q) := by
  rw [shows_iff]
  simp [Ribbon.scal_apply, Matrix.one_apply]

lemma shows_zero : C.Shows D 0 0 :=
  (shows_iff ..).mpr (fun _ _ => rfl)

lemma shows_cast (p : X = Y) (e : I ≃ J)
    (h : ∀ i, Shape.castSlot p a (C.lab i) = D.lab (e i)) :
    C.Shows D (fwd _ e) (.cast p) :=
  section_fwd _ (Shape.castSlot p a) h

lemma shows_braid (C : Chart X a I) (D : Chart Y b J) (p : a*b=d) :
    (C.prod D p).Shows (D.prod C (Grading.rev p))
      (line (Equiv.prodComm I J) (fun _ => c.g.twist p)) (.braid X Y) :=
  (section_line (e := C.lab.prodCongr D.lab) (f := D.lab.prodCongr C.lab)
    (Equiv.prodComm I J) (Equiv.prodComm ..)
    (fun _ => c.g.twist p) (fun _ => c.g.twist p)
    (fun _ => rfl) (fun _ => rfl)).trans (Ribbon.braid_sec X Y p)

namespace Shows
variable {C D} {m m' : Wire (c.g.R a) I J} {f g : Ribbon X Y}

lemma comp {E : Chart Z a K} {n t} (q : D.Shows E n t) (p : C.Shows D m f) :
    C.Shows E (n*m) (t.comp f) :=
  Section.mul q p

lemma add (p : C.Shows D m f) (q : C.Shows D m' g) :
    C.Shows D (m+m') (f+g) :=
  Section.add p q

lemma sum {α : Type*} {m : α → Wire (c.g.R a) I J} {f : α → Ribbon X Y}
    (p : ∀ i, C.Shows D (m i) (f i)) (s : Finset α) :
    C.Shows D (∑ i ∈ s, m i) (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using C.shows_zero D
  | insert i s h ih =>
    rw [Finset.sum_insert h,Finset.sum_insert h]
    exact (p i).add ih

lemma same (p : C.Shows D m f) (q : C.Shows D m' g) (e : m = m') : f = g := by
  subst m'
  apply Ribbon.ext
  intro b
  by_cases h : b = a
  · subst b
    ext j i : 1
    obtain ⟨j,rfl⟩ := D.lab.surjective j
    obtain ⟨i,rfl⟩ := C.lab.surjective i
    rw [shows_iff] at p q
    rw [p,q]
  · have := C.off h
    exact Matrix.ext fun _ i => isEmptyElim i

lemma tensor {T : Shape c} {E : Chart Z b K} {F : Chart T b L} {n v}
    (h : a*b=d) (p : C.Shows D m f) (q : E.Shows F n v) :
    (C.prod E h).Shows (D.prod F h)
      (Wire.tensor (c.g.zip h) m n) (f.tensor v) :=
  (Section.tensor (z := c.g.zip h) p q).trans (f.sec v h)

end Shows

lemma part_fwd [Cell.ExactTheory] {A : c.S.F}
    {ι τ : Type} [Fintype ι] [Fintype τ] (e : ι ≃ τ) (x : Chip c.S A ι) :
    Chip.Part e x (Chip.map (fwd _ e) x) := by
  rw [Chip.Part, Chip.tile_fwd]
  exact Tile.part_perm _ _

abbrev Core (a : c.g.G) (I : Slots) := Chip c.S (c.g.R a) I

def Contains (x : Core a I) (u : Ledger X) :=
  Chip.Part C.lab x (u a)

lemma contains_bot : C.Contains ⊥ ⊥ :=
  Tile.part_zero _ C.lab.injective

lemma contains_top : C.Contains ⊤ ⊤ :=
  Tile.part_flat _ C.lab.injective _

def cut [Cell.ExactTheory] (x : Core a I) : Ledger X :=
  .mk (atGrade (fun _ => ⊥) a (Chip.map (fwd _ C.lab) x))

lemma contains [Cell.ExactTheory] (x : Core a I) : C.Contains x (C.cut x) := by
  rw [Contains, cut, Ledger.mk, atGrade_self]
  exact part_fwd _ _

lemma covers : Divides (fun _ : Unit => (C.lab : I → X.Slot a)) where
  inj _ := C.lab.injective
  eq _ := rfl
  cover i := ⟨(),C.lab.surjective i⟩

namespace Contains
variable {C} {x y : Core a I} {u v : Ledger X}

lemma same (p : C.Contains x u) (q : C.Contains y v) (e : x = y) : u = v := by
  subst y
  apply Ledger.ext
  intro b
  by_cases h : b = a
  · subst b
    exact Chip.test_eq fun i => ⟨_,_,_,x,C.lab.surjective i,p,q⟩
  · have := C.off h
    exact Subsingleton.elim ..

lemma inf (p : C.Contains x u) (q : C.Contains y v) :
    C.Contains (x ⊓ y) (u ⊓ v) :=
  Chip.Part.inf p q

lemma sup (p : C.Contains x u) (q : C.Contains y v) :
    C.Contains (x ⊔ y) (u ⊔ v) :=
  Chip.Part.sup p q

lemma fsup {α : Type*} {x : α → Core a I} {u : α → Ledger X}
    (p : ∀ i, C.Contains (x i) (u i)) (s : Finset α) :
    C.Contains (s.sup x) (s.sup u) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.sup_empty] using C.contains_bot
  | insert i _ _ ih => rw [Finset.sup_insert,Finset.sup_insert]; exact (p i).sup ih

lemma len_eq (p : C.Contains x u) :
    len u = c.g.weight a * Chip.mass x := by
  rw [(Ledger.tally_len u).only a]
  · rw [Chip.mass_pack C.covers (fun _ => x) _ (fun _ => p)]
    simp [finsum_eq_sum_of_fintype]
  · intro b h
    have := C.off h
    exact Chip.mass_empty _

lemma reg (p : C.Contains x u) (hx : x.Reg) : u.Reg := by
  intro b
  by_cases h : b = a
  · subst b
    exact (Chip.reg_pack C.covers (fun _ => x) _ (fun _ => p)).mpr (fun _ => hx)
  · have := C.off h
    exact Chip.reg_empty _

lemma deg_eq (p : C.Contains x u) (hx : x.Reg)
    {t : Dye c.S (c.g.R a) I} {s : Palette X} (h : Dye.Part C.lab t (s a)) :
    Ledger.deg s u = c.g.weight a * Chip.deg t x := by
  rw [(Ledger.tally_deg s u).only a]
  · rw [Chip.deg_pack C.covers (fun _ => x) _ (fun _ => p)
      (fun _ => t) _ (fun _ => h) (p.reg hx a)]
    simp [finsum_eq_sum_of_fintype]
  · intro b k
    have := C.off k
    exact Chip.deg_empty ..

variable [Cell.ExactTheory]

lemma map {D m} {f : Ribbon X Y} (p : C.Contains x u)
    (q : C.Shows (J := J) D m f) :
    D.Contains (Chip.map m x) (Ledger.map f u) :=
  Chip.Part.map p D.lab.injective q

lemma right (p : C.Contains x u) (D : Chart Y b J) (h : a*b=d) :
    (C.prod D h).Contains (Chip.right (c.g.zip h) J x) (Ledger.right u Y) :=
  (Tile.Part.tensor (c.g.zip h) p
    (Tile.part_zero _ D.lab.injective)).trans (Ledger.packed_right u Y h)

end Contains

include C in
lemma rk : Ledger.rk X = c.g.weight a * Fintype.card I := by
  simpa only [Ledger.rk, Chip.mass_top] using C.contains_top.len_eq

end Chart
end OAI.NumberTheory.BSD.RADCOM.C03.Casting
