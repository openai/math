module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Point.Thicket.Field

/-!
# All-sort extension

An element is named by a family of charts and a seed germ.
Quotient by eventual equality.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Point.Thicket

open Set Filter

variable (W : Field) (X : W.I → Type) [∀ i, MulAction (W.E i).M (X i)]

abbrev Charts := ∀ i, Chart (W.E i) (W.κ i) (X i)

structure Name where
  c : Charts W X
  x : W.F.X

variable {W X} {Y : W.I → Type} [∀ i, MulAction (W.E i).M (Y i)]

def read (c : Charts W X) (x : W.F.X) (ω : W.F.Ω) :=
  (c (W.F.idx ω)).f (W.F.rep x ω)

def read2 (R : ∀ i, Set (X i × Y i)) (c : Charts W X) (d : Charts W Y) :
    Set (W.F.X × W.F.X) :=
  {p | ∀ᶠ ω in W.F.env, (read c p.1 ω, read d p.2 ω) ∈ R (W.F.idx ω)}

theorem read2_k {R : ∀ i, Set (X i × Y i)}
    (r : ∀ᶠ i in W.u, (W.E i).Stable (R i)) (c d) :
    W.F.target.Compact (read2 R c d) := by
  let f (i) (p : W.d i × W.d i) := ((c i).f p.1,(d i).f p.2)
  have eq (i) : (W.E i).Equivar (f i) :=
    fun m _ => Prod.ext ((c i).eq m _) ((d i).eq m _)
  exact two_compact W (R := fun i => f i ⁻¹' R i) (r.mono fun i h => h.preimage (eq i))

variable (W X)

def same : Setoid (Name W X) where
  r p q := ∀ᶠ ω in W.F.env, read p.c p.x ω = read q.c q.x ω
  iseqv := by
    constructor
    · exact fun _ => .of_forall fun _ => rfl
    · exact fun h => h.mono fun _ => Eq.symm
    · intro _ _ _ h g
      filter_upwards [h,g] with _ a b; exact a.trans b

def Obj := Quotient (same W X)

variable {W X}

def make (c : Charts W X) (x : W.F.X) : Obj W X :=
  Quotient.mk _ ⟨c,x⟩

def name (x : Obj W X) : Name W X := Quotient.out x

theorem named (x : Obj W X) : make (name x).c (name x).x = x :=
  Quotient.out_eq x

def rep (x : Obj W X) := read (name x).c (name x).x

theorem ext {x y : Obj W X} (e : ∀ᶠ ω in W.F.env, rep x ω = rep y ω) :
    x = y :=
  (named x).symm.trans ((Quotient.sound e).trans (named y))

theorem rep_make (c : Charts W X) (x) :
    ∀ᶠ ω in W.F.env, rep (make c x) ω = read c x ω :=
  Quotient.exact (named _)

theorem exists_make (x : Obj W X) : ∃ c y, x = make c y :=
  ⟨_,_,(named x).symm⟩

instance [∀ i, Nonempty (X i)] : Nonempty (Obj W X) :=
  ⟨make Classical.ofNonempty Classical.ofNonempty⟩

theorem read_eqs (c d : Charts W X) :
    W.F.target.Compact {p : W.F.X × W.F.X | make c p.1 = make d p.2} := by
  let R (i) := {p : X i × X i | p.1 = p.2}
  have e := read2_k (R := R) (.of_forall (fun _ m _ h => congrArg (m • ·) h)) c d
  convert e using 1
  exact Set.ext fun p => show make c p.1 = make d p.2 ↔ _ from ⟨Quotient.exact,fun h => Quotient.sound h⟩

instance : MulAction W.F.target.M (Obj W X) where
  smul m := Quotient.lift (fun p => make p.c (m • p.x))
    (fun a b h => (read_eqs a.c b.c).stable m
      (show (a.x,b.x) ∈ _ from Quotient.sound h))
  one_smul x := by
    obtain ⟨c,y,rfl⟩ := exists_make x
    exact congrArg (make c) (one_smul _ y)
  mul_smul m n x := by
    obtain ⟨c,y,rfl⟩ := exists_make x
    exact congrArg (make c) (mul_smul m n y)

theorem make_eq (c : Charts W X) : W.F.target.Equivar (make c) :=
  fun _ _ => rfl

def paired (R : ∀ i, Set (X i × Y i)) : Set (Obj W X × Obj W Y) :=
  {p | ∀ᶠ ω in W.F.env, (rep p.1 ω, rep p.2 ω) ∈ R (W.F.idx ω)}

theorem mem_paired {R : ∀ i, Set (X i × Y i)} {c d x y} :
    (make c x, make d y) ∈ paired R ↔ (x,y) ∈ read2 R c d := by
  simp only [paired,read2,mem_ofPred_eq]
  refine eventually_congr ?_
  filter_upwards [rep_make c x,rep_make d y] with ω h g
  rw [h,g]

theorem preserve (R : ∀ i, Set (X i × Y i))
    (r : ∀ᶠ i in W.u, (W.E i).Stable (R i)) :
    W.F.target.Stable (paired R) := by
  rintro m ⟨x,y⟩
  obtain ⟨c,x,rfl⟩ := exists_make x
  obtain ⟨d,y,rfl⟩ := exists_make y
  exact fun h => mem_paired.mpr ((read2_k r c d).stable m (mem_paired.mp h))

/-- Pulled-back existential witnesses through a fixed output chart. -/
theorem witness {α : Type} [Finite α] (d : Charts W Y)
    (R : ∀ i, Set ((α → W.d i) × Y i))
    (r : ∀ᶠ i in W.u, (W.E i).Stable (R i))
    (x : α → W.F.X)
    (h : ∀ᶠ ω in W.F.env, ∃ y ∈ range (d (W.F.idx ω)).f,
      ((fun j => W.F.rep (x j) ω), y) ∈ R (W.F.idx ω)) :
    ∃ y, ∀ᶠ ω in W.F.env, ((fun j => W.F.rep (x j) ω), rep (make d y) ω) ∈ R (W.F.idx ω) := by
  let f (i) (p : (α → W.d i) × W.d i) := (p.1,(d i).f p.2)
  have eq (i) : (W.E i).Equivar (f i) := fun m _ => Prod.ext rfl ((d i).eq m _)
  obtain ⟨y,g⟩ := solve W (fun i => f i ⁻¹' R i) (r.mono fun i a => a.preimage (eq i)) x
    (h.mono (by rintro _ ⟨_,⟨z,rfl⟩,k⟩; exact ⟨z,k⟩))
  refine ⟨y,?_⟩
  filter_upwards [g,rep_make d y] with ω k e
  rw [e]; exact k

end OAI.NumberTheory.Langlands.BlochKato.TP.Point.Thicket
