module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.M.Inside.Band
public import Mathlib.LinearAlgebra.Quotient.Basic
public import Mathlib.Algebra.Module.TransferInstance
public import Mathlib.Logic.Small.Basic
public import Mathlib.LinearAlgebra.Finsupp.Defs

/-!
# The tape of arrows

Implementation helper for stabilization by tensor powers.

We have spaces of arrows indexed by two pads, and a shift-forward operation.
Each arrow has degree determined by the difference of pad indices.
Here we construct the space of all arrows, with finite degree support, in the
direct limit over pads.

Small Homs (shrink to Type). We assume padding maps injective.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.M.Inside

universe u

/-- Pads: integral degree and nonnegative weight. -/
@[ext] structure Pad where
  pt : Grid
  ok : 0 ≤ pt.2

/-- Two arrows from `a` to `b` and `c` to `d` are comparable by padding. -/
structure Rise (a b c d : Pad) : Prop where
  deg : b.pt - a.pt = d.pt - c.pt
  le : a.pt.2 ≤ c.pt.2

namespace Rise

variable {a b c d e f : Pad}

lemma refl : Rise a b a b := ⟨rfl, le_rfl⟩

lemma trans (h : Rise a b c d) (k : Rise c d e f) : Rise a b e f :=
  ⟨h.deg.trans k.deg, h.le.trans k.le⟩

end Rise
lemma Pad.exists_large (t : Grid) (n : ℤ) :
    ∃ a b : Pad, b.pt - a.pt = t ∧ n ≤ a.pt.2 := by
  let p : Grid := (0, max (max n 0) (-t.2))
  have h : n ≤ p.2 := le_trans (le_max_left ..) (le_max_left ..)
  have h' : 0 ≤ p.2 := le_trans (le_max_right ..) (le_max_left ..)
  have : -t.2 ≤ p.2 := le_max_right ..
  exact ⟨⟨p,h'⟩, ⟨t+p,by rw [Prod.snd_add]; omega⟩, add_sub_cancel_right .., h⟩

lemma Rise.common {a b c d : Pad} (h : b.pt - a.pt = d.pt - c.pt) :
    ∃ e f, Rise a b e f ∧ Rise c d e f := by
  obtain ⟨e,f,h',l⟩ := Pad.exists_large (b.pt - a.pt) (max a.pt.2 c.pt.2)
  exact ⟨e,f,⟨h'.symm,le_trans (le_max_left ..) l⟩,
    ⟨(h'.trans h).symm,le_trans (le_max_right ..) l⟩⟩

/-- Padding a morphism space. -/
structure Roll (V : Pad → Pad → Type u) [∀ a b, AddCommGroup (V a b)] where
  raise {a b c d} : Rise a b c d → V a b →+ V c d
  inj {a b c d} (h : Rise a b c d) : Function.Injective (raise h)
  trans {a b c d e f} (h : Rise a b c d) (k : Rise c d e f) (x) :
    raise k (raise h x) = raise (h.trans k) x


variable {V : Pad → Pad → Type u} [∀ a b, AddCommGroup (V a b)]

/-- Interface: a presentation of the bigraded space obtained via direct limit. -/
structure Tape (r : Roll V) where
  band : Band
  stamp : ∀ {a b}, V a b →+ band
  pure {a b} (x : V a b) : band.Pure (b.pt - a.pt) (stamp x)
  inj {a b} : Function.Injective (stamp (a := a) (b := b))
  stamp_raise {a b c d} (h : Rise a b c d) (x) : stamp (r.raise h x) = stamp x
  output {t x} : band.Pure t x → ∃ a b, ∃ v : V a b, b.pt - a.pt = t ∧ stamp v = x

variable [∀ a b, Module ℚ (V a b)]
variable [∀ a b, Small.{0} (V a b)]

namespace Roll

variable (r : Roll V)

/-! Implementation via "matrix germs": families in V, modulo eventual equality
at pads with sufficiently large weight in the first coordinate. -/

variable (V) in
def null : Submodule ℚ (∀ a b, V a b) where
  carrier := {z | ∃ n : ℤ, ∀ a b : Pad, n ≤ a.pt.2 → z a b = 0}
  zero_mem' := ⟨0, fun _ _ _ => rfl⟩
  add_mem' := by
    rintro x y ⟨n,h⟩ ⟨m,k⟩
    refine ⟨max n m, fun a b u => ?_⟩
    obtain ⟨i,j⟩ := max_le_iff.mp u
    simp [h a b i,k a b j]
  smul_mem' := by
    rintro c x ⟨n,h⟩
    exact ⟨n, fun a b u => by simp [h a b u]⟩

structure Ambient (r : Roll V) where
  U : Type
  [add : AddCommGroup U]
  [module : Module ℚ U]
  emit : ∀ {a b}, V a b →+ U
  inj : ∀ {a b}, Function.Injective (emit (a := a) (b := b))
  compat : ∀ {a b c d} (h : Rise a b c d) (x), emit (r.raise h x) = emit x

lemma ambient_exists : Nonempty (Ambient r) := by
  classical
  let G := (∀ a b, V a b) ⧸ null V
  let U := Shrink.{0} G
  let e : U ≃ G := (equivShrink G).symm
  let := e.addCommGroup
  let := e.addEquiv.module ℚ
  let out : G ≃ₗ[ℚ] U := (e.addEquiv.linearEquiv ℚ).symm
  let q := (out.toLinearMap.comp (null V).mkQ).toAddMonoidHom
  have qe (x y) : q x = q y ↔ x-y ∈ null V :=
    out.injective.eq_iff.trans (Submodule.Quotient.eq _)
  let emit {a b} : V a b →+ (∀ a b, V a b) :=
    AddMonoidHom.mk' (fun x c d => if h : Rise a b c d then r.raise h x else 0) (by
      intros
      funext c d
      simp only [Pi.add_apply]
      split <;> simp)
  refine ⟨{ U := U, emit := q.comp emit, inj := ?_, compat := ?_ }⟩
  · intro a b x y h
    obtain ⟨n,k⟩ := (qe (emit x) (emit y)).mp h
    obtain ⟨c,d,i,j⟩ := Pad.exists_large (b.pt - a.pt) (max a.pt.2 n)
    obtain ⟨p,q⟩ := max_le_iff.mp j

    have l : Rise a b c d := ⟨i.symm,p⟩
    apply r.inj l
    simpa [emit,l,sub_eq_zero] using k c d q
  · intro a b c d h x
    apply (qe _ _).mpr
    refine ⟨c.pt.2, fun e f hf => ?_⟩
    by_cases k : Rise c d e f
    · simp [emit,k,h.trans k,r.trans h k]
    · have k' : ¬ Rise a b e f := fun l => k ⟨h.deg.symm.trans l.deg,hf⟩
      simp [emit,k,k']

variable {r} (A : Ambient r)
omit [∀ a b, Small.{0} (V a b)] in section

namespace Ambient

attribute [instance] add module

/-- Vectors obtained in the indicated degree. -/
def good (t : Grid) : Submodule ℚ A.U where
  carrier := {x | ∃ a b, ∃ y : V a b, b.pt - a.pt = t ∧ A.emit y = x}
  zero_mem' := by
    obtain ⟨a,b,h,-⟩ := Pad.exists_large t 0
    exact ⟨a,b,0,h,map_zero _⟩
  add_mem' := by
    rintro _ _ ⟨a,b,x,h,rfl⟩ ⟨c,d,y,k,rfl⟩
    obtain ⟨e,f,i,j⟩ := Rise.common (h.trans k.symm)
    exact ⟨e,f,r.raise i x + r.raise j y,i.deg.symm.trans h,
      by rw [map_add,A.compat,A.compat]⟩
  smul_mem' := by
    rintro r _ ⟨a,b,x,h,rfl⟩
    exact ⟨a,b,r • x,h,map_rat_smul ..⟩

/-- The bigraded space. -/
def polys : Submodule ℚ (Grid →₀ A.U) where
  carrier := {p | ∀ t, p t ∈ A.good t}
  zero_mem' t := (A.good t).zero_mem
  add_mem' h k t := (A.good t).add_mem (h t) (k t)
  smul_mem' r _ h t := (A.good t).smul_mem r (h t)

lemma single_mem (t x) (h : x ∈ A.good t) : Finsupp.single t x ∈ A.polys := by
  intro s
  rw [Finsupp.single_apply]
  split
  · subst s; exact h
  · exact (A.good s).zero_mem

def band : Band where
  carrier := A.polys
  part t := AddMonoidHom.mk'
    (fun x => ⟨Finsupp.single t (x.val t), A.single_mem _ _ (x.property t)⟩)
    (by intros; apply Subtype.ext; simp)
  part_part i j x := by
    split
    · subst j; apply Subtype.ext; simp
    · next h => apply Subtype.ext; simp [Ne.symm h]
  fin x := by
    apply x.val.support.finite_toSet.subset
    intro t ht
    apply Finset.mem_coe.mpr
    apply Finsupp.mem_support_iff.mpr
    exact fun h => ht (Subtype.ext (by simp [h]))
  detect := by
    intro x y h
    apply Subtype.ext
    apply Finsupp.ext
    intro t
    simpa using congrArg (fun p : A.polys => p.val t) (h t)

def stamp {a b} : V a b →+ A.band :=
  AddMonoidHom.mk'
    (fun x => ⟨Finsupp.single (b.pt - a.pt) (A.emit x),
      A.single_mem _ _ ⟨a,b,x,rfl,rfl⟩⟩)
    (by intros; apply Subtype.ext; simp [band])

def tape : Tape r where
  band := A.band
  stamp := A.stamp
  pure {a b} x := by
    apply Subtype.ext
    let t := b.pt - a.pt
    change Finsupp.single t (Finsupp.single t (A.emit x) t) = Finsupp.single t (A.emit x)
    rw [Finsupp.single_eq_same]
  inj := by
    intro a b x y h
    apply A.inj
    simpa [stamp] using congrArg (fun p : A.polys => p.val (b.pt - a.pt)) h
  stamp_raise h x := by apply Subtype.ext; simp [stamp,A.compat,h.deg]
  output := by
    intro t x hx
    obtain ⟨a,b,v,h,k⟩ := x.property t
    refine ⟨a,b,v,h,Eq.trans ?_ hx⟩
    apply Subtype.ext
    change Finsupp.single (b.pt - a.pt) (A.emit v) = Finsupp.single t (x.val t)
    rw [h,k]

end Ambient
end

/-- Build the tape, keeping the chosen implementation hidden. -/
noncomputable opaque tape (r : Roll V) : Tape r :=
  (Classical.choice r.ambient_exists).tape

end Roll

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.M.Inside
