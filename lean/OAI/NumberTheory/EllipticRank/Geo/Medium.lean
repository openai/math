module

public import OAI.NumberTheory.EllipticRank.Geo.Frames

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Geo

open FW

/-- Tape rewrite interface (projected values coded as bounded naturals). -/
structure Medium (p : Stage) where
  Tape : Type
  [fin : Fintype Tape]
  read : Block → Tape → ℕ
  write : Block → ℕ → Tape → Tape
  card : Fintype.card Tape = p.blank.lanes
  bound (a x) : read a x < a.rank p
  recover {a k} (h : k < Block.rank a p) (x) : read a (write a k x) = k
  rewrite (a x) : write a (read a x) x = x
  overwrite (a k l x) : write a k (write a l x) = write a k x
  apart {a b} (h : Block.Compat a b) (l x) : read a (write b l x) = read a x
  swap {a b} (h : Block.Compat a b) (k l x) :
    write a k (write b l x) = write b l (write a k x)

attribute [instance] Medium.fin

/-- Use the binary projections of `Frames`. -/
theorem hasMedium (p : Stage) : Nonempty (Medium p) := by
  classical
  let P := Frames.lights p
  have eq (a) : Fintype.card (P a).Fix = a.rank p :=
    (Nat.card_eq_fintype_card.symm.trans (Frames.lights_mass ..))
  let code (a) := Fintype.equivFinOfCardEq (eq a)
  let parse (a : Block) (k : ℕ) := (code a).symm ⟨k%a.rank p,Nat.mod_lt _ (p.width_pos _)⟩
  refine ⟨{
    Tape := Frames.Space p
    read := fun a x => (code a ((P a).raw x)).val
    write := fun a k x => (P a).write (parse a k) x
    card := Frames.space_card p
    bound := fun _ _ => Fin.isLt _
    recover := ?_
    rewrite := ?_
    overwrite := fun a _ _ _ => (P a).overwrite ..
    apart := ?_
    swap := fun h _ _ _ => Prism.write_comm _ _ (Frames.lights_apart p h)
      (Frames.lights_apart p h.symm) ..
  }⟩
  · intro a k h x
    rw [Prism.raw_write]
    unfold parse
    rw [Equiv.apply_symm_apply]
    exact Nat.mod_eq_of_lt h
  · intro a x
    have inv (f) : parse a (code a f).val = f := by
      apply (code a).injective
      unfold parse
      rw [Equiv.apply_symm_apply]
      exact Fin.ext (Nat.mod_eq_of_lt (code a f).isLt)
    rw [inv, Prism.write_raw]
  · intro a b h l x
    rw [(P a).raw_apart (P b) (Frames.lights_apart p h)]

def medium (p) := (hasMedium p).some

abbrev Celluloid (p : Stage) := (medium p).Tape

namespace Block
variable {p : Stage}

def read (a : Block) (x : Celluloid p) := (medium p).read a x

def put (a : Block) (k : ℕ) (x : Celluloid p) := (medium p).write a k x

def wipe (a : Block) (x : Celluloid p) := a.put 0 x

variable (a : Block)

theorem bound (x : Celluloid p) : a.read x < a.rank p := (medium p).bound ..

@[simp] theorem put_read (x : Celluloid p) : a.put (a.read x) x = x :=
  (medium p).rewrite ..

@[simp] theorem put_put (k l) (x : Celluloid p) : a.put k (a.put l x) = a.put k x :=
  (medium p).overwrite ..

@[simp] theorem read_put {k} (h : k < a.rank p) (x : Celluloid p) : a.read (a.put k x) = k :=
  (medium p).recover h x

@[simp] theorem read_wipe (x : Celluloid p) : a.read (a.wipe x) = 0 :=
  a.read_put (p.width_pos _) _

@[simp] theorem put_wipe (k) (x : Celluloid p) : a.put k (a.wipe x) = a.put k x := a.put_put ..

@[simp] theorem wipe_put (k) (x : Celluloid p) : a.wipe (a.put k x) = a.wipe x := a.put_put ..

variable {a b : Block} {x y : Celluloid p}

theorem wipe_eq_iff : a.wipe x = a.wipe y ↔ a.put (a.read y) x = y :=
  ⟨fun e => by rw [←a.put_wipe _ x,e,put_wipe,put_read],
   fun e => (a.wipe_put _ _).symm.trans (congrArg a.wipe e)⟩

theorem wipe_ext (e : a.wipe x = a.wipe y) (g : a.read x = a.read y) : x = y := by
  rw [wipe_eq_iff,←g,put_read] at e
  exact e

theorem Compat.apart (h : a.Compat b) (l) (x : Celluloid p) :
    a.read (b.put l x) = a.read x := (medium p).apart h ..

theorem Compat.swap (h : a.Compat b) (k l) (x : Celluloid p) :
    a.put k (b.put l x) = b.put l (a.put k x) := (medium p).swap h ..

theorem Compat.read (h : a.Compat b) (e : b.wipe x = b.wipe y) : a.read x = a.read y :=
  (h.apart (b.read y) x).symm.trans (congrArg a.read (wipe_eq_iff.mp e))

end Block
end OAI.NumberTheory.EllipticRank.Geo
