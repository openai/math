module
public import OAI.NumberTheory.BSD.C02.Assembly.Diorama
public import OAI.NumberTheory.BSD.C02.Compare.Bench
public import OAI.NumberTheory.BSD.C02.LA.Energy

/-!
# Single-copy representation

Input for `Recording`. Model representatives are not required unique.
The emission tests use energy zero in just one orientation, for a
convenient choice of representatives.
-/

set_option autoImplicit false
@[expose] public noncomputable section

namespace OAI.NumberTheory.BSD.C02
open HeckeWeil.Ent

/-- Sufficient condition for a shear to become invisible on repetition. -/
def Note.Emits {p : Nat.Primes} {s : Scale} {A B : Reg s.ent}
    (x : Note p (letter A)) (f : Value A B) (y : Note p (letter B)) : Prop :=
  Energy s (x.prod y) ((x.prod y).reindex (Gate.shear f)) 0

structure Sketch (p : Nat.Primes) (s : Scale) (d : Diorama s.ent) where
  self {i} (x : d.Pt i) : d.sq x x = 0
  symm {i} (x y : d.Pt i) : d.sq x y = d.sq y x
  reps {i} (x : d.Pt i) : Set (Note p (letter (d.lab i)))
  nonempty {i} (x : d.Pt i) : (reps x).Nonempty
  fits {i} {x : d.Pt i} {a} : a ∈ reps x → a.Fits
  origin (i) : Note.origin p _ ∈ reps (d.anc i 0)
  anchor (i) {t} : 0 < t → Note.staff p _ t ∈ reps (d.anc i t)
  energy {i} {x y : d.Pt i} {a b} : a ∈ reps x → b ∈ reps y → Note.Energy s a b (d.sq x y)
  shear {i j} {x : d.Pt i} {y : d.Pt j} {f} :
    d.shear x y f → ∃ a ∈ reps x, ∃ b ∈ reps y, a.Emits f b

theorem Sketch.funded {p : Nat.Primes} {s : Scale} {d : Diorama s.ent}
    (k : Sketch p s d) {i} {x : d.Pt i} {a} (ha : a ∈ k.reps x) :
    a.Funded s (d.sq x (d.anc i 0)) where
  fits := k.fits ha
  self := k.self x ▸ k.energy ha ha
  left := k.energy ha (k.origin i)
  right := k.symm _ _ ▸ k.energy (k.origin i) ha

structure Portfolio (B : Bench) (d : B.F.Pl → Diorama B.size.ent)
    (goals : Set (Set (Request d))) where
  staff (v : B.V) (A : Reg B.size.ent) :
    Note.Ray B.size (Note.staff v.val.1 (letter A) 1) A.rate
  sketch (v : B.V) : Sketch v.val.1 B.size (d v)
  request (g : goals) : Request d
  mem (g : goals) : request g ∈ g.val
  X (g : goals) (v : B.V) : Note v.val.1 (letter (request g).lab)
  ray (g v) : Note.Ray B.size (X g v) (request g).mass
  emits (g : goals) (v : B.V) (t : ℝ) (ht : 0 < t) (i y f) (hy : (request g).tests v t i y f) :
    ∃ a ∈ (sketch v).reps y, ((X g v).dilate t).Emits f a

end OAI.NumberTheory.BSD.C02
