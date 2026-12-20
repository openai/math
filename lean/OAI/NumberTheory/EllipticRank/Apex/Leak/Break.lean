module
public import OAI.NumberTheory.EllipticRank.Apex.Leak.Roll
public import OAI.NumberTheory.EllipticRank.Apex.Leak.Cross
public import OAI.NumberTheory.EllipticRank.Apex.ACT.Cloning

@[expose] public section
set_option autoImplicit false
noncomputable section
open scoped Classical

namespace OAI.NumberTheory.EllipticRank.Apex

open OAI.NumberTheory.RankCircuits DeskTheory DeskTheory.Proof
open Flow (Test)
open LEX.Env LEX.Env.Trace
open ANG hiding tap
open Gate Drum

variable {ι : Type} [Fintype ι] {E : Studio ι} {A : Problem ι}
variable {τ : E.lex.Trace} {G : Exact E.Ω}

namespace Roll
variable {R I : Type} [Finite R] [Finite I] {k : ℕ}
local notation "B" => A.repeatOn R (I × Fin k)

structure Pack (E : Studio ι) (A : Problem ι) (R I : Type) (k : ℕ) where
  f : E.Ω → X A R I k
  g : E.Ω → Y A R
  tx : XTyped f
  ty : YTyped g

namespace Pack
variable (P : Pack E A R I k)

/-- Digit expansion to binary, sharing Y. -/
def bit : (B).Wire → E.Ω → Dig :=
  Sum.elim (fun x t => read (P.f t x.1 x.2.1.1 x.2.2) x.2.1.2)
    (fun y t => P.g t y.1 y.2)

lemma typed : Ping.Typed P.bit := by
  rintro (x | y)
  · exact (P.tx ..).map (fun b => read b x.2.1.2)
  · exact P.ty ..

def all (t) := (P.f t,P.g t)

lemma live (l : τ.Live G P.all) : τ.Live G (Ping.wire P.bit) := by
  refine Live.pi ?_
  rintro (x | y)
  · exact l.map fun p => read (p.1 x.1 x.2.1.1 x.2.2) x.2.1.2
  · exact l.map fun p => p.2 y.1 y.2

lemma height (l : τ.Live G P.all) (g : τ.Good G) :
    τ.H G P.all ≤ τ.H G (Ping.wire P.bit) := by
  refine g.H_mono (P.live l) fun _ _ h => Prod.ext ?_ ?_
  · exact funext fun r => funext fun i => funext fun x =>
      ext fun j => congrFun h (.inl (r,(i,j),x))
  · exact funext fun r => funext fun y => congrFun h (.inr (r,y))

def tick (z : (B).Z) := z.2.1.2

def atX (s : Bits k → Bits k) : E.Ω → X A R I k :=
  fun t r i x => s (P.f t r i x)

omit [Finite R] [Finite I] in
lemma type_at (s) : XTyped (P.atX s) := fun r i x => (P.tx r i x).map _

/-- Single cyclic output when X inputs transformed. -/
def view (s : Bits k → Bits k) (z : (B).Z) :=
  fun t => output A (P.atX s) P.g t z.1 z.2.1.1 z.2.2

def raise (j : Fin k) (x : Bits k) := scale j * x

def loft (j : Fin k) (x : Bits k) := lift j (read x j)

/-- Output after shift of X inputs, bringing digit j to the high bit. -/
def raised (z) := P.view (raise (tick z)) z

private lemma map_sum {J M N : Type} [Finite J] [AddCommMonoid M] [AddCommMonoid N]
    (e : M →+ N) (v : J → E.Ω → M) :
    (fun t => e ((∑ᶠ i, v i) t)) = ∑ᶠ i, fun t => e (v i t) := by
  let := Fintype.ofFinite J
  funext
  simp [finsum_eq_sum_of_fintype]

lemma raised_agree (z) :
    Agree (P.raised z) (fun t => scale (tick z) * P.view id z t) := by
  have via := map_sum (E := E) (AddMonoidHom.mulLeft (scale (tick z)))
    (J := Paths A z.2.2)

  rw [show (fun t => scale (tick z) * P.view id z t) =
    (fun t => AddMonoidHom.mulLeft (scale (tick z))
      ((fun u => output A P.f P.g u z.1 z.2.1.1 z.2.2) t)) from rfl]
  rw [output_paths,via,raised]
  unfold view
  rw [output_paths]
  exact agree_fin fun p => beam.mul _ (P.tx ..).color (P.ty ..).color _

/-- Split into lower-digit term and an isolated digit j term. -/
lemma raised_peel (z) :
    Agree (P.raised z) (P.view (low (tick z)) z + P.view (loft (tick z)) z) := by
  unfold raised view
  rw [show P.atX (raise (tick z)) = P.atX (low (tick z)) + P.atX (loft (tick z)) from
    funext fun _ => funext fun _ => funext fun _ => funext fun _ => peel ..]
  intro S p
  exact (output_add (P.type_at _) (P.type_at _) P.ty S p).map
    (fun v => v z.1 z.2.1.1 z.2.2)

def paths (z : (B).Z) : Paths A z.2.2 ≃ Paths B z where
  toFun p := ⟨((z.1,z.2.1,p.1.1),(z.1,p.1.2)),rfl,rfl,rfl,p.2⟩
  invFun p := ⟨(p.1.1.2.2,p.1.2.2),p.2.2.2.2⟩
  left_inv _ := rfl
  right_inv p := Subtype.ext <| Prod.ext
    (Prod.ext p.2.1.symm (Prod.ext p.2.2.2.1.symm rfl)) (Prod.ext p.2.2.1.symm rfl)

/-- Isolated term agrees with embedding of the binary output. -/
lemma loft_agree (z : (B).Z) :
    Agree (P.view (loft (tick z)) z) (fun t => lift (tick z) (Ping.sum P.bit z t)) := by
  rw [Ping.paths z, ← finsum_comp_equiv (paths z),map_sum]
  unfold view
  rw [output_paths]
  refine agree_fin fun p => ?_
  refine Agree.trans (Agree.of_eq ?_)
    (proj_map _ ((P.typed _).color.mul (P.typed _).color) _)
  unfold beam
  apply congrArg (ANG.proj (A.sz z.2.2))
  funext
  exact (link ..).symm

end Pack
end Roll
end OAI.NumberTheory.EllipticRank.Apex
