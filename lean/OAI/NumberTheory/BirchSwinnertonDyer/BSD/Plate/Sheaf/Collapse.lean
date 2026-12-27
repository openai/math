module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Sheaf.TruncH
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Sheaf.RGlobal
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Sheaf.RQI

/-!
# Canonical dévissage for a sheaf with one cohomological degree

For a DG sheaf with cohomology concentrated in degree `i`, hypercohomology
is canonically identified with that of its cohomology sheaf. This allows
checking certain zigzag squares by stalk cohomology.

-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate

namespace Sheaf
open Filter
open scoped Topology
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
  {f : CMap Y X} {A : Sheaf X} {B : Sheaf Y} {x : X} {y : Y} {i j k : ℤ}
open Function

/-- Concentrated stalk cohomology. -/
abbrev Focused (A : Sheaf X) (i : ℤ) : Prop := A.H.Single i

namespace Focused

variable (h : A.Focused i)
include h

theorem qi_left : (A.tau i).ι.RΓ.QI := Map.QI.RΓ (qi_tau_ι.mpr h.le)

theorem qi_right : (A.tauProj i).RΓ.QI := Map.QI.RΓ (qi_tauProj.mpr h)

/-- Canonical isomorphism to hypercohomology of the cohomology sheaf. -/
def collapse : A.RΓ.H.Hom A.H.RΓ.H :=
  (A.tauProj i).RΓ.H.comp ((A.tau i).ι.RΓ.H.inverse₀ h.qi_left.bijective)

theorem collapse_ι (x) :
    h.collapse ((A.tau i).ι.RΓ.H x) = (A.tauProj i).RΓ.H x := by
  simp [collapse]

theorem bijective : Bijective h.collapse :=
  h.qi_right.bijective.comp (DG.Hom.bijective_inverse _ h.qi_left.bijective)

theorem linear (R : Type) [CommRing R] [∀ x, Module R (A.stalk x)] [A.Linear R] :
    h.collapse.Linear R :=
  (A.tauProj_linear i R).RΓ.H.comp
    (DG.Hom.Linear.inverse ((A.tau i).ι_linear R).RΓ.H h.qi_left.bijective)

theorem natural (g : B.Focused j) (u : A.Map f B k) (e : i+k = j) (a) :
    g.collapse (u.RΓ.H a) = u.H.RΓ.H (h.collapse a) := by
  obtain ⟨x,rfl⟩ := h.qi_left.surjective a
  have l : (B.tau j).ι.RΓ.H ((u.tauMap i j e.le).RΓ.H x)
      = u.RΓ.H ((A.tau i).ι.RΓ.H x) := by
    apply DG.Hom.H_comm
    exact Map.RΓ_square (fun _ _ => rfl)
  rw [← l,g.collapse_ι,h.collapse_ι]
  apply DG.Hom.H_comm
  exact Map.RΓ_square (fun y a => (u.tauProj_naturality e y a).symm)

theorem natural₀ (g : B.Focused i) (u : A.Map f B) (a) :
    g.collapse (u.RΓ.H a) = u.H.RΓ.H (h.collapse a) :=
  h.natural g u (add_zero i) a

theorem congr (g : B.Focused j) {u v : A.Map f B k}
    (e : i+k = j) (t : u.H = v.H) :
    u.RΓ.H = v.RΓ.H := by
  ext a
  apply g.bijective.injective
  rw [h.natural g u e,h.natural g v e,t]

end Focused

private theorem lift_comp {P : Sheaf X} (l : A.Hom P) (u : A.Map f B k)
    (b : l.Bijective)
    (c : P.Hom P) (d : B.Hom B)
    (sq : ∀ y x x', c (f y) (l (f y) x) = l (f y) x' → d y (u y x) = u y x')
    (a a') (e : c.RΓ.H (l.RΓ.H a) = l.RΓ.H a') :
    d.RΓ.H (u.RΓ.H a) = u.RΓ.H a' := by
  let m : A.Hom A := (l.inverse₀ b).comp (c.comp l)
  have left x z : c x (l x z) = l x (m x z) :=
    ((l x).apply_inverse (b x) _).symm
  have mid : m.RΓ.H a = a' := by
    apply (l.RΓ.qi_of_bijective b.RΓ).injective
    rw [← e]
    symm
    apply DG.Hom.H_comm
    exact Map.RΓ_square left
  rw [← mid]
  apply DG.Hom.H_comm
  exact Map.RΓ_square (fun y z => sq y _ _ (left _ z))

/-- Intertwining two symmetries through a focused zigzag is
detected on stalk cohomology. Consider
`P ← A → B` with endomorphisms c of P and d of B. Suppose
all three have stalk cohomology concentrated in a single degree
(up to shift), and the left arrow is a quasi-isomorphism. On stalk
cohomology, if the zigzag intertwines c and d, then the same holds
on hypercohomology. Allows change of space for the right arrow.
-/
theorem Focused.lift_square {P : Sheaf X}
    (h : A.Focused i) (p : P.Focused i) (g : B.Focused j)
    (l : A.Hom P) (u : A.Map f B k) (e : i+k = j)
    (q : l.QI)
    (c : P.Hom P) (d : B.Hom B)
    (sq : ∀ y x x', (c (f y)).H ((l (f y)).H x) = (l (f y)).H x' →
      (d y).H ((u y).H x) = (u y).H x')
    (a a') (t : c.RΓ.H (l.RΓ.H a) = l.RΓ.H a') :
    d.RΓ.H (u.RΓ.H a) = u.RΓ.H a' := by
  apply g.bijective.injective
  rw [g.natural₀ g,h.natural g u e,h.natural g u e]
  refine lift_comp l.H u.H q.bijective c.H d.H sq _ _ ?_
  simpa only [p.natural₀ p,h.natural₀ p] using congrArg p.collapse t

end Sheaf

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate
