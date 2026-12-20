module
public import OAI.NumberTheory.BSD.RADCOM.C09.Star.Cloth
public import OAI.NumberTheory.BSD.RADCOM.Pressure.Defs

@[expose] public noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.C09.Weaver
open Sheet OAI.NumberTheory.HeckeWeil.AR

variable {W : Coh} {G : QGroup} {ι : Type}

/-- Generic trial cut. `T` is center, `B` opposite bundle;
`D` gives diagonal constraints at center. -/
def trialCut (T B : W.C.Ob) (D : W.G.Cut) (X : W.C.Ob) (M : W.G.Cut)
    (K C : ι → W.G.Cut) : W.G.Cut :=
  meets (D * (W.η.ob X).full ⊓ (W.η.ob T).full * M)
    fun j => W.cyl T (B * X) (K j) (C j)

/-- Penalties counted by portion lengths. -/
def fees (l r : ι → ℝ) (C : ι → W.G.Cut) : Pens ι W.G.Cut :=
  ⟨fun j => max (r j - l j) 0, C⟩

variable [W.Strict] {L : Weaver W G}

/-- All diagonal constraints for incident profiles. -/
def Cloth.incident [Finite ι] (c : L.Cloth ι) (T : Kernel W G) (P : ι → Profile G) :
    W.G.Cut :=
  (c.net c.full).diag T (W.η.ob T.obj).full P

class Masked (L : Weaver W G) : Prop where
  clear_mask (d w l r) : W.Clear (L.tape d w).obj (L.mask d w l r)
  mask_anti (d w) {l r l' r' : ℝ} (h : Set.Ico l' r' ⊆ Set.Ico l r) :
    L.mask d w l r ≤ L.mask d w l' r'
  len_mask (d w l r) :
    len (L.mask d w l r) = max (w - max (r - l) 0) 0
  pressure (d w) {I J : Type} [Finite I] [Fintype J]
      (c : L.Cloth I) {P : I → Profile G} (hp : ∀ i, (P i).Lsc)
      {X : W.C.Ob} (hx : W.Neutral X)
      {M : W.G.Cut} (hm : W.Clear (c.obj * X) M)
      {l r : J → ℝ} (hd : Pairwise fun i j =>
        Disjoint (Set.Ico (l i) (r i)) (Set.Ico (l j) (r j)))
      {C : J → W.G.Cut} (hc : ∀ j, W.Clear (c.obj * X) (C j)) :
    len (trialCut (L.tape d w).obj c.obj (c.incident (L.tape d w) P) X M
        (fun j => L.mask d w (l j) (r j)) C) =
      ((W.D (c.obj * X)).restrict (· ≤ M ⊓ c.kernels P * (W.η.ob X).full)).P (fees l r C) w

export Masked (clear_mask mask_anti len_mask pressure)

end OAI.NumberTheory.BSD.RADCOM.C09.Weaver
