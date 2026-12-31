module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Comp.Alloy

/-!
# Rectangles and diagonals
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Comp
open ArithmeticIntersections Shutter Toric MDS Audit
open Arith (Coherent)

variable {ι : Type}

section
variable {C : Ac} [Abel C] [Measured C] [LengthComplete C] {X : C}

structure Rack (X : C) (ι : Type) where
  ax : ι → MDS X
  cross : Pairwise fun i j => (ax i).Cross (ax j)

structure Loom (X : C) (ι : Type) extends Rack X ι where
  base : BaseGeo X
  fit i : (ax i).Fit base

variable {D : Ac} [Abel D] [Measured D] [LengthComplete D] {Y : D}
  (f : RankHom (Sb X) (Sb Y))

namespace Rack

variable (h : Rack X ι)

abbrev width (i) := (h.ax i).w

def twist (g : ι → DyadRoot) : Rack X ι where
  ax i := (h.ax i).rot (g i)
  cross _ _ n :=
    ((h.cross n).changeSite_right _).symm.changeSite_right _ |>.symm

def shape (P : ι → Site) (z : ι → ℝ) :=
  ⨅ i, (h.ax i).pkt (P i) (z i)

lemma mono (P) : Monotone (h.shape P) :=
  fun _ _ k => iInf_mono fun i => (h.ax i).mono _ (k i)

def map : Rack Y ι where
  ax i := (h.ax i).map f
  cross _ _ n := (h.cross n).map f

lemma map_shape (P z) :
    (h.map f).shape P z = f (h.shape P z) :=
  (f.map_iInf _).symm

end Rack

namespace Loom

variable (v : Loom X ι)

def foot (u) (P) (y) := v.shape P y ⊓ v.base.age u

lemma foot_mono {u u' P y y'} (a : u ≤ u') (b : y ≤ y') :
    v.foot u P y ≤ v.foot u' P y' :=
  inf_le_inf (v.mono P b) (v.base.mono a)

def map : Loom Y ι where
  toRack := v.toRack.map f
  base := v.base.map f
  fit i := (v.fit i).map f

lemma map_foot (u P y) :
    (v.map f).foot u P y = f (v.foot u P y) := by
  simp [foot,map,Rack.map_shape,BaseGeo.map]

section

variable [Tensor C] {Z : C} (h : Rack Z ι)
open scoped Ac

abbrev Charge [Fintype ι] (u : ℝ) (y z : ι → ℝ) :=
  u + ∑ i, (v.base.L*y i + z i)

def rect (u) (P : ι → Site) (y z) :=
  (v.foot u P y).tensor (h.shape P z)

variable [Fintype ι]

/-- The diagonal matching cone. Strict charges, finite sites (including 0).
Weight geometry is finer than the constant vertical tariff. -/
def delta (e) :=
  ⨆ u, ⨆ (_ : 0 ≤ u), ⨆ P, ⨆ (_ : ∀ i : ι, P i ≠ Site.infinity),
  ⨆ y, ⨆ z, ⨆ (_ : v.Charge u y z < e), v.rect h u P y z

lemma rect_in {u e y z} (n : 0 ≤ u) {P} (o : ∀ i : ι, P i ≠ Site.infinity)
    (q : v.Charge u y z < e) :
    v.rect h u P y z ≤ v.delta h e :=
  le_iSup_of_le u (le_iSup_of_le n (le_iSup_of_le P (le_iSup_of_le o
    (le_iSup_of_le y (le_iSup_of_le z (le_iSup_of_le q le_rfl))))))

lemma delta_le {e U} (k : ∀ u, 0 ≤ u → ∀ P, (∀ i : ι, P i ≠ Site.infinity) →
    ∀ y z, v.Charge u y z < e → v.rect h u P y z ≤ U) :
    v.delta h e ≤ U := by simpa [delta]

lemma delta_mono : Monotone (v.delta h) :=
  fun _ _ le => v.delta_le h (fun _ n _ o _ _ q => v.rect_in h n o (q.trans_le le))

end
end Loom
end

variable {B : Base} [Coherent B.R]
  {A C : B.R.Bundle} (v : Loom A.gen ι) (h : Rack C.gen ι)

def lace : Warp (v.base.map (ambL A C)) Station ι :=
  Mate.warp (fun i => alloy A C (v.fit i) (h.ax i))
    (fun _ _ n => (v.cross n).map _) (fun _ _ => amb_cross _ _ _ _)
    (fun _ _ n => (h.cross n).map _)

lemma lace_box (u s) :
    (lace v h).box u s =
      v.rect h u (fun i => (s i).p.s) (fun i => (s i).y) (fun i => (s i).z) := by
  rw [Loom.rect, ←amb_inf A C,Loom.foot,map_inf,Rack.shape,Rack.shape,
    (ambL A C).map_iInf, (ambR A C).map_iInf, inf_right_comm, ← iInf_inf_eq]
  rfl

lemma lace_cone [Fintype ι] (e) : (lace v h).cone e = v.delta h e := by
  apply le_antisymm
  · refine Warp.cone_le _ (fun u n s q => ?_)
    rw [lace_box]
    exact v.rect_in h n (fun i => (s i).p.finite) q
  · refine v.delta_le h (fun u n P o y z q => ?_)
    let s i : Stamp Station := ⟨⟨_,o i⟩, y i,z i⟩
    exact (lace_box v h u s).ge.trans ((lace v h).box_cone n q)

end OAI.NumberTheory.Langlands.FundamentalCurve.Comp
