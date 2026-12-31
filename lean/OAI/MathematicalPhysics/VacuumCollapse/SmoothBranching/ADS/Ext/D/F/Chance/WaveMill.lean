module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.FastAdd
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.F.WaveSpool
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.F.Bare.StressTools

/-!
# Linearity and conjugation in the emission wave operator
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.F.Chance

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open ZoomCalc T.Glide Spool
open scoped Matrix FastAdd

variable [Request] [Design] [Forecast] [Zoom]

open scoped ComplexConjugate

variable (c : Chance)

theorem pack_conj (P : Covector) (f : Place → KM) (p : Place) :
    c.pack (-P) (fun x => (f x).map conj) p = Bare.flip (c.pack P f p) := by
  simp only [pack, Bare.flip, der_conj]

theorem dx_conj (i : Fin 4) (f : Cyl → KM) :
    dx c i (fun x => (f x).map conj) = fun x => (dx c i f x).map conj :=
  funext fun _ => difZ_conj ..

theorem jet_conj (f : Cyl → KM) (z : Cyl) :
    c.jet (fun x => (f x).map conj) z = Bare.flip (c.jet f z) := by
  simp only [jet, Bare.flip, c.dx_conj]

theorem met_conj (p) : (c.met p).map conj = c.met p := by
  ext i j : 1
  simp [met]

theorem volume_conj (p) : conj (c.volume p) = c.volume p := by simp [volume]

theorem flip_spot (p) : Bare.flip (c.spot p) = c.spot p := by
  simp only [spot, ← c.pack_conj, neg_zero, met_conj]

theorem lin_conj {Λp : KC} (h : conj Λp = Λp)
    (P : Covector) (f : Place → KM) (p : Place) :
    c.lin Λp (-P) (fun x => (f x).map conj) p =
      (c.lin Λp P f p).map conj := by
  simp only [lin, Bare.linear_conj, pack_conj, flip_spot, volume_conj, h]

variable (Λp : KC) {P : Covector} {f g : Place → KM} {p : Place}

theorem lin_eq (f : Place → KM) (p) :
    c.lin Λp P f p =
      Bare.linearMap Λp (c.volume p) (c.spot p) (c.pack P f p) := rfl

theorem lin_zero : c.lin Λp P (fun _ => 0) p = 0 := by
  rw [lin_eq, pack_zero, map_zero]

variable [ArcTheory]

theorem lin_add (hf : HolAt f p) (hg : HolAt g p) (hP : HolAt P p) :
    c.lin Λp P (fun x => f x + g x) p = c.lin Λp P f p + c.lin Λp P g p := by
  simp only [lin_eq, pack_add c hf hg hP, map_add]

theorem lin_sub (hf : HolAt f p) (hg : HolAt g p) (hP : HolAt P p) :
    c.lin Λp P (fun x => f x - g x) p = c.lin Λp P f p - c.lin Λp P g p := by
  rw [eq_sub_iff_add_eq, ← c.lin_add Λp (hf.sub hg) hg hP]
  simp only [sub_add_cancel]

theorem lin_const_smul (hf : HolAt f p) (hP : HolAt P p) (a : KC) :
    c.lin Λp P (fun x => a • f x) p = a • c.lin Λp P f p := by
  simp only [lin_eq, pack_const_smul c hf hP, map_smul]

theorem lin_sum {ι : Type*} (t : Finset ι) (F : ι → Place → KM)
    (hf : ∀ i ∈ t, HolAt (F i) p) (hP : HolAt P p) :
    c.lin Λp P (fun x => ∑ i ∈ t, F i x) p = ∑ i ∈ t, c.lin Λp P (F i) p := by
  simp only [lin_eq, pack_sum c t F hf hP, map_sum]

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.F.Chance
