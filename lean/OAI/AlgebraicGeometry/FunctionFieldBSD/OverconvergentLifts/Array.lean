module

public import OAI.AlgebraicGeometry.FunctionFieldBSD.SelmerFiltrations.Defs
public import OAI.AlgebraicGeometry.FunctionFieldBSD.SelmerFiltrations.Point

/-!
# Arrays of power series
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.FunctionFieldBSD.Tail

open _root_.AlgebraicGeometry OAI.NumberTheory.Transcendence La Depth

variable {A B I : Type} [CommRing A] [CommRing B]

abbrev ev (i : I) : (I → A) →+* A := Pi.evalRingHom _ i

lemma jointO : Joint (fun i : I => PowerSeries.map (ev (A := A) i)) := by
  intro x y h
  ext n i
  simpa using congrArg (PowerSeries.coeff n) (h i)

lemma jointK : Joint (fun i : I => Lmap (ev (A := A) i)) := by
  intro x y h
  ext n i
  simpa [coeff_Lmap] using congrArg (fun z => z.coeff n) (h i)

def pack (x : I → O A) : O (I → A) := PowerSeries.mk (fun n i => PowerSeries.coeff n (x i))

@[simp] lemma map_pack (x : I → O A) (i : I) :
    PowerSeries.map (ev i) (pack x) = x i := by ext; simp [pack]

def knob (A : Type) [CommRing A] (d : I → ℕ) : O (I → A) :=
  pack (fun i => u A ^ d i)

@[simp] lemma map_knob (d : I → ℕ) (i : I) :
    PowerSeries.map (ev i) (knob A d) = u A ^ d i := map_pack ..

lemma Lmap_invU_apply (f : A →+* B) (x : O A) :
    Lmap f (invU A x) = invU B (PowerSeries.map f x) := Lmap_coe f x

def blast (f : A →+* B) : (I → A) →+* (I → B) := RingHom.pi (fun i => f.comp (ev i))

lemma L_ev_blast (f : A →+* B) (i : I) (x : K (I → A)) :
    Lmap (ev i) (Lmap (blast f) x) = Lmap f (Lmap (ev i) x) := by
  ext; simp only [coeff_Lmap]; rfl

variable (p : ℕ) [Fact p.Prime]

abbrev hall (v : Bool) (I : Type) : ProbeEnd p (I → k p) :=
  path p v (RingHom.pi fun _ => ck p)

lemma maps_hall (v : Bool) (i : I) : (hall p v I).Maps (geo p v) (ev i) :=
  maps_path ..

end OAI.AlgebraicGeometry.FunctionFieldBSD.Tail
