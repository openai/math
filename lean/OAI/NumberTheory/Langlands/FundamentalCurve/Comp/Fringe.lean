module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Comp.Motif
public import OAI.NumberTheory.Langlands.IsoA.MapFlag

/-! Right tensor extension of a motif. -/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.FundamentalCurve.Comp
open ArithmeticIntersections Arith
open scoped Ac
variable {B : Base} [Coherent B.R]
open Shutter Toric
variable {A C : B.R.Bundle} {ι : Type}

section
variable {X Y : B.R.G} {σ : Type} {b : BaseGeo X} {c : BaseGeo Y}

lemma Reel.map_weight (r : Reel b σ) (s : Reel c σ) (p : σ) (f : RankHom (Sb X) (Sb Y))
    (v : ∀ t, (r.v.pre p t).map f = s.v.pre p t)
    (h : ∀ t, (r.h.pre p t).map f = s.h.pre p t)
    (l : ∀ t, (b.band.pre t).map f = c.band.pre t) (t) :
    (r.weight p t).map f = s.weight p t := by
  have m (x y z) : (r.head p x y z).map f = s.head p x y z := by
    simp [head, map_both,v,h,l]
  apply Shutter.ext <;> simp only [weight,map_join,Cohere.join_lit,Cohere.join_dim,m]

end

variable (A C) (D : B.R.Bundle)

namespace Fringe
abbrev reassoc := (tAssoc A.gen C.gen D.gen).rankHom

def stretch : RankHom (A.tensor C).Cut (A.tensor (C.tensor D)).Cut :=
  (reassoc A C D).comp (ambL _ D)

def pad (K : D.Cut) (X : (A.tensor C).Cut) : (A.tensor (C.tensor D)).Cut :=
  reassoc A C D (X.tensor K)

omit [B.R.Coherent] in
lemma tensor (x : A.Cut) (y : C.Cut) (K) :
    pad A C D K (x.tensor y) = x.tensor (y.tensor K) :=
  Sb.assoc_push_tensor ..

lemma pad_iSup (K) {ι : Sort*} (X : ι → (A.tensor C).Cut) :
    pad A C D K (⨆ i, X i) = ⨆ i, pad A C D K (X i) := by
  simp only [pad,iSup_tensor, RankHom.map_iSup]

def back (K) (Y) := ⨆ X, ⨆ (_ : pad A C D K X ≤ Y), X

lemma gc (K) : GaloisConnection (pad A C D K) (back A C D K) := by
  intro X Y
  refine ⟨fun h => le_iSup₂_of_le X h le_rfl, fun h => ?_⟩
  have m : Monotone (pad A C D K) :=
    fun _ _ q => (reassoc A C D).monotone (Sb.tensor_mono q le_rfl)
  refine (m h).trans ?_
  simp only [back,pad_iSup,iSup_le_iff]
  exact fun _ h => h

lemma keeps (K) {a : Shutter (A.tensor C).gen} {X} (h : a.Keeps X) :
    (a.map (stretch A C D)).Keeps (pad A C D K X) := by
  unfold pad
  rw [← amb_inf]
  exact ((h.map _).inf (ambL_keeps ..)).map _

lemma boost (x : A.Cut) (y : C.Cut) :
    stretch A C D (x.tensor y) = x.tensor (ambL C D y) := by
  change reassoc A C D (ambL (A.tensor C) D _) = _
  rw [ambL_eq,ambL_eq]
  exact tensor A C D x y ⊤

lemma left (x : A.Cut) :
    stretch A C D (ambL A C x) = ambL A (C.tensor D) x := by
  rw [ambL_eq,ambL_eq,boost,map_top]

lemma right (y : C.Cut) :
    stretch A C D (ambR A C y) = ambR A (C.tensor D) (ambL C D y) := by
  rw [ambR_eq,ambR_eq,boost]

variable {A C} (v : Loom A.gen ι) (r : Rack C.gen ι)

lemma weight (i t) :
    (((lace v r).pair i).weight Station.zero t).map (stretch A C D) =
    ((lace v (r.map (ambL _ D))).pair i).weight Station.zero t := by
  refine Reel.map_weight _ _ _ _ (fun _ => Shutter.ext ?_ ?_)
    (fun _ => Shutter.ext ?_ ?_) (fun _ => Shutter.ext ?_ ?_) _
  all_goals first | exact left A C D _ | exact right A C D _

end Fringe

namespace Motif
open Fringe
variable {A C} (m : Motif C ι) (K : D.Cut)

def fringe : Motif (C.tensor D) ι where
  toRack := m.toRack.map (ambL C D)
  span P t := (m.span P t).tensor K
  mono_span _ _ _ l := Sb.tensor_mono (m.mono_span _ l) le_rfl

variable [Fintype ι] (v : Loom A.gen ι)

lemma fringe_cut (e) : (fringe D m K).cut v e = pad A C D K (m.cut v e) := by
  simp only [cut,pad_iSup, Fringe.tensor]
  rfl

variable {m v}

lemma Woven.fringe (h : m.Woven v) : (fringe D m K).Woven v where
  lower {e Q} l P o u t r n q y w := by
    rw [fringe_cut, gc] at l
    change (v.foot u P y).tensor ((m.span P t).tensor K) ≤ _
    rw [← Fringe.tensor, gc]
    exact h.lower l o n q fun d a b => (gc A C D K _ _).mp (by
      rw [Fringe.tensor]
      exact (Sb.tensor_mono le_rfl le_top).trans (w d a b))
  upper i o _ big _ _ w := by
    rw [fringe_cut, gc]
    exact h.upper i o big fun u n j t q => (gc A C D K _ _).mp (by
      rw [Fringe.tensor]; exact w u n j t q)
  generate i o _ _ w := by
    rw [fringe_cut, gc]
    exact h.generate i o fun u n j y t q => (gc A C D K _ _).mp (by
      rw [Fringe.tensor]; exact w u n j y t q)
  stripe i t e := by
    rw [fringe_cut]
    convert keeps A C D K (h.stripe i t e) using 1
    exact (weight ..).symm

end OAI.NumberTheory.Langlands.FundamentalCurve.Comp.Motif
