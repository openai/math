module

public import OAI.NumberTheory.Langlands.BlochKato.TP.CX.Arc.Altimeter
public import OAI.NumberTheory.Langlands.BlochKato.TP.CX.Arc.Haze

/-!
# Cost of VC ambiguity after restriction

Already cheap to measure a whole VC ambiguity after
restriction to a thin seam. The spanning cut rule leaves
the factor of mass at the end *other* than the one with the
VC patch.
-/

@[expose] public section

noncomputable section

open OAI.NumberTheory.Langlands.BlochKato

variable {epochIndex : Unit} [epoch : TP.Epoch epochIndex]

open Set Filter
open scoped Topology ENNReal Classical
open TP
open Studio Scale
open scoped DC
open Twist
open Local Fabric

namespace OAI.NumberTheory.Langlands.BlochKato.TP.CX.Arc

open FIN

/-- Kernel after a crop can only cost as much as some other kernel: compare
from common source. -/
private theorem gate {E : Point} {X Y Z U V H : Type}
    [AddCommGroup X] [Module E.R X] [AddCommGroup Y] [Module E.R Y]
    [AddCommGroup Z] [Module E.R Z] [AddCommGroup U] [Module E.R U]
    [AddCommGroup V] [Module E.R V] [AddCommGroup H] [Module E.R H]
    {f : X →ₗ[E.R] Y} {g : X →ₗ[E.R] Z} {h : Y →ₗ[E.R] H}
    (i : X →ₗ[E.R] U) {a : U →ₗ[E.R] V}
    (p : ∀ x, i x = 0 → h (f x) = 0) (q : ∀ x, g x = 0 → a (i x) = 0) :
    E.length ((g.ker.map f).map h) ≤ E.length a.ker := by
  let s := g.ker.subtype
  have m : bitRate E (i.comp s) ≤ E.length a.ker :=
    E.length_mono (by rintro _ ⟨x,rfl⟩; exact q _ x.2)
  refine (E.length_mono ?_).trans
    ((channel E _ ((h.comp f).comp s) (fun x => p x.1)).trans m)
  rintro _ ⟨_,⟨x,hx,rfl⟩,rfl⟩
  exact ⟨⟨x,hx⟩,rfl⟩

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K]
  [MeasurableSpace K] [BorelSpace K]

section
variable {E : Point} (T : Zoom E) (p : ℕ)
  (X Y Z : Warp E.R (Paint K))

abbrev booth (k : Set (Paint K)) (d) := Wire T (fun n => (X.F (height p n)).slot k d)

def scan (k : Set (Paint K)) (d) : booth T p X ∅ d →ₗ[T.target.R] booth T p X k d :=
  send T (fun _ => (X.F _).res (empty_subset k) _)

variable {X Y Z} {d e : Paint K}

def hand (f : X.CoOp Y ∅ 0) (le : d ≤ e) : booth T p X ∅ d →ₗ[T.target.R] booth T p Y ∅ e :=
  send T (fun _ => (f.op _).map ((add_zero _).le.trans le))

def pass (f : X.CoOp Y ∅ 0) (k : Set (Paint K)) (le : d ≤ e) :
    booth T p X k d →ₗ[T.target.R] booth T p Y k e :=
  send T (fun _ => ((f.op _).cut (empty_subset k)).map ((add_zero _).le.trans le))

variable {T p}

lemma scan_hand (f : X.CoOp Y ∅ 0) (k : Set (Paint K)) (le : d ≤ e) (x) :
    scan T p Y k e (hand T p f le x) = pass T p f k le (scan T p X k d x) :=
  send_square _ (Eventually.of_forall fun _ => (Op.cut_res ..).symm) _

private lemma scan_erase (f : X.CoOp Y ∅ 0) {k} (le : d ≤ e)
    {x} (z : scan T p X k d x = 0) :
    scan T p Y k e (hand T p f le x) = 0 := by
  rw [scan_hand,z,map_zero]

private lemma pass_erase (f : X.CoOp Y ∅ 0) (g : Y.CoOp Z ∅ 0)
    (k) (x : booth T p X ∅ d) (z : hand T p f le_rfl x = 0) :
    pass T p (g.putR f) k le_rfl (scan T p X k d x) = 0 := by
  have e : hand T p (g.putR f) le_rfl x = hand T p g le_rfl (hand T p f le_rfl x) := by
    symm
    exact send_chain _ _ _ _ (Eventually.of_forall fun _ => (Op.putR_map ..).symm) _
  rw [← scan_hand,e,z,map_zero,map_zero]

end

open CMP
variable {A : Stage K} {p : ℕ} [Fact p.Prime] {I : Type} [Fintype I] [DecidableEq I]
  (T : Zoom A.E) (Q : Bench A p I)

def glint (i : ↥Q.J) (k) :
    window T Q i →ₗ[T.target.R]
      booth T p (Q.tier.patch i Q.b.C Q.b.C) k (-drip K i Q.day) :=
  scan T p _ k _

private lemma glint_erase (i : ↥Q.J) (k) (x : vcCable T Q i)
    (z : scan T p (Q.tier.patch i 0 Q.b.C) k (-drip K i Q.cold) x = 0) :
    glint T Q i k (viaTest T Q i x) = 0 := by
  have step := scan_erase (Q.tier.raise i 0 Q.b.C Q.b.a Q.b.C) le_rfl z
  have step' := scan_erase (Q.tier.raise i Q.b.a Q.b.C Q.b.C Q.b.C) le_rfl step
  have le : -drip K i Q.cold ≤ -drip K i Q.day := neg_le_neg (drip_mono K _ Q.day_le_cold)
  exact scan_erase (.id ..) le step'

lemma length_crop_haze (i : ↥Q.J) (k) :
    T.target.length ((haze T Q i).map (glint T Q i k)) ≤
    T.target.length (send T (tap p
      ((Q.tier.bare i).putR (Q.tier.raise i 0 Q.b.C 0 0))
      Q.S i k Q.D Q.D)).ker := by
  change _ ≤ T.target.length (pass T p _ k
    (le_refl (slipway Q.S i Q.D Q.D))).ker
  rw [← drip_cold K Q.toRoute i]
  exact gate _ (glint_erase T Q i k) (pass_erase (Q.tier.raise i 0 Q.b.C 0 0) _ k)


end OAI.NumberTheory.Langlands.BlochKato.TP.CX.Arc
