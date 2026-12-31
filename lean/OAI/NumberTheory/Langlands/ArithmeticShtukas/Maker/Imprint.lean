module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Maker.Edition
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.SpinLaw
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Equation
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Spinning.SpinningEnd

/-!
Maker equations from spark motion, spin and trace.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas

open LatticeModifications _root_.Filter Topology

variable {F : Type} [Field F] [NumberField F]
variable {g : Config F} {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Evaluators K]
variable {I J : Type} {U : UFrame I} {V : UFrame J}

open Supply Emission

variable {L : Ac.{0}} [Tensor L]

variable [Serre.Available.{0}]
variable {s : Stage g.d.N} {S : Finset Nat.Primes}
variable {R : RGov g K L} {G : GGov g L}

variable {D : Depot L}

namespace Maker

open _root_.CategoryTheory SatakeEq DG

variable (t : Maker G)

variable {t} {u : Traffic R G (Stage.last g.N_pos)}
variable {roots : Donor K → g.Emb → Fin g.n → ℂˣ}

abbrev Motor (t : Maker G) (D : Depot L) (K : Type) :=
  (g.d.High → TimeGroup K) → (t.B D ⟶ t.B D)

variable {act : t.Motor D K} {Y : (t.B D).Obj → ℂ}

/-- Full payload for motion on a spark at one station. -/
structure Driven (t : Maker G) (D : Depot L) (u : Traffic R G (Stage.last g.N_pos))
    (act : t.Motor D K) : Prop where
  entry : IsIso (t.enter D)
  one : act 1 = 𝟙 _
  mul {z w} : g.Fixes z → g.Fixes w → act (z * w) = act z ≫ act w
  iso {z} : g.Fixes z → IsIso (act z)
  motion {z} : g.Fixes z → t.ByMotion D u z (act z)

structure Imprint (t : Maker G) (D : Depot L) (S : Finset Nat.Primes)
    (roots : Donor K → g.Emb → Fin g.n → ℂˣ)
    (act : t.Motor D K) (Y : (t.B D).Obj → ℂ) : Prop where
  charge : IsCharge (C := (t.B D).triCat) Y
  spin : SpinLaw g mainU Y act
  block : BlockIdentity g S roots Y (fun x z => (act z).h.obj x)

variable [IsIso (t.enter D)]

def peel (act : t.Motor D K) (z : g.d.High → TimeGroup K) : t.C D ⟶ t.C D :=
  t.enter D ≫ act z ≫ inv (t.enter D)

omit [Group K] [TopologicalSpace K] [GalCompact K] [Evaluators K] in
lemma peel_square (act : t.Motor D K) (z) :
    peel act z ≫ t.enter D = t.enter D ≫ act z := by
  rw [peel, Category.assoc, Category.assoc, IsIso.inv_hom_id, Category.comp_id]

lemma Driven.legitimate (v : t.Driven D u act) :
    t.Legitimate D u (peel act) where
  enter := v.entry
  iso z h := by
    have := v.iso h
    unfold peel
    infer_instance
  motion _ h := ⟨_, v.motion h, peel_square ..⟩

namespace Imprint

variable (h : t.Imprint D S roots act Y)
include h

lemma block_peel :
    BlockIdentity g S roots ((t.enter D).pull Y)
      (fun x z => (peel act z).h.obj x) := by
  have e (x z) : (t.enter D).pull Y ((peel act z).h.obj x) =
      Y ((act z).h.obj ((t.enter D).h.obj x)) := by
    have q := congrArg (fun f => DMap.pull f Y) (peel_square act z)
    rw [h.charge.pull_comp, h.charge.pull_comp] at q
    exact congrFun q _
  intro d hd x b a
  simp_rw [e]
  exact h.block d hd _ b a

lemma good (v : t.Driven D u act) (ne : Y ≠ 0) :
    (t.triple D (peel act) Y).Good where
  move_iso i z := ⟨(peel act (g.start z)).h.mapIso i⟩
  move_one x := by
    have e : peel act (g.start 1) = 𝟙 _ := by
      rw [peel, map_one, v.one, Category.id_comp, IsIso.hom_inv_id]
    change Nonempty ((peel act (g.start 1)).h.obj x ≅ x)
    rw [e]
    exact ⟨(DMap.hId _).app x⟩
  move_mul x z w := by
    have e : peel act (g.start (z * w)) =
        peel act (g.start z) ≫ peel act (g.start w) := by
      unfold peel
      rw [map_mul, v.mul (g.fixes_start z) (g.fixes_start w)]
      simp only [Category.assoc, IsIso.inv_hom_id_assoc]
    change Nonempty (_ ≅ (peel act (g.start (z * w))).h.obj x)
    rw [e]
    exact ⟨((DMap.hComp ..).app x).symm⟩
  charge := h.charge.pull _
  nonzero := by
    by_contra! e
    refine ne ?_
    funext x
    exact (congrFun (h.charge.inv_pull (t.enter D)).symm x).trans (e _)

variable {V : Type} {e : PlacementData (ZF K g.ι) V} {r : V → Multiset ℂ}

lemma experiments (v : t.Driven D u act) (ne : Y ≠ 0)
    (lifts : HasLifts e (fun p => g.Marked S roots (r p))) :
    (t.triple D (peel act) Y).Experiments motionWeight e r where
  toGood := h.good v ne
  repetition := by
    have : mainU.CI := (show t.i.tempo.Valid from t.full.in_time).ci
    obtain ⟨_, w⟩ := (h.spin.conj h.charge (t.enter D)).spinning
    exact ⟨_, _, _, w.repeats⟩
  trace :=
    lifts.mono fun _ i => i.mono fun _ j f k =>
      let ⟨z, a, b⟩ := j f k
      ⟨z, a, h.block_peel.equation b⟩

end Imprint
end Maker
end OAI.NumberTheory.Langlands.ArithmeticShtukas
