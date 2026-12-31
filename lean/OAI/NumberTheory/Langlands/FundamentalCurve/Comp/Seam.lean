module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Comp.Wink
public import OAI.NumberTheory.Langlands.FundamentalCurve.Comp.Interlock
public import OAI.NumberTheory.Langlands.FundamentalCurve.Comp.TwistAPI
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.ArithNeutral

/-! Horizontal tensor of untwisted and translated registers. -/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.FundamentalCurve.Comp
open ArithmeticIntersections Arith
open scoped Ac
variable {B : Base} [Coherent B.R]
open Shutter
variable {G : Type} [Fintype G] {S : SectorRay B G}
variable [∀ v : B.R.Place, v.canSpec.Good]
variable {ι : Type} [Fintype ι]

structure Seam (S : SectorRay B G) (A T : B.R.Bundle)
    (e : IsoA A.gen T.gen) (r : Rack A.gen ι) (c : ι → ℝ) : Prop where
  neutral : A.Neutral
  translated : T.Neutral
  mirror {p : Nat.Primes} : p ≠ S.r → (B.prime p).Mirror A T e
  tuned : Tuned A r
  tucked : ∃ u : Tuck S A T e.hom, Flash u r c

section
variable {A : B.R.Bundle}

def Tuck.trivial (S : SectorRay B G) (A : B.R.Bundle) : Tuck S A A (aid _) where
  floor := 0
  bound := by rw [map_zero, neg_zero, Bundle.budget_zero]; exact A.integral_aid

def rack0 (A : B.R.Bundle) : Rack A.gen (Fin 0) where
  ax := Fin.elim0
  cross := fun i => Fin.elim0 i

omit [B.R.Coherent] [∀ v : B.R.Place, v.canSpec.Good] in
lemma Tuck.trivial_run (i : G) (l : Glimpse A.gen) :
    (trivial S A).Run i l 0 :=
  fun _ m => .of_forall fun _ => ((trivial S A).base ..).less m.le

lemma Seam.empty (c) (n : A.Neutral) : Seam S A A (.refl _) (rack0 A) c :=
  ⟨n,n,fun _ => .refl .., fun j => Fin.elim0 j, Tuck.trivial S A,
    fun j => Fin.elim0 j, fun i {_ _} _ => by
      simp only [SectorRay.rate,Finset.univ_eq_empty,Finset.sum_empty]
      exact Tuck.trivial_run i _⟩

def rack1 (a : MDS A.gen) : Rack A.gen (Fin 1) where
  ax _ := a
  cross _ _ n := False.elim (n (Subsingleton.elim ..))

lemma HB.seam {w : ℝ} {H : HB B.R w} (pos : 0 < w) (h : H.Law) (l : HB.Local B H)
    (c) (k : H.Translation S (c 0)) :
    Seam S H.E (H.twist S (c 0)) (.refl _) (rack1 (axis pos h)) c := by
  refine ⟨h.neutral,k.neutral,fun n => (k.mirror n).symm, fun _ => ready pos h l,
    tuck h k.toTwistLaw, fun _ => axis_stays pos h, ?_⟩
  intro i _ _ a
  rw [SectorRay.rate,Fin.sum_univ_one]
  exact wink pos h k.toTwistLaw i (a 0)

end

variable {A T C V : B.R.Bundle}
  {f : IsoA A.gen T.gen} {g : IsoA C.gen V.gen} {d : ℕ}

def consRack (a : MDS A.gen) (r : Rack C.gen (Fin d)) :
    Rack (A.tensor C).gen (Fin (d+1)) where
  ax := Fin.cons (a.map (ambL A C)) (fun j => (r.ax j).map (ambR A C))
  cross := by
    intro i j n
    cases i using Fin.cases <;> cases j using Fin.cases
    · exact False.elim (n rfl)
    · exact amb_cross A C a _
    · exact (amb_cross A C a _).symm
    · exact (r.cross (fun e => n (congrArg _ e))).map _

omit [∀ v : B.R.Place, v.canSpec.Good] in
lemma cons_shape (a : MDS A.gen) (r : Rack C.gen (Fin d)) (P z) :
    (consRack a r).shape P z = (a.pkt (P 0) (z 0)).tensor (r.shape (Fin.tail P) (Fin.tail z)) := by
  have split (w : Fin (d+1) → (A.tensor C).Cut) :
      ⨅ i, w i = w 0 ⊓ ⨅ j : Fin d, w j.succ :=
    eq_of_forall_le_iff fun x => by rw [le_inf_iff, le_iInf_iff, le_iInf_iff, Fin.forall_fin_succ]
  rw [Rack.shape, split, ←amb_inf A C, Rack.shape,(ambR A C).map_iInf]
  rfl

variable [NeutralTensor B.R]

lemma Seam.cons {a : MDS A.gen} {r : Rack C.gen (Fin d)} (c)
    (h : Seam S A T f (rack1 a) (fun _ => c 0))
    (k : Seam S C V g r (Fin.tail c)) :
    Seam S (A.tensor C) (T.tensor V) (f.tensor g) (consRack a r) c := by
  obtain ⟨u,p⟩ := h.tucked
  obtain ⟨v,q⟩ := k.tucked
  refine ⟨h.neutral.tensor k.neutral, h.translated.tensor k.translated,
    fun n => (h.mirror n).tensor (k.mirror n), ?_, u.tensor v, ?_, ?_⟩
  · exact Fin.cases ((h.tuned 0).map (carries_L ..)) (fun j => (k.tuned j).map (carries_R ..))
  · intro i t
    cases i using Fin.cases with
    | zero => exact (p.stays 0 t).map (carries_L ..)
    | succ j => exact (q.stays j t).map (carries_R ..)
  · intro i l z e
    have w := Tuck.Run.tensor (l := l)
      (p.pay i (z := fun _ => z 0) (fun _ => Glimpse.Value.restrict (e 0)))
      (q.pay i (z := Fin.tail z) (fun j => Glimpse.Value.restrict (e j.succ)))
    rw [SectorRay.rate, Fin.sum_univ_one] at w
    rw [SectorRay.rate, Fin.sum_univ_succ]; exact w

lemma Seam.extend {r : Rack A.gen ι} {c} (h : Seam S A T f r c) (n : C.Neutral) :
    Seam S (A.tensor C) (T.tensor C) (f.tensor (.refl _)) (r.map (ambL A C)) c := by
  obtain ⟨u,p⟩ := h.tucked
  refine ⟨h.neutral.tensor n, h.translated.tensor n,
    fun m => (h.mirror m).tensor (.refl ..), h.tuned.map (carries_L ..),
    u.tensor (Tuck.trivial S C), fun j t => (p.stays j t).map (carries_L ..), ?_⟩
  intro i l z e
  rw [←add_zero (S.rate c i z)]
  exact Tuck.Run.tensor (p.pay i (fun j => Glimpse.Value.restrict (e j))) (Tuck.trivial_run i _)

end OAI.NumberTheory.Langlands.FundamentalCurve.Comp
