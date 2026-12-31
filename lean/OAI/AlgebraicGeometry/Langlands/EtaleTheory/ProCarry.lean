module

public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Carry
public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.ProSlot
public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.RAdic
public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Tower.Scalar
import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Sh.Sub

/-! # Compatible comparison maps -/

@[expose] public section

noncomputable section

namespace OAI.AlgebraicGeometry.Langlands.EtaleTheory

open Function CategoryTheory

namespace Cx

lemma Hom.liftCycle {A B : Cx} (f : A.Hom B)
    (h : ∀ i, Surjective (f.f i))
    (i) (c : A.H i) (y : B.cycles i) (e : f.H i c = B.π i y) :
    ∃ x, A.π i x = c ∧ f.cycles i x = y := by
  induction c using A.induction with
  | cls x hx =>
    rw [H_cls] at e
    have t := (B.cls_sub (f.f i x) y.1 (f.cocycle hx) y.2).trans (sub_eq_zero.mpr e)
    cases i with
    | zero =>
      exact ⟨⟨x,hx⟩,rfl,Subtype.ext (sub_eq_zero.mp (B.eq_zero_of_cls t))⟩
    | succ i =>
      obtain ⟨z,hz⟩ := B.exact_of_cls t
      obtain ⟨w,rfl⟩ := h _ z
      refine ⟨(⟨x,hx⟩ : A.cycles _) - A.dCycles i w,?_,Subtype.ext ?_⟩
      · rw [map_sub]
        exact sub_eq_self.mpr (A.cls_d w)
      · change f.f _ (x - A.d i w) = _
        rw [map_sub, ← f.comm, hz, sub_sub_cancel]

end Cx

variable {ℓ : ℕ} {S : Site} {X Y : Spc}

lemma Sh.surj_R_terms {A B : Sh S X} {f : A.Hom B} (h : f.Surjective)
    (i) : Surjective (f.R.f i) := by
  have e : SES f.ker.ι f := by
    intro p
    exact ⟨f.ker.injective p, fun x => ⟨fun t => ⟨⟨x,t⟩,rfl⟩, by rintro ⟨y,rfl⟩; exact y.2⟩, h p⟩
  exact (e.R i).surj

lemma Adic.lift_cycles (A : Adic ℓ S X) (h : ∀ n, (A.step n).Surjective)
    (i) (x : (A.H i).lim) :
    ∃ y : ∀ n, (A.obj n).R.cycles i,
      (∀ n, (A.obj n).R.π i (y n) = x.val n) ∧
      (∀ n, (A.step n).R.cycles i (y (n+1)) = y n) := by
  let L n := {z // (A.obj n).R.π i z = x.val n}
  obtain ⟨w⟩ : Nonempty (L 0) := by
    unfold L
    generalize x.val 0 = c
    induction c using (A.obj 0).R.induction with
    | cls a h => exact ⟨⟨⟨a,h⟩,rfl⟩⟩
  have a (n) (y : L n) : ∃ z : L (n+1), (A.step n).R.cycles i z.1 = y.1 := by
    obtain ⟨z,e,hz⟩ := (A.step n).R.liftCycle (Sh.surj_R_terms (h n)) i (x.val _) y.1
      ((x.compat n).trans y.2.symm)
    exact ⟨⟨z,e⟩,hz⟩
  choose f hf using a
  let z := Nat.rec (motive := L) w f
  exact ⟨fun n => (z n).1, fun n => (z n).2, fun n => hf n (z n)⟩

lemma Adic.unit_step_surj (ℓ : ℕ) (S : Site) (X : Spc) (n) :
    ((unit ℓ S X).step n).Surjective := by
  intro p x
  obtain ⟨w,rfl⟩ := Ab.residue_int_surjective (ℓ^(n+1)) x
  exact ⟨(w : Ab.residue (ℓ^(n+1+1))),
    map_intCast (Ab.residueCast (pow_dvd_pow ℓ (Nat.le_succ (n+1)))) w⟩

namespace RAdic

open GAlg

variable {ι : Type 1} {d : ι → ℕ}

abbrev U (S : Site) (ℓ : ℕ) (X : Spc) := Adic.unit ℓ S X

abbrev Vec (S : Site) (ℓ : ℕ) (X : Spc) (d : ι → ℕ) :=
  ∀ i, (co S ℓ X (d i)).lim

structure Reps (v : Vec S ℓ X d) where
  z (n) : Residue.cocycles S (ℓ^(n+1)) X d
  cls (n i) : Residue.classes (z n) i = (v i).val n
  compat (n i) : ((U S ℓ X).step n).R.f (d i) (z (n+1) i).1 = (z n i).1

lemma exists_reps (v : Vec S ℓ X d) : Nonempty (Reps v) := by
  choose z h e using fun i =>
    (U S ℓ X).lift_cycles (Adic.unit_step_surj ℓ S X) (d i) (v i)
  exact ⟨⟨fun n i => z i n, fun n i => h i n,
    fun n i => congrArg Subtype.val (e i n)⟩⟩

variable (f : X ⟶ Y) {v : Vec S ℓ X d} (r : Reps v)

abbrev toTotal (S : Site) (ℓ : ℕ) (f : X ⟶ Y) (k) :
    (co S ℓ X k).Hom (((U S ℓ X).dp f).total k) :=
  (U S ℓ X).resolved.toPush f k

abbrev put (S : Site) (ℓ : ℕ) (Y : Spc) {k} (s : Slot d k) :
    (co S ℓ Y s.j).Hom (((U S ℓ Y).resolved.slot d).total k) :=
  (U S ℓ Y).resolved.put s

variable [Finite ι]

def comparison (f : X ⟶ Y) (r : Reps v) :
    ((U S ℓ Y).resolved.slot d).Hom ((U S ℓ X).dp f) where
  app n := Residue.comparison f (r.z n)
  comm n := Residue.comparison_nat f (r.z _) (r.z n) ((U S ℓ Y).step n)
    (Sh.residueCast_mul S Y (pow_dvd_pow ℓ (Nat.le_succ (n+1)))) (r.compat n)

variable [Fact ℓ.Prime]

lemma comparison_limglobal {k} (s : Slot d k) (x) :
    ((comparison f r).total k).lim ((put S ℓ Y s).lim x) =
      (toTotal S ℓ f k).lim
        ((intCup S ℓ X s.eq).lim ((intPull S ℓ f s.j).lim x) (v s.i)) := by
  apply Tower.lim.ext'
  intro n
  have h := Residue.comparison_putH f (r.z n) s (x.val n)
  rw [r.cls] at h
  exact h

lemma comparison_global {k} (s : Slot d k) (x) :
    ((comparison f r).total k).Q ((put S ℓ Y s).Q x) =
      (toTotal S ℓ f k).Q ((alg S ℓ X).cup s.eq (pull S ℓ f s.j x)
        ((co S ℓ X _).of (v s.i))) := by
  change _ = (toTotal S ℓ f k).Q ((intCup S ℓ X s.eq).Q ((intPull S ℓ f s.j).Q x)
    ((co S ℓ X _).of (v s.i)))
  obtain ⟨a,x,rfl⟩ := Tower.smul_integral x
  simp only [map_smul,LinearMap.smul_apply,Tower.Hom.Q_of,Tower.Pair.Q_of,
    comparison_limglobal]

lemma basisOfComparison (h : ∀ k, Bijective ((comparison f r).total k).Q) :
    BasisOver (pull S ℓ f) d (fun i => (co S ℓ X _).of (v i)) := by
  intro k
  have t : Bijective (toTotal S ℓ f k).Q :=
    ((U S ℓ X).resolved.toPush_bijective f k).Q
  apply (t.of_comp_iff' _).mp
  have u : Bijective (fun x : ∀ s : Slot d k, alg S ℓ Y s.j =>
      ∑ s, (put S ℓ Y s).Q (x s)) :=
    (U S ℓ Y).resolved.put_Q d k
  refine (congrArg Bijective ?_).mp ((h k).comp u)
  funext x
  rw [comp_apply,comp_apply,expand_apply,map_sum,map_sum]
  exact Finset.sum_congr rfl fun _ _ => comparison_global ..

variable (p : S.Pt Y)

abbrev view (ℓ) (f : X ⟶ Y) (p : S.Pt Y) (k) :=
  ((U S ℓ X).image f k).pt p

abbrev intEdge (ℓ) (f : X ⟶ Y) (p : S.Pt Y) (k) :
    (co S ℓ X k).Hom (view ℓ f p k) :=
  (((U S ℓ X).image f k).gammaPt p).comp ((U S ℓ X).edge f k)

abbrev edge (ℓ) [Fact ℓ.Prime] (f : X ⟶ Y) (p : S.Pt Y) (k) :
    alg S ℓ X k →ₗ[ℚ_[ℓ]] (view ℓ f p k).Q :=
  (intEdge ℓ f p k).Q

def LocalFrame (f : X ⟶ Y) (d : ι → ℕ) (w : ∀ i, alg S ℓ X (d i)) : Prop :=
  ∀ (p : S.Pt Y) (k) [Fintype (Fiber d k)],
    Bijective (fun c : Fiber d k → ℚ_[ℓ] =>
      ∑ i, c i • edge ℓ f p k (atFiber (alg S ℓ X) w i))

abbrev qvec (v : Vec S ℓ X d) (i) : alg S ℓ X (d i) := (co S ℓ X _).of (v i)

abbrev source (ℓ) (p : S.Pt Y) (d : ι → ℕ) (k) :=
  (((U S ℓ Y).resolved.slot d).coh S k).pt p

abbrev seed (ℓ) (p : S.Pt Y) {k} (i : Fiber d k) :
    (Tower.scalar ℓ).Hom (source ℓ p d k) :=
  ((U S ℓ Y).seed i).pt p

abbrev compStalk (f : X ⟶ Y) (r : Reps v) (p : S.Pt Y) (k) :
    (source ℓ p d k).Hom (view ℓ f p k) :=
  ((comparison f r).coh S k).pt p

lemma comparison_local (k) (i : Fiber d k) :
    (compStalk f r p k).Q ((seed ℓ p i).Q (Tower.qOne ℓ)) =
      edge ℓ f p k (atFiber (alg S ℓ X) (qvec v) i) := by
  rcases i with ⟨i,rfl⟩
  change _ = (intEdge ℓ f p _).Q ((co S ℓ X _).of (v i))
  rw [Tower.qOne,Tower.Hom.Q_of,Tower.Hom.Q_of,Tower.Hom.Q_of]
  congr 1
  apply Tower.lim.ext'
  intro n
  have e := Residue.comparison_seedTerm f (r.z n) p ⟨i,rfl⟩
  rw [atFiber_self,r.cls] at e
  exact e

lemma seed_bijective (d : ι → ℕ) (k) [Fintype (Fiber d k)] :
    Bijective (fun c : Fiber d k → ℚ_[ℓ] =>
      ∑ i, (seed ℓ p i).Q (c i • Tower.qOne ℓ)) := by
  have e : Bijective (fun c : Fiber d k → ℚ_[ℓ] => fun i => c i • Tower.qOne ℓ) :=
    (Equiv.piCongrRight (fun _ => Equiv.ofBijective _ (Tower.qOne_bijective ℓ))).bijective
  have e' : Bijective (fun x : Fiber d k → (Tower.scalar ℓ).Q =>
      ∑ i, (seed ℓ p i).Q (x i)) :=
    (U S ℓ Y).seed_Q d k p
  exact e'.comp e

lemma comparison_stalk_bijective (h : LocalFrame f d (qvec v)) (k) :
    Bijective (compStalk f r p k).Q := by
  let := Fintype.ofFinite (Fiber d k)
  apply ((seed_bijective (ℓ:=ℓ) p d k).of_comp_iff _).mp
  refine (congrArg Bijective ?_).mpr (h p k)
  funext c
  rw [comp_apply,map_sum]
  simp only [map_smul,comparison_local]

end RAdic

end OAI.AlgebraicGeometry.Langlands.EtaleTheory
