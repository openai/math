module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Spanning.Screen
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Selmer.Comparison
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Raw.Sheet.Len
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.SelmerExact
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.WeakMWImpl


@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Spanning
open Common Function

open Selmer _root_.CategoryTheory CategoryTheory CategoryTheory.Limits

variable {K : Type} [Field K] [NumberField K] [Places K]
  (A : AV K) (p : Nat.Primes) (r : Ref K)

def kummer (n : ℕ) : ModPow p n (A.pts K) →+ classicalSel A p n r :=
  (A.kummerPow p n).toAddMonoidHom.codRestrict _ (fun x =>
    (A.mem_selmerPowAbs_av ..).mpr fun v => ⟨_, (A.kummerPow_rest p n (r v) x).symm⟩)

theorem obs_surjective (n : ℕ) : Surjective (A.selmerPowObs p n r) := by
  -- As in AV.finite_sha_ntors
  intro x
  obtain ⟨c,hc⟩ := (A.kummerPow_obs_exact p n x.val.val).mp
    (congrArg Subtype.val (ntors.mem_iff.mp x.prop))
  refine ⟨⟨c,(A.mem_selmerPowAbs_av ..).mpr ((A.mem_sha_obs_iff p n r c).mp ?_)⟩, ?_⟩
  · rw [hc]; exact x.val.prop
  · refine Subtype.ext (Subtype.ext ?_)
    rw [GS.selmerPowObs_val]; exact hc


theorem obs_exact (n : ℕ) : Exact (kummer A p r n) (A.selmerPowObs p n r) := by
  intro c
  constructor
  · intro h
    have h' : (A.selmerPowObs p n r c).val.val = 0 := by rw [h]; rfl
    rw [GS.selmerPowObs_val, A.kummerPow_exact] at h'
    obtain ⟨x,hx⟩ := h'
    exact ⟨x, Subtype.ext hx⟩
  · rintro ⟨x,rfl⟩
    refine Subtype.ext (Subtype.ext ?_)
    rw [GS.selmerPowObs_val]
    exact (A.kummerPow_exact p n _).mpr ⟨x,rfl⟩

lemma finite_sel (n : ℕ) : Finite (classicalSel A p n r) :=
  A.finite_selmerPowAbs p n r

def sequences : Sequences p (A.pts K) A.Sha where
  sel n := classicalSel A p n r
  finite := finite_sel A p r
  points := kummer A p r
  inj n _ _ e := A.kummerPow_injective p n (congrArg Subtype.val e)
  obs n := A.selmerPowObs p n r
  surj := obs_surjective A p r
  ex := obs_exact A p r

/-- Class of point. -/
def point (n : ℕ) (a : A.pts K) : classicalSel A p n r :=
  kummer A p r n (ModPow.mk p n a)


theorem point_eq_mk_iff (n : ℕ) (a : A.pts K) (z : (A.torsGalP p n).Z1) :
    (point A p r n a).val = CRep.H1.mk z ↔
      A.IsKummerMod (p.val ^ n) a (fun σ => (A.torsGalEquiv (p.val ^ n)) (z σ)) :=
  A.kummerPow_mk_eq_iff p n a z

lemma one_one (n : ℕ) (a : A.pts K) :
    (sequences A p r).one n a (1 : ZMod (p.val ^ n)) = point A p r n a :=
  (sequences A p r).one_one n a

variable {A p r}
section

variable {C : Type*} [Category* C] [Abelian C] (D : Screen (sequences A p r) C)

/-- Certificate results. -/
structure Certificates : Prop where
  plateau (m : ℕ) (x : Fin m → A.pts K) :
    Spans x ↔ ∃ k, D.b (k+1) x = D.b k x
  negative (m : ℕ) (x : Fin m → A.pts K) :
    ¬ Spans x ↔ ∃ (d : ℕ) (_ : Relations x d) (m' : ℕ) (y : Fin m' → A.pts K),
      (d + (torsDimension (A.pts K) p : ℝ)) * Real.log p.val < D.len (D.J 1 y)
  delay (hr : Module.finrank ℤ (A.pts K) = 1) (a : A.pts K)
    (ha : ∀ i : ℤ, i ≠ 0 → i • a ≠ 0) (N : ℕ) :
    ¬ Spans (fun _ : Fin 1 => (0:A.pts K)) ∧
    Spans (fun _ : Fin 1 => p.val ^ N • a) ∧
    ∀ n ≤ N,
      point A p r n 0 = point A p r n (p.val ^ N • a) ∧
      D.mark n 0 = D.mark n (p.val ^ N • a)

end


open Raw SharedCat
variable {S : Finset Nat.Primes} {X : Atlas K S} {C : P4.Context}
  {D : Sheet C} {J : Finset ℝ} (h : X.Comparison D J) (hJ : 2 ≤ J.card)
  (ready : Ready A p S) (codes : ∀ n, (ready.kummer n X.ref).Codes)

/-- Look for certificates on the section side of the comparison. -/
def actual : Screen (sequences A p X.ref) (Book C) where
  W := D.PW
  len := D.nlen
  norm M _ e := (D.nlen_iso e).trans (D.nlen_PW M)
  K n := kernel (test X D J (codes n))
  iso n := (classical_comparison ready n h hJ (codes n)).iso

lemma actual_len_ok {Y : Book C} (hy : (actual h hJ ready codes).Measured Y) : FinLen Y := by
  obtain ⟨M,hM,⟨e⟩⟩ := hy
  unfold FinLen
  rw [plen_iso e]
  exact D.finite_PW M
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Spanning
