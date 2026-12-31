module

public import OAI.GroupTheory.Langlands.GC.Compact
public import OAI.GroupTheory.Langlands.GC.Stable
public import OAI.GroupTheory.Langlands.GC.Kills.Bounded
import OAI.GroupTheory.Langlands.GC.GMod.SES

/-!
# Computing the local range in compact H³
-/

public section

noncomputable section

namespace OAI.GroupTheory.Langlands.GC

variable {G : Type} [Group G] [TopologicalSpace G]
  {D : GMod G} (L : Loc G) (p : ℕ)

namespace Spot

open NumberTheory.Langlands

abbrev localH (A : GMod G) (v) := (A.res (L.r v)).H 2

variable (i : ∀ v, localH L D v →+ QZ)

abbrev atTor (v) : localH L (D.tor p) v →+ QZ :=
  (i v).comp (((D.torIncl p).res (L.r v)).H 2)

abbrev value (v : L.I) : D.H 2 →+ QZ :=
  (i v).comp (D.resH (L.r v) 2)

/-- Spotted at v against distinguished place w. -/
@[expose] def Peak (w v : L.I) :=
  ∃ (n : ℕ) (y : D.H 2), p ^ n • y = 0 ∧ y ≠ 0 ∧
    ∀ u, u ≠ w → u ≠ v → value L i u y = 0

variable [Fintype L.I]

structure Ready (w : L.I) : Prop where
  dual : Dualizing p D
  inj : Function.Injective (L.locH (D.tor p) 2)
  faithful (v) : Function.Injective (atTor L p i v)
  sum (y) : ∑ v, value L i v y = 0
  card : Nat.card (localH L (D.tor p) w) = p

variable {L p i} {w : L.I} (r : Ready L p i w)
include r

private theorem away (x)
    (h : ∀ v, v ≠ w → L.locH (D.tor p) 2 x v = 0) : x = 0 := by
  have z : ∑ v, atTor L p i v (L.locH (D.tor p) 2 x v) = 0 := by
    rw [← r.sum ((D.torIncl p).H 2 x)]
    exact Finset.sum_congr rfl (fun v _ ↦ by
      rw [L.locH_val,value,AddMonoidHom.comp_apply,AddMonoidHom.comp_apply,GMod.resH_map])
  rw [Finset.sum_eq_single w (fun v _ hv ↦ by rw [h v hv,map_zero])
    (fun hn ↦ (hn (Finset.mem_univ _)).elim)] at z
  apply r.inj
  rw [map_zero]
  funext v
  by_cases hv : v = w
  · subst v
    exact r.faithful _ (z.trans (map_zero _).symm)
  · exact h v hv

variable [Fact p.Prime] [IsTopologicalGroup G]

private theorem peak (v) (k : Peak L p i w v) :
    ∃ x, L.locH (D.tor p) 2 x v ≠ 0 ∧
      ∀ u, u ≠ w → u ≠ v → L.locH (D.tor p) 2 x u = 0 := by
  obtain ⟨n,y,ky,ny,hy⟩ := k
  induction n generalizing y with
  | zero => rw [pow_zero,one_smul] at ky; exact (ny ky).elim
  | succ n ih =>
    by_cases zy : p • y = 0
    case neg =>
      exact ih (p • y) (by rw [← mul_smul,← pow_succ,ky]) zy (fun u h g ↦ by
        rw [map_nsmul,hy u h g,smul_zero])
    have := r.dual.discrete
    have s := (D.times p).ses_ker (r.dual.divisible p (NeZero.ne _))
    have e := GMod.exact_map_discrete (D.torIncl p) (D.times p) s.inj s.exact s.surj
    obtain ⟨x,rfl⟩ := (e.exact_mid 2 y).mp ((D.times_H p 2 y).trans zy)
    have g (u) (h : u ≠ w) (t : u ≠ v) : L.locH (D.tor p) 2 x u = 0 := by
      apply r.faithful u
      rw [map_zero,L.locH_val,atTor,AddMonoidHom.comp_apply,← GMod.resH_map]
      exact hy u h t
    refine ⟨x,fun h ↦ ny ?_, g⟩
    rw [away r x (fun u t ↦ by
      by_cases b : u = v
      · subst u; exact h
      · exact g u t b),map_zero]

variable (k : ∀ v, v ≠ w → Nontrivial (localH L (D.tor p) v) → Peak L p i w v)
include k

private theorem fill (y : L.P (D.tor p) 2) :
    ∃ x, ∀ v, v ≠ w → L.locH (D.tor p) 2 x v = y v := by
  classical
  have one v : ∃ x, (v ≠ w → L.locH (D.tor p) 2 x v = y v) ∧
      ∀ u, u ≠ w → u ≠ v → L.locH (D.tor p) 2 x u = 0 := by
    by_cases z : v ≠ w → 0 = y v
    · exact ⟨0, by rw [map_zero]; exact z, by rw [map_zero]; intros; rfl⟩
    push Not at z
    obtain ⟨x,hx,h⟩ := peak r v (k v z.1 ⟨_,_,z.2⟩)
    have kill : Kills p ((D.tor p).res (L.r v)) := D.kills_tor p
    obtain ⟨a,ha⟩ := ((kill.H 2).generates (r.faithful v) hx).2 (y v)
    exact ⟨a • x,fun _ ↦ by rw [map_zsmul]; exact ha,
      fun u e t ↦ by rw [map_zsmul,Pi.smul_apply,h u e t,smul_zero]⟩
  choose x hx h using one
  exact ⟨∑ v, x v, fun v e ↦ by
    rw [map_sum,Finset.sum_apply,Finset.sum_eq_single v (fun u _ t ↦ h _ v e t.symm)
      (fun t ↦ (t (Finset.mem_univ _)).elim),hx v e]⟩

theorem card : Nat.card (L.bd (D.tor p) 2).range = p := by
  classical
  let f := (L.bd (D.tor p) 2).rangeRestrict.comp (AddMonoidHom.single _ w)
  suffices Function.Bijective f from (Nat.card_eq_of_bijective f this).symm.trans r.card
  constructor
  · refine (injective_iff_map_eq_zero _).mpr fun x hx ↦ ?_
    obtain ⟨a,ha⟩ := (L.exact_bd _ 2 (Pi.single w x)).mp (congrArg Subtype.val hx)
    rw [away r a (fun v e ↦ by rw [ha,Pi.single_eq_of_ne e]), map_zero] at ha
    simpa only [Pi.single_eq_same, Pi.zero_apply] using congrFun ha.symm w
  · rintro ⟨_,y,rfl⟩
    obtain ⟨a,ha⟩ := fill r k y
    let z := y - L.locH (D.tor p) 2 a
    refine ⟨z w,Subtype.ext ?_⟩
    change L.bd (D.tor p) 2 (Pi.single w (z w)) = L.bd (D.tor p) 2 y
    have e : Pi.single w (z w) = z := by
      funext v
      by_cases h : v = w
      · subst v; exact Pi.single_eq_same ..
      · rw [Pi.single_eq_of_ne h]
        unfold z
        rw [Pi.sub_apply,ha v h,sub_self]
    rw [e]
    unfold z
    rw [map_sub,(L.exact_bd _ 2).apply_apply_eq_zero,sub_zero]

end Spot

end OAI.GroupTheory.Langlands.GC
