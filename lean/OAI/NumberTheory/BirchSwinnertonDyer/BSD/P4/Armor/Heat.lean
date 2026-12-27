module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Armor.Compare
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Armor.Trial
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Ports.Thermo.Heat

import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Spec.Cure.CompareHeat

/-!
# Facets in the arch reel comparison

At target cutoff equal to fuel, the quantitative integral
comparison applies at all depths linear in fuel. This
transfers facets from the source beam.
-/

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Armor

open _root_.CategoryTheory CategoryTheory BSDSpec Laurent Ports
open _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound Trial Spec.Cure

variable {P : Plaza} {L : Alphabet P} {C : Chamber L} {D : Dock C.Z}
    {K : Sky L} {M : Menu} {S : Finset Nat.Primes} {s : Scene M S}

section
variable {I J : Type} {T : Trial I}

lemma log_f (T : Trial I) : Poly T.u (fun i => Real.log (T.f i)) :=
  poly_of_exp_le (fun i => by
    rw [abs_of_nonneg (Real.log_nonneg (T.one_real i)), Real.exp_log (lt_of_lt_of_le zero_lt_one (T.one_real i))])

lemma ratio_f {k : I → ℤ} (hk : T.lin k) (r : J → I)
    {d : J → ℤ} (h : ∀ j, |d j| ≤ k (r j)) :
    Poly (fun j => T.u (r j)) (fun j => d j / Real.exp (Real.log (T.f (r j)))) := by
  obtain ⟨c,hc⟩ := hk
  refine (Poly.const _ c).of_le' (fun j => ?_)
  have hp := lt_of_lt_of_le zero_lt_one (T.one_real (r j))
  rw [Real.exp_log hp, abs_div, abs_of_pos hp, div_le_iff₀ hp]
  exact le_trans (by exact_mod_cast h j) ((le_abs_self _).trans (hc (r j)))

end

public lemma seasoned (A B : Shield D K s)
    (ha : ∀ I h, (A.e I h).Seasoned) (hb : ∀ I h, (B.e I h).Seasoned)
    (X : M.Entries S) (a : Test) {I : Type} (T : Trial I) {G : I → Grain C.R}
    {r : I → ℝ} (hr : ∀ i, Real.exp |r i| ≤ T.f i)
    {x : Beam G (fun i => A.i.L X a (r i) s.arch)} (hx : T.Bounded x) (hf : T.Faceted x)
    (hs : Sparse (fun i => A.i.L X a (r i) s.arch)) :
    T.Faceted (x.post (fun i => lc A B X a (r i) (Real.log (T.f i)) s.arch)) := by
  obtain ⟨N,h,ha'⟩ := some_look K a
  let t (i) := Real.log (T.f i)
  let cal := A.calibrated N h
  let cal' := B.calibrated N h
  have same := compares A B N h
  choose g hg using fun i => (result cal cal' same (B.merlin ..) X a ha' (r i) (t i)).exists
  obtain ⟨k,hk,deep⟩ := hx
  intro d hd
  have he := hd.add (T.lin_const 1)
  refine hf.clear_window hk he hs (fun i j l => g i l j) ?_ ?_
  · intro J e j l hj hl
    refine compare_weight cal cal' (B.merlin ..) same (ha N h) (hb N h) (two_range s A.guarded)
      X a ha' (fun i => hg (e i)) l j ((poly_of_exp_le hr).comp e) ((log_f T).comp e)
      ?_ ?_ (ratio_f hd e hj)
    · simpa using ratio_f (T.lin_const 1) e (d := fun _ => 1) (by simp)
    refine ratio_f (hk.neg.max hd) e (fun i => abs_le.mpr ?_)
    have := hl i
    simp only [Set.mem_Ico] at this
    exact ⟨(neg_le.mp (le_max_left ..)).trans this.1, (Int.lt_add_one_iff.mp this.2).trans (le_max_right ..)⟩
  · intro i j hj p n hn
    rw [Beam.post, lc_arch _ _ N h _ _ ha', Category.assoc]
    rw [(preserves cal cal' same X a ha' _ _ p n (d i + 1)).sum (deep i p n hn)
      (((le_abs_self _).trans hj).trans_lt (lt_add_one _))]
    exact Finset.sum_congr rfl (fun l _ =>
      congrArg (x i p n ≫ (A.i.L X a (r i) s.arch).read p n l ≫ ·) (forced _ (hg i) l j))

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Armor
