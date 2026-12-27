module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Density
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Ribbon.Mirror
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Ribbon.Valid.Decomp
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Ribbon.Pane
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Sheet


namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Ribbon

open _root_.CategoryTheory CategoryTheory

variable {X : Ribbon} {C : Context}

private lemma volume (hx : X.Valid C) (hl : X.leaves = ∅) (hs : X.coeff = 1)
    (D : C.R.Rect) (t : ℝ) (ht : 0 ≤ t)
    (h : ∀ i, (D i).width = if i = X.star.root then t else X.width i) :
    D.volume = X.density C * t := by
  let g := fun i => if i = X.star.root then t / C.R.b else 1
  have off : ∀ i, i ≠ X.star.root → g i = 1 := fun _ h => ite_eq_right h
  have hg : Function.HasFiniteMulSupport g :=
    (Set.finite_singleton X.star.root).subset (fun i hi => by_contradiction fun n => hi (off i n))
  have hf : Function.HasFiniteMulSupport (X.factor C) :=
    hx.finite.subset (X.mulSupport_factor C)
  have eq : C.R.vol D = ∏ᶠ i, X.factor C i * g i := by
    refine finprod_congr fun i => ?_
    rw [h]
    split
    next h => subst i; rw [factor_root, max_eq_left ht, one_mul]; exact (ite_eq_left rfl).symm
    next hn =>
      have he : i ∉ X.star.face := by
        intro hi; have := X.mem_leaves.mpr ⟨hi, hn⟩; simp [hl] at this
      rw [X.factor_spectator C he, max_eq_left (hx.spectator _ he), off _ hn, mul_one]
  rw [← C.R.vol_volume, eq, finprod_mul_distrib hf hg,
    finprod_eq_single g X.star.root off, show g X.star.root = _ from ite_eq_left rfl, density, hs,
    show Fintype.card (1 : Wrd Unit).ι = 1 from Fintype.card_unit, Nat.cast_one]
  ring

public lemma Valid.pane_scalar_rank (hx : X.Valid C) (hs : X.coeff = 1) (hp : X.pane = X)
    (v : Place ℚ) (k l : ℝ) :
    (X.wide C).dimB v k l = X.density C * max (l-k) 0 := by
  rw [Wide.dimB, hx.pane_scalar hp hs]
  set D := X.frameRect C v k l
  exact (C.R.rankA_rectW D.physical).trans ((P2.Box.volume_onAxes ..).trans
    (volume hx (by rw [← hp, leaves_pane]) hs D _ (le_max_right ..) (hx.width_frameRect v k l)))

private lemma arch_rank (hx : X.Valid C) (k l : ℝ) :
    (X.wide C).dimB (.infinite ratInf) k l =
      Fintype.card X.coeff.ι * ((X.tag 1).wide C).dimB (.infinite ratInf) k l := by
  obtain ⟨row,col,sum,delta⟩ := hx.arch_decomp k l
  rw [Wide.dimB,Wide.dimB,
    C.R.rankA_direct_sum col row (fun i => by simp [delta]) (fun {i j} h => by simp [delta,h]) sum,
    Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

public lemma Valid.pane_arch_rank (hx : X.Valid C) (hp : X.pane = X) (k l : ℝ) :
    (X.wide C).dimB (.infinite ratInf) k l = X.density C * max (l-k) 0 := by
  have h : (X.tag 1).pane = X.tag 1 := by rw [← hp]; rfl
  rw [arch_rank hx, Valid.pane_scalar_rank (hx.tag 1) rfl h]
  change (Fintype.card X.coeff.ι : ℝ) *
      ((Fintype.card Unit / C.R.b * (∏ᶠ i, X.factor C i)) * _) =
    (Fintype.card X.coeff.ι : ℝ) / C.R.b * (∏ᶠ i, X.factor C i) * _
  rw [Fintype.card_unit, Nat.cast_one]
  ring

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Ribbon
