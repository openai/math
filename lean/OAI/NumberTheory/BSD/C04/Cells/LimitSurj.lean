module

public import OAI.NumberTheory.BSD.C04.Cells.Surj
public import OAI.NumberTheory.BSD.C04.Ambient.Model
public import OAI.NumberTheory.BSD.C02.Entropy.FullPages
import OAI.NumberTheory.BSD.C02.Entropy.PageOps

namespace OAI.NumberTheory.BSD.C04

open Filter C02 HeckeWeil.AR ShaFiniteness ShaFiniteness.Stage.Obj
open HeckeWeil.Ent (Reg Value)

private lemma gap_spec {s : HeckeWeil.Ent.Scale} {K : NF} (P : FullPages s K) {A : Reg s}
    (v : K.Pl) (d : ℝ) (x y : P.G.Cut A) :
    gap ((P.ca A).spec v x d) ((P.ca A).spec v y d) =
      gap (P.spec v d x) (P.spec v d y) := by
  rw [← P.loc_spec, ← P.loc_spec, gap_eq, gap_eq, ← P.loc_inf, P.len_loc, P.len_loc]

private lemma sector_pull {s : HeckeWeil.Ent.Scale} {K : NF} (P : FullPages s K) {A B : Reg s}
    (f : Value B A) (hf : Function.Surjective (P.G.map f)) (v : Sector) (d : ℝ) (x y) :
    (P.ca A).sectorGap v d ((P.G.map f).comap x) ((P.G.map f).comap y) =
      (P.ca B).sectorGap v d x y := by
  unfold CA.sectorGap
  refine congrArg _ (funext fun w => ?_)
  rw [gap_spec, gap_spec, P.spec_comap_of_surjective d (K.wt_pos w) hf,
    P.spec_comap_of_surjective d (K.wt_pos w) hf, ← Hom.gap_map,
    Hom.map_comap_of_surjective (P.spec_surjective_of_surjective d (K.wt_pos w) hf)]


variable {ι : Type} {u : Ultrafilter ι} {k : ι → ℝ} {s : ι → HeckeWeil.Ent.Scale} {K : ι → NF}

public theorem first_surj (P : ∀ i, FullPages (s i) (K i)) {A B : ∀ i, Reg (s i)}
    (M : FirstModel u (fun i => (P i).ca (A i)) k)
    (N : FirstModel u (fun i => (P i).ca (B i)) k)
    (f : ∀ i, Value (B i) (A i))
    (hf : ∀ᶠ i in u, Function.Surjective ((P i).G.map (f i))) :
    ∃ q : M.a.Surj N.a,
      (∀ x, q.push (M.r₁.lim x) = N.r₁.lim (fun i => ((P i).G.map (f i)).map (x i))) ∧
      q.ker = M.r₁.lim (fun i => ((P i).G.map (f i)).ker) := by
  let push' (x : ∀ i, (P i).G.Cut (A i)) :=
    N.r₁.lim fun i => ((P i).G.map (f i)).map (x i)
  let pull' (y : ∀ i, (P i).G.Cut (B i)) :=
    M.r₁.lim fun i => ((P i).G.map (f i)).comap (y i)
  have gp' (x y) : gap (push' x) (N.r₁.lim y) = gap (M.r₁.lim x) (pull' y) :=
    tendsto_nhds_unique ((N.r₁.tendsto_gap ..).congr fun _ => by rw [Hom.gap_map])
      (M.r₁.tendsto_gap ..)
  let push (x) := push' (M.r₁.rep x)
  let pull (y) := pull' (N.r₁.rep y)
  have gp (x y) : gap (push x) y = gap x (pull y) := by
    simpa only [RLim.lim_rep] using gp' (M.r₁.rep x) (N.r₁.rep y)
  have ps (x) : push (M.r₁.lim x) = push' x := by
    apply eq_of_forall_ge_iff
    intro y
    rw [← gap_eq_zero, ← gap_eq_zero, gp]
    unfold pull
    rw [← gp', RLim.lim_rep]
  have pl (y) : pull (N.r₁.lim y) = pull' y := by
    apply eq_of_forall_le_iff
    intro x
    rw [← gap_eq_zero, ← gap_eq_zero, ← gp]
    unfold push
    rw [gp', RLim.lim_rep]
  have spl (y) : push (pull y) = y := by
    obtain ⟨y, rfl⟩ := N.r₁.surj y
    rw [pl]
    dsimp only [pull']
    rw [ps]
    exact N.r₁.lim_congr (hf.mono fun i hi => Hom.map_comap_of_surjective hi _)
  have kpl : pull ⊥ = M.r₁.lim (fun i => ((P i).G.map (f i)).ker) := by
    rw [← N.r₁.lim_bot, pl]
    rfl
  have ps_cost x : N.a.ht (push x) ≤ M.a.ht x := by
    obtain ⟨x, rfl, hx⟩ := M.ht_opt₁ x
    rw [ps]
    refine N.ht_le_of₁ hx (.of_forall fun i => WT.mul_le (M.k_pos i).le ?_)
    rw [(P i).ht_ca, (P i).ht_ca]
    exact (P i).cost_map_le ..
  have pl_cost y : M.a.ht (pull y) ≤ N.a.ht y := by
    obtain ⟨y, rfl, hy⟩ := N.ht_opt₁ y
    rw [pl]
    refine M.ht_le_of₁ hy (.of_forall fun i => WT.mul_le (N.k_pos i).le ?_)
    rw [(P i).ht_ca, (P i).ht_ca]
    exact (P i).cost_comap_le ..
  refine ⟨⟨push, pull, ?_, spl, ?_, ?_, ?_, ?_⟩, ps, kpl⟩
  · intro x y
    rw [← gap_eq_zero, gp, gap_eq_zero]
  · intro x
    obtain ⟨x, rfl⟩ := M.r₁.surj x
    rw [ps, kpl]
    unfold push'
    rw [pl, ← RLim.lim_sup]
    refine M.r₁.lim_congr (.of_forall fun i => ?_)
    rw [Hom.comap_map, sup_comm]
  · intro y z
    rw [← gp, spl]
  · intro y
    exact (pl_cost y).antisymm (by simpa only [spl] using ps_cost (pull y))
  · intro v d y z
    obtain ⟨y, rfl⟩ := N.r₁.surj y
    obtain ⟨z, rfl⟩ := N.r₁.surj z
    rw [pl, pl]
    exact tendsto_nhds_unique ((M.tendsto_gap₁ ..).congr' (hf.mono fun i hi =>
      by rw [sector_pull _ _ hi])) (N.tendsto_gap₁ ..)

end OAI.NumberTheory.BSD.C04
