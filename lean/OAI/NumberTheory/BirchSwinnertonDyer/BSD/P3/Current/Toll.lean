module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Read
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Level.CycloTower
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plateau
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Estimates
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Level.CycloBound
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Rx.Basic

/-!
# Price of separating colors

We use one toll (a pin with a given p-window component) guarding a
single color against *all* other colors; the p part grows at most
linearly in the cyclotomic level, with coefficient the thickness bound.
-/

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Current
open P2 SharedCat Filter
open scoped Cut
variable {p : Nat.Primes} {E : Cut Seam} {K : Level}
open scoped Classical

/-- One color of a seam. -/
public def shard (E : Cut Seam) (K : Level) (i : K.G) : Cut Seam :=
  ⟨E.val.color K i,Seam.color_nonneg E.property K i⟩

public lemma shard_apply (i : K.G) (x) :
    (shard E K i).val x = if K.res x.g = i then E.val x else 0 := Seam.color_apply ..

public lemma compact_shard (hE : E.val.Compact) (i : K.G) : (shard E K i).val.Compact :=
  Seam.compact_color hE ..

public lemma shard_le (i : K.G) : shard E K i ≤ E := by
  intro x
  rw [shard_apply]
  split
  · exact le_rfl
  · exact E.property x

public lemma sum_shard [Fintype K.G] :
    ∑ i : K.G, shard E K i = E := by
  apply Subtype.ext
  ext x
  let f : Cut Seam →+ ℝ := ⟨⟨fun a => a.val x,rfl⟩,fun _ _ => rfl⟩
  change f _ = _
  rw [map_sum]
  change ∑ i : K.G, (shard E K i).val x = _
  simp [shard_apply]

/-- Complement. -/
public def rest (E : Cut Seam) (K : Level) (i : K.G) : Cut Seam :=
  ⟨E.val - (shard E K i).val, sub_nonneg.mpr (shard_le _)⟩

public lemma add_rest (i : K.G) :
    shard E K i + rest E K i = E := Subtype.ext (add_sub_cancel ..)

private lemma apart_color (i : K.G) :
    apart (shard E K i).val (rest E K i).val := by
  intro x
  change _ ∨ E.val x - (shard E K i).val x = 0
  rw [shard_apply]; split <;> simp

private abbrev rx (E : Cut Seam) : Rx := Rx.ofSeam (rev E.val).toProfile

private def toll (E : Cut Seam) (K : Level) (i : K.G) :=
  leastGuard K (rx (shard E K i)) (rx (rest E K i))

private lemma guards (hE : E.val.Compact) (hl : E.val.AtLevel K) (i : K.G) :
    Guards (rx (shard E K i)) (rx (rest E K i)) (toll E K i) := by
  let F := revCut (shard E K i)
  let G := revCut (rest E K i)
  have hF := compact_shard hE i
  have l : (shard E K i).val.AtLevel K := Seam.color_atLevel hl le_rfl
  refine FiniteCosts.guards
    (finiteCosts_gap zero_lt_one F.property G.property hF.transpose
      (hE.sub hF).transpose ?_)
    ((Rx.atLevel_ofSeam ..).mpr l.transpose)
    ((Rx.atLevel_ofSeam ..).mpr (hl.sub l).transpose)
  intro x y hx hy he
  exfalso
  change 0 < (rev (shard E K i).val) x at hx
  rw [Seam.toProfile_rev, Profile.transpose_apply,shard_apply] at hx
  split at hx
  swap; · simp at hx
  rename_i h
  change 0 < (rev (E.val - (shard E K i).val)) y at hy
  rw [Seam.toProfile_rev,Profile.transpose_apply,Seam.toProfile_sub,Profile.sub_apply,
    shard_apply,_root_.ite_eq_left] at hy
  · simp at hy
  simpa [he] using h

private lemma bound_toll {m : ℕ} {b U : ℝ} (hb : 0 ≤ b) (hu : 0 ≤ U)
    (he : ∀ x, E.val x ≤ b)
    (hm : ∀ x, 0 < (rev E.val) x → |x.t| < m * Real.log p.val / 2)
    (hw : ∀ w : FPlace K, w.p = p → ∀ r, U ≤ r → FPlace.upper ℚ w r = ⊥)
    (i : K.G) (z : AbsPlace) (hz : z.base = .finite (ratPlace p)) :
    toll E K i (.inl z) ≤ b * (m + U) * Real.log p.val := by
  have hp : 0 < Real.log p.val := Phase.period_pos p
  have hzl : (z.res K).below ℚ = _ := (z.below K).trans hz
  have hl : (toll E K i).AtLevel K := leastGuard_level ..
  rw [← hl.down_res z]
  cases hr : z.res K with
  | infinite => simp [hr,Place.below_infinite] at hzl
  | finite v =>
    rw [hr,Place.below_finite,FPlace.below_rat] at hzl
    have hv : v.p = p := Place.finite.inj hzl
    let F := revCut (shard E K i)
    let G := revCut (rest E K i)
    have ha : apart F.val G.val := Seam.apart_rev (apart_color _)
    have ef : F.val.toProfile + G.val.toProfile = (rev E.val).toProfile :=
      congrArg Seam.toProfile ((map_add rev _ _).symm.trans
        (congrArg (fun c : Cut Seam => rev c.val) (add_rest _)))
    rw [show Real.log p.val = Guard.period v by rw [Guard.period,hv]]
    have pos : 0 < Guard.period v := by rw [Guard.period,hv]; exact hp
    refine leastGuard_le (by positivity) (cost_fin_upper
      (p := F.val) (q := G.val) ?_ hu hb ?_ ?_ ?_)
    · apply le_antisymm _ (le_inf F.property G.property)
      intro x
      rcases ha x with h|h
      · exact (min_le_left ..).trans_eq h
      · exact (min_le_right ..).trans_eq h
    · intro x
      rw [ef,Seam.toProfile_rev,Profile.transpose_apply,mul_inv_cancel_left₀ x.R_pos.ne']
      apply he
    · rw [ef]
      intro x y hx hy
      rw [Guard.period,hv]
      linarith [(abs_lt.mp (hm x hx)).1,(abs_lt.mp (hm y hy)).2]
    · intro x y hx hy ht u hur
      by_contra! ne
      rw [hw v hv _ ne.le] at hur
      have hg : x.g = y.g := inv_mul_eq_one.mp (Subgroup.mem_bot.mp hur)
      have e : x = y := by ext : 1 <;> assumption
      subst y
      exact hx.ne' ((ha _).resolve_right hy.ne')

private lemma common_guard (hE : E.val.Compact) (hl : E.val.AtLevel K) (s : NNReal)
    (h : ∀ (i : K.G) (z : AbsPlace), z.base = .finite (ratPlace p) →
      toll E K i (.inl z) ≤ s * Real.log p.val) :
    ∃ v : Pole, 0 ≤ v ∧ apart (Pole.window p 1) v ∧
      ∀ i, Guards (rx (shard E K i)) (rx (rest E K i)) (Pole.window p s + v) := by
  let u := Pole.window p s
  let a i := (toll E K i - u) ⊔ 0
  refine ⟨∑ i, a i,Finset.sum_nonneg (fun _ _ => le_sup_right),?_,fun i => ?_⟩
  · rintro (z | z)
    · rw [Pole.window_inl]
      split
      · next hz =>
          right
          rw [Pole.sum_apply]
          refine Finset.sum_eq_zero fun i _ => ?_
          change max (toll E K i (.inl z) - Pole.window p _ (.inl z)) 0 = 0
          rw [Pole.window_inl,_root_.ite_eq_left hz,max_eq_right (sub_nonpos.mpr (h i z hz))]
      · left; rfl
    · left; rw [Pole.window_inr]
  refine (guards hE hl i).mono ?_ ?_
  · rw [← sub_le_iff_le_add']
    refine le_trans ?_ (Finset.single_le_sum (fun _ _ => le_sup_right) (Finset.mem_univ i))
    exact le_sup_left
  · intro x
    have hz (j) : toll E K j (.inr x) = 0 := leastGuard_pin ..
    simp [a,u,hz]

variable {I : Type} {x y : I}

section
variable (P : Type*) [AddCommGroup P] [Lattice P] [Apart P] [IsOrderedAddMonoid P] [HasOrdinary P]

/-- A guard common to all colors. -/
@[expose] public def Toll (p : Nat.Primes) (x y : I) (E : Cut Seam) (K : Level) (s : NNReal) : Prop :=
  ∃ u : Cut P, apart (windowPole P p 1).val u.val ∧
    ∀ i, FrameRule (seamCut x y (shard E K i)) (seamCut x y (rest E K i))
      (window p x s + unaryCut x u)

variable [Mass P ℝ] [Controls P] [RefinesPole P]

private lemma toll_of (hxy : x ≠ y) (hE : E.val.Compact) (hl : E.val.AtLevel K) (s : NNReal)
    (h : ∀ (i : K.G) (z : AbsPlace), z.base = .finite (ratPlace p) →
      toll E K i (.inl z) ≤ s * Real.log p.val) :
    Toll P p x y E K s := by
  obtain ⟨v,hv,ha,hg⟩ := common_guard hE hl s h
  let u : Cut P := ⟨ordinary P v, map_nonneg _ hv⟩
  refine ⟨u, RefinesPole.apart_ordinary ha, fun i => ?_⟩
  have he : window p x s + unaryCut (S := Seam) x u = unaryCut x (windowPole P p s + u) :=
    Subtype.ext (map_add (Twist.unaryHom x) _ _).symm
  have hs := compact_shard hE i
  rw [he, ← seamCut_rev y x (shard ..), ← seamCut_rev y x (rest ..)]
  exact .costEdges hxy.symm hs.transpose (hE.sub hs).transpose
    (Seam.apart_rev (apart_color _)) ⟨_,map_add _ _ _,hg i⟩

public theorem toll_cyclo (p : Nat.Primes) (hxy : x ≠ y) (hE : E.val.Compact)
    {b : ℝ} (hb : 0 ≤ b) (he : ∀ t, E.val t ≤ b) :
    ∀ᶠ K : Level in atTop, ∃ (M : ℝ) (s : ℕ → NNReal), (∀ n, s n = (b * n + M : ℝ)) ∧
      ∀ n, Toll P p x y E (K.cycloTower p n) (s n) := by
  filter_upwards [E.val.eventually_atLevel] with K hK
  obtain ⟨D,hD⟩ := hE.transpose
  have hp : 0 < Real.log p.val := Phase.period_pos p
  obtain ⟨m,hm⟩ := exists_nat_gt (2*D / Real.log p.val)
  rw [div_lt_iff₀ hp] at hm
  obtain ⟨C,hC⟩ := K.upper_cycloTower_bound p
  have hc : 0 ≤ max C 0 := le_max_right ..
  refine ⟨b * (m + max C 0), fun n => ⟨b * (m + (n + max C 0)), by positivity⟩,
    fun n => by change b * _ = _; ring, fun n => ?_⟩
  refine toll_of P hxy hE (hK.mono (K.le_cycloTower ..)) _
    (bound_toll hb (by positivity) he ?_ ?_)
  · exact fun t ht => lt_of_le_of_lt (hD t ht.ne') (by linarith)
  · exact fun w hw r hr => hC n w hw r
      ((add_le_add le_rfl (le_max_left ..)).trans hr)

end
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Current
