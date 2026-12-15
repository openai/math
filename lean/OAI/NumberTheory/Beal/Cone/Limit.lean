module
public import OAI.NumberTheory.Beal.Cone.Back
import OAI.NumberTheory.Beal.Cone.Convexity
import OAI.NumberTheory.Beal.Cone.Slide

public section
noncomputable section

namespace OAI.NumberTheory.Beal.Cone.Proof
open Body OAI.NumberTheory.ExtendedRiemannHypothesis OAI.NumberTheory.Transcendence.Tensor
open scoped Classical

open Filter Topology
variable {L : PriceModel} {X Y : Type} [Finite X] [Nonempty X]
variable {b c : Body L X}

/-- The corrected stage is convex and bounded above on the positive ray,
so it is antitone. -/
private theorem stage_anti (R : Rows X) (b : Body L X) : Antitone (stage b R) := by
  have hc : ConvexOn ℝ Set.univ (stage b R) :=
    b.stage_convex_of_slide R (fun h ht _ _ _ => slide_ord h ht)
  obtain ⟨d,hd⟩ := exists_frame (sep_tap 0) b
  refine antitone_of_convex_bdd hc ⟨d, ?_⟩
  change ∀ᶠ r in atTop, stage b R r ≤ d
  filter_upwards [eventually_ge_atTop 0] with r hr
  rw [stage, ← ord_std L R hr, sub_le_iff_le_add']
  exact hd.stage R r

/-- Rear formula with actual limit in every presentation. -/
theorem tendsto_cost (R : Rows X) (hb : b.Sep) :
    Tendsto (stage b R) atTop (𝓝 (b.cost R.env)) := by
  obtain ⟨d,hd⟩ := exists_frame hb (tap L 0 id)
  have ha := stage_anti R b
  have hbd : BddBelow (Set.range (stage b R)) := by
    refine ⟨-d, ?_⟩
    rintro _ ⟨r,rfl⟩
    refine le_trans ?_ (ha (le_max_left r 0))
    rw [stage, ← ord_std L R (le_max_right r 0), neg_le_sub_iff_le_add]
    exact hd.stage R _
  have h := tendsto_atTop_ciInf ha hbd
  have he : R.env.IsIso R.env.rows.env (.refl X) := by
    rw [Env.rows_env]; exact fun _ _ _ => Iff.rfl
  have k : stage b R =ᶠ[atTop] stage b R.env.rows := by
    filter_upwards [eventually_ge_atTop 0] with r hr
    simpa using stage_iso he b hr
  have eq : b.cost R.env = ⨅ r, stage b R r := (h.congr' k).limUnder_eq
  rwa [eq]

theorem cost_le_stage (R : Rows X) (hb : b.Sep) (r : ℝ) :
    b.cost R.env ≤ stage b R r :=
  le_of_tendsto (tendsto_cost R hb) ((eventually_ge_atTop r).mono (fun _ h => stage_anti R b h))

theorem cost_iso [Finite Y] [Nonempty Y]
    {A : Env X} {B : Env Y} {e : X ≃ Y} {b : Body L Y} (he : A.IsIso B e) (hb : b.Sep) :
    (b.comap e).cost A = b.cost B := by
  obtain ⟨R,rfl⟩ := A.rows_exists
  obtain ⟨R',rfl⟩ := B.rows_exists
  refine tendsto_nhds_unique_of_eventuallyEq (tendsto_cost R (hb.comap e.injective))
    (tendsto_cost R' hb) ?_
  exact (eventually_ge_atTop 0).mono (fun _ => stage_iso he b)

theorem tendsto_delta (R : Rows X) (hb : b.Sep) (hc : c.Sep) :
    Tendsto (fun r => (b.backed R r).ord - (c.backed R r).ord)
      atTop (𝓝 (b.cost R.env - c.cost R.env)) := by
  simpa only [stage, sub_sub_sub_cancel_right] using (tendsto_cost R hb).sub (tendsto_cost R hc)

theorem cost_mono (A : Env X) (hb : b.Sep) (hc : c.Sep) (h : b ≤ c) :
    b.cost A ≤ c.cost A := by
  obtain ⟨R,rfl⟩ := A.rows_exists
  exact le_of_tendsto_of_tendsto' (tendsto_cost R hb) (tendsto_cost R hc) fun r =>
    sub_le_sub_right (ord_mono (sep_backed ..) (add_le_add h le_rfl)) _

theorem cost_slide {t : ℝ} {b₀ b₁ bm : Body L X}
    (A : Env X) (h : Slide t b₀ b₁ bm) (ht : t ∈ Set.Icc 0 1)
    (h₀ : b₀.Sep) (h₁ : b₁.Sep) (hm : bm.Sep) :
    bm.cost A ≤ (1-t) * b₀.cost A + t * b₁.cost A := by
  obtain ⟨R,rfl⟩ := A.rows_exists
  refine le_of_tendsto_of_tendsto' (tendsto_cost R hm)
    (((tendsto_cost R h₀).const_mul _).add ((tendsto_cost R h₁).const_mul _)) (fun r => ?_)
  simp only [stage, backed]
  linear_combination slide_ord (h.add (.refl (view L (R.backs r)))) ht

theorem cost_taps (L : PriceModel) (R : Rows X) {S : Finset Plane} (hs : S.Nonempty) :
    (taps L S id).cost R.env = ∑ i, (R.tag i).w S * Real.log (Nat.card (R.α i)) := by
  apply tendsto_nhds_unique (tendsto_cost R (sep_taps hs))
  have h := tendsto_finsetSum Finset.univ (fun i _ =>
    (width_tail_sub (R.tag i) hs (Finset.singleton_nonempty 0)).mul_const
      (Real.log (Nat.card (R.α i))))
  simp only [Sector.w_singleton,Sector.dot_zero,sub_zero] at h
  refine h.congr' ?_
  filter_upwards [eventually_ge_atTop 0] with r hr
  rw [stage,ord_backed_taps, ← ord_std L R hr, ← taps_singleton,ord_backed_taps]
  simp only [sub_mul,Finset.sum_sub_distrib]

theorem cost_atom (L : PriceModel) (X : Type) [Finite X] [Nonempty X] (I : Sector)
    {S : Finset Plane} (hs : S.Nonempty) :
    (taps L S id).cost (.atom I X) = I.w S * Real.log (Nat.card X) := by
  rw [← Rows.env_atom,cost_taps L _ hs]
  simp [Rows.atom]
  convert one_mul _ using 2
  exact_mod_cast Fintype.card_unique (α := Unit)

private theorem cost_tap (L : PriceModel) (R : Rows X) (a : Plane) :
    (tap L a id).cost R.env = R.drift a := by
  simpa [Rows.drift] using cost_taps L R (Finset.singleton_nonempty a)

theorem cost_tap_zero (L : PriceModel) (A : Env X) :
    (tap L 0 id).cost A = 0 := by
  obtain ⟨R,rfl⟩ := A.rows_exists
  simp [cost_tap, Rows.drift]

theorem drift (L : PriceModel) (R : Rows X) (a : Plane) :
    R.env.drift a = R.drift a := by
  rw [Env.drift, ← cost_tap L, Env.rows_env, cost_tap]

omit [Finite X] [Nonempty X] in
theorem drift_mix (A : Env X) (s t : ℝ) (a p : Plane) :
    A.drift (s • a + t • p) = s * A.drift a + t * A.drift p := by
  simp only [Env.drift,Rows.drift,Sector.dot_add,Sector.dot_smul,add_mul,mul_assoc,
    Finset.sum_add_distrib,Finset.mul_sum]

/-! ### Translation -/

private theorem cost_shift_le (R : Rows X) (hb : b.Sep) (a : Plane) :
    (b.shift a).cost R.env ≤ b.cost R.env + R.drift a := by
  let F (x : ℝ) := (b.shift (x • a)).cost R.env
  have hc : ConvexOn ℝ Set.univ F := by
    refine ⟨convex_univ, ?_⟩
    intro x _ y _ s t hs ht e
    have : s = 1-t := by linarith
    subst s
    simp only [smul_eq_mul,F,add_smul,mul_smul]
    exact cost_slide _ ((Slide.refl b).shift _ _) ⟨ht,by linarith⟩
      (hb.shift _) (hb.shift _) (hb.shift _)
  have hc' : ConvexOn ℝ Set.univ (fun x => F x - x * R.drift a) := by
    refine ⟨convex_univ, ?_⟩
    intro x hx y hy s t hs ht e
    refine (sub_le_sub_right (hc.2 hx hy hs ht e) _).trans_eq ?_
    simp only [smul_eq_mul]; ring
  obtain ⟨d,hd⟩ := exists_frame (sep_tap 0) b
  have hbound (x : ℝ) : F x - x * R.drift a ≤ d := by
    have h := frame_shift hd (x • a)
    rw [shift_tap,zero_add] at h
    have e : (tap L (x • a) id).cost R.env = x * R.drift a := by
      simp only [cost_tap,Rows.drift,Sector.dot_smul,mul_assoc,Finset.mul_sum]
    rw [← e]
    exact le_of_tendsto (tendsto_delta R (hb.shift _) (sep_tap _))
      (.of_forall fun r => sub_le_iff_le_add'.mpr (h.stage R r))
  have ha := antitone_of_convex_bdd hc' ⟨d,show ∀ᶠ x in atTop, F x - x * R.drift a ≤ d from
    .of_forall hbound⟩ zero_le_one
  simpa [F, sub_le_iff_le_add] using ha

theorem cost_shift (A : Env X) (hb : b.Sep) (a : Plane) :
    (b.shift a).cost A = b.cost A + A.drift a := by
  obtain ⟨R,rfl⟩ := A.rows_exists
  rw [drift L]
  refine le_antisymm (cost_shift_le R hb a) ?_
  have h := cost_shift_le R (hb.shift a) (-a)
  have hn : R.drift (-a) = -R.drift a := by simp [Rows.drift,Sector.dot_neg]
  simpa [hn, ← sub_eq_add_neg, le_sub_iff_add_le] using h

/-! ### Products -/

theorem cost_prod [Finite Y] [Nonempty Y] {c : Body L Y}
    (A : Env X) (B : Env Y) (hb : b.Sep) (hc : c.Sep) :
    (b.comap Prod.fst + c.comap Prod.snd).cost (A.prod B) = b.cost A + c.cost B := by
  obtain ⟨R,rfl⟩ := A.rows_exists
  obtain ⟨S,rfl⟩ := B.rows_exists
  rw [← Rows.env_prod]
  refine tendsto_nhds_unique (tendsto_cost _ (hb.prod hc))
    (((tendsto_cost R hb).add (tendsto_cost S hc)).congr ?_)
  intro r
  have he : (b.comap Prod.fst + c.comap Prod.snd).backed (R.prod S) r =
      (b.backed R r).comap Prod.fst + (c.backed S r).comap Prod.snd := by
    rw [backed,backed,backed,comap_add,comap_add,add_add_add_comm (b.comap Prod.fst),
      back_sum,back_sum,back_sum]
    simp only [comap_sum,comap_taps]
    apply congrArg
    exact Fintype.sum_sum_type (α₁ := R.ι) (α₂ := S.ι) _
  have hbase : (R.prod S).base = R.base + S.base := by
    exact Fintype.sum_sum_type (α₁ := R.ι) (α₂ := S.ι) _
  rw [stage,stage,stage,he,ord_prod (sep_backed ..) (sep_backed ..),
    hbase,mul_add,add_sub_add_comm]

theorem backed_pi {ι : Type} [Fintype ι] {X : ι → Type} [∀ i, Finite (X i)]
    (R : ∀ i, Rows (X i)) (b : ∀ i, Body L (X i)) (r : ℝ) :
    (∑ i, (b i).comap (fun x : ∀ i, X i => x i)).backed (Rows.pi R) r =
      ∑ i, ((b i).backed (R i) r).comap (fun x => x i) := by
  simp only [backed,comap_add,Finset.sum_add_distrib,back_sum,comap_sum,comap_taps]
  apply congrArg
  exact Fintype.sum_sigma (α := fun i => (R i).ι) _

theorem cost_pi {ι : Type} [Fintype ι] {X : ι → Type}
    [∀ i, Finite (X i)] [∀ i, Nonempty (X i)] {b : ∀ i, Body L (X i)}
    (A : ∀ i, Env (X i)) (hb : ∀ i, (b i).Sep) :
    (∑ i, (b i).comap (fun x : ∀ i, X i => x i)).cost (.pi A)
      = ∑ i, (b i).cost (A i) := by
  let R i := (A i).rows
  rw [show A = fun i => (R i).env from funext fun i => (A i).rows_env.symm, ← Rows.env_pi]
  refine tendsto_nhds_unique (tendsto_cost _ (sep_pi hb))
    ((tendsto_finsetSum Finset.univ (fun i _ => tendsto_cost (R i) (hb i))).congr ?_)
  intro r
  have hbase : (Rows.pi R).base = ∑ i, (R i).base := by
    exact Fintype.sum_sigma (α := fun i => (R i).ι) _
  simp only [stage,backed_pi,ord_pi (fun i => (b i).sep_backed (R i) r),Finset.sum_sub_distrib,
    hbase,Finset.mul_sum]

end OAI.NumberTheory.Beal.Cone.Proof
