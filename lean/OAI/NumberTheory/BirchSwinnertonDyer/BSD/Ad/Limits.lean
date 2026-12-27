module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Cap.Diagram

/-! Thermal long and short switch cost limits. The incremental inequality. -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad

open Flat H H.Row _root_.Filter Filter Topology
open scoped Classical


open Cap Long Fan

theorem Place.Rated.dim_top {p : Place} {A : Slot} [Live A] (ha : p.Rated A)
    (h : 0 < p.rate A) : Tendsto A.dim p.u atTop := by
  suffices hl : Tendsto (fun i => Real.log (A.dim i)) p.u atTop by
    apply (Real.tendsto_exp_atTop.comp hl).congr
    intro i
    exact Real.exp_log (A.dim_pos i)
  apply tendsto_atTop.2
  intro b
  have h := ((p.tendsto.pow 2).mul_const b).eventually_lt ha.tendsto (by simpa)
  filter_upwards [h] with i hi
  exact le_of_lt (lt_of_mul_lt_mul_left hi (sq_nonneg _))

private theorem card_dim (A : Slot) (i) :
    (Nat.card (A i) : ℝ) = A.dim i := by
  simp [Shape.dim,Shape.card,Nat.card_eq_fintype_card]

namespace Cap

variable (a : Ambient) (A : Slot) (F G : Fan)

/-- Cloud including base tap of probe. -/
def pad (x lam : ℝ) :=
  insert (point 0 lam x) (insert 0 (F.edge 0 lam ∪ G.edge 0 lam))

def span (x lam : ℝ) :=
  (insert x (insert 0 (F.taps ∪ G.taps))).sup' (Finset.insert_nonempty ..)
    (fun t => |lam * t|)

theorem tags_sub (I : Type) [Finite I] (x lam) :
    (F.rack I lam).tags (G.rack I lam) ⊆ pad F G x lam :=
  Rack.tags_sub (by simp [pad])
    ((F.broadcast I lam).on.mono (by intro p hp; simp [pad,hp]))
    ((G.broadcast I lam).on.mono (by intro p hp; simp [pad,hp]))

theorem span_nonneg (x lam) : 0 ≤ span F G x lam :=
  le_trans (abs_nonneg (lam*x)) (Finset.le_sup' (fun t => |lam*t|) (Finset.mem_insert_self ..))

theorem pad_thin (x lam) : Long.Thin (span F G x lam) (pad F G x lam) := by
  have e : pad F G x lam =
      (insert x (insert 0 (F.taps ∪ G.taps))).image (point 0 lam) := by
    simp [pad,edge,point,Finset.image_union]
  rw [e]
  intro p hp
  obtain ⟨t,ht,rfl⟩ := Finset.mem_image.mp hp
  exact ⟨_,Finset.le_sup' (fun t => |lam*t|) ht,rfl⟩

theorem span_small (x) :
    Tendsto (fun i => span F G x (a.lam i)) a.u (𝓝 0) := by
  have h (t) : Tendsto (fun i => |a.lam i * t|) a.u (𝓝 0) := by
    simpa using (a.tendsto.mul_const t).abs
  unfold span
  simpa using Tendsto.finset_sup'_nhds_apply
    (Finset.insert_nonempty x (insert 0 (F.taps ∪ G.taps))) (fun t _ => h t)

theorem short_upper (i x) {s} (hs : 0 < s) (c) [Live A] :
    F.short G (A i) (a.P i) x s 0 c ≤
      pool s (F.quote (wire x) s (a.lam i) (A.dim i))
        (G.quote (wire x) s (a.lam i) (A.dim i) + c)
      + (2 * span F G x (a.lam i) + a.lam i) := by
  have hp := (a.fits i).sharp
  have hw : point 0 (a.lam i) x ∈ pad F G x (a.lam i) := Finset.mem_insert_self ..
  have hu := F.short_upper G (A i) hp x s 0 c
  have hl := Swap.slope_probe hp hw (span_nonneg ..) (pad_thin _ _ _ _) hs
  have hsub := tags_sub F G (A i) x (a.lam i)
  rw [add_zero,card_dim] at hu
  rw [← WithBot.coe_le_coe,WithBot.coe_add,← pool_coe hs]
  apply hu.trans
  apply lseTwo_slack hs (add_nonneg (mul_nonneg (by norm_num) (span_nonneg ..))
    (a.pos i).le)
  refine le_trans ?_ hl
  unfold Price.slope
  exact max_le_max le_rfl (add_le_add
    ((a.P i).width_mono (Finset.insert_subset_insert _ hsub)) le_rfl)

/-- Short limiting cost c-switch. -/
def S (x s c : ℝ) :=
  (a.ζ (fun i => F.short G (A i) (a.P i) x s 0 c)).std

/-- Long limiting cost c-switch = thermal call curve. -/
def call (c : ℝ) :=
  (a.ζ (fun i => F.long G (A i) (a.P i) 0 c)).std

variable {A} [Live A] (ha : a.Rated A) {s : ℝ}
include ha

theorem short_stat (x) (hs : 0 < s) (c) :
    Tendsto (fun i => F.short G (A i) (a.P i) x s 0 c) a.u
        (𝓝 (S a A F G x s c)) ∧
    F.sep (wire x) (a.rate A) / (2*s) ≤ S a A F G x s c ∧
    G.sep (wire x) (a.rate A) / (2*s) + c ≤ S a A F G x s c ∧
    S a A F G x s c ≤ pool s (F.sep (wire x) (a.rate A) / (2*s))
      (G.sep (wire x) (a.rate A) / (2*s) + c) := by
  have lo := F.quote_limit (wire x) ha hs
  have ro := (G.quote_limit (wire x) ha hs).add_const c
  have hi := (pool_tendsto s lo ro).add (((span_small a F G x).const_mul 2).add a.tendsto)
  rw [mul_zero,add_zero,add_zero] at hi
  have hl i := F.short_left G (A i) (a.fits i).sharp x s 0 c
  have hr i := F.short_right G (A i) (a.fits i).sharp x s 0 c
  simp_rw [add_zero,card_dim] at hl
  simp_rw [card_dim] at hr
  have hu i := short_upper a A F G i x hs c
  have t := (Place.Z.finite_of_bounds
    ((a.ζ_cash.mpr lo).symm.trans_le (a.ζ_mono (Eventually.of_forall hl)))
    ((a.ζ_mono (Eventually.of_forall hu)).trans_eq (a.ζ_cash.mpr hi))).tendsto
  exact ⟨t,le_of_tendsto_of_tendsto' lo t hl,le_of_tendsto_of_tendsto' ro t hr,
    le_of_tendsto_of_tendsto' t hi hu⟩

theorem call_limit (c) :
    Tendsto (fun i => F.long G (A i) (a.P i) 0 c) a.u
      (𝓝 (call a A F G c)) :=
  (Place.Z.finite_of_bounds
    (a.ζ_mono (Eventually.of_forall (fun i =>
      F.long_left G (A i) (a.fits i).sharp 0 c)))
    ((a.ζ_mono (Eventually.of_forall (fun i =>
      F.long_le G (A i) (a.fits i).sharp 0 1 0 c))).trans_eq
      (a.ζ_cash.mpr (short_stat a F G ha 0 one_pos c).1))).tendsto

theorem call_nonneg (c) : 0 ≤ call a A F G c :=
  ge_of_tendsto' (call_limit a F G ha c) (fun i => F.long_left G (A i) (a.fits i).sharp 0 c)

theorem le_call (c) : c ≤ call a A F G c :=
  ge_of_tendsto' (call_limit a F G ha c) (fun i => F.long_right G (A i) (a.fits i).sharp 0 c)

theorem call_comm (c) :
    call a A F G c = call a A G F (-c) + c := by
  refine tendsto_nhds_unique_of_eventuallyEq (call_limit a F G ha c)
    ((call_limit a G F ha (-c)).add_const c) ?_
  filter_upwards with i
  rw [← G.long_add F (A i) (a.fits i).sharp,zero_add,neg_add_cancel,
    F.long_comm G (A i) (a.fits i).sharp]

theorem call_mono : Monotone (call a A F G) :=
  fun _ _ h => le_of_tendsto_of_tendsto' (call_limit a F G ha _) (call_limit a F G ha _)
    (fun i => F.long_mono G (A i) (a.fits i).sharp le_rfl h)

theorem continuous_call : Continuous (call a A F G) := by
  apply LipschitzWith.continuous (K:=1)
  apply LipschitzWith.of_dist_le_mul
  intro x y
  rw [NNReal.coe_one,one_mul,Real.dist_eq,Real.dist_eq]
  wlog h : x ≤ y generalizing x y
  · rw [abs_sub_comm,abs_sub_comm x]
    exact this _ _ (le_of_not_ge h)
  rw [abs_of_nonpos (sub_nonpos.mpr (call_mono a F G ha h)),
    abs_of_nonpos (sub_nonpos.mpr h),call_comm a F G ha x,call_comm a F G ha y]
  linarith [call_mono a G F ha (neg_le_neg h)]

theorem S_anti (x c) (hs : 0 < s) {t} (ht : s ≤ t) :
    S a A F G x t c ≤ S a A F G x s c :=
  le_of_tendsto_of_tendsto' (short_stat a F G ha x (hs.trans_le ht) c).1
    (short_stat a F G ha x hs c).1
    (fun _ => short_antitone _ _ _ _ _ _ _ ht)

variable (A)

omit ha in
private theorem step (x c : ℝ) {h} (hh : 0 ≤ h)
    (i) (M : Type) [Fintype M] [Nonempty M] :
    let W := wire x
    let r := Nat.card M / (A.dim i)
    W.long G (A i) (a.P i) 0 c + h +
      r * (W.short G (A i) (a.P i) x 1 0 (c+h) - tariff (a.lam i) 1 * Real.log r) ≤
    (1+r)*(pool 1 (W.short G (A i) (a.P i) x 1 0 c + h) 0
      - tariff (a.lam i) 1 * Real.log (1+r)) +
    W.long G (A i) (a.P i) 0 (c+h) +
    (1+r+1)*(6*span W G x (a.lam i) + 4*a.lam i) := by
  intro W
  have hp := (a.fits i).sharp
  have on : (W.bundle G (A i) (a.lam i)).On (pad W G x (a.lam i)) :=
    (Rack.sumOn _ _).mono (tags_sub ..)
  have hw : coord 0 (a.lam i * x) ∈ pad W G x (a.lam i) := Finset.mem_insert_self ..
  have thin := pad_thin W G x (a.lam i)
  have hr := span_nonneg W G x (a.lam i)
  have branch : Branch _ _ _ := Branch.of_inherits a.triv a.realizes (denseRange_isAlgClosed _)
    (a.fits i).inherits hr thin
  have b := Swap.bound hp hw hr thin on branch one_pos M
    (W.both_gets G _ (a.pos i) (show 0 ≤ 0+h by simpa) le_rfl)
    (W.first_gets G _ _ _ (c+h)) (W.full_both ..) (W.full_both ..) (W.full_first ..)
  dsimp only at b
  rw [W.first_short G _ hp,W.first_long G _ hp,W.quote_self zero_le_one,add_zero,add_zero,
    card_dim] at b
  rw [← W.long_add G _ hp, ← W.short_add]
  exact b

variable {A}

private theorem exists_ratios (hr : 0 < a.rate A) {r : ℝ} (hr' : 0 < r) :
    ∃ n : ℕ → ℕ, (∀ i, 0 < n i) ∧ Tendsto (fun i => n i / (A.dim i)) a.u (𝓝 r) := by
  refine ⟨fun i => ⌈r * A.dim i⌉₊,fun i => Nat.ceil_pos.mpr (mul_pos hr' (A.dim_pos i)), ?_⟩
  have top := ha.dim_top hr
  have hi := (top.const_div_atTop 1).const_add r
  rw [add_zero] at hi
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hi ?_ ?_
  · intro i
    exact (le_div_iff₀ (A.dim_pos i)).mpr (Nat.le_ceil _)
  · intro i
    rw [div_le_iff₀ (A.dim_pos i), add_mul,div_mul_cancel₀ _ (A.dim_pos i).ne']
    exact (Nat.ceil_lt_add_one (mul_nonneg hr'.le (A.dim_pos i).le)).le

theorem increment (hr : 0 < a.rate A) (x c : ℝ) {h} (hh : 0 ≤ h) :
    call a A (wire x) G c + h - call a A (wire x) G (c+h) ≤
    Real.exp h * Real.exp (S a A (wire x) G x 1 c) -
      Real.exp (S a A (wire x) G x 1 (c+h)) := by
  let W := wire x
  let f := S a A W G x 1
  let r := Real.exp (f (c+h))
  have rp : 0 < r := Real.exp_pos _
  obtain ⟨n,hn,rat⟩ := exists_ratios a ha hr rp
  have l c := call_limit a W G ha c
  have s c := (short_stat a W G ha x one_pos c).1
  have t : Tendsto (fun i => tariff (a.lam i) 1) a.u (𝓝 1) := by
    simpa [tariff] using (a.tendsto.div_const 2).const_add (1:ℝ)
  have err := ((span_small a W G x).const_mul 6).add (a.tendsto.const_mul 4)
  have one := rat.const_add 1
  have z : 0 < 1+r := by positivity
  have e := le_of_tendsto_of_tendsto'
    (((l c).add_const h).add (rat.mul ((s (c+h)).sub (t.mul (rat.log rp.ne')))))
    (((one.mul ((pool_tendsto 1 ((s c).add_const h)
      (tendsto_const_nhds (x:=0))).sub (t.mul (one.log z.ne')))).add (l (c+h))).add
        ((one.add_const 1).mul err)) (fun i => by
      have : NeZero (n i) := ⟨(hn i).ne'⟩
      have b := step a A G x c hh i (Fin (n i))
      rw [Nat.card_fin] at b
      exact b)
  rw [one_mul,show Real.log r = S a A W G x 1 (c+h) from Real.log_exp _,
    sub_self,one_mul,pool] at e
  simp only [mul_zero,add_zero,div_one,Real.exp_zero,one_mul] at e
  rw [sub_le_iff_le_add]
  refine e.trans (add_le_add ?_ le_rfl)
  rw [← Real.exp_add, add_comm h]
  let b := Real.exp (f c + h)
  change (1+r) * (Real.log (b+1) - Real.log (1+r)) ≤ b-r
  have bp : 0 < b+1 := add_pos (Real.exp_pos _) one_pos
  rw [← Real.log_div bp.ne' z.ne']
  apply (mul_le_mul_of_nonneg_left
    (Real.log_le_sub_one_of_pos (div_pos bp z)) z.le).trans
  rw [mul_sub,mul_div_cancel₀ _ z.ne']
  linarith

end Cap
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad
