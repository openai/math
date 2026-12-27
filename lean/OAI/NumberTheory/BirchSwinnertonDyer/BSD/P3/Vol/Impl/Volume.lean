module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.Impl.Ball.Ball
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.Impl.Auto


@[expose] public section
noncomputable section

universe u

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits Filter
open scoped ENNReal Topology

namespace BSD.P3.Vol
open Probe Probe.RAb

variable {P : Probe.{u}} {𝕜 : Type} [RCLike 𝕜]

namespace Impl

variable {X : P.RAb} {B : Gauge X}

namespace Ball

variable {U V W : P.C} (hB : B.IsLC)

/-! ### A tower shrinking a given section to zero -/

private def Budget (B : Gauge X) (z : X U) (d : EReal) (a : V ⟶ U) : Prop :=
  P.loss a ≠ ⊤ ∧
  (P.loss a : EReal) + (G B).val (X.res a z) < d

private def Bound (B : Gauge X) (z : X U) (d : EReal) (a : V ⟶ U) (s : ℝ) : Prop :=
  Good B s ∧ B.ball s (X.res a z) ∧ (P.loss a : EReal) + b B s < d

include hB

private theorem budget_step (z : X U) (d : EReal)
    (a : V ⟶ U) (ha : Budget B z d a) {s : ℝ} (hs : 0 < s) :
    ∃ W, ∃ f : W ⟶ V, ∃ t < s, Budget B z d (f ≫ a) ∧ Bound B z d (f ≫ a) t := by
  obtain ⟨r, hr0, hr, -⟩ := good_seq B Set.countable_empty
  obtain ⟨n, hn, hn'⟩ := ((hr0.eventually (gt_mem_nhds hs)).and
    (((EFin.enn.mpr ha.1).tendsto_add tendsto_const_nhds
      (val_lim hB hr hr0 (X.res a z))).eventually (gt_mem_nhds ha.2))).exists
  change (P.loss a : EReal) + _ < d at hn'
  rw [add_left_comm] at hn'
  replace hn' := mt (e_le_cost_add (hB.positive (hr n).1 (X.res a z))) hn'.not_ge
  push Not at hn'
  obtain ⟨W, f, hf, hf', hf''⟩ := hn'
  have hx : B.ball (r n) (X.res (f ≫ a) z) := by simpa using hf
  rw [← add_assoc, ← EReal.coe_ennreal_add] at hf''
  have hh := lt_of_le_of_lt
    (add_le_add (EReal.coe_ennreal_strictMono.monotone (P.loss_comp f a)) le_rfl) hf''
  exact ⟨W, f, _, hn, ⟨ne_top_of_le_ne_top (ENNReal.add_ne_top.mpr ⟨hf', ha.1⟩)
      (P.loss_comp f a), lt_of_le_of_lt (add_le_add le_rfl (val_le_b (hr _) hx)) hh⟩,
    hr _, hx, hh⟩

private theorem shrink [P.Saturated] (z : X U) (d : EReal)
    (h : (G B).val z < d) (π : U ⟶ V) (c : EReal)
    (hb : ∀ ⦃W⦄ (a : W ⟶ U) s, Bound B z d a s → (P.loss (a ≫ π) : EReal) ≤ c) :
    ∃ W, ∃ a : W ⟶ U, X.res a z = 0 ∧ (P.loss (a ≫ π) : EReal) ≤ c := by
  let I := Σ W, {a : W ⟶ U // Budget B z d a}
  have step (n : ℕ) (i : I) : ∃ j : I, (∃ f : j.1 ⟶ i.1, f ≫ i.2.val = j.2.val) ∧
      ∃ t < 1 / ((n:ℝ)+1), Bound B z d j.2.val t := by
    obtain ⟨W, f, t, ht, hf, hf'⟩ :=
      budget_step hB z d _ i.2.property (s := 1 / (n+1)) (by positivity)
    exact ⟨⟨W, _, hf⟩, ⟨f, rfl⟩, t, ht, hf'⟩
  choose next hnext using step
  let i : ℕ → I := Nat.rec ⟨U, 𝟙 U, by simp [Budget, h]⟩ next
  let W n := (i (n+1)).1
  let a (n : ℕ) : W n ⟶ U := (i (n+1)).2.val
  choose t ht ha using show ∀ n : ℕ, ∃ t < 1 / ((n:ℝ)+1), Bound B z d (a n) t from
    fun n => (hnext n (i n)).2
  choose f hf using show ∀ n, ∃ f : W (n+1) ⟶ W n, f ≫ a n = a (n+1) from
    fun n => (hnext _ (i (n+1))).1
  have ec : (c.toENNReal : EReal) = c :=
    EReal.coe_toENNReal ((EReal.coe_ennreal_nonneg _).trans (hb _ _ (ha 0)))
  obtain ⟨T, p, hp, hp'⟩ := Saturated.cone (B := c.toENNReal) f (fun n => a n ≫ π)
    (fun n => by rw [← Category.assoc, hf])
    (fun n => EReal.coe_ennreal_le_coe_ennreal_iff.mp (by rw [ec]; exact hb _ _ (ha n)))
  refine ⟨T, p 0 ≫ a 0, B.eq_zero ?_, ?_⟩
  · intro s hs
    obtain ⟨n, hn⟩ := (tendsto_one_div_add_atTop_nhds_zero_nat.eventually
      (ge_mem_nhds hs)).exists
    have eq (m) : p 0 ≫ a 0 = p m ≫ a m := by
      induction m with
      | zero => rfl
      | succ m ih => rw [ih, ← hf, ← Category.assoc, hp]
    rw [eq n, X.res_comp]
    exact B.mono_mem ((ht n).le.trans hn) ((B.ball _).res _ (ha n).2.1)
  · rw [Category.assoc]
    exact (EReal.coe_ennreal_strictMono.monotone hp').trans ec.le

/-! ### Comparison by subtraction -/

variable [P.Saturated]

theorem subtraction (x : X U) (y : X V) {S : X.Part} (hy : S y) :
    (S.cost x : EReal) + (G B).val y ≤ (G B).val
      (X.res (V := P.k.prod U V) P.k.fst x - X.res P.k.snd y) := by
  refine EReal.add_le_of_forall_lt fun c hc d hd => le_of_not_gt fun h => ?_
  let z := X.res (V := P.k.prod U V) P.k.fst x - X.res P.k.snd y
  have hb : ∀ ⦃W⦄ (a : W ⟶ P.k.prod U V) s, Bound B z (c+d) a s →
      (P.loss (a ≫ P.k.fst) : EReal) ≤ c := by
    intro W a s bound
    have g := loss_add (B.ball s) x (-y) (Iso.refl _) a
      (by simpa [z, sub_eq_add_neg] using bound.2.1)
    simp only [Iso.refl_hom, Category.id_comp] at g
    rw [← val_neg B y] at hd
    refine le_of_not_gt fun hg => bound.2.2.not_ge ?_
    refine (add_le_add hg.le (hd.le.trans (val_le _ bound.1))).trans ?_
    rw [← add_assoc, ← EReal.coe_ennreal_add]
    exact add_le_add (EReal.coe_ennreal_strictMono.monotone g) le_rfl

  obtain ⟨W, a, ha, ha'⟩ := shrink hB z _ h P.k.fst c hb
  have hx : S (X.res (a ≫ P.k.fst) x) := by
    rw [X.res_comp]
    rw [show X.res a (X.res P.k.fst x) = X.res a (X.res P.k.snd y)
      from sub_eq_zero.mp (by simpa [z] using ha)]
    exact S.res _ (S.res _ hy)
  exact hc.not_ge ((EReal.coe_ennreal_strictMono.monotone (cost_le _ hx)).trans ha')

theorem padding (A S : X.Part) :
    (h A S : EReal) + (G B).volume S ≤ (G B).volume (A-S) := by
  refine e_h_add_le fun _ x hx => (G B).add_volume_le fun _ y hy =>
    (subtraction hB x y hy).trans ((G B).val_le ?_)
  exact Part.mem_sub (A.res _ hx) (S.res _ hy)

theorem haar : IsHaar B (G B).volume where
  ball _ := volume_ball hB
  compare _ ht _ hs := by
    refine ⟨(G B).pad (.inl (volume_ball hB hs).1),
      (padding hB ..).trans ((G B).volume_mono ?_)⟩
    rw [sub_eq_add_neg, B.neg_ball]
    exact B.add_ball ht.le hs.le
  gain _ D hD := by simp only [gainOff_eq hB _ hD]; rfl

theorem positive {S : X.Part} : CostPositive S ↔ (G B).volume S ≠ ⊥ := by
  refine ⟨(haar hB).ne_bot_of_positive, fun h => ?_⟩
  obtain ⟨_, y, hy, hy'⟩ := ((G B).volume_ne_bot_iff).mp h
  intro U x hx
  have hs := subtraction hB x y hy
  rw [hx, EReal.coe_ennreal_top, EReal.top_add_iff_ne_bot.mpr hy'] at hs
  exact val_ne_top hB _ (top_unique hs)


/-! ### Comparing gauges

We prove a cross inequality comparing v and w on a native continuity
ball each, by comparing to common intersections of small balls and
cross-cancelling the costs. Extend one test set at a time against
the other gauge via gain restriction. Taking care about infinities
this avoids needing a separate preliminary argument on cross-gauge
finiteness.
-/

private abbrev Vlm (B : Gauge X) := (G B).volume

private theorem extend {C : Gauge X} {c d : EReal} (hd : EFin d)
    (h : ∀ t > 0, ContinuousAt (Vlm B ∘ B.ball) t →
      c + Vlm C (B.ball t) ≤ d + Vlm B (B.ball t))
    (A : X.Part) : c + Vlm C A ≤ d + Vlm B A := by
  refine (G C).add_volume_le fun _ x hx => ?_
  have hD := (haar hB).countable
  refine le_trans ?_ (add_le_add le_rfl ((haar hB).gain_le hD hx))
  simp only [gainOff, hd.add_iInf]
  refine le_iInf fun t => le_iInf fun ht => le_iInf fun hc => ?_
  refine le_trans (add_le_add le_rfl ((G C).restrict (hB.positive ht x))) ?_
  rw [add_left_comm, add_left_comm d]
  exact add_le_add le_rfl (h t ht (not_not.mp hc))

private theorem small_upper {A : X.Part} {t u : ℝ} (ht : 0 < t) (hu : 0 < u)
    (ha : A ≤ B.ball u) :
    (h (B.ball t) A : EReal) + Vlm B A ≤ Vlm B (B.ball (t + u)) := by
  refine (padding hB ..).trans ((G B).volume_mono ((Part.sub_mono le_rfl ha).trans ?_))
  rw [sub_eq_add_neg, B.neg_ball]
  exact B.add_ball ht.le hu.le

variable {C : Gauge X} (hC : C.IsLC)
include hC

private theorem cross (S A : X.Part) (fin : EFin (Vlm C S)) :
    Vlm B S + Vlm C A ≤ Vlm C S + Vlm B A := by
  refine extend hB fin ?_ A
  intro t ht hct
  rw [add_comm, add_comm (Vlm C S)]
  refine extend hC (volume_ball hB ht) ?_ S
  intro s hs hcs
  have e (r : ℝ) : Tendsto (r + ·) (𝓝[>] 0) (𝓝 r) := by
    simpa using ((show Tendsto id (𝓝[>] (0:ℝ)) (𝓝 0) from
      tendsto_id.mono_left nhdsWithin_le_nhds).const_add r)
  refine ge_of_tendsto ((volume_ball hB ht).tendsto_add
    (hct.tendsto.comp (e t)) (hcs.tendsto.comp (e s))) ?_
  filter_upwards [self_mem_nhdsWithin] with u hu
  change _ ≤ Vlm B (B.ball (t+u)) + Vlm C (C.ball (s+u))
  have p := (hB.positive hu).inf (hC.positive hu)
  refine (add_le_add
    ((G C).pad (.inl ((positive hC).mp p)))
    ((G B).pad (.inl ((positive hB).mp p)))).trans ?_
  exact le_trans (le_of_eq (by ac_rfl))
    (add_le_add (small_upper hB ht hu (inf_le_left (b := C.ball u)))
      (small_upper hC hs hu (inf_le_right (a := B.ball u))))

private theorem cross_haar : IsHaar B (G C).volume := by
  let S := B.ball 1 ⊓ C.ball 1
  have p := (hB.positive zero_lt_one).inf (hC.positive zero_lt_one)
  have hb : EFin (Vlm B S) := ⟨(positive hB).mp p, ne_top_of_le_ne_top
    (volume_ball hB zero_lt_one).2 ((G B).volume_mono inf_le_left)⟩
  have hc : EFin (Vlm C S) := ⟨(positive hC).mp p, ne_top_of_le_ne_top
    (volume_ball hC zero_lt_one).2 ((G C).volume_mono inf_le_right)⟩
  let x := (Vlm B S).toReal
  let y := (Vlm C S).toReal
  have e : (G C).volume = fun A => Vlm B A + ↑(y-x) := by
    funext A
    apply hb.add_eq.mp
    change Vlm B S + Vlm C A = _
    rw [le_antisymm (cross hB hC S A hc) (cross hC hB S A hb),
      add_comm, add_left_comm (Vlm B S)]
    have ex : (x : EReal) = _ := hb.real
    have ey : (y : EReal) = _ := hc.real
    rw [← ex, ← ey, ← EReal.coe_add, add_sub_cancel]
  rw [e]
  exact (haar hB).shift _

omit hC

theorem vol_shift : ∃ a : ℝ, vol = fun S => (G B).volume S + a := by
  have h := cross_haar hB.lc.isLC hB
  obtain ⟨a, ha⟩ := h.unique (vol_spec_of_exists hB.lc ⟨_, h⟩).1
  exact ⟨a, funext ha⟩

end Ball

variable [P.Saturated]

theorem isHaar (hB : B.IsLC) : IsHaar B vol := by
  obtain ⟨a, e⟩ := Ball.vol_shift hB
  rw [e]
  exact (Ball.haar hB).shift _

theorem pad_sub (hX : LC X) (A S : X.Part) :
    (h A S : EReal) + vol S ≤ vol (A-S) := by
  obtain ⟨a, e⟩ := Ball.vol_shift hX.isLC
  rw [e, ← add_assoc]
  exact add_le_add (Ball.padding hX.isLC ..) le_rfl

theorem positive_iff (hX : LC X) {S : X.Part} : CostPositive S ↔ vol S ≠ ⊥ := by
  obtain ⟨a, e⟩ := Ball.vol_shift hX.isLC
  rw [e, EReal.add_ne_bot_iff, Ball.positive hX.isLC]
  simp

end Impl
end BSD.P3.Vol

end OAI.NumberTheory.BirchSwinnertonDyer
