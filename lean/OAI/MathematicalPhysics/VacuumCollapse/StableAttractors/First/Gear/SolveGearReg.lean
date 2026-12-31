module

import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcCv
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.DSS.Regularity
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Gear.SolveLawGas
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.SolvePace

/-!
# Regularity and asymptotic bounds

`Thin` bookkeeping for embedding; scaling, interpolation, continuity,
strip convergence.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Gear

set_option autoImplicit false

public section
noncomputable section

open Filter
open scoped FastAdditive

/-- Domain dimensions ≤ 8. -/
class Thin (F : Type) [Gear F] [AddCommGroup F] [Module ℝ F] [Lawful F] : Prop where
  dim (i : Tap F) : (ch i).d ≤ 8

section
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
instance : Thin (X 3 → E) := ⟨fun _ => show 3 ≤ 8 by decide⟩
instance : Thin (X 4 → E) := ⟨fun _ => show 4 ≤ 8 by decide⟩
instance : Thin (X 6 → E) := ⟨fun _ => show 6 ≤ 8 by decide⟩
instance : Thin (X 7 → E) := ⟨fun _ => show 7 ≤ 8 by decide⟩
end

instance : Thin GasDir := ⟨fun _ => show 6 ≤ 8 by decide⟩
instance : Thin Br := ⟨fun _ => show 7 ≤ 8 by decide⟩

variable {F G : Type}
  [Gear F] [AddCommGroup F] [Module ℝ F] [Lawful F]
  [Gear G] [AddCommGroup G] [Module ℝ G] [Lawful G] {s t : ℝ}

instance [Thin F] [Thin G] : Thin (F × G) :=
  ⟨Sum.rec (fun i => Thin.dim i) (fun i => Thin.dim i)⟩

section
variable {k n : ℕ} {f : F}

lemma Thin.half [Thin F] (i : Tap F) : ((ch i).d : ℝ) / 2 ≤ 4 := by
  have h : ((ch i).d : ℝ) ≤ 8 := by exact_mod_cast Thin.dim i
  exact (div_le_iff₀ (by norm_num)).mpr (h.trans (by norm_num))

/-- Sobolev embedding. -/
lemma Has.c [Thin F] (h : Has k s f) (l : 4 + (n : ℝ) < s) : C n f :=
  c_iff.mpr ⟨h.rep, fun i => (h.tap i).cOn ((add_le_add_left (Thin.half i) _).trans_lt l)⟩

lemma C.has (h : C n f) (p : Periodic k f) : Has k n f :=
  has_iff.mpr ⟨h.rep, fun i => DSS.has_of_cOn ((periodic_iff h.rep).mp p i) (h.tap i)⟩

lemma C.has_top (h : C ⊤ f) (p : Periodic k f) : Has k s f :=
  has_iff.mpr ⟨h.rep, fun i => DSS.has_of_smooth ((periodic_iff h.rep).mp p i) (h.tap i) _⟩

lemma C.punc (h : C n f) : Has 0 n f := h.has (periodic_zero_length _)

lemma Bd.eq_zero (h : Bd k s f 0) (hk : 0 < k) : f = 0 := by
  apply Lawful.ext h.rep rep_zero
  intro i
  change Gear.tap i f = Gear.tap i 0
  rw [map_zero, ← (h.has.tap i).hnorm_eq_zero hk (origin h.rep i)]
  exact le_antisymm (h.tap i).le (DSS.hnorm_nonneg ..)

lemma Has.norm_eq_zero (h : Has k s f) (hk : 0 < k) : norm k s f = 0 ↔ f = 0 :=
  ⟨fun e => (h.bd.mono e.le).eq_zero hk, fun e => by rw [e, norm_zero]⟩

variable (F) in
lemma bd_scale (s : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ ⦃k⦄ ⦃f : F⦄ ⦃r a : ℝ⦄, Bd k s f r → 0 < a →
      Bd k s (scale a f) (C * r) := by
  choose C pos good using fun i : Tap F => DSS.bd_dilate (ch i).d (ch i).E s
  obtain ⟨i, hi⟩ := Finite.exists_max C
  refine ⟨C i, pos i, ?_⟩
  intro k f r a h l
  refine bd_iff.mpr ⟨h.rep.scale l, fun j => ?_⟩
  rw [scale_ch j l]
  exact (good j (h.tap j) l).mono (mul_le_mul_of_nonneg_right (hi j) h.nonneg)

variable (F) in
lemma ub_scale (s : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ ⦃f : F⦄ ⦃r a : ℝ⦄, Ub s f r → 0 < a →
      Ub s (scale a f) (C * r) := by
  choose C pos good using fun i : Tap F => DSS.ub_dilate (ch i).d (ch i).E s
  obtain ⟨i, hi⟩ := Finite.exists_max C
  refine ⟨C i, pos i, ?_⟩
  intro f r a h l
  refine ub_iff.mpr ⟨h.rep.scale l, fun j => ?_⟩
  rw [scale_ch j l]
  exact (good j (h.tap j) l).mono (mul_le_mul_of_nonneg_right (hi j) h.nonneg)

lemma Has.scale (h : Has k s f) {a : ℝ} (l : 0 < a) : Has k s (scale a f) := by
  obtain ⟨_, _, b⟩ := bd_scale F s
  exact (b h.bd l).has

variable {r q θ : ℝ}

lemma Bd.interp (h : Bd k s f r) (l : Bd k t f q) (h0 : 0 ≤ θ) (h1 : θ ≤ 1) :
    Bd k ((1 - θ) * s + θ * t) f (r ^ (1 - θ) * q ^ θ) :=
  bd_iff.mpr ⟨h.rep, fun i => (h.tap i).interp (l.tap i) h0 h1⟩

lemma Ub.interp (h : Ub s f r) (l : Ub t f q) (h0 : 0 ≤ θ) (h1 : θ ≤ 1) :
    Ub ((1 - θ) * s + θ * t) f (r ^ (1 - θ) * q ^ θ) :=
  ub_iff.mpr ⟨h.rep, fun i => (h.tap i).interp (l.tap i) h0 h1⟩

lemma Level.interp {T : Bool} (h : Level T k s f r) (l : Level T k t f q)
    (h0 : 0 ≤ θ) (h1 : θ ≤ 1) :
    Level T k ((1 - θ) * s + θ * t) f (r ^ (1 - θ) * q ^ θ) := by
  cases T
  · have a := h.2.interp l.2 h0 h1
    exact ⟨a.has h.1.periodic, a⟩
  · exact Bd.interp h l h0 h1

end

section
variable {T B : Bool} {k : ℋ ℕ} {f : ℋ F} {r q : ℋ ℝ}

/-- Uniform cost to rescale by an arbitrary positive sequence. -/
lemma Pace.scale (h : Pace T B k s f r) {a : ℋ ℝ} (l : Ev (0 < a)) :
    Pace T B k s (scale a f) r := by
  apply h.upgrade
  intro d hd
  obtain ⟨M, m, hm⟩ := hd
  cases T
  · obtain ⟨C, p, b⟩ := ub_scale F s
    refine ⟨C * M, mul_pos p m, ?_⟩
    evt [l, hm]
    rw [mul_assoc]
    exact ⟨hm.1.scale l, b hm.2 l⟩
  · obtain ⟨C, p, b⟩ := bd_scale F s
    refine ⟨C * M, mul_pos p m, ?_⟩
    evt [l, hm]
    rw [mul_assoc]
    exact b hm l

lemma Pace.interp {θ : ℝ} (h : Pace T true k s f r) (l : Pace T true k t f q)
    (h0 : 0 ≤ θ) (h1 : θ ≤ 1) :
    Pace T true k ((1 - θ) * s + θ * t) f (r ^ (1 - θ) * q ^ θ) := by
  have rp := h.nn
  have qp := l.nn
  obtain ⟨M, m, a⟩ := h
  obtain ⟨N, n, b⟩ := l
  refine ⟨M ^ (1 - θ) * N ^ θ, mul_pos (Real.rpow_pos_of_pos m _) (Real.rpow_pos_of_pos n _), ?_⟩
  evt [a, b, rp, qp]
  rw [mul_mul_mul_comm, ← Real.mul_rpow m.le rp, ← Real.mul_rpow n.le qp]
  exact a.interp b h0 h1

lemma Pace.interp_tiny {θ : ℝ} (h : Pace T true k s f r) (l : Pace T false k t f q)
    (h0 : 0 < θ) (h1 : θ ≤ 1) :
    Pace T false k ((1 - θ) * s + θ * t) f (r ^ (1 - θ) * q ^ θ) := by
  obtain ⟨a, c, p, w⟩ := l.factor
  have cv : Cv (a ^ θ) 0 := by
    simpa only [Real.zero_rpow h0.ne'] using c.rpow_const (Or.inr h0.le)
  have z := h.interp (pace_big w) h0.le h1
  apply Pace.tiny_mul (B := true) _ cv (by
    evt [h.nn, l.nn] with rp qp
    exact mul_nonneg (Real.rpow_nonneg rp _) (Real.rpow_nonneg qp _))
  apply z.rcongr
  evt [p, l.nn] with p qp
  rw [Real.mul_rpow p.le qp, mul_left_comm]

/-- Gain smallness by sacrificing any amount of regularity. -/
lemma Pace.squeeze {s' : ℝ} (h : Pace T true k s f r) (l : Pace T false k t f r)
    (hs : s' < s) : Pace T false k s' f r := by
  let p (θ : ℝ) := (1 - θ) * s + θ * t
  have hp : Continuous p :=
    ((continuous_const.sub continuous_id).mul continuous_const).add
      (continuous_id.mul continuous_const)
  have e : ∀ᶠ θ in nhds (0 : ℝ), s' ≤ p θ :=
    hp.continuousAt.eventually (le_mem_nhds (by
      simpa only [p, sub_zero, one_mul, zero_mul, add_zero] using hs))
  obtain ⟨θ, ht, hθ⟩ :=
    (e.filter_mono (nhdsWithin_le_nhds (s := Set.Ioi 0)) |>.and
      (Ioc_mem_nhdsGT (show (0 : ℝ) < 1 from one_pos))).exists
  apply ((h.interp_tiny l hθ.1 hθ.2).lower ht).rcongr
  evt [h.nn] with rp
  rw [← Real.rpow_add_of_nonneg rp (sub_nonneg.mpr hθ.2) hθ.1.le, sub_add_cancel, Real.rpow_one]

end

section cont
variable {X : Type} [TopologicalSpace X] {k : ℕ} {D : Set X}
  {f : X → F} {g : X → G} {u : X → F × G}

lemma ContinuousOn.lower (h : ContinuousOn k s f D)
    (hf : ∀ x ∈ D, Has k s (f x)) (l : t ≤ s) : ContinuousOn k t f D := by
  intro x hx
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg ..) ?_ (h x hx)
  filter_upwards [self_mem_nhdsWithin] with y hy
  exact ((hf y hy).sub (hf x hx)).norm_lower l

lemma ContinuousOn.toTiny (h : ContinuousOn k s f D) (hf : ∀ x ∈ D, Has k s (f x))
    {x : X} (hx : x ∈ D) {y : ℋ X} (c : Cv y x) (hy : Ev (y ∈ D)) :
    o k s (f y - f x) 1 := by
  apply tiny_of_norm (hy.mono fun hy => (hf y hy).sub (hf x hx))
  exact (h x hx).comp (tendsto_nhdsWithin_iff.mpr ⟨c, hy⟩)

lemma continuousOn_of_tiny [FirstCountableTopology X]
    (h : ∀ x ∈ D, ∀ y : ℋ X, Cv y x → Ev (y ∈ D) → o k s (f y - f x) 1) :
    ContinuousOn k s f D := by
  intro x hx
  apply tendsto_of_follows
  intro y hy
  obtain ⟨c, a⟩ := tendsto_nhdsWithin_iff.mp hy
  exact (h x hx y c a).norm_cv

omit [Module ℝ G] [Lawful G] in
lemma ContinuousOn.fst (h : ContinuousOn k s u D) :
    ContinuousOn k s (fun x => (u x).1) D :=
  fun x hx => squeeze_zero (fun _ => norm_nonneg ..) (fun _ => le_max_left ..) (h x hx)

omit [Module ℝ F] [Lawful F] in
lemma ContinuousOn.snd (h : ContinuousOn k s u D) :
    ContinuousOn k s (fun x => (u x).2) D :=
  fun x hx => squeeze_zero (fun _ => norm_nonneg ..) (fun _ => le_max_right ..) (h x hx)

omit [Module ℝ F] [Lawful F] [Module ℝ G] [Lawful G] in
lemma ContinuousOn.prod (h : ContinuousOn k s f D) (l : ContinuousOn k s g D) :
    ContinuousOn k s (fun x => (f x, g x)) D := by
  intro x hx
  have a := (h x hx).max (l x hx)
  rw [max_self] at a
  exact a

end cont

section strip
variable {f g : ℋ F} {x : F}

omit [Module ℝ F] [Lawful F] in
lemma StripLim.cv (h : StripLim s f x) (i : ℤ) : Cv (strip i s (f - x)) 0 := h i

lemma StripLim.lower (h : StripLim s f x)
    (a : Ev (Has 0 s f)) (b : Has 0 s x) (l : t ≤ s) : StripLim t f x := by
  intro i
  refine squeeze_zero' (Ev.all (strip_nonneg ..)) ?_ (h i)
  exact a.mono fun a => (a.sub b).strip_lower l i

lemma StripLim.change (h : StripLim s f x)
    (a : Ev (Has 0 s f)) (b : Has 0 s x) {k : ℋ ℕ} (l : Uo k s (g - f) 1) :
    StripLim s g x := by
  intro i
  have c := (l.strip_cv i).add (h i)
  rw [add_zero] at c
  refine squeeze_zero' (Ev.all (strip_nonneg ..)) ?_ c
  change Ev _
  evt [a, l.has] with a w
  simpa only [sub_add_sub_cancel] using w.strip_add (a.sub b) i

lemma Pace.stripLim {k : ℋ ℕ} (h : Uo k s (f - x) 1) : StripLim s f x :=
  fun i => h.strip_cv i

variable {w : ℋ G} {y : G} {u : ℋ (F × G)} {z : F × G}

omit [Module ℝ G] [Lawful G] in
lemma StripLim.fst (h : StripLim s u z) : StripLim s u.1 z.1 :=
  fun i => squeeze_zero (fun _ => strip_nonneg ..) (fun _ => le_max_left ..) (h i)

omit [Module ℝ F] [Lawful F] in
lemma StripLim.snd (h : StripLim s u z) : StripLim s u.2 z.2 :=
  fun i => squeeze_zero (fun _ => strip_nonneg ..) (fun _ => le_max_right ..) (h i)

omit [Module ℝ F] [Lawful F] [Module ℝ G] [Lawful G] in
lemma StripLim.prod (h : StripLim s f x) (l : StripLim s w y) :
    StripLim s (f, w) (x, y) := by
  intro i
  have a := (h i).max (l i)
  rw [max_self] at a
  exact a

lemma StripLim.tap (h : StripLim s f x) (j : Tap F) :
    StripLim s (tap j f) (tap j x) := by
  intro i
  refine squeeze_zero (fun _ => strip_nonneg ..) (fun _ => ?_) (h i)
  simp only [← map_sub]
  exact strip_tap ..

/-- Uniform scalar bound by saturation. -/
lemma uniform_bound {I : ℋ (Type*)} [∀ [Cur], Nonempty I]
    (q : ℋ (I → ℝ)) (h : ∀ i : ℋ I, ∃ M : ℝ, Ev (q i ≤ M)) :
    ∃ M : ℝ, 0 < M ∧ Ev (∀ i, q i ≤ M) := by
  refine uniform_cost fun _ hc => Ev.forall_dep.mpr fun i => ?_
  obtain ⟨M, l⟩ := h i
  exact (l.and (hc M)).mono fun a => a.1.trans a.2

/-- Obtain a uniform local bound by taking strip limits at each scale. -/
lemma bounded_of_strip {k : ℋ ℕ} (a : Ev (Has k s f))
    (h : ∀ i : ℋ ℤ, ∃ x : F, Has 0 s x ∧ StripLim s (scale (2 ^ i) f) x) :
    Bounded k s f := by
  have one (i : ℋ ℤ) : ∃ M : ℝ, Ev (strip i s f ≤ M) := by
    obtain ⟨x, b, l⟩ := h i
    have e : Ev (strip 0 s (scale (2 ^ i) f - x) ≤ 1) := (l 0).eventually (ge_mem_nhds one_pos)
    refine ⟨1 + strip 0 s x, ?_⟩
    evt [a, e]
    have t := (((a.patch i).punc.sub b).strip_add b 0).trans (add_le_add_left e _)
    rwa [sub_add_cancel, strip_patch, zero_add] at t
  obtain ⟨M, m, b⟩ := uniform_bound (fun i => strip i s f) one
  refine ⟨M, m, ?_⟩
  evt [a, b]
  rw [mul_one]
  exact ⟨a, (a.ub_iff_strip _).mpr b⟩

lemma stripLim_of_tap (h : ∀ j, StripLim s (tap j f) (tap j x)) : StripLim s f x := by
  intro i
  refine cv_of_ev_le (Ev.all (strip_nonneg ..)) fun ε he => ?_
  have a : ∀ᶠ z in curU, ∀ j, strip i s (tap j (@f z) - tap j x) ≤ ε :=
    eventually_all.mpr fun j => (h j i).eventually (ge_mem_nhds he)
  refine a.mono fun z l => strip_le.mpr fun j => ?_
  rw [map_sub]
  exact l j

end strip

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Gear
