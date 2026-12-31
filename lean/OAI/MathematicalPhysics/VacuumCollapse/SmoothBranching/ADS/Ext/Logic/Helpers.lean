module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Logic.Estimate
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.BRawTheory

/-!
# Toolkit for the WKB engine

See `Logic.API` for context.

* Building/using input qualifications: domain restriction, congruence,
  tariff bounds, etc.
* Evaluating to get axis claims, prior to estimating any error.
* Whole-series identities across the solution (`Web`).

Like the contraction proof itself, these tools for using the engine work
even if some positive-degree prices are negative.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Logic

set_option autoImplicit false

@[expose] public section

noncomputable section

section

open ZoomCalc

variable [Zoom] {α : Type} {ι : α → Type} {σ β : Type}
variable [Finite α] [∀ a, Finite (ι a)] [LinearOrder α]
variable {D : Set (MI σ)} {G : Grammar σ β ι} {w : ℝ} {n : MI σ}
variable {F : Frame σ β ι} {L : β → Loom ι}
variable {f g : β → Meter σ ι}
variable {x y seed : β → Threads σ ι}

/-! ## Grammar and projections -/

namespace Master

open Clocks

variable (m : Master D G w)
include m

theorem before {h} (hn : n ∈ D) (hh : G n h) {s : Set α} (hs : IsLowerSet s) :
    G n (fun b => before s (h b)) := by
  have e : (fun b => Clocks.before s (h b)) =
      h - ∑ a ∈ s.toFinite.toFinset, fun b => Clocks.proj a (h b) := by
    funext b
    rw [Pi.sub_apply, Finset.sum_apply, eq_sub_iff_add_eq]
    exact before_add_sum hs (h b)
  rw [e]
  exact m.sub hn hh (m.sum hn (fun a _ => m.proj hn hh a))

variable {h : β → GM ι}

theorem ok_uniform [RawTheory] (hn : n ∈ D) (hh : OK G n h) (b) :
    UniformZ w (h b) :=
  uniform_matrix.mpr fun i j => m.uniform hn (hh i j) b

theorem ok_proj (hn : n ∈ D) (hh : OK G n h) (a) :
    OK G n (fun b => Clocks.proj a (h b)) := by
  intro i j
  simp only [proj_apply_apply]
  exact m.proj hn (hh i j) a

theorem ok_before (hn : n ∈ D) (hh : OK G n h) {s : Set α} (hs : IsLowerSet s) :
    OK G n (fun b => Clocks.before s (h b)) := by
  intro i j
  simp only [before_apply_apply]
  exact m.before hn (hh i j) hs

theorem ok_mean (hn : n ∈ D) (hh : OK G n h) :
    OK G n (fun b => Clocks.before Set.univ (h b)) :=
  m.ok_before hn hh isLowerSet_univ

theorem ok_lim {v : ℕ → β → GM ι} (hn : n ∈ D) (hv : ∀ k, OK G n (v k)) (hl : Convs v h) :
    OK G n h := by
  intro i j
  refine m.lim hn (fun k => hv k i j) (fun p => (hl p).mono fun k hk => ?_)
  exact fun b z => hk b z i j

end Master

namespace Works

open Clocks

variable (m : Works F L)
include m

theorem down : MI.Down F.D := m.master.down

theorem width_pos : 0 < F.w := lt_of_lt_of_le m.gain_pos m.gain_le

theorem linear (b a) : ((L b).ops a).IsLinear (F.zone b a) :=
  (m.contracts b a).linear

theorem sane_proj {h} (hn : n ∈ F.D) (hh : OK F.G n h) (b a) :
    (F.zone b a).saneF (proj a (h b)) :=
  m.sane hn (m.master.ok_proj hn hh a) (fun _ => only_proj ..) b

theorem T_proj {h} (hn : n ∈ F.D) (hh : OK F.G n h) (a) :
    YOK F n a (fun b => ((L b).ops a).T (proj a (h b))) :=
  m.T hn (m.master.ok_proj hn hh a) (fun _ => only_proj ..)

/-! ### Single projected coefficients -/

theorem yok_zero (hn : n ∈ F.D) (a) : YOK F n a 0 where
  ok := m.master.ok_zero hn
  only _ := .zero
  sane b := (m.linear b a).zeroY

section

variable {a : α} {v v' : β → GM ι}
variable (hn : n ∈ F.D)
include hn

theorem yok_add (h : YOK F n a v) (h' : YOK F n a v') : YOK F n a (v+v') where
  ok := m.master.ok_add hn h.ok h'.ok
  only b := (h.only b).add (h'.only b)
  sane b := (m.linear b a).addY (h.sane b) (h'.sane b)

theorem yok_sub (h : YOK F n a v) (h' : YOK F n a v') : YOK F n a (v-v') where
  ok := m.master.ok_sub hn h.ok h'.ok
  only b := (h.only b).sub (h'.only b)
  sane b := (m.linear b a).subY (h.sane b) (h'.sane b)

theorem yok_neg (h : YOK F n a v) : YOK F n a (-v) := by
  simpa only [zero_sub] using m.yok_sub hn (m.yok_zero hn a) h

theorem yok_sum {κ : Type*} {s : Finset κ} {v : κ → β → GM ι}
    (hv : ∀ i ∈ s, YOK F n a (v i)) :
    YOK F n a (∑ i ∈ s, v i) :=
  Finset.sum_induction _ _ (fun _ _ => m.yok_add hn) (m.yok_zero hn a) hv

theorem yok_lim [RawTheory] {u : ℕ → β → GM ι}
    (hu : ∀ k, YOK F n a (u k)) (hl : Convs u v) : YOK F n a v := by
  have hok := m.master.ok_lim hn (fun k => (hu k).ok) hl
  have hp (b) : Only a (v b) := by
    rw [← proj_eq_iff]
    refine eq_of_price fun p => ?_
    obtain ⟨k,hk⟩ := (hl p).exists
    have hk' : Price p (u k b - v b) := hk b
    have h := (m.master.ok_uniform hn (m.master.ok_sub hn (hu k).ok hok) b).proj_price hk' a
    rw [Pi.sub_apply, proj_sub, ((hu k).only b).proj_eq] at h
    exact h.sub_symm.sub_trans hk'
  exact ⟨hok, hp, m.sane_lim hn hu hl hok hp⟩

end

/-! ### All through coefficients -/

theorem thread_zero : ThreadOK F 0 where
  zero _ _ := rfl
  yok hn a := m.yok_zero hn a
  bounded _ := ⟨0, fun _ _ => Price.zero⟩

theorem thread_add (hx : ThreadOK F x) (hy : ThreadOK F y) : ThreadOK F (x+y) where
  zero b a := by rw [Pi.add_apply, Pi.add_apply, Series.add_apply, hx.zero, hy.zero, add_zero]
  yok hn a := m.yok_add hn (hx.yok hn a) (hy.yok hn a)
  bounded hn := by
    obtain ⟨p,hp⟩ := hx.bounded hn
    obtain ⟨q,hq⟩ := hy.bounded hn
    exact ⟨min p q, fun b a =>
      ((hp b a).mono (min_le_left ..)).add ((hq b a).mono (min_le_right ..))⟩

theorem thread_neg (hy : ThreadOK F y) : ThreadOK F (-y) where
  zero b a := by rw [Pi.neg_apply, Pi.neg_apply, Series.neg_apply, hy.zero, neg_zero]
  yok hn a := m.yok_neg hn (hy.yok hn a)
  bounded hn := (hy.bounded hn).imp fun _ hp b a => (hp b a).neg

theorem thread_sub (hx : ThreadOK F x) (hy : ThreadOK F y) : ThreadOK F (x-y) := by
  rw [sub_eq_add_neg]
  exact m.thread_add hx (m.thread_neg hy)

theorem thread_sum {κ : Type*} {s : Finset κ} {v : κ → β → Threads σ ι}
    (hv : ∀ i ∈ s, ThreadOK F (v i)) :
    ThreadOK F (∑ i ∈ s, v i) :=
  Finset.sum_induction _ _ (fun _ _ => m.thread_add) m.thread_zero hv

open Filter in
theorem thread_lim [RawTheory] {v : ℕ → β → Threads σ ι}
    (hv : ∀ k, ThreadOK F (v k))
    (hl : ∀ n ∈ F.D, ∀ a, Convs (fun k b => v k b a n) (fun b => y b a n)) :
    ThreadOK F y where
  zero b a := by
    have h := hl 0 m.down.zero a
    simp only [(hv _).zero] at h
    exact congrFun (h.uniq (.const 0)) b
  yok hn a := m.yok_lim hn (fun k => (hv k).yok hn a) (hl _ hn a)
  bounded {n} hn := by
    have h : ∀ᶠ k in atTop, ∀ a, Price 0 ((fun b => v k b a n) - fun b => y b a n) :=
      eventually_all.mpr fun a => hl n hn a 0
    obtain ⟨k,hk⟩ := h.exists
    obtain ⟨p,hp⟩ := (hv k).bounded hn
    refine ⟨min p 0, fun b a => ?_⟩
    have hd : Price 0 (v k b a n - y b a n) := hk a b
    have h' := ((hp b a).mono (min_le_left ..)).sub (hd.mono (min_le_right ..))
    rwa [sub_sub_cancel] at h'

end Works

theorem ThreadOK.uniform [RawTheory] (hy : ThreadOK F y) (m : Works F L)
    (hn : n ∈ F.D) (b a) : UniformZ F.w (y b a n) :=
  m.master.ok_uniform hn (hy.yok hn a).ok b

theorem Ground.uniform [RawTheory] (hg : Ground F g) (m : Works F L)
    (hn : n ∈ F.D) (b) : UniformZ F.w (g b n) :=
  m.master.ok_uniform hn (hg.fits.ok hn) b

/-! ## Partial input

One can work on a smaller domain at no cost, including with unknown inputs
beyond that domain. Also see the strict causality lemmas (`solve_causal`,
`corr_causal`).
-/

omit [Finite α] in
theorem ThreadOK.through (hx : ThreadOK F x) (hz : 0 ∈ F.D)
    (e : ∀ b a, Series.Agree F.D (x b a) (y b a)) :
    ThreadOK F y where
  zero b a := by rw [← e b a hz, hx.zero]
  yok hn a := by simp only [← e _ a hn]; exact hx.yok hn a
  bounded hn := by simp only [← e _ _ hn]; exact hx.bounded hn

omit [Finite α] [∀ a, Finite (ι a)] [LinearOrder α] in
theorem Fits.through (hf : Fits D G f) (hz : 0 ∈ D)
    (e : ∀ b, Series.Agree D (f b) (g b)) :
    Fits D G g := by
  refine hf.extend (fun b => (e b hz).symm) ?_
  intro n hn
  simp only [← e _ hn]
  exact hf.ok hn

omit [Finite α] [∀ a, Finite (ι a)] in
theorem Ground.through (hf : Ground F f) (hz : 0 ∈ F.D)
    (e : ∀ b, Series.Agree F.D (f b) (g b)) :
    Ground F g where
  fits := hf.fits.through hz e
  slow hn b := by rw [← e b hn]; exact hf.slow hn b
  bounded hn := by simp only [← e _ hn]; exact hf.bounded hn
  star b z := by rw [← e b hz]; exact hf.star b z
  gw b a := by rw [← e b hz]; exact hf.gw b a

theorem Ready.through (h : Ready F L f x) (eg : ∀ b, Series.Agree F.D (f b) (g b))
    (ey : ∀ b a, Series.Agree F.D (x b a) (y b a)) :
    Ready F L g y :=
  ⟨h.works, h.ground.through h.works.down.zero eg, h.seed_ok.through h.works.down.zero ey⟩

def Frame.restrict (F : Frame σ β ι) (D : Set (MI σ)) : Frame σ β ι :=
  { F with D }

theorem Master.restrict {E} (m : Master D G w) (d : MI.Down E) (s : E ⊆ D) :
    Master E G w where
  down := d
  uniform hn := m.uniform (s hn)
  zero hn := m.zero (s hn)
  one := m.one
  half := m.half
  neg hn := m.neg (s hn)
  add hn := m.add (s hn)
  mul hn := m.mul (s hn)
  dx hn := m.dx (s hn)
  mean hn := m.mean (s hn)
  proj hn := m.proj (s hn)
  lim hn := m.lim (s hn)

omit [Finite α] in
theorem yok_restrict {a v} : YOK (F.restrict D) n a v ↔ YOK F n a v :=
  ⟨fun h => ⟨h.ok, h.only, h.sane⟩, fun h => ⟨h.ok, h.only, h.sane⟩⟩

theorem Works.restrict (m : Works F L) (d : MI.Down D) (s : D ⊆ F.D) :
    Works (F.restrict D) L where
  master := m.master.restrict d s
  lambda := m.lambda
  lambda_price := m.lambda_price
  gain_pos := m.gain_pos
  gain_le := m.gain_le
  sane hn := m.sane (s hn)
  C hn hy := yok_restrict.mpr (m.C (s hn) (yok_restrict.mp hy))
  T hn hf ho := yok_restrict.mpr (m.T (s hn) hf ho)
  sane_lim hn hv := m.sane_lim (s hn) (fun k => yok_restrict.mp (hv k))
  contracts := m.contracts

omit [Finite α] in
theorem ThreadOK.restrict (hy : ThreadOK F y) (s : D ⊆ F.D) :
    ThreadOK (F.restrict D) y where
  zero := hy.zero
  yok hn a := yok_restrict.mpr (hy.yok (s hn) a)
  bounded hn := hy.bounded (s hn)

omit [Finite α] [∀ a, Finite (ι a)] [LinearOrder α] in
theorem Fits.restrict {E} (hg : Fits D G g) (s : E ⊆ D) : Fits E G g where
  ok hn := hg.ok (s hn)
  det := hg.det
  vol := hg.vol

omit [Finite α] [∀ a, Finite (ι a)] in
theorem Ground.restrict (hg : Ground F g) (s : D ⊆ F.D) :
    Ground (F.restrict D) g where
  fits := hg.fits.restrict s
  slow hn := hg.slow (s hn)
  bounded hn := hg.bounded (s hn)
  star := hg.star
  gw := hg.gw

theorem Ready.restrict (h : Ready F L g seed) (d : MI.Down D) (s : D ⊆ F.D) :
    Ready (F.restrict D) L g seed :=
  ⟨h.works.restrict d s, h.ground.restrict s, h.seed_ok.restrict s⟩

/-! ## Payments in axis weights -/

section

variable {t : Tariff σ} {p q : ℝ} {b : β} {u v : Threads σ ι}

omit [Finite α] [∀ a, Finite (ι a)] [LinearOrder α] in
theorem Weighed.through (h : Weighed F b t p u) (e : ∀ a, Series.Agree t.D (u a) (v a)) :
    Weighed F b t p v := by
  intro n hn h0 a
  rw [← e a hn]
  exact h hn h0 a

namespace Works

variable (m : Works F L)
include m

theorem wt_zero (b a) : F.wt b a p 0 :=
  (m.contracts b a).of_pay Price.zero

theorem weighed_zero : Weighed F b t p 0 :=
  fun _ _ _ a => m.wt_zero b a

theorem weighed_add (hu : Weighed F b t p u) (hv : Weighed F b t p v) :
    Weighed F b t p (u+v) :=
  fun _ hn h0 a => (m.contracts b a).add (hu hn h0 a) (hv hn h0 a)

theorem weighed_sub (hu : Weighed F b t p u) (hv : Weighed F b t p v) :
    Weighed F b t p (u-v) :=
  fun _ hn h0 a => (m.contracts b a).sub (hu hn h0 a) (hv hn h0 a)

theorem weighed_neg (hu : Weighed F b t p u) : Weighed F b t p (-u) := by
  simpa only [zero_sub] using m.weighed_sub m.weighed_zero hu

theorem weighed_mono (hu : Weighed F b t p u) (h : q ≤ p) : Weighed F b t q u :=
  fun _ hn h0 a => (m.contracts b a).mono (hu hn h0 a) (by gcongr)

theorem weighed_cheaper {s : Tariff σ} (hu : Weighed F b t p u) (hD : s.D ⊆ t.D)
    (h : ∀ n ∈ s.D, n ≠ 0 → s.p n + q ≤ t.p n + p) :
    Weighed F b s q u :=
  fun n hn h0 a => (m.contracts b a).mono (hu (hD hn) h0 a) (h n hn h0)

theorem weighed_sub_trans {r} (h : Weighed F b t p (u-v)) (h' : Weighed F b t p (v-r)) :
    Weighed F b t p (u-r) := by
  rw [← sub_add_sub_cancel u v r]
  exact m.weighed_add h h'

theorem weighed_sub_symm (h : Weighed F b t p (u-v)) : Weighed F b t p (v-u) := by
  simpa only [neg_sub] using m.weighed_neg h

theorem weighed_sum {κ : Type*} {s : Finset κ} {v : κ → Threads σ ι}
    (hv : ∀ i ∈ s, Weighed F b t p (v i)) :
    Weighed F b t p (∑ i ∈ s, v i) :=
  Finset.sum_induction _ _ (fun _ _ => m.weighed_add) m.weighed_zero hv

theorem paid (hu : Weighed F b t p u) (a) : Paid t p (u a) :=
  fun _ hn h0 => (m.contracts b a).pay (hu hn h0 a)

theorem weighed (hu : ∀ a, Paid t (p + F.w) (u a)) : Weighed F b t p u := by
  intro n hn h0 a
  apply (m.contracts b a).of_pay
  rw [add_assoc]
  exact hu a hn h0

open Filter

theorem wt_lim {a} {r : ℕ → GM ι} {f} (hr : ∀ᶠ k in atTop, F.wt b a p (r k))
    (hl : Convs r f) : F.wt b a p f := by
  obtain ⟨k,hk,hd⟩ := (hr.and (hl (p + F.w))).exists
  have h := (m.contracts b a).sub hk ((m.contracts b a).of_pay hd)
  rwa [sub_sub_cancel] at h

theorem weighed_lim {r : ℕ → Threads σ ι} (hr : ∀ᶠ k in atTop, Weighed F b t p (r k))
    (hl : ∀ n ∈ t.D, ∀ a, Convs (fun k => r k a n) (u a n)) :
    Weighed F b t p u :=
  fun n hn h0 a => m.wt_lim (hr.mono fun _ hk => hk hn h0 a) (hl n hn a)

end Works

omit [Finite α] [∀ a, Finite (ι a)] [LinearOrder α] in
theorem Funds.through {f g} (h : Funds F b t f u) (eg : Series.Agree t.D f g)
    (ev : ∀ a, Series.Agree t.D (u a) (v a)) :
    Funds F b t g v :=
  ⟨h.valid, h.sub, h.paid.through eg, h.weighed.through ev⟩

omit [Finite α] [∀ a, Finite (ι a)] [LinearOrder α] in
theorem Funds.restrict {g} (h : Funds F b t g u) (s : t.D ⊆ D) :
    Funds (F.restrict D) b t g u :=
  ⟨h.valid, s, h.paid, h.weighed⟩

end

/-! ## The stitched metric -/

section

variable {g g' : Meter σ ι} {y y' : Threads σ ι}

open Clocks

theorem proj_stitch (hg : Free Set.univ (g n)) (hy : ∀ a, Only a (y a n)) (a) :
    proj a (stitch g y n) = y a n := by
  let := Fintype.ofFinite α
  rw [stitch_apply, proj_add, (hg a (Set.mem_univ _)).proj_eq_zero, zero_add]
  exact proj_sum_only hy a

theorem mean_stitch (hg : Free Set.univ (g n)) (hy : ∀ a, Only a (y a n)) :
    before Set.univ (stitch g y n) = g n := by
  let := Fintype.ofFinite α
  rw [stitch_apply, before_add, hg.before_eq, before_sum_only hy, add_zero]

omit [∀ a, Finite (ι a)] [LinearOrder α]

theorem stitch_eq_of_zero (hy : ∀ a, y a n = 0) : stitch g y n = g n := by
  let := Fintype.ofFinite α
  simp only [stitch_apply, hy, Finset.sum_const_zero, add_zero]

theorem stitch_zero : stitch g (0 : Threads σ ι) = g :=
  Series.ext fun _ => stitch_eq_of_zero (fun _ => rfl)

theorem stitch_sub : stitch g y - stitch g' y' = stitch (g - g') (y - y') := by
  let := Fintype.ofFinite α
  apply Series.ext; intro n
  simp only [stitch_apply, Series.sub_apply, Pi.sub_apply, Finset.sum_sub_distrib]
  abel

variable {t : Tariff σ} {p : ℝ}

theorem Paid.stitch (hg : Paid t p g) (hy : ∀ a, Paid t p (y a)) : Paid t p (stitch g y) := by
  let := Fintype.ofFinite α
  intro n hn h0
  rw [stitch_apply]
  exact (hg hn h0).add (Price.sum fun a _ => hy a hn h0)

theorem Paid.stitch_sub (hg : Paid t p (g - g')) (hy : ∀ a, Paid t p (y a - y' a)) :
    Paid t p (Logic.stitch g y - Logic.stitch g' y') := by
  rw [Logic.stitch_sub]
  exact hg.stitch hy

end

namespace Ground

open Clocks

theorem proj_stitch (hg : Ground F g) (hy : ThreadOK F y) (hn : n ∈ F.D) (b a) :
    proj a (stitch (g b) (y b) n) = y b a n :=
  Logic.proj_stitch (hg.slow hn b) (fun a => (hy.yok hn a).only b) a

theorem mean_stitch (hg : Ground F g) (hy : ThreadOK F y) (hn : n ∈ F.D) (b) :
    before Set.univ (stitch (g b) (y b) n) = g b n :=
  Logic.mean_stitch (hg.slow hn b) (fun a => (hy.yok hn a).only b)

end Ground

theorem ThreadOK.stitch_zero (hy : ThreadOK F y) (b) (g : Meter σ ι) :
    stitch g (y b) 0 = g 0 :=
  stitch_eq_of_zero (hy.zero b)

namespace Works

variable (m : Works F L)
include m

theorem fits_stitch (hg : Ground F g) (hy : ThreadOK F y) :
    Fits F.D F.G (fun b => stitch (g b) (y b)) := by
  let := Fintype.ofFinite α
  apply hg.fits.extend (fun b => hy.stitch_zero b _)
  intro n hn
  have e : (fun b => stitch (g b) (y b) n) =
      (fun b => g b n) + ∑ a, fun b => y b a n := by
    funext b
    rw [stitch_apply, Pi.add_apply, Finset.sum_apply]
  rw [e]
  exact m.master.ok_add hn (hg.fits.ok hn)
    (m.master.ok_sum hn (fun a _ => (hy.yok hn a).ok))

section

variable [RawTheory] (hg : Ground F g)
include hg

theorem uniform_stitch (hy : ThreadOK F y) (hn : n ∈ F.D) (b) :
    UniformZ F.w (stitch (g b) (y b) n) :=
  m.master.ok_uniform hn ((m.fits_stitch hg hy).ok hn) b

variable {b : β} {t : Tariff σ}

theorem lit (hs : t.D ⊆ F.D) (hp : Paid t 0 (g b)) :
    Lit t F.w (g b) :=
  ⟨fun hn => hg.uniform m (hs hn) b, hg.star b, hp⟩

theorem lit_stitch (hy : ThreadOK F y) (hs : t.D ⊆ F.D) (hp : Paid t 0 (g b))
    (hw : Weighed F b t 0 (y b)) : Lit t F.w (stitch (g b) (y b)) where
  uniform hn := m.uniform_stitch hg hy (hs hn) b
  star z := by rw [hy.stitch_zero]; exact hg.star b z
  paid := hp.stitch (m.paid hw)

end
end Works

/-! ## On any finite part, some linear tariff always works -/

variable [Finite σ]

section

open Filter

omit [Zoom] in
theorem through_finite (n : MI σ) : (Set.Iic n).Finite :=
  (MI.cap n.size).finite_toSet.subset fun _ h => MI.mem_cap.mpr (MI.size_mono h)

omit [Zoom] in
private theorem cheap (D : Set (MI σ)) (hn : n ≠ 0) (p q r : ℝ) :
    ∀ᶠ c in atBot, (Tariff.linear D c r).p n + q ≤ p := by
  refine (eventually_le_atBot ((p-r-q) / n.size)).mono fun c hc => ?_
  have h : 0 < (n.size : ℝ) := by exact_mod_cast MI.size_pos.mpr hn
  rw [le_div_iff₀ h] at hc
  change c * n.size + r + q ≤ p
  linarith only [hc]

omit [Finite α] [∀ a, Finite (ι a)] in
theorem Ground.eventually_paid (hg : Ground F g) (hs : D ⊆ F.D) (hf : D.Finite) (r p : ℝ) :
    ∀ᶠ c in atBot, ∀ b, Paid (Tariff.linear D c r) p (g b) := by
  have h : ∀ᶠ c in atBot, ∀ n ∈ D, n ≠ 0 → ∀ b, Price ((Tariff.linear D c r).p n + p) (g b n) := by
    refine (eventually_all_finite hf).mpr fun n hn => ?_
    by_cases h0 : n = 0
    · exact .of_forall fun _ h => (h h0).elim
    obtain ⟨q,hq⟩ := hg.bounded (hs hn)
    exact (cheap D h0 q p r).mono fun _ hc _ b => (hq b).mono hc
  exact h.mono fun _ hc b n hn h0 => hc n hn h0 b

theorem ThreadOK.eventually_weighed (hy : ThreadOK F y) (m : Works F L)
    (hs : D ⊆ F.D) (hf : D.Finite) (r p : ℝ) :
    ∀ᶠ c in atBot, ∀ b, Weighed F b (Tariff.linear D c r) p (y b) := by
  have h : ∀ᶠ c in atBot, ∀ n ∈ D, n ≠ 0 → ∀ b a,
      F.wt b a ((Tariff.linear D c r).p n + p) (y b a n) := by
    refine (eventually_all_finite hf).mpr fun n hn => ?_
    by_cases h0 : n = 0
    · exact .of_forall fun _ h => (h h0).elim
    obtain ⟨q,hq⟩ := hy.bounded (hs hn)
    exact (cheap D h0 (q-F.w) p r).mono fun _ hc _ b a =>
      (m.contracts b a).of_pay ((hq b a).mono (le_sub_iff_add_le.mp hc))
  exact h.mono fun _ hc b n hn h0 => hc n hn h0 b

theorem Ready.eventually_funded (h : Ready F L g seed) (d : MI.Down D) (hs : D ⊆ F.D)
    (hf : D.Finite) {r} (hr : 10000*F.w ≤ r) :
    ∀ᶠ c in atBot, ∀ b, Funds F b (Tariff.linear D c r) (g b) (seed b) := by
  filter_upwards [h.ground.eventually_paid hs hf r 0, h.seed_ok.eventually_weighed h.works hs hf r 0]
    with c hg hy b
  exact ⟨Tariff.linear_valid d h.works.width_pos hr, hs, hg b, hy b⟩

theorem Ready.exists_funds (h : Ready F L g seed) (hn : n ∈ F.D) :
    ∃ t : Tariff σ, n ∈ t.D ∧ ∀ b, Funds F b t (g b) (seed b) :=
  let ⟨c,hc⟩ := (h.eventually_funded (D := Set.Iic n) (MI.down_le n)
    (fun _ hk => h.works.down.mem hn hk) (through_finite n) le_rfl).exists
  ⟨Tariff.linear (Set.Iic n) c _, le_refl n, hc⟩

end

/-! ## Using the main theorem -/

theorem Loom.corr_free (l : Loom ι) (g : Meter σ ι) (seed : Threads σ ι) (n) :
    Clocks.Free Set.univ (l.corr g seed n) := by
  rw [corr_apply]
  exact (Clocks.free_before _ _).sub (Clocks.free_before _ _)

theorem Correct.raw_fp (h : Correct F L g seed) (hn : n ∈ F.D) (b a) :
    (L b).solve (g b) (seed b) a n =
    seed b a n + ((L b).ops a).C ((L b).solve (g b) (seed b) a n) -
      ((L b).ops a).T
        (Clocks.proj a (dens (L b).Λ ((L b).fabric (g b) (seed b)) n)) := by
  refine (h.fp hn b a).trans ((h.turn_eq h.solve_ok hn b a).trans ?_)
  exact (L b).rawTurn_apply ..

namespace Ready

open Clocks

variable [Theory] (h : Ready F L g seed)
include h

theorem fabric_fits : Fits F.D F.G (fun b => (L b).fabric (g b) (seed b)) :=
  h.works.fits_stitch h.ground h.correct.solve_ok

theorem proj_fabric (hn : n ∈ F.D) (b a) :
    proj a ((L b).fabric (g b) (seed b) n) = (L b).solve (g b) (seed b) a n :=
  h.ground.proj_stitch h.correct.solve_ok hn b a

theorem mean_fabric (hn : n ∈ F.D) (b) :
    before Set.univ ((L b).fabric (g b) (seed b) n) = g b n :=
  h.ground.mean_stitch h.correct.solve_ok hn b

theorem fabric_bounded (hn : n ∈ F.D) :
    ∃ p, ∀ b, Price p ((L b).fabric (g b) (seed b) n) := by
  by_cases h0 : n = 0
  · simp only [h0, Loom.fabric_zero]
    exact h.ground.bounded h.works.down.zero
  obtain ⟨_,hm,hf⟩ := h.exists_funds hn
  exact ⟨_, fun b => (h.correct.bound (hf b)).fabric hm h0⟩

theorem corr_bounded (hn : n ∈ F.D) :
    ∃ p, ∀ b, Price p ((L b).corr (g b) (seed b) n) := by
  by_cases h0 : n = 0
  · exact ⟨0, fun b => by rw [h0, Loom.corr_zero]; exact Price.zero⟩
  obtain ⟨_,hm,hf⟩ := h.exists_funds hn
  exact ⟨_, fun b => (h.correct.bound (hf b)).corr hm h0⟩

theorem sane_Y (hn : n ∈ F.D) (b a) :
    (F.zone b a).saneY ((L b).solve (g b) (seed b) a n) :=
  (h.correct.solve_ok.yok hn a).sane b

theorem sane_F (hn : n ∈ F.D) (b a) :
    (F.zone b a).saneF (proj a (dens (L b).Λ ((L b).fabric (g b) (seed b)) n)) :=
  h.works.sane_proj hn (h.correct.dens_ok hn) b a

variable [RawTheory]

theorem solve_uniform (hn : n ∈ F.D) (b a) :
    UniformZ F.w ((L b).solve (g b) (seed b) a n) :=
  h.correct.solve_ok.uniform h.works hn b a

theorem fabric_uniform (hn : n ∈ F.D) (b) :
    UniformZ F.w ((L b).fabric (g b) (seed b) n) :=
  h.works.master.ok_uniform hn (h.correct.fabric_ok hn) b

theorem dens_uniform (hn : n ∈ F.D) (b) :
    UniformZ F.w (dens (L b).Λ ((L b).fabric (g b) (seed b)) n) :=
  h.works.master.ok_uniform hn (h.correct.dens_ok hn) b

theorem corr_uniform (hn : n ∈ F.D) (b) :
    UniformZ F.w ((L b).corr (g b) (seed b) n) :=
  h.works.master.ok_uniform hn (h.correct.corr_ok hn) b

theorem fabric_lit {b t} (hf : Funds F b t (g b) (seed b)) :
    Lit t F.w ((L b).fabric (g b) (seed b)) :=
  h.works.lit_stitch h.ground h.correct.solve_ok hf.sub hf.paid (h.correct.bound hf).weighed

theorem dens_bounded [ArcTheory] (hn : n ∈ F.D) :
    ∃ p, ∀ b, Price p (dens (L b).Λ ((L b).fabric (g b) (seed b)) n) := by
  obtain ⟨t,hm,hf⟩ := h.exists_funds hn
  exact ⟨_, fun b =>
    (((h.fabric_lit (hf b)).refl (d := 0)).dens (hf b).valid.modest
      (h.works.lambda_price b) hm).left⟩

end Ready

/-! ## No seeds, no waves -/

namespace Loom

open Clocks

variable {l : Loom ι} {g : Meter σ ι} {seed : Threads σ ι}
variable (hop : ∀ a, (l.ops a).C 0 = 0 ∧ (l.ops a).T 0 = 0)
variable (hg : ∀ m < n, Free Set.univ (g m)) (hs : ∀ m ≤ n, ∀ a, seed a m = 0)

variable [RawTheory]
include hop hg hs

theorem trial_eq_zero (k a) : l.trial g seed k a n = 0 := by
  induction k generalizing n a with
  | zero => rw [trial_zero]; rfl
  | succ k ih =>
    have hfree : Free Set.univ (quad l.Λ (stitch g (l.trial g seed k)) n) := by
      refine quad_free _ fun m hm => ?_
      have h0 : ∀ a, l.trial g seed k a m = 0 :=
        ih (fun i hi => hg i (hi.trans hm)) (fun i hi => hs i (hi.trans hm.le))
      rw [stitch_eq_of_zero h0]
      exact hg m hm
    rw [trial_succ]
    by_cases h0 : n = 0
    · rw [h0, turn_zero]
    rw [turn_of_ne _ _ _ _ _ h0, hs n le_rfl a, ih hg hs a, (hop a).1, Raw.lin_zero,
        (hfree a (Set.mem_univ _)).proj_eq_zero, add_zero, (hop a).2, sub_self]

theorem solve_eq_zero (a) : l.solve g seed a n = 0 := by
  rw [solve_apply]
  simp only [trial_eq_zero hop hg hs]
  exact (convs_profileLimit ⟨0,.const 0⟩).uniq (.const 0)

theorem fabric_of_zero : l.fabric g seed n = g n :=
  stitch_eq_of_zero (solve_eq_zero hop hg hs)

omit hs in
theorem corr_eq_zero (hs : ∀ m < n, ∀ a, seed a m = 0) :
    l.corr g seed n = 0 := by
  have e : ∀ m < n, l.fabric g seed m = g m :=
    fun m hm => fabric_of_zero hop (fun i hi => hg i (hi.trans hm))
      (fun i hi => hs i (hi.trans_lt hm))
  rw [corr_apply, quad_causal _ e, sub_self]

end Loom

omit [Finite σ] in
theorem Works.op_zero (m : Works F L) (b a) :
    ((L b).ops a).C 0 = 0 ∧ ((L b).ops a).T 0 = 0 :=
  ⟨(m.linear b a).C_zero, (m.linear b a).T_zero⟩

namespace Ready

variable [RawTheory] (h : Ready F L g seed) (hn : n ∈ F.D) {b : β}
include h hn

theorem solve_eq_zero (hs : ∀ m ≤ n, ∀ a, seed b a m = 0) (a) :
    (L b).solve (g b) (seed b) a n = 0 :=
  Loom.solve_eq_zero (h.works.op_zero b)
    (fun _ hm => h.ground.slow (h.works.down.mem hn hm.le) b) hs a

theorem corr_eq_zero (hs : ∀ m < n, ∀ a, seed b a m = 0) :
    (L b).corr (g b) (seed b) n = 0 :=
  Loom.corr_eq_zero (h.works.op_zero b)
    (fun _ hm => h.ground.slow (h.works.down.mem hn hm.le) b) hs

end Ready

/-! ## Evaluation: exact fixed point

The formal density need **not** give the true Einstein density of the evaluated
metric. What is exact: evaluating the formal density gives a density satisfying
all the projected fixed point relations. Later, closeness to the true Einstein
density is only needed at the base of the layer tower.
-/

namespace Ready

open Clocks

variable [Theory] (h : Ready F L g seed)
variable {d : ℕ} (hd : ∀ n : MI σ, n.size ≤ d → n ∈ F.D)
include h hd

theorem proj_eval_fabric (b a) :
    proj a (Series.eval d ((L b).fabric (g b) (seed b))) =
      Series.eval d ((L b).solve (g b) (seed b) a) := by
  rw [Series.eval, proj_sum, Series.eval]
  exact Finset.sum_congr rfl fun n hn => h.proj_fabric (hd n (MI.mem_cap.mp hn)) b a

theorem mean_eval_fabric (b) :
    before Set.univ (Series.eval d ((L b).fabric (g b) (seed b))) =
      Series.eval d (g b) := by
  rw [Series.eval, before_sum, Series.eval]
  exact Finset.sum_congr rfl fun n hn => h.mean_fabric (hd n (MI.mem_cap.mp hn)) b

theorem mean_eval_dens (b) :
    before Set.univ (Series.eval d (dens (L b).Λ ((L b).fabric (g b) (seed b)))) =
      Series.eval d (dens (L b).Λ (g b)) +
      Series.eval d ((L b).corr (g b) (seed b)) := by
  rw [Series.eval, before_sum, Series.eval, Series.eval, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun n hn => h.correct.effective (hd n (MI.mem_cap.mp hn)) b

theorem sane_eval_Y (b a) :
    (F.zone b a).saneY (Series.eval d ((L b).solve (g b) (seed b) a)) :=
  (h.works.linear b a).sumY fun n hn => h.sane_Y (hd n (MI.mem_cap.mp hn)) b a

theorem sane_eval_F (b a) :
    (F.zone b a).saneF
      (proj a (Series.eval d (dens (L b).Λ ((L b).fabric (g b) (seed b))))) := by
  rw [Series.eval, proj_sum]
  exact (h.works.linear b a).sumF fun n hn => h.sane_F (hd n (MI.mem_cap.mp hn)) b a

theorem eval_fp (b a) :
    Series.eval d ((L b).solve (g b) (seed b) a) =
      Series.eval d (seed b a) +
      ((L b).ops a).C (Series.eval d ((L b).solve (g b) (seed b) a)) -
      ((L b).ops a).T (proj a (Series.eval d (dens (L b).Λ ((L b).fabric (g b) (seed b))))) := by
  simp only [Series.eval, proj_sum]
  rw [(h.works.linear b a).C_sum (fun n hn => h.sane_Y (hd n (MI.mem_cap.mp hn)) b a),
      (h.works.linear b a).T_sum (fun n hn => h.sane_F (hd n (MI.mem_cap.mp hn)) b a),
      ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun n hn => h.correct.raw_fp (hd n (MI.mem_cap.mp hn)) b a

variable [RawTheory]

theorem uniform_eval_fabric (b) :
    UniformZ F.w (Series.eval d ((L b).fabric (g b) (seed b))) :=
  UniformZ.sum fun n hn => h.fabric_uniform (hd n (MI.mem_cap.mp hn)) b

theorem uniform_eval_dens (b) :
    UniformZ F.w (Series.eval d (dens (L b).Λ ((L b).fabric (g b) (seed b)))) :=
  UniformZ.sum fun n hn => h.dens_uniform (hd n (MI.mem_cap.mp hn)) b

end Ready

end

/-! ## Whole-series identities across a solution

The scalar property `P` sees a family at a time and is compatible
with nonlinear algebra, differentiation and limits (`Web`).
We build on the grammar lemma and iterate.

`P` need **not** be coefficientwise, nor preserved by excision:
for the correction, we use the effective equation rather than its
defining formula. The checks at operators can use qualifications
of each coefficient.
-/

open ZoomCalc Clocks

variable [Zoom] {σ β α : Type} {ι : α → Type} [Finite σ]

/-- Apply an operation to every coefficient. -/
def operate (op : GM ι → GM ι) (g : Meter σ ι) : Meter σ ι := ⟨fun n => op (g n)⟩

variable {P : WebRule σ β ι}

namespace Web

variable {D : Set (MI σ)} (w : Web D P)
variable {f g : β → Meter σ ι}
include w

theorem congr {r r'} (hr : P r) (e : ∀ b, Series.Agree D (r b) (r' b)) : P r' := by
  refine w.lim (fun _ => hr) fun n hn => ?_
  have he : (fun b => r b n) = fun b => r' b n := funext fun b => e b hn
  rw [← he]
  exact .const _

theorem entries_congr (hf : Entries P f) (e : ∀ b, Series.Agree D (f b) (g b)) :
    Entries P g :=
  fun i j => w.congr (hf i j) fun b _ hn =>
    funext fun z => congrArg (fun v => v z i j) (e b hn)

theorem entries_zero : Entries P 0 := fun _ _ => w.zero

theorem entries_neg (hf : Entries P f) : Entries P (-f) := fun i j => w.neg (hf i j)

theorem entries_add (hf : Entries P f) (hg : Entries P g) : Entries P (f + g) :=
  fun i j => w.add (hf i j) (hg i j)

theorem entries_sub (hf : Entries P f) (hg : Entries P g) : Entries P (f - g) := by
  rw [sub_eq_add_neg]
  exact w.entries_add hf (w.entries_neg hg)

theorem entries_sum {κ : Type*} {s : Finset κ} {v : κ → β → Meter σ ι}
    (hv : ∀ i ∈ s, Entries P (v i)) :
    Entries P (∑ i ∈ s, v i) :=
  Finset.sum_induction _ _ (fun _ _ => w.entries_add) w.entries_zero hv

theorem entries_lim {v : ℕ → β → Meter σ ι} (hv : ∀ k, Entries P (v k))
    (hl : ∀ n ∈ D, Convs (fun k b => v k b n) (fun b => g b n)) : Entries P g :=
  fun i j => w.lim (fun k => hv k i j) fun n hn p =>
    (hl n hn p).mono fun _ hk b z => hk b z i j

theorem stitch_input [Finite α] {y : β → Threads σ ι}
    (hg : WebInput P g)
    (hz : ∀ b a, y b a 0 = 0)
    (hy : ∀ a, Entries P (fun b => y b a)) :
    WebInput P (fun b => stitch (g b) (y b)) where
  entries := by
    let := Fintype.ofFinite α
    have e : (fun b => stitch (g b) (y b)) = g + ∑ a, fun b => y b a := by
      funext b; apply Series.ext; intro n
      rw [stitch_apply, Pi.add_apply, Finset.sum_apply, Series.add_apply, Series.sum_apply]
    rw [e]
    exact w.entries_add hg.entries (w.entries_sum (fun a _ => hy a))
  det := by simp only [stitch_eq_of_zero (hz _)]; exact hg.det
  vol := by simp only [stitch_eq_of_zero (hz _)]; exact hg.vol

end Web

variable [Finite α] [∀ a, Finite (ι a)] [LinearOrder α]

/-- A whole-series invariant compatible with the operators of the loom. -/
structure Net (F : Frame σ β ι) (L : β → Loom ι) (P : WebRule σ β ι) : Prop where
  web : Web F.D P
  lambda : P (fun b => Series.C (fun _ => (L b).Λ))
  proj {f : β → Meter σ ι} : (∀ n ∈ F.D, OK F.G n (fun b => f b n)) →
    Entries P f → ∀ a, Entries P (fun b => operate (proj a) (f b))
  mean {f : β → Meter σ ι} : (∀ n ∈ F.D, OK F.G n (fun b => f b n)) →
    Entries P f → Entries P (fun b => operate (before Set.univ) (f b))
  C {a} {f : β → Meter σ ι} : (∀ n ∈ F.D, YOK F n a (fun b => f b n)) →
    Entries P f → Entries P (fun b => operate ((L b).ops a).C (f b))
  T {a} {f : β → Meter σ ι} : (∀ n ∈ F.D, OK F.G n (fun b => f b n)) →
    (∀ n ∈ F.D, ∀ b, Only a (f b n)) →
    Entries P f → Entries P (fun b => operate ((L b).ops a).T (f b))

namespace Net

variable [Theory] {F : Frame σ β ι} {L : β → Loom ι}
variable {g : β → Meter σ ι} {seed : β → Threads σ ι}
variable (w : Net F L P) (h : Ready F L g seed) (hg : WebInput P g)
variable (hs : ∀ a, Entries P (fun b => seed b a))
include w h hg hs

theorem turn_entries {y} (hy : ThreadOK F y)
    (he : ∀ a, Entries P (fun b => y b a)) (a) :
    Entries P (fun b => (L b).turn (g b) (seed b) (y b) a) := by
  let m := h.works.master
  let f (b) := dens (L b).Λ (stitch (g b) (y b))
  have hf : ∀ n ∈ F.D, OK F.G n (fun b => f b n) :=
    fun _ hn => m.ok_dens _ h.works.lambda (h.works.fits_stitch h.ground hy) hn
  have hef : Entries P f := by
    apply w.web.dens_entries (w.web.stitch_input hg hy.zero he) _ w.lambda
    intro b z
    rw [hy.stitch_zero]
    exact (h.ground.star b z).det_ne
  have hep := w.proj hf hef a
  have hc := w.C (fun _ hn => hy.yok hn a) (he a)
  have ht := w.T (fun _ hn => m.ok_proj hn (hf _ hn) a)
    (fun _ _ _ => only_proj a _) hep
  refine w.web.entries_congr (w.web.entries_sub (w.web.entries_add (hs a) hc) ht) ?_
  intro b n hn
  rw [h.correct.turn_eq hy hn b a, Loom.rawTurn_apply]
  rfl

theorem trial_entries (k a) :
    Entries P (fun b => (L b).trial (g b) (seed b) k a) := by
  induction k generalizing a with
  | zero =>
    simp only [Loom.trial_zero]
    exact w.web.entries_zero
  | succ k ih =>
    simp only [Loom.trial_succ]
    exact w.turn_entries h hg hs (h.correct.trial_ok k) ih a

theorem solve_entries (a) : Entries P (fun b => (L b).solve (g b) (seed b) a) :=
  w.web.entries_lim (fun k => w.trial_entries h hg hs k a)
    (fun _ hn => h.correct.limit hn a)

theorem fabric_input : WebInput P (fun b => (L b).fabric (g b) (seed b)) :=
  w.web.stitch_input hg h.correct.solve_ok.zero (w.solve_entries h hg hs)

theorem dens_entries : Entries P (fun b => dens (L b).Λ ((L b).fabric (g b) (seed b))) := by
  apply w.web.dens_entries (w.fabric_input h hg hs) _ w.lambda
  intro b z
  rw [Loom.fabric_zero]
  exact (h.ground.star b z).det_ne

theorem corr_entries : Entries P (fun b => (L b).corr (g b) (seed b)) := by
  have h₁ := w.mean (fun _ hn => h.correct.dens_ok hn) (w.dens_entries h hg hs)
  have h₂ := w.web.dens_entries hg (fun b z => (h.ground.star b z).det_ne) w.lambda
  refine w.web.entries_congr (w.web.entries_sub h₁ h₂) ?_
  intro b n hn
  change before Set.univ _ - _ = _
  rw [h.correct.effective hn b, add_sub_cancel_left]

end Net

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Logic
