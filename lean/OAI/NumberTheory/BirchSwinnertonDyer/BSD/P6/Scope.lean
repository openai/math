module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Epoch.Oven
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.EvalTwin
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Telescope.Model.Rapid
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.RankApproxBan
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.ExactRank
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.StaticExact

/-!
# Rank through depth cuts

To obtain the thin-generator estimate we bound the rank of a
respected depth cut, which catches all row-column tests. This in
turn reduces through cable presentation to the rank of certain
bands. In the oven budget we pay the loss of depth and the headers
with very little slack in the exponent.
-/

namespace OAI.NumberTheory.BirchSwinnertonDyer

namespace BSD.P6.Scope

open _root_.CategoryTheory CategoryTheory Log BSD.Bound P3.Telescope Model P3.Vol

noncomputable section

variable {P : Probe} [P.Saturated] {I : Type} {W : Ban ℝ P}

private abbrev frame (W : Ban ℝ P) := Ban.evalRaw (RingHom.id (End W))

private lemma rank_test {X Y : Raw (End W)} (f : X ⟶ Y) {A B : Ban ℝ P}
    (u : X.shape → (A ⟶ W)) (v : Y.shape → (W ⟶ B)) :
    Ban.rk (∑ y, (∑ x, u x ≫ f.matrix y x) ≫ v y) ≤ Ban.rk ((frame W).map f) := by
  let ρ := RingHom.id (End W)
  let U := ∑ x, u x ≫ Ban.evalIncl ρ X x
  let V := ∑ y, Ban.evalProj ρ Y y ≫ v y
  set g := (frame W).map f
  apply le_trans _ ((Ban.rk_comp_le_right U (g ≫ V)).trans (Ban.rk_comp_le_left _ _))
  apply le_of_eq; apply congrArg
  simp only [V,Preadditive.comp_sum,U,Preadditive.sum_comp,Category.assoc]
  refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun x _ => ?_
  rw [Ban.evalIncl_map_proj_assoc ρ f x y]
  rfl

private lemma tsum_prefix {C : Type*} [AddCommMonoid C] [TopologicalSpace C]
    (x : RList) (d : ℕ) (g : x → C) (h : ∀ i, d < x.d i → g i = 0) :
    ∑' i, g i = ∑ i : x.cut d, g i.val := by
  rw [← tsum_fintype (L := .unconditional _)]
  exact ((Subtype.val_injective (p := fun i => x.d i ≤ d)).tsum_eq
    fun i hi => ⟨⟨i,le_of_not_gt fun k => hi (h i k)⟩,rfl⟩).symm

private abbrev eval (b : PBase W I) (i : I) :=
  Proj.eval b.arch.ctrl i ⋙ frame W

private lemma needle_cut {b : PBase W I} {X Y : PCat b} (f : X ⟶ Y) (i : I)
    {d e : PLevel b.u} (h : f.floor.Respects d e) {L H}
    (le : L ≤ (e i : ℝ))
    (rank : Ban.rk ((eval b i).map (f.cut d e)) ≤ ENNReal.ofReal H) :
    Needle (ray ((PCat.evalTwin b i).map f)) L H := by
  intro A B u v hv
  change X.l i → (A ⟶ W) at u
  change Y.l i → (W ⟶ B) at v
  change ∀ y, L < (((Y.l i).d y : ℤ) : ℝ) → v y = 0 at hv
  change Ban.rk (∑' y, (∑' x, u x ≫ f.floor i y x) ≫ v y) ≤ _
  rw [tsum_prefix (Y.l i) (e i) _ (fun y hy => by
    rw [hv y (le.trans_lt (by exact_mod_cast hy)),Limits.comp_zero])]
  refine le_trans ?_ ((rank_test ((Proj.eval b.arch.ctrl i).map (f.cut d e))
    (fun x => u x.val) (fun y => v y.val)).trans rank)
  apply le_of_eq; apply congrArg
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [tsum_prefix (X.l i) (d i) _ (fun x hx => by
    rw [h i y.val x y.property hx]; exact Limits.comp_zero ..)]
  rfl

private lemma rank_square {C : Type*} [Category* C] {A B X Y : C}
    (F : C ⥤ Ban ℝ P) (p : A ⟶ X) (q : B ⟶ Y)
    (g : A ⟶ B) (f : X ⟶ Y) [IsSplitEpi p] (h : p ≫ f = g ≫ q) :
    Ban.rk (F.map f) ≤ Ban.rk (F.map g) := by
  conv_lhs => rw [← Category.id_comp f, ← IsSplitEpi.id p, Category.assoc,h,
    F.map_comp,F.map_comp]
  exact (Ban.rk_comp_le_right ..).trans (Ban.rk_comp_le_left ..)

open P4 Cable

private lemma rank_eval (e : Epoch) {X Y : Raw e.R.A} (f : X ⟶ Y) :
    Ban.rk ((frame e.R.W.arch).map (e.signal.realize.map f)) =
      ENNReal.ofReal (e.R.rankA.raw f) := by
  let ρ := e.signal.ρ.f
  have h := Ban.finite_evalRaw ρ e.R.W.finite X
  change Ban.rk ((Ban.evalRaw ρ).map f) =
    ENNReal.ofReal (Ban.evalMatRank ρ f.matrix)
  rw [Ban.evalMatRank_matrix ρ e.R.W.finite, Ban.arrowRank,
    ← Ban.rk_toReal_eq_dim_image h, ENNReal.ofReal_toReal (Ban.rk_ne_top h _)]

section pin

variable {e : Epoch} {b : PBase e.R.W.arch I}
    {X : I → Oval (Place ℚ) e.R.A} {f : ∀ i, (X i).wide ⟶ (X i).wide}
    (hx : e.signal.Ready b X) (hf : e.signal.ReadyMap b 0 f)

public abbrev DensityBound (e : Epoch) {Z : Wide (Place ℚ) (Raw e.R.A)}
    (g : Z ⟶ Z) (c : ℝ) : Prop :=
  ∀ ⦃l r l' r'⦄ (h : (g.localMap .two).Allows l l') (k : (g.localMap .two).Allows r r'),
    e.R.rankA.raw ((g.localMap .two).app h k) ≤ c * max (r-l) 0

private lemma pin {d t k u : PLevel b.u} (p : e.signal.Gates b X d t)
    (q : e.signal.Gates b X k u)
    (hl : ∀ i, ((f i).localMap .two).Allows (-(t i : ℝ)) (-(u i : ℝ)))
    (ha : ∀ i, (f i).Allows (e.station.low (d i)) (e.station.low (k i)))
    (i : I) {c} (h : DensityBound e (f i) c) :
    Needle (ray ((PCat.evalTwin b i).map (hx.mapY hx hf))) (k i)
      (c * ((d i : ℝ) + t i)) := by
  apply needle_cut _ i
    (hx.mapY_respects hx hf (p.head hx.toGood) (q.head hx.toGood) ha) le_rfl
  have hr (i) : ((f i).localMap e.station.p).Allows (d i) (k i) := by
    simpa only [Station.low,e.station.diag_mem _ e.station.p_mem,neg_neg] using ha i e.station.p
  apply (rank_square (eval b i) _ _ _ _ (hx.bandTo_cut hx hf p q hl hr ha)).trans
  apply (rank_eval e (((f i).localMap .two).app (hl i) (hr i))).le.trans
  apply ENNReal.ofReal_le_ofReal
  have := h (hl i) (hr i)
  rw [sub_neg_eq_add,max_eq_left (by positivity)] at this
  exact this

private lemma pin_one (i : I) (d k : ℕ) (hd : (X i).head ≤ d) (hk : (X i).head ≤ k)
    (ha : (f i).Allows (e.station.low d) (e.station.low k))
    {c} (h : DensityBound e (f i) c) :
    Needle (ray ((PCat.evalTwin b i).map (hx.mapY hx hf))) k
      (c * ((e.station.S.card + 2 : ℝ) * d)) := by
  let t := d + e.station.S.card*d
  obtain ⟨l,hl⟩ := ((f i).localMap .two).low (-(t : ℝ))
  let u := max ((X i).head + e.station.S.card*k) ⌈-l⌉₊
  have eq : (e.station.S.card + 2 : ℝ) * d = (d : ℝ) + t := by unfold t; push_cast; ring
  rw [eq]
  exact pin (d := .const _ d) (t := .const _ t) (k := .const _ k) (u := .const _ u)
    (hx.reindex (b.can_point i)) (hf.reindex (b.can_point i))
    ⟨fun _ => .of_le hd (Nat.add_le_add_right hd _)⟩
    ⟨fun _ => .of_le hk (le_max_left ..)⟩
    (fun _ => hl.mono le_rfl (neg_le.mp ((Nat.le_ceil _).trans (Nat.cast_le.mpr (le_max_right ..)))))
    (fun _ => ha) () h

end pin

open Epoch Prominence Furnace Real

public abbrev base (e : Epoch) (s : Finset ℝ) {d : I → ℝ} (hd : ∀ i, 0 ≤ d i) :=
  e.base s (oven hd)

public abbrev instrument (e : Epoch) :=
  Model.meter (Ban ℝ e.R.P.up) Furnace.nonneg

variable {e : Epoch} {s : Finset ℝ} {d : I → ℝ} {hd : ∀ i, 0 ≤ d i}

private lemma bill_bound {ε : ℝ} (hε : 0 < ε) {w} (h : (base e s hd).Bill w) :
    ∃ k, 0 < k ∧ ∀ i, w i ≤ k * exp ((exponent+ε) * d i) := by
  obtain ⟨P,p⟩ := h
  obtain ⟨n,hn⟩ := (P.comp (Growth.const ε⁻¹ * Growth.id)).power
  have hfac : 0 < (n.factorial : ℝ) := by exact_mod_cast n.factorial_pos
  refine ⟨n.factorial * exp 2,by positivity,fun i => ?_⟩
  have hi : w i / exp (exponent * d i) ≤ P (d i) := by
    have := (le_abs_self _).trans (p i)
    change _ ≤ P |d i| at this
    rwa [abs_of_nonneg (hd i)] at this
  have h0 := mul_nonneg hε.le (hd i)
  specialize hn _ h0
  rw [Growth.comp_apply, Growth.mul_apply, Growth.const_apply,
    abs_of_pos (inv_pos.mpr hε), Growth.id_apply, max_eq_right h0,
    inv_mul_cancel_left₀ hε.ne'] at hn
  have he := (div_le_iff₀ hfac).mp (pow_div_factorial_le_exp (2 + ε * d i)
    (add_nonneg (by norm_num) h0) n)
  apply le_trans ((div_le_iff₀ (exp_pos _)).mp ((hi.trans hn).trans he))
  rw [add_mul, exp_add, exp_add]
  exact le_of_eq (by ring)

section
variable {X Y : PCat (base e s hd)} (f : X ⟶ Y)

open SharedCat in
public theorem rapid {a : ℝ} (hf : Del a f) :
    Rapid exponent d a (fun i => (PCat.evalTwin _ i).map f) := by
  obtain ⟨K,hK,_,h⟩ := hf
  let l := Depth.Label.single a K (zero_lt_one.trans_le hK)
  have eq : bill exponent d l = (base e s hd).label a hK := by
    funext i; rw [bill,abs_of_nonneg (hd i)]; rfl
  exact ⟨l,le_rfl,eq.symm ▸ (h.receipt X.format Y.format hK)⟩

private lemma paid :
    Paid exponent d 0 (fun i => ray ((PCat.evalTwin _ i).map f)) := by
  obtain ⟨_,hf⟩ := SharedCat.exists_del f
  exact (rapid f hf).paid

public theorem good : (instrument e).Good d (fun i => (PCat.evalTwin _ i).map f) :=
  (paid f).funded

private lemma of_static (h : f.Static) (i y x n) :
    ray ((PCat.evalTwin _ i).map f) y x (n + 1) = 0 := by
  change Formal.coeff (f.mat i y x) _ = 0
  rw [h]
  rfl

end

variable {X : I → Oval (Place ℚ) e.R.A} {f : ∀ i, (X i).wide ⟶ (X i).wide}
    (hx : e.signal.Ready (base e s hd) X)
    (hf : e.signal.ReadyMap (base e s hd) 0 f)

/-- The depth rank bound. Test length L, plus additive slack at
rate exponent+ε (for loss and heads). -/
private theorem digits {ε : ℝ} (hε : 0 < ε) :
    ∃ K, 0 < K ∧ ∀ i L, 0 ≤ L → ∀ c, 0 ≤ c → DensityBound e (f i) c →
    Needle (ray ((PCat.evalTwin _ i).map (hx.mapY hx hf))) L
      (c * (K * (L + exp ((exponent+ε) * d i)))) := by
  obtain ⟨w,b,n,p⟩ := hf.book
  obtain ⟨k,hk,bound⟩ := bill_bound hε (hx.bill.add b)
  refine ⟨(e.station.S.card + 2 : ℝ) * (k+2),by positivity,
    fun i L hL c hc h => ?_⟩
  let H := (X i).head
  let N := H + ⌈L⌉₊
  let D := N + ⌈w i⌉₊
  have allow : (f i).Allows (e.station.low D) (e.station.low N) := by
    apply p i D N (by positivity)
    simpa [D] using Nat.le_ceil (w i)
  apply (pin_one hx hf i D N (by omega) (by omega) allow h).mono
  · exact (Nat.le_ceil L).trans (Nat.cast_le.mpr (by omega))
  rw [mul_assoc (_+2) (k+2)]
  gcongr
  have he := one_le_exp_iff.mpr (mul_nonneg
    (add_nonneg Furnace.nonneg hε.le) (hd i))
  have hi : (H : ℝ) + w i ≤ k * exp ((exponent+ε) * d i) := bound i
  dsimp only [D,N]
  push_cast
  linarith [Nat.ceil_lt_add_one hL, Nat.ceil_lt_add_one (n i),mul_nonneg hk.le hL]

public theorem thin {K p} (hK : 0 ≤ K) (hp : exponent+1 < p)
    (h : ∀ i, DensityBound e (f i) (K * exp (-p * d i))) :
    (instrument e).Thin d (fun i => (PCat.evalTwin _ i).map (hx.mapY hx hf)) := by
  let ε := (p - (exponent+1))/2
  have hε : 0 < ε := by unfold ε; linarith
  refine ⟨paid (hx.mapY hx hf),of_static _ (hx.mapY_static hx hf), ε, hε, fun c hc => ?_⟩
  obtain ⟨B,hB,b⟩ := digits hx hf hε
  refine ⟨(K+1) * (B * (c+1)), by positivity, fun i t ht => ?_⟩
  rw [abs_of_nonneg (hd i)]
  apply (b i _ (by positivity) _ (by positivity) (h i)).mono le_rfl
  set E := exp ((exponent+ε) * d i)
  have hE : 1 ≤ E := one_le_exp_iff.mpr (mul_nonneg
    (add_nonneg Furnace.nonneg hε.le) (hd i))
  have merge : exp (-p * d i) * E ≤ exp (-(1+ε) * d i) := by
    unfold E
    rw [← exp_add,← add_mul]
    exact exp_le_exp.mpr (mul_le_mul_of_nonneg_right (by unfold ε; linarith) (hd i))
  calc
    _ ≤ K * exp (-p * d i) * (B * (c * (t * E + E) + (t * E + E))) := by
      gcongr
      · exact le_mul_of_one_le_right ht hE
      · exact le_add_of_nonneg_left (by positivity)
    _ = K * (B * (c+1)) * (exp (-p * d i) * E) * (1+t) := by ring
    _ ≤ _ := by gcongr; exact le_add_of_nonneg_right zero_le_one

end
end BSD.P6.Scope

/-! ## Removal residuals -/

namespace BSD.P6.Epoch

open _root_.CategoryTheory CategoryTheory Log P4 Wide Cable SharedCat P3.Stars P3.Telescope Real

variable {e : Epoch} {s J : Finset ℝ}

/-- Band read of a residual unchanged after precomposing the marked band residual:
the read kills insertions of marked labels. -/
private lemma swallow {V : Type} [Nonempty V] {C : Type*} [Category* C] [Preadditive C]
    {X : Subsets J ⥤ Wide V C} (p : Static X) (r : Removals X)
    {v} (clear : ClearAt r v) (l : List ℝ) (t : Subsets J)
    {x y x' y'} (a : (((r.residual l).app t).localMap v).Allows x x')
    (b : (((r.residual l).app t).localMap v).Allows y y') :
    let f := (((r.residual l).app t).localMap v).app a b
    ((clear.band p x y).residual l).app t ≫ f = f := by
  dsimp only
  by_cases h : ∀ i ∈ l, i ∈ t.val
  · apply Removals.residual_comp _ h
    intro i m u d
    rw [Static.B_map, Band.Hom.app_app]
    exact (Band.Hom.congr_app (congrArg (·.localMap v)
      (r.map_residual_eq_zero m d.notMem d.hom)) _ _).trans (Band.Hom.app_zero ..)
  push Not at h
  obtain ⟨i,m,k⟩ := h
  have z : (((r.residual l).app t).localMap v) = 0 :=
    congrArg (·.localMap v) (r.residual_zero m k)
  rw [Band.Hom.congr_app z, Band.Hom.app_zero]
  exact Limits.comp_zero

private lemma swallow_rank (hs : e.Zone s) (q : ℝ)
    {E : Insertion (short s) J} (w : e.Sweet E)
    {c d} (gap : Gap (fun _ => e.R.b) c d E)
    (l : List ℝ) (nd : l.Nodup) (t : Subsets J) :
    Scope.DensityBound e (((w.insertRemovals hs none q).residual l).app t)
      (e.eclipse s c l.length * exp (-(l.length : ℝ) * d)) := by
  have p : Static (e.insertWire hs none q E) :=
    ⟨fun _ _ f => e.insertSpin_fits hs none q E f⟩
  have clear : ClearAt (w.insertRemovals hs none q) .two :=
    ⟨fun _ _ _ d => (w.burst d).unplug_two hs none q⟩
  intro x y x' y' a b
  rw [← swallow p _ clear l t a b]
  exact (e.R.rankA.raw_comp_le_left ..).trans
    (gap_rank gap hs q .two x y (clear.band p x y) (fun _ => rfl) l nd t)

variable {I : Type}

section
variable {b : PBase e.R.W.arch I} {X Y Z : I → Oval (Place ℚ) e.R.A}
    {hx : e.signal.Ready b X} {hy : e.signal.Ready b Y} {hz : e.signal.Ready b Z}

/-- Static image relation for positive ports. -/
private def Pair (hx : e.signal.Ready b X) (hy : e.signal.Ready b Y)
    (f : ∀ i, (X i).wide ⟶ (Y i).wide) (u : hx.y ⟶ hy.y) : Prop :=
  ∃ h : e.signal.ReadyMap b 0 f, hx.mapY hy h = u

private lemma Pair.id : Pair hx hx (fun _ => 𝟙 _) (𝟙 _) :=
  ⟨_,hx.mapY_id⟩
private lemma Pair.zero : Pair hx hy (fun _ => 0) 0 :=
  ⟨_,hx.mapY_zero hy⟩
private lemma Pair.sub {f g u v} (h : Pair hx hy f u) (k : Pair hx hy g v) :
    Pair hx hy (fun i => f i - g i) (u-v) := by
  obtain ⟨h,rfl⟩ := h
  obtain ⟨k,rfl⟩ := k
  simp only [sub_eq_add_neg]
  exact ⟨_,(hx.mapY_add hy h k.neg).trans (congrArg _ (hx.mapY_neg hy k))⟩

private lemma Pair.comp {f g u v} (h : Pair hx hy f u) (k : Pair hy hz g v) :
    Pair hx hz (fun i => f i ≫ g i) (u ≫ v) := by
  obtain ⟨h,rfl⟩ := h
  obtain ⟨k,rfl⟩ := k
  refine ⟨(h.comp k hx.toGood hz.toGood).mono (by norm_num),
    (hx.mapY_comp hy hz h k).symm⟩

end

variable (hs : e.Zone s) (q : ℝ) {E : I → Insertion (short s) J}

private lemma pair_residual {b : Bgt I}
    (h : e.Ripe b (fun _ => none) (fun _ => q) E)
    (w : ∀ i, e.Sweet (E i))
    (l : List ℝ) (t : Subsets J) :
    Pair ((h.good t).ready hs) ((h.good t).ready hs)
      (fun i => (((w i).insertRemovals hs none q).residual l).app t)
      (((h.removals hs).residual l).app t) := by
  induction l with
  | nil => exact Pair.id
  | cons x l ih =>
    simp only [Removals.residual_cons,NatTrans.comp_app]
    refine Pair.comp ?_ ih
    by_cases hx : x ∈ t.val
    · obtain ⟨u,d⟩ := AddsFr.of_mem hx
      simp only [Removals.proj_eq _ d]
      refine Pair.id.sub (Pair.comp (hy := (h.good u).ready hs) ?_ ?_)
      · exact ⟨(h.good u).unplug_ready (h.good t) hs (h.full d),rfl⟩
      · exact ⟨(h.good u).spin_ready (h.good t) hs
          (fun i => .same (bud_mono (E i) d.le) rfl le_rfl),rfl⟩
    simp only [Removals.proj_zero _ hx]
    exact Pair.zero

open Scope Prominence

/-- The quantitative residual estimate. -/
public theorem Ripe.thin {c} {d : I → ℝ} {hd : ∀ i, 0 ≤ d i}
    (h : e.Ripe (oven hd) (fun _ => none) (fun _ => q) E)
    (gap : ∀ i, Gap (fun _ => e.R.b) c (d i) (E i))
    (l : List ℝ) (nd : l.Nodup) (hp : Furnace.exponent + 1 < l.length)
    (t : Subsets J) :
    (instrument e).Thin d (fun i => (PCat.evalTwin _ i).map (((h.removals hs).residual l).app t)) := by
  obtain ⟨hf,eq⟩ := pair_residual hs q h (fun i => gap_sweet (gap i)) l t
  rw [← eq]
  exact Scope.thin ((h.good t).ready hs) hf (e.eclipse_nonneg _) hp
    (fun i => swallow_rank hs q (gap_sweet (gap i)) (gap i) l nd t)

end BSD.P6.Epoch

end OAI.NumberTheory.BirchSwinnertonDyer
