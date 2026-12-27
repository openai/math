module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Depth.Slender
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.AtlanticObj

/-!
# Width of Laurent models
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory

namespace BSD

open Depth _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound RankCat
open scoped ENNReal

variable {C : Type*} [Category* C] [Preadditive C] [RankCat C]

/-- Object rank. -/
def Depth.objRank (X : C) : ℝ≥0∞ := ENNReal.ofReal (rk (𝟙 X))

namespace Depth

/-- A retract estimate for a depth-zero coordinate. -/
lemma core_through {X Y : DSeq C} {f : X ⟶ Y} {g : Y ⟶ X}
    (e : f ≫ g = 𝟙 _) {h : ℝ} (df : f.Drop h) (dg : g.Drop h)
    (x) (ex : X.d x = 0) :
    objRank (X.obj x) ≤ radiusRank objRank Y h := by
  have eq : ∑' y, f y x ≫ g x y = 𝟙 _ := by
    simpa only [DSeq.comp_apply] using
      (DSeq.ent_congr e x x).trans (Mat.id_self x)
  refine le_trans (ofReal_norm (𝟙 (X.obj x))).le ?_
  rw [← eq]
  refine enorm_tsum_le_tsum_enorm.trans (ENNReal.tsum_le_tsum fun y => ?_)
  split
  · rw [← ofReal_norm]
    exact ENNReal.ofReal_le_ofReal ((rk_comp_le_left ..).trans (by
      simpa using rk_comp_le_right (f y x) (𝟙 _)))
  · rename_i hy
    suffices f y x ≫ g x y = 0 by simp [this]
    by_cases a : f y x = 0
    · simp [a]
    by_cases b : g x y = 0
    · simp [b]
    have l := df a
    have r := dg b
    rw [ex,Int.cast_zero] at l r
    exact (hy (abs_le.mpr ⟨by linarith,by linarith⟩)).elim


end Depth

namespace P4.Laurent

open Wide

private lemma tsum_opt {α : Type} (f : Option α → ℝ≥0∞) :
    ∑' x, f x = f none + ∑' x, f (some x) := by
  rw [← (Equiv.optionEquivSumPUnit.{0} α).symm.tsum_eq f,
    Summable.tsum_sum ENNReal.summable ENNReal.summable,
    tsum_fintype (β := PUnit), Fintype.sum_unique, add_comm]
  rfl

lemma opt_rank_le {D : Type*} (r : D → ℝ≥0∞) (X : DSeq D) {o : Option X.ι → D}
    (h : ∀ x, o (some x) = X.obj x) (b : ℝ) :
    radiusRank r ⟨opt X.toShape,o⟩ b ≤ r (o none) + radiusRank r X b := by
  unfold radiusRank
  rw [tsum_opt]
  refine add_le_add (by split <;> first | exact le_rfl | exact bot_le) ?_
  refine ENNReal.tsum_le_tsum fun x => ?_
  change (if |(X.d x : ℝ)| ≤ b then r (o (some x)) else 0) ≤ _
  rw [h]

variable {V : Type} {X : Wide V C} {c : X.Coords}
    {s : Finset V} {a : Pole V} (M : Model c s a)

lemma Model.Y_rank_le (b : ℝ) :
    radiusRank objRank M.Y b ≤
      radiusRank objRank (X.LA s) M.H + radiusRank objRank (X.LA s) b :=
  (opt_rank_le _ M.tail M.Y_some b).trans
    (add_le_add (core_through M.sec_proj M.sec_drop M.proj_drop none rfl)
      (radiusRank_restr_le ..))

lemma Model.Γ_rank_le (b : ℝ) :
    radiusRank objRank M.Γ b ≤
      radiusRank objRank (X.LA s) M.H + radiusRank objRank (X.LA s) b :=
  (opt_rank_le _ M.head M.Γ_some b).trans
    (add_le_add (core_through M.incl_ret M.incl_drop M.ret_drop none rfl)
      (radiusRank_restr_le ..))

end P4.Laurent

namespace P4.Wide.Band

omit [RankCat C] in
lemma width_bound {r : C → ℝ≥0∞} (X : Band C) {k : ℝ}
    (h : ∀ x, r (X.LA.obj x) ≤ ENNReal.ofReal k)
    (b : ℝ) (hb : 0 ≤ b) :
    radiusRank r X.LA b ≤ ENNReal.ofReal (3 * k * (1+b)) := by
  let n := ⌈b⌉₊
  let : Finite (X.LA.Ball n) := X.LA.finite n
  let := Fintype.ofFinite (X.LA.Ball n)
  refine (radiusRank_mono _ _ (Nat.le_ceil b)).trans ?_
  rw [radiusRank_nat,tsum_fintype]
  refine (Finset.sum_le_card_nsmul _ (fun x : X.LA.Ball n => r (X.LA.obj x)) _ (fun x _ => h x)).trans ?_
  rw [Finset.card_univ,nsmul_eq_mul, mul_right_comm, ENNReal.ofReal_mul (by positivity)]
  gcongr
  rw [← ENNReal.ofReal_natCast,← Nat.card_eq_fintype_card]
  apply ENNReal.ofReal_le_ofReal
  refine le_trans (Nat.cast_le.mpr (Nat.card_le_card_of_injective _
    (ballEmbedding n).injective)) ?_
  rw [Nat.card_fin]
  push_cast
  linarith [show (n:ℝ) < b+1 from Nat.ceil_lt_add_one hb]

end P4.Wide.Band

namespace P4

open Wide

variable {I J : Type*} {V : Type} {v n : I → ℝ} {h : V → ℝ}
    {s : I → Finset V} {a : I → Pole V}

namespace Laurent

lemma height_clamp (h : V → ℝ) (s : Finset V) (a : Pole V) :
    height h (fill s a 0) ≤ height h a := by
  refine (height_triangle h a 0 ?_).trans (by simp)
  intro p
  by_cases e : p ∈ s
  · simp [fill_mem _ _ _ e]
  · simp [fill_notMem _ _ _ e]

omit [RankCat C] in
/-- Width bound on the padding in Laurent models. -/
lemma expLin_radius {X : I → Wide V C}
    (hc : ExpLin v (fun i => (X i).ceil)) (hf : ExpLin v (fun i => (X i).floor))
    (s : I → Finset V) (ha : ExpLin v (fun i => height h (a i))) :
    ExpLin v (fun i => radius (X i) (s i) (a i)) := by
  have d : ExpLin v (fun i => deg (fill (s i) (a i) 0)) :=
    ha.of_le' fun _ => (abs_deg_le_height ..).trans (height_clamp ..)
  refine ((ExpLin.const v 1).max (((hc.max hf.neg).add d.abs).add (.const v 1))).of_le'
    (fun _ => ?_)
  rw [abs_of_nonneg (Int.cast_nonneg (radius_pos ..).le)]
  exact radius_upper ..

end Laurent

namespace Wide

/-- Exponential-linear bounds for windows and density, with a decay
factor in the latter. -/
structure Lithe (v n : I → ℝ) (X : I → Wide V C) : Prop where
  ceil : ExpLin v (fun i => (X i).ceil)
  floor : ExpLin v (fun i => (X i).floor)
  unit : ∃ k : I → ℝ, ExpLin v k ∧ ∃ δ > 0, ∀ i p x,
    rk (𝟙 (((X i).band p).B x (x+1))) ≤ k i * Real.exp (-δ * |n i|)

namespace Lithe

section
variable {X : I → Wide V C}

lemma reindex (hx : Lithe v n X) (f : J → I) :
    Lithe (v ∘ f) (n ∘ f) (X ∘ f) :=
  let ⟨_,hk,_,hd,u⟩ := hx.unit
  ⟨hx.ceil.comp f,hx.floor.comp f,_,hk.comp f,_,hd,fun j => u (f j)⟩

lemma mono (hx : Lithe v n X) {v' : I → ℝ} (h : Lin v' v) :
    Lithe v' n X :=
  let ⟨_,hk,_,hd,u⟩ := hx.unit
  ⟨hx.ceil.mono h,hx.floor.mono h,_,hk.mono h,_,hd,u⟩

lemma localLA (hx : Lithe v n X) (p : I → V) :
    Slender objRank v n (fun i => ((X i).band (p i)).LA) := by
  obtain ⟨k,hk,d,hd,u⟩ := hx.unit
  refine Slender.of_bound ((ExpLin.const v 3).mul hk) hd fun i b hb => ?_
  rw [mul_assoc 3 (k i)]
  refine Band.width_bound (r := objRank) _ (fun x => ENNReal.ofReal_le_ofReal ?_) b hb
  change rk (𝟙 (((X i).band (p i)).B x (↑(x+1 : ℤ) : ℝ))) ≤ _
  rw [Int.cast_add,Int.cast_one]
  exact u ..

lemma LA (hx : Lithe v n X) (ms : ExpLin v (fun i => (s i).card)) :
    Slender objRank v n (fun i => (X i).LA (s i)) :=
  Slender.sigma (A := fun i => ↥(s i)) (by simpa)
    ((hx.reindex Sigma.fst).localLA (fun j : Σ i, ↥(s i) => j.2.val))

end

variable {o : V} {T : TameSys C} [T.Law] [T.RankComplete]
    {P : Pack C} [T.Packs P]
    {A : I → Atlantic o h T P}

lemma Y (hx : Lithe v n (fun i => (A i).wide))
    (ms : ExpLin v (fun i => (s i).card)) (ma : ExpLin v (fun i => height h (a i)))
    (hs : ∀ i, o ∈ s i) :
    Slender objRank v n (fun i => ((A i).Y (s i) (a i) (hs i)).seq) :=
  (hx.LA ms).add_prefix (Laurent.expLin_radius hx.ceil hx.floor s ma)
    (fun i b _ => ((A i).model (s i) (a i) (hs i)).Y_rank_le b)

lemma Γ (hx : Lithe v n (fun i => (A i).wide))
    (ms : ExpLin v (fun i => (s i).card)) (ma : ExpLin v (fun i => height h (a i)))
    (hs : ∀ i, o ∈ s i) :
    Slender objRank v n (fun i => ((A i).Γ (s i) (a i) (hs i)).seq) :=
  (hx.LA ms).add_prefix (Laurent.expLin_radius hx.ceil hx.floor s ma)
    (fun i b _ => ((A i).model (s i) (a i) (hs i)).Γ_rank_le b)

section
variable {X : I → Wide V C}

lemma of_unit {k : I → ℝ}
    (hc : ExpLin v (fun i => (X i).ceil)) (hf : ExpLin v (fun i => (X i).floor))
    (hk : ExpLin v k) (e : ∀ i p x, rk (𝟙 (((X i).band p).B x (x+1))) ≤ k i) :
    Lithe v 0 X :=
  ⟨hc,hf,_,hk,1,zero_lt_one,fun i p x => by simpa using e i p x⟩

/-- Geometric decay as in endpoint lanes. -/
lemma of_geometric {z : I → ℤ} {k ρ : I → ℝ}
    (hc : ExpLin v (fun i => (X i).ceil)) (hf : ExpLin v (fun i => (X i).floor))
    (hz : ExpLin v (fun i => z i))
    (hk : ExpLin v k) (hp : ∀ i, 0 ≤ ρ i) (hb : ∀ i, ρ i ≤ 0.5)
    (e : ∀ i p x, rk (𝟙 (((X i).band p).B x (x+1))) ≤
      k i * (z i).toNat * ρ i ^ ((z i).toNat - 1)) :
    Lithe v (fun i => z i) X := by
  refine ⟨hc,hf,_,(hk.abs.mul hz.abs).mul (.const _ 2), -Real.log 0.5,
    neg_pos.mpr (Real.log_neg (by norm_num) (by norm_num)), fun i p x => (e i p x).trans ?_⟩
  rcases le_or_gt (z i) 0 with hi|hi
  · rw [Int.toNat_of_nonpos hi,Nat.cast_zero,mul_zero,zero_mul]
    positivity
  have a : |(z i : ℝ)| = (z i).toNat := by
    rw [abs_of_pos (by exact_mod_cast hi)]
    exact_mod_cast (Int.toNat_of_nonneg hi.le).symm
  rw [neg_neg,a,mul_comm (Real.log _),Real.exp_nat_mul,Real.exp_log (by norm_num),
    mul_assoc (_ * _) 2]
  have g : (0.5 : ℝ)^((z i).toNat-1) = 2*0.5^(z i).toNat := by
    nth_rw 2 [show (z i).toNat = (z i).toNat - 1 + 1 by omega]
    rw [pow_succ]; ring
  rw [← g]
  have := hp i
  gcongr
  · exact le_abs_self _
  · exact hb i

end

end Lithe
end Wide
end P4
end BSD

/-! ## Counting coordinates -/

namespace BSD
open Depth _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound
open scoped ENNReal

variable {C : Type*} {I : Type*} {v n : I → ℝ}

lemma Depth.Slender.add {X : I → DSeq C} {r s : C → ℝ≥0∞}
    (hr : Slender r v n X) (hs : Slender s v n X) :
    Slender (fun A => r A + s A) v n X := by
  let c := Sum.elim r s
  have lr : Slender c v n (fun i => (X i).map Sum.inl) := hr.map _ (fun _ _ => le_rfl)
  have ls : Slender c v n (fun i => (X i).map Sum.inr) := hs.map _ (fun _ _ => le_rfl)
  refine (lr.sum ls).of_le fun i b _ => ?_
  rw [radiusRank_sum]
  unfold radiusRank
  rw [← ENNReal.tsum_add]
  refine ENNReal.tsum_le_tsum fun x => ?_
  split
  · exact le_rfl
  · exact bot_le

namespace P4
open Wide

variable [Category* C] [Preadditive C]
    {V : Type} {s : I → Finset V}

lemma Wide.Band.count (v : I → ℝ) (X : I → Band C) :
    Slender (fun _ => 1) v 0 (fun i => (X i).LA) := by
  refine Slender.of_bound (ExpLin.const v 3) zero_lt_one fun i b hb => ?_
  simpa using (X i).width_bound (r := fun _ => 1) (k := 1) (by simp) b hb

lemma Wide.count (ms : ExpLin v (fun i => (s i).card)) (X : I → Wide V C) :
    Slender (fun _ => 1) v 0 (fun i => (X i).LA (s i)) :=
  Slender.sigma (A := fun i => ↥(s i)) (by simpa) (Band.count ..)

lemma Wide.rankOne (X : Wide V C) {s : Finset V} (hs : s.Nonempty) :
    1 ≤ radiusRank (fun _ => 1) (X.LA s) 0 :=
  let ⟨_,hp⟩ := hs
  le_radiusRank (fun _ => 1) (X.LA s) 0 ⟨⟨_,hp⟩,(0:ℤ)⟩
    (by change |(↑(0:ℤ) : ℝ)| ≤ 0; simp)

namespace Atlantic

variable [RankCat C] {o : V} {h : V → ℝ} {T : TameSys C} [T.Law] [T.RankComplete]
    {P : Pack C} [T.Packs P]

lemma countY (ms : ExpLin v (fun i => (s i).card)) (A : I → Atlantic o h T P)
    (a : I → Pole V) (hs : ∀ i, o ∈ s i) :
    Slender (fun _ => 1) v 0 (fun i => ((A i).Y (s i) (a i) (hs i)).seq) := by
  refine (Wide.count ms (fun i => (A i).wide)).add_prefix (.const _ 0)
    fun i b _ => ?_
  let M := (A i).model (s i) (a i) (hs i)
  exact (Laurent.opt_rank_le _ M.tail M.Y_some b).trans
    (add_le_add ((A i).wide.rankOne M.nonempty) (radiusRank_restr_le ..))

lemma countΓ (ms : ExpLin v (fun i => (s i).card)) (A : I → Atlantic o h T P)
    (a : I → Pole V) (hs : ∀ i, o ∈ s i) :
    Slender (fun _ => 1) v 0 (fun i => ((A i).Γ (s i) (a i) (hs i)).seq) := by
  refine (Wide.count ms (fun i => (A i).wide)).add_prefix (.const _ 0)
    fun i b _ => ?_
  let M := (A i).model (s i) (a i) (hs i)
  exact (Laurent.opt_rank_le _ M.head M.Γ_some b).trans
    (add_le_add ((A i).wide.rankOne M.nonempty) (radiusRank_restr_le ..))

end Atlantic
end P4
end BSD

end OAI.NumberTheory.BirchSwinnertonDyer
