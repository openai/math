module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Ports.Overflow
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Spec.Inventory
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Spec.Flood.Underflow
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.FiniteRank
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Ratio

/-!
# Widths in the inventory

* Reindexing for the overflow pattern.
* Realization from a Laurent model by an additive functor to grains,
  applying the splitting results of `Underflow`.
* Application to the inventory.
* Also: band sizes and joint niceness.
-/

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Filter
open BSDSpec.Ports Overflow

noncomputable section

namespace BSD.P4.Spec

namespace Flood

open BSDSpec.Laurent (Plaza Alphabet)
variable {P : Plaza} {Λ : Alphabet P} {B : Board Λ ℝ}

section Reindex

variable {ι ι' κ : Type} (e : ι' ≃ ι)
variable {X : ι → Grain B} {Y : κ → Grain B}
variable {p : ∀ j i, (X i).Map (Y j)} {s : ∀ i j, (Y j).Map (X i)}

private lemma re_partner (i : ι') (j : κ) (h : Partners X Y p s (e i) j) :
    Partners (fun i => X (e i)) Y (fun j i => p j (e i)) (fun i => s (e i)) i j :=
  ⟨h.1, h.2.1, h.2.2.1, fun _ hi => h.2.2.2 _ (e.injective.ne hi)⟩

private lemma re_delta (i i' : ι') :
    delta X (e i') (e i) = delta (fun i => X (e i)) i' i := by
  by_cases h : i = i'
  · subst i; simp [delta]
  · simp [delta, e.injective.ne h, h]

variable {V W : Type} [Fintype V] [Fintype W] (f : W ≃ V)
variable {v : ι → V} (w : ι' → W) {x : ι → ℤ} {y : κ → ℤ}
variable {n : ℕ} {r : ℝ} {H : ℤ}

private lemma re_mild (k : W → ℤ) (q : ∀ i j, (Y j).Map (X i))
    (h : Mild X Y s q x y n r H (fun v => k (f.symm v))) :
    Mild (fun i => X (e i)) Y (fun i => s (e i)) (fun i => q (e i))
      (fun i => x (e i)) y n r H k := by
  refine ⟨?_, fun _ _ hj hle => h.2 _ _ hj (fun _ => hle _)⟩
  have : size r (fun v => k (f.symm v)) = size r k :=
    congrArg _ (f.symm.sum_comp (fun w => lg (k w)))
  intro i j
  rw [← this]
  exact h.1 (e i) j

private lemma reindex (h : Pattern X Y p s v x y n r H) (sq : ∀ i, v (e i) = f (w i)) :
    Pattern (fun i => X (e i)) Y (fun j i => p j (e i)) (fun i => s (e i))
      w (fun i => x (e i)) y n r H where
  costP j i := h.costP j (e i)
  costS i j := h.costS (e i) j
  deepX i hi := by
    obtain ⟨j, eq, hj⟩ := h.deepX (e i) hi
    exact ⟨j, eq, re_partner e i j hj⟩
  deepY j hj := by
    obtain ⟨a, eq, ha⟩ := h.deepY j hj
    obtain ⟨i, rfl⟩ := e.surjective a
    exact ⟨i, eq, re_partner e i j ha⟩
  low k hk := by
    obtain ⟨q, mq, oq⟩ := h.low (fun u => k (f.symm u))
      ((f.symm.sum_comp k).le.trans hk)
    refine ⟨fun i => q (e i), re_mild e f k q mq, fun d hd hle => ?_⟩
    obtain ⟨t, ht, hq⟩ := oq d hd (fun u => hle _)
    refine ⟨t.map e.symm.toEmbedding, ?_, ?_⟩
    · intro i
      simp only [Finset.mem_map_equiv, Equiv.symm_symm, ht, sq, Equiv.symm_apply_apply]
    · intro j j' hj hj'
      rw [← hq j j' hj hj']
      exact Finset.sum_equiv e (fun _ => Finset.mem_map_equiv) (fun _ _ => rfl)
  high k hk := by
    obtain ⟨q, mq, oq⟩ := h.high (fun u => k (f.symm u))
      (hk.trans (f.symm.sum_comp k).ge)
    refine ⟨fun i => q (e i), re_mild e f k q mq, fun d hd hle => ?_⟩
    obtain ⟨t, ht, hq⟩ := oq d hd (fun u => hle _)
    refine ⟨t, ht, fun i i' hi hi' => ?_⟩
    rw [← re_delta]
    apply hq (e i) (e i')
    · simpa only [sq, Equiv.symm_apply_apply]
    · simpa only [sq, Equiv.symm_apply_apply]

end Reindex

/-! ## Realizing a model -/

open Depth DSeq Wide Laurent

private structure Realizer (C : Type*) [Category* C] [Preadditive C] (B : Board Λ ℝ) where
  obj : C → Grain B
  map {X Y} : (X ⟶ Y) → (obj X).Map (obj Y)
  unit (X) : (map (𝟙 X)).arch = 𝟙 _
  comp {X Y Z} (a : X ⟶ Y) (b : Y ⟶ Z) :
    (map (a ≫ b)).arch = (map a).arch ≫ (map b).arch
  add {X Y} (a b : X ⟶ Y) : (map (a + b)).arch = (map a).arch + (map b).arch

section Abstract

variable {C : Type*} [Category* C] [Preadditive C] (R : Realizer C B)

private def Realizer.arch : C ⥤ B.C where
  obj X := (R.obj X).arch
  map f := (R.map f).arch
  map_id := R.unit
  map_comp := R.comp

private instance : R.arch.Additive where
  map_add := R.add _ _

private abbrev Realizer.slots (U : DSeq C) (i) := R.obj (U.obj i)

private lemma map_delta (U : DSeq C) (i' i : U.ι) :
    R.arch.map (Mat.id U i' i) = delta (R.slots U) i' i := by
  by_cases h : i = i'
  · subst i; simp [delta]; rfl
  · simp [delta, h, Ne.symm h]

variable [∀ a b : C, TopologicalSpace (a ⟶ b)] [IsTopCat C]
variable {V : Type} {s : Finset V}

section

variable {X : Wide V C} {c : X.Coords}
variable (M : Laurent.Model c s 0) (F : X.Frame)

private abbrev Realizer.grid {U Z : DSeq C} (a : U ⟶ Z) (j i) :
    (R.slots U i).Map (R.slots Z j) := R.map (a j i)

private lemma matches_deep (i : M.tail.ι) :
    Partners (R.slots (X.LA s)) (R.slots M.Y) (R.grid M.proj) (R.grid M.sec) i.1 (some i) := by
  unfold Partners Realizer.grid
  refine ⟨?_, ?_, fun j ne => ?_, fun j ne => ?_⟩
  · rw [← R.comp, M.proj_some i, M.sec_some i]
    simp [R.unit]
  · rw [← R.comp, M.proj_some i, M.sec_some i]
    simp [R.unit]
  · rw [M.proj_some i, show Mat.id M.Y j (some i) = 0 by simp [ne], Limits.comp_zero]
    exact R.arch.map_zero _ _
  · rw [M.sec_some i, show Mat.id (X.LA s) j i.1 = 0 by simp [ne], Limits.comp_zero]
    exact R.arch.map_zero _ _

omit [∀ a b : C, TopologicalSpace (a ⟶ b)] [IsTopCat C] in
private lemma transfer_sum {U Z : DSeq C} (f : U ⟶ Z) (g : Z ⟶ U) (t : Finset Z.ι)
    (i i' : U.ι) (h : (∑ j ∈ t, f j i ≫ g i' j) = Mat.id U i' i) :
    (∑ j ∈ t, (R.grid f j i).arch ≫ (R.grid g i' j).arch) =
      delta (R.slots U) i' i := by
  rw [← map_delta, ← h, R.arch.map_sum]
  exact Finset.sum_congr rfl (fun _ _ => (R.comp _ _).symm)

private def Realizer.Price {U Z : DSeq C} (n : ℕ) (r : ℝ) (a : U ⟶ Z) : Prop :=
  ∀ j i, Cost n r (U.d i) (Z.d j) (R.grid a j i)

private lemma pattern {n} {r} (v : s) (safe : Safe M)
    (hp : R.Price n r M.proj) (hs : R.Price n r M.sec)
    (hl : ∀ k hk, R.Price n (size r k) (lo M F k safe hk))
    (hh : ∀ k hk, R.Price n (size r k) (hi M F k v safe hk)) :
    Pattern (R.slots (X.LA s)) (R.slots M.Y) (R.grid M.proj) (R.grid M.sec)
      (fun i => i.1) (X.LA s).d M.Y.d n r M.H where
  costP := hp
  costS := hs
  deepX i hi := ⟨_, rfl, matches_deep R M ⟨i, hi⟩⟩
  deepY := by
    rintro (_ | i) h
    · exact (M.pos.not_ge h).elim
    · exact ⟨_, rfl, matches_deep R M i⟩
  low k hk := by
    refine ⟨_, ⟨hl k hk, ?_⟩, ?_⟩
    · intro i j hj hle
      unfold Realizer.grid
      rw [lo_deep M F k safe hk i j hj hle]
    · intro d hd _
      obtain ⟨t, ht, q⟩ := low M F k d safe hd hk
      exact ⟨t, ht, fun _ _ h h' => transfer_sum R _ _ t _ _ (q _ _ h h')⟩
  high k hk := by
    refine ⟨_, ⟨hh k hk, ?_⟩, ?_⟩
    · intro i j hj hle
      unfold Realizer.grid
      rw [hi_deep M F k v safe hk i j hj hle]
    · intro d hd hle
      obtain ⟨t, ht, q⟩ := high M F k d v safe hd hle hk
      exact ⟨t, ht, fun _ _ h h' => transfer_sum R _ _ t _ _ (q _ _ h h')⟩

variable {W : Type} [Fintype W]

/-- Packed pattern for literal matrices. -/
private def Realizer.Has {U : W → DSeq C} {Z : DSeq C}
    (p : ∀ w, U w ⟶ Z) (a : ∀ w, Z ⟶ U w) (n : ℕ) (r : ℝ) (H : ℤ) : Prop :=
  (∀ w, Function.Bijective (U w).d) ∧
  (∀ d, Nonempty ({j // Z.d j = d} ↪ Option W)) ∧
  Pattern (fun i : Σ w, (U w).ι => R.slots (U i.1) i.2)
    (R.slots Z)
    (fun j i => R.grid (p i.1) j i.2)
    (fun i j => R.grid (a i.1) i.2 j)
    (fun i => i.1) (fun i => (U i.1).d i.2) Z.d n r H

private lemma has {n} {r} (e : W ≃ s)
    (h : Pattern (R.slots (X.LA s)) (R.slots M.Y) (R.grid M.proj) (R.grid M.sec)
      (fun i => i.1) (X.LA s).d M.Y.d n r M.H) :
    R.Has (fun w => Hold.π M (e w)) (fun w => Hold.σ M (e w)) n r M.H := by
  refine ⟨fun _ => Function.bijective_id, fun d => ?_, ?_⟩
  · let g (i : M.tail.ι) := e.symm i.1.1
    refine ⟨⟨fun x => Option.map g x.1, ?_⟩⟩
    rintro ⟨(_|i), hi⟩ ⟨(_|j), hj⟩ eq
    · rfl
    · cases eq
    · cases eq
    · have e₁ := e.symm.injective (Option.some.inj eq)
      have e₂ : (i.1.2 : ℤ) = j.1.2 := hi.trans hj.symm
      have : i = j := Subtype.ext (Sigma.ext e₁ (heq_of_eq e₂))
      subst this
      rfl
  · let f : (Σ v, (X.areas s (e v)).ι) ≃ (X.LA s).ι := e.sigmaCongr (fun _ => Equiv.refl _)
    simp only [Realizer.grid, Hold.π, Hold.σ, σι_comp_apply, comp_σπ_apply]
    exact reindex f e (fun i => i.1) h (fun _ => rfl)

end

open BSD.Bound

/-- Literal tameness implies eventual pricing. -/
private def Realizer.Prices (T : TameSys C) : Prop :=
  ∀ {I : Type} {u : I → ℝ} {X Y : I → DSeq C} {f : ∀ i, X i ⟶ Y i}, DSeq.Tame T u f →
    ∀ᶠ n in atTop, ∀ i, R.Price n (u i) (f i)

variable {T : TameSys C} [T.Law] (prices : R.Prices T)
variable {X : ℝ → Wide V C} {c : ∀ r, (X r).Coords} {F : ∀ r, (X r).Frame}
    {M : ∀ r, Laurent.Model (c r) s 0}
    {h : V → ℝ} (hM : Laurent.Model.Tame T h id M) (hF : Frame.Tame T h id F)
    (safe : ∀ r, Safe (M r)) (v : s)

include prices hM hF

/-- Uniform tameness of a construction, tested at the full parameter
|r| + sum of log sizes of k. -/
private lemma price_all {p : ℝ → (s → ℤ) → Prop}
    (q : ∀ r k, p r k → ((M r).Y ⟶ (X r).LA s))
    (tame : ∀ {I : Type} {u : I → ℝ} (r : I → ℝ) (k : I → s → ℤ),
      Model.Tame T h u (fun i => M (r i)) →
      Frame.Tame T h u (fun i => F (r i)) →
      (∀ v, Moderate u (fun i => k i v)) →
      ∀ hk : ∀ i, p (r i) (k i), DSeq.Tame T u (fun i => q (r i) (k i) (hk i))) :
    ∀ᶠ n in atTop, ∀ r k hk, R.Price n (size r k) (q r k hk) := by
  let I := Σ r, {k // p r k}
  let u := fun i : I => size i.1 i.2.1
  have mr : Poly u Sigma.fst :=
    (Poly.refl u).of_le fun i =>
      le_trans (le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => ell_nonneg _))
        (le_abs_self (u i))
  have mk (v : s) : Moderate u (fun i => i.2.1 v) := by
    refine (Poly.refl u).of_le (fun i => ?_)
    rw [abs_of_nonneg (ell_nonneg _)]
    refine le_trans ?_ (le_abs_self (u i))
    exact le_add_of_nonneg_of_le (abs_nonneg _) (Finset.single_le_sum
      (f := fun w => lg (i.2.1 w)) (fun _ _ => ell_nonneg _) (Finset.mem_univ v))
  exact (prices (tame _ _ (hM.test _ mr) ((hF.reindex _).mono mr) mk (fun i => i.2.2))).mono
    fun _ h r k hk => h ⟨r, k, hk⟩

include safe v

private lemma all_pages {W : Type} [Fintype W] (e : W ≃ s) :
    ∃ n, ∀ r, R.Has (fun w => Hold.π (M r) (e w)) (fun w => Hold.σ (M r) (e w))
      n r (M r).H := by
  have low := price_all R prices hM hF (fun r k => lo (M r) (F r) k (safe r))
    (fun r _ a b c => lo_tame a b c (fun i => safe (r i)))
  have high := price_all R prices hM hF (fun r k => hi (M r) (F r) k v (safe r))
    (fun r _ a b c => hi_tame a b c v (fun i => safe (r i)))
  obtain ⟨n, ⟨hl, hh⟩, hp, hs⟩ := ((low.and high).and ((prices hM.proj).and (prices hM.sec))).exists
  exact ⟨n, fun r => has R _ e (pattern R _ _ v (safe r) (hp r) (hs r) (hl r) (hh r))⟩

end Abstract

/-! ## Realization on grains of sand -/

open P3.Vol

private def onSand (C : Context) : Realizer (Log.Raw C.R.A) ((chamber C).R) where
  obj := sand C
  map := dust C
  unit X := congrArg Lat.Hom.arch (C.R.evalLat.map_id X)
  comp f g := congrArg Lat.Hom.arch (C.R.evalLat.map_comp f g)
  add f g := congrArg Lat.Hom.arch (C.R.evalLat.map_add (f := f) (g := g))

variable (C : Context)

private lemma sand_prices : (onSand C).Prices C.R.W.tameA := by
  intro I u X Y f hf
  obtain ⟨n, hn⟩ := (weigh_iff C).mpr (C.R.W.preservesArchA.map_all hf.entries)
  filter_upwards [eventually_ge_atTop n] with m hm
  intro i y x h hh
  let e : MEntry X Y := ⟨i, x, y⟩
  have p := Entry.param_nonneg u e
  have g := hn e h hh
  rw [Pi.zero_apply, zero_add, abs_of_nonneg p] at g
  have le : (2 + (Entry.param u e + h)) ^ n ≤ (2 + (Entry.param u e + h)) ^ m :=
    pow_le_pow_right₀ (by linarith) hm
  exact (ocost_mono _ le).trans g

private lemma raw {V : Type} [Fintype V]
    {U : V → Pool C} {Z : Pool C} {p : ∀ v, (U v).seq ⟶ Z.seq}
    {a : ∀ v, Z.seq ⟶ (U v).seq}
    {p' : ∀ v, U v ⟶ Z} {a' : ∀ v, Z ⟶ U v}
    {hp : ∀ v, (p' v).mat = (p v).mat} {ha : ∀ v, (a' v).mat = (a v).mat}
    {n : ℕ} {r : ℝ} {H : ℤ}
    (h : (onSand C).Has p a n r H) :
    Page (fun v => rawRoll C _ _ (hp v)) (fun v => rawRoll C _ _ (ha v)) n r H :=
  h

open BSD.Bound

private lemma poly_proxy {I : Type} (r : I → ℝ) (d : I → ℤ) :
    Poly (fun i => ell (proxy (r i) (d i))) (fun i => |r i| + ell (d i)) := by
  have p (t : ℝ) (x : ℤ) : Real.exp |t| + |(x : ℝ)| ≤ |(proxy t x : ℝ)| := by
    refine le_trans ?_ (le_abs_self _)
    rw [proxy, Int.cast_add, Int.cast_abs]
    gcongr
    exact Int.le_ceil _
  refine Poly.add ((Poly.refl _).of_le (fun i => ?_)) ((Poly.refl _).of_le (fun i => ?_))
  · rw [abs_abs, abs_of_nonneg (ell_nonneg _)]
    apply (Real.le_log_iff_exp_le (by positivity)).mpr
    linarith [p (r i) (d i), abs_nonneg (d i : ℝ)]
  · rw [abs_of_nonneg (ell_nonneg _), abs_of_nonneg (ell_nonneg _)]
    exact Real.log_le_log (by positivity)
      (by linarith [p (r i) (d i), Real.exp_pos |r i|])

private lemma fair (X : ℝ → Pool C)
    (h : RTame C.R.W.tameA id (fun r => (X r).seq)) :
    Fair (fun r => rawReel C (X r)) (sandstone C) :=
  let g := h.obj.mono (poly_proxy _ _)
  ⟨sand_layered C _ _ g, sand_gentle C _ _ g⟩

section

open OpenPort Afloat

variable (X : Shore C.R) (s : Finset (Place ℚ)) (hs : Place.infinite () ∈ s)

private lemma sea_tame :
    Frame.Tame C.R.W.tameA Place.sizeR id (fun r => (X.sea r).frame) :=
  ((X.tame.reindex (fun _ => ())).mono (.const ..)).frame (Poly.refl id)

private lemma sea_model :
    Model.Tame C.R.W.tameA Place.sizeR id (fun r => (X.sea r).model s 0 hs) :=
  (sea_tame C X).model (Log.Raw.pack _) (.const ..) (.zero ..) _

private lemma sea_safe (r) : Safe ((X.sea r).model s 0 hs) := by
  have h := radius_lower (X.sea r).wide s 0
  simp only [fill_zero_zero, deg_zero, abs_zero, add_zero, max_le_iff] at h
  exact ⟨h.1, h.2⟩

private lemma sea_fair :
    Fair (fun r => Y C (X.sea r) s hs) (sandstone C) ∧
    ∀ v, Fair (fun r => L C (X.sea r) v) (sandstone C) :=
  ⟨fair C (fun r => (X.sea r).Y s 0 hs) (sea_model C X s hs).Y,
   fun v => fair C (fun r => (X.sea r).LA v)
     ((sea_tame C X).obj.band (.const ..)).LA⟩

private lemma sea_pages (V : Type) [Fintype V] (e : V ≃ s) :
    ∃ n, ∀ r,
      Page (fun v => π C (X.sea r) s hs (e v)) (fun v => σ C (X.sea r) s hs (e v))
        n r (radius (X.X r) s 0) := by
  obtain ⟨n, hn⟩ := all_pages (onSand C) (sand_prices C)
    (sea_model C X s hs) (sea_tame C X) (sea_safe C X s hs) ⟨_, hs⟩ e
  refine ⟨n, fun r => ?_⟩
  unfold π σ
  refine raw C (hp := fun _ => rfl) (ha := fun _ => rfl) ?_
  exact hn r

end

/-! ## Linear threshold -/

private lemma linear (m b x : ℝ) :
    ∃ c : ℝ, ∀ t : ℝ, 0 ≤ t →
      max 1 (max (m*t + b - x) (-(-(m*t+b) - x)) + 1) ≤ c * (1+t) := by
  let c := max 1 (max m (b+|x|+1))
  have h : 1 ≤ c := le_max_left ..
  have hm : m ≤ c := le_max_of_le_right (le_max_left ..)
  have hb : b+|x|+1 ≤ c := le_max_of_le_right (le_max_right ..)
  refine ⟨c, fun t ht => max_le (one_le_mul_of_one_le_of_one_le h (by linarith)) ?_⟩
  have := mul_le_mul_of_nonneg_right hm ht
  rw [← max_add_add_right, max_le_iff]
  constructor
  · linarith [neg_le_abs x]
  · linarith [le_abs_self x]

private lemma buoy_radius (s : Finset (Place ℚ)) (X : Primary) (a : C.Coast) :
    ∃ c : ℝ, ∀ r, (radius ((C.buoy X a).X r) s 0 : ℝ) ≤ c * (1 + Real.exp r) := by
  let g := C.rock a
  obtain ⟨c, h⟩ := linear (C.model.cost (.plus X)) g.buffer (g.width g.star.root)
  refine ⟨c, fun r => (radius_upper _ _ _).trans ?_⟩
  rw [fill_zero_zero, deg_zero, abs_zero, add_zero]
  change max 1 (max ((g.prim X r).ceil C) (-((g.prim X r).floor C)) + 1) ≤ _
  simp only [Ribbon.ceil, Ribbon.floor, Ribbon.margin, Ribbon.prim,
    Ribbon.tag, WW.margin_ins, ite_true]
  exact h _ (Real.exp_pos r).le

/-! ## Band rank -/

private lemma sand_rank (X : Log.Raw C.R.A) :
    ((chamber C).R.rank (sand C X).arch).toReal = RankCat.rk (𝟙 X) :=
  (C.R.evalLat.obj X).arch.toReal_rank.trans
    ((C.R.rankA_proj X).symm.trans (C.R.W.logRankA_mat_eq_rk C.R.W_dim (𝟙 X)))

private lemma slot_rank (X : Primary) (a : C.Coast) (v : Place ℚ) (r : ℝ)
    (i : (Afloat.L C ((C.buoy X a).sea r) v).ι) :
    ((chamber C).R.rank ((Afloat.L C ((C.buoy X a).sea r) v).slot i).arch).toReal =
      Fintype.card X.obj.ι / C.R.b * ∏ j ∈ a.face.erase a.center, (a.wind j).mass / C.R.b := by
  change ℤ at i
  refine (sand_rank C ((C.buoy X a).atBand v r i (i+1 : ℤ))).trans ?_
  rw [C.buoy_band_rank]
  simp

end Flood

/-! ## Headroom -/

open Flood OpenPort

private lemma mass (B : Basin) (a : Test) :
    let g := sandbar B a
    ∏ j ∈ g.face.erase g.center, (g.wind j).mass / B.R.b =
      ∏ j ∈ a.face.erase a.root, (∫ t, a.wind j t) / B.R.b := by
  intro g
  rw [show g.face = _ from route_face B a, show g.center = _ from route_root B a,
    ← Finset.map_erase, Finset.prod_map]
  refine Finset.prod_congr rfl (fun i _ => ?_)
  have : (g.wind (B.axis i)).mass = ∫ t, a.wind i t := by
    change (∫ t, ((route B).obj a).val.wind (B.axis i) () t) = _
    simp_rw [route_wind]
  rw [this]

public theorem headroom (B : Basin) (S : Finset Nat.Primes) (V : Type) [Fintype V]
    (e : V ≃ opens S) :
    (inventory B S V e).Headroom B.R.b (sandstone B.toContext) where
  overflow X a := by
    obtain ⟨c, h⟩ := buoy_radius B.toContext (opens S) X.obj (sandbar B a)
    obtain ⟨n, q⟩ := sea_pages B.toContext (quay B X.obj a) _ (arch_mem_opens S) V e
    exact ⟨c, n, fun r => ⟨_, Laurent.radius_pos .., h r, q r⟩⟩
  gauged X a r v i :=
    (slot_rank B.toContext X.obj (sandbar B a) (e v) r i).trans
      (congrArg (_ * ·) (mass B a))
  faired X a := by
    have h := sea_fair B.toContext (quay B X.obj a) _ (arch_mem_opens S)
    exact ⟨h.1, fun v => h.2 (e v)⟩

end BSD.P4.Spec

end
end OAI.NumberTheory.BirchSwinnertonDyer
