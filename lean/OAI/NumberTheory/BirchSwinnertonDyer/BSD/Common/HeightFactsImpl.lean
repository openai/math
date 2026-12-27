module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.DiagonalMetric
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Biext.HeightFacts
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Degree
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.FieldProduct
public import Mathlib.NumberTheory.Height.NumberField

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common

open CategoryTheory Function Filter

variable {K L : Type} [Field K] [Field L] [NumberField L] [Places L]

def Album.places (i : K →+* L) : Album K where
  V := Place L
  I := Place L
  v := id
  F v := v.Completion
  embed v := (algebraMap L v.Completion).comp i
  add_bound := by
    let c : Place L → ℝ := (fun
      | .finite _ => 0
      | .infinite _ => Real.log 2)
    have hc : c.HasFiniteSupport :=
      Place.eventually_cofinite_iff.mpr (Eventually.of_forall (fun _ => rfl))
    refine ⟨Finsupp.ofSupportFinite c hc,?_⟩
    rintro (v | v) x y
    · change ‖x + y‖ ≤ Real.exp 0 * _
      rw [Real.exp_zero,one_mul]
      exact IsUltrametricDist.norm_add_le_max (S := v.Completion) x y
    · exact Album.norm_add_log_two ..
  const_bound a := by
    refine ⟨Finsupp.ofSupportFinite _ (Place.hasFiniteSupport_log_norm (i a)),fun v => ?_⟩
    exact Real.le_exp_log _

namespace Biext

variable {A B : GS K} [A.IsAV] [B.IsAV] (P : Biext A B) (i : K →+* L)

private lemma fin {I : Type*} {f : I → ℝ} (h : f.HasFiniteSupport) (g : I → ℝ) :
    HasFiniteSupport (fun v => g v * f v) :=
  (show ∀ᶠ v in cofinite, f v = 0 from h).mono (fun v hv => by simp only [hv,mul_zero])

private lemma loc_fin (x : (P.obj i).E) :
    HasFiniteSupport (fun v => P.localLog i v x) := by
  obtain ⟨c,hc⟩ := (P.bc i).tame_const (Album.places (.id L)) x
  simp only [localLog,nsmul_eq_mul]
  refine fin ?_ _
  exact (show ∀ᶠ v in cofinite, c v = 0 from c.hasFiniteSupport).mono
    (fun v hv => abs_nonpos_iff.mp ((hc v).trans_eq hv))

private lemma loc_sum_smul (x) (a : Lˣ) :
    ∑ᶠ v, P.localLog i v (a • x) = ∑ᶠ v, P.localLog i v x := by
  symm
  rw [← zero_add (∑ᶠ v, P.localLog i v x), ← Place.product_formula_log (a : L),
      ← finsum_add_distrib (fin (Place.hasFiniteSupport_log_norm (a : L)) _) (P.loc_fin i x)]
  refine finsum_congr fun v => ?_
  rw [localLog,localLog,map_smul,logNorm_smul,smul_add,← nsmul_eq_mul]
  rfl

private lemma ht_eq (x) {a b} (ea : (P.obj i).fst x = a) (eb : (P.obj i).snd x = b) :
    P.height i a b = -(∑ᶠ v, P.localLog i v x) := by
  rw [height, ← P.loc_sum_smul i x ((P.obj i).ratio (P.pick a b) x),
    (P.obj i).ratio_smul ((P.fst_pick ..).trans ea.symm) ((P.snd_pick ..).trans eb.symm)]

private lemma ht_add (a b c) :
    P.height i (a+b) c = P.height i a c + P.height i b c := by
  rw [P.ht_eq i ((P.obj i).h.add (P.pick a c) (P.pick b c))
      (a := a+b) (b := c) (by simp) (by simp),
    height,height, ← neg_add, ← finsum_add_distrib (P.loc_fin ..) (P.loc_fin ..)]
  refine congrArg Neg.neg (finsum_congr fun v => ?_)
  rw [localLog,localLog,localLog,map_h _ _ _ (by simp),logNorm_h_add _ _ (by simp),smul_add]

private lemma ht_flip (a b) : P.flip.height i b a = P.height i a b := by
  rw [P.flip.ht_eq i (P.pick a b) (P.snd_pick a b) (P.fst_pick a b),height]
  refine congrArg Neg.neg (finsum_congr fun v => ?_)
  rw [localLog,localLog,logNorm_flip]
  rfl

private lemma ht_adj {C D : GS K} [C.IsAV] [D.IsAV] {Q : Biext C D} {f : A ⟶ C} {g : D ⟶ B}
    (h : P.IsAdjoint Q f g) (x y) :
    Q.height i (f.app i x) y = P.height i x (g.app i y) := by
  obtain ⟨u⟩ := h
  obtain ⟨z,e,r⟩ := ((u.graph i).forth _ _ (P.snd_pick x (g.app i y))).exists
  rw [Q.ht_eq i z (by rw [(u.graph i).fst r,fst_pick]) e,height]
  refine congrArg Neg.neg (finsum_congr fun v => ?_)
  rw [localLog,localLog,u.logNorm_eq (u.naturality _ _ r)]

section

variable {M : Type} [Field M] [NumberField M] [Places M] [Algebra L M] {j : K →+* M}

private lemma loc_map (e : (algebraMap L M).comp i = j) (x) (w : Place M) :
    P.localLog j w (P.map _ e x) = w.relDegree L • P.localLog i (w.below L) x := by
  subst j
  have eq : (w.completionMap (K := L) rfl).comp (algebraMap L _) =
      (algebraMap M w.Completion).comp (algebraMap L M) :=
    RingHom.ext (w.completionMap_algebraMap rfl)
  rw [localLog,localLog, w.localDegree_tower L, mul_comm, mul_smul,
      ← P.logNorm_map _ (right_whisker i eq) (w.norm_completionMap rfl), map_map,map_map]
  simp only [eq]

  rfl

lemma fibers {I J : Type} (p : I → J) [∀ j, Fintype {x // p x = j}]
    {f : I → ℝ} {g : J → ℝ} (hf : f.HasFiniteSupport) (hg : g.HasFiniteSupport)
    (e : ∀ j, ∑ x : {x // p x = j}, f x = g j) :
    ∑ᶠ i, f i = ∑ᶠ j, g j := by
  let u := Equiv.sigmaFiberEquiv p
  rw [← tsum_eq_finsum (L := .unconditional _) hf, ← tsum_eq_finsum (L := .unconditional _) hg,
    ← u.tsum_eq f, Summable.tsum_sigma]
  · refine tsum_congr fun j => ?_
    rw [tsum_fintype]; exact e j
  · exact u.summable_iff.mpr (summable_of_hasFiniteSupport hf)

private lemma ht_map (e : (algebraMap L M).comp i = j) (x y) :
    P.height j (A.map _ e x) (B.map _ e y) = Module.finrank L M • P.height i x y := by
  rw [P.ht_eq j (P.map _ e (P.pick x y)) (by simp) (by simp),height,smul_neg,nsmul_eq_mul,mul_finsum]
  refine congrArg Neg.neg (fibers (Place.below L) (P.loc_fin j _) (fin (P.loc_fin i _) _) fun v => ?_)
  rw [← nsmul_eq_mul, ← v.sum_relDegree M, Finset.sum_smul]
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [loc_map,w.property]

end

open LineBundle Height

variable {J : Type} [Fintype J]

private def mx (z : J → L) (v : Place L) : ℝ :=
  ‖fun j => algebraMap L v.Completion (z j)‖

private lemma mx_one {z : J → L} (hz : z ≠ 0) :
    ∀ᶠ v in cofinite, mx z v = 1 := by
  obtain ⟨j,hj⟩ := Function.ne_iff.mp hz
  filter_upwards [Place.eventually_norm_eq_one hj,
    eventually_all.mpr (fun i => Place.eventually_norm_le_one (z i))] with v e b
  exact ((pi_norm_le_iff_of_nonneg zero_le_one).mpr b).antisymm
    (e.symm.trans_le (norm_le_pi_norm (fun i => algebraMap L _ (z i)) j))

private lemma norm_sup {F : Type} [NormedField F] [Nonempty J]
    (x : J → F) (n : ℕ) : ‖x‖ ^ n = ⨆ j, ‖x j‖ ^ n := by
  obtain ⟨j,e⟩ := Album.norm_mx x
  refine le_antisymm ?_ (ciSup_le fun i => pow_le_pow_left₀ (norm_nonneg _) (norm_le_pi_norm ..) _)
  rw [← e]
  exact le_ciSup (Finite.bddAbove_range (fun i => ‖x i‖ ^ n)) j

private lemma logHeight_sum {z : J → L} (hz : z ≠ 0) :
    logHeight z = ∑ᶠ v : Place L, (v.localDegree : ℝ) * Real.log (mx z v) := by
  obtain ⟨j,hj⟩ := Function.ne_iff.mp hz
  have : Nonempty J := ⟨j⟩
  have h (v : Place L) : 0 < mx z v ^ v.localDegree := by
    refine pow_pos (norm_pos_iff.mpr (Function.ne_iff.mpr ⟨j,(map_ne_zero _).mpr hj⟩)) _
  simp_rw [← Real.log_pow]
  rw [← Real.log_finprod h,Place.finprod_split _ ((mx_one hz).mono fun v hv =>
    by simp only [hv,one_pow]), logHeight, NumberField.mulHeight_eq hz,
    ← finprod_eq_prod_of_fintype, ← finprod_comp_equiv IPlace.equivInfinite,
    ← finprod_comp_equiv FPlace.equivFinite,mul_comm]
  symm
  refine congrArg Real.log (congrArg₂ (· * ·) (finprod_congr fun v => ?_) (finprod_congr fun v => ?_))
  · rw [mx,norm_sup]
    exact iSup_congr fun j => v.norm_pow_localDegree' _
  · have e := norm_sup (fun i => algebraMap L v.Completion (z i)) 1
    simp only [pow_one,v.norm_eq] at e
    exact congrArg₂ (fun a (n : ℕ) => a ^ n) e v.localDegree_eq_mult

private lemma abs_sum {I : Type} {f g : I → ℝ} (hg : g.HasFiniteSupport)
    (h : ∀ i, |f i| ≤ g i) : |∑ᶠ i, f i| ≤ ∑ᶠ i, g i := by
  have fs : (support g).Finite := hg
  have sub : support f ⊆ ↑fs.toFinset :=
    fun i hi => fs.mem_toFinset.mpr (show g i ≠ 0 from fun e =>
      hi (abs_nonpos_iff.mp ((h i).trans_eq e)))
  rw [finsum_eq_sum_of_support_subset _ sub, finsum_eq_sum_of_support_subset _
      (fun _ h => fs.mem_toFinset.mpr h)]
  exact (Finset.abs_sum_le_sum_abs ..).trans (Finset.sum_le_sum (fun i _ => h i))

variable (f : A ⟶ B) (m : ℕ) (s : J → ((P.diagonal f)^m).Section)

private lemma comparison (hs : Generated s) (c : Place L → ℝ)
    (hc : c.HasFiniteSupport)
    (hb : ∀ (v : Place L) (u : (P.diagonal f).Total ((algebraMap L v.Completion).comp i)),
      |P.discrepancy f s u| ≤ c v) :
    ∀ (u : (P.diagonal f).Total i),
      |m * P.height i u.point (f.app i u.point) - logHeight ((u.pow m).vals s)| ≤
        ∑ᶠ v : Place L, (v.localDegree : ℝ) * c v := by
  intro u
  rw [P.ht_eq i _ (P.fst_onDiag f u) (P.snd_onDiag f u),logHeight_sum (hs.vals_ne _),
      mul_neg, ← neg_mul, mul_finsum,
      ← finsum_sub_distrib (fin (P.loc_fin ..) _) (fin ((mx_one (hs.vals_ne (u.pow m))).mono
        fun v hv => by simp only [hv,Real.log_one]) _)]
  refine abs_sum (fin hc _) fun v => ?_

  have e := hb v ((P.diagonal f).mapTotal (algebraMap L v.Completion) rfl u)
  rw [localLog,nsmul_eq_mul,mul_left_comm,← mul_sub,abs_mul, Nat.abs_cast,map_onDiag,
    neg_mul, neg_sub_comm]
  rw [discrepancy, ← Total.map_pow, Total.fs, Total.vals_map] at e
  exact mul_le_mul_of_nonneg_left e (Nat.cast_nonneg _)

theorem heightComparisonBound (hs : Generated s) (c : Place L → ℝ)
    (hc : c.HasFiniteSupport)
    (hb : ∀ (v : Place L) (u : (P.diagonal f).Total ((algebraMap L v.Completion).comp i)),
      |P.discrepancy f s u| ≤ c v) :
    ∀ (x : A.pt i) (a : (((P.diagonal f)^m).fiber x).Frame),
      |m * P.height i x (f.app i x) - logHeight (fun j => a.coord ((s j).app x))| ≤
        ∑ᶠ v : Place L, (v.localDegree : ℝ) * c v := by
  intro x a
  let u : (P.diagonal f).Total i := ⟨x,Classical.ofNonempty⟩
  let v : ((P.diagonal f)^m).Total i := ⟨x,a⟩
  change |_ - logHeight (v.vals s)| ≤ _
  obtain ⟨b,e⟩ := Total.exists_smul (u := u.pow m) (v := v) rfl
  rw [← e,Total.vals_smul, logHeight_smul_eq_logHeight _ (b⁻¹).ne_zero]
  exact P.comparison i f m s hs c hc hb u

theorem heightComparisonImpl (hs : Generated s) :
    ∃ C : ℝ, ∀ (x : A.pt i) (a : (((P.diagonal f)^m).fiber x).Frame),
      |m * P.height i x (f.app i x) - logHeight (fun j => a.coord ((s j).app x))| ≤ C := by
  obtain ⟨c,hc⟩ := P.discrepancy_bound f hs (Album.places i)
  exact ⟨_,P.heightComparisonBound i f m s hs c c.hasFiniteSupport hc⟩

omit [Places L] in
private lemma comp_one (z : J → L) (h : ∃ j, z j = 1) (k : J) :
    logHeight₁ (z k) ≤ logHeight z := by
  obtain ⟨j,h⟩ := h
  rw [logHeight₁_eq_logHeight, show ![z k,1] = z ∘ ![k,j] from by
    funext i; fin_cases i; rfl; exact h.symm]
  exact logHeight_comp_le _ _

omit [Places L] [NumberField L] [Fintype J] in
private lemma normalized {X : Sch K} {D : LineBundle X} {s : J → D.Section}
    (hs : Generated s) (x : X.pt i) : ∃ u : D.Total i, u.point = x ∧ ∃ j, u.vals s j = 1 := by
  let u : D.Total i := ⟨x,Classical.ofNonempty⟩
  obtain ⟨j,hj⟩ := Function.ne_iff.mp (hs.vals_ne u)
  let a := Units.mk0 _ hj
  refine ⟨a • u,rfl,j,?_⟩
  rw [Total.vals_smul]
  exact a.inv_mul

omit [A.IsAV] [B.IsAV] in
lemma normalizedCoords {E} (hs : Presents s E) (C : ℝ)
    (h : ∀ (x : A.pt i) (a : (((P.diagonal f)^m).fiber x).Frame),
      |m * P.height i x (f.app i x) - logHeight (fun j => a.coord ((s j).app x))| ≤ C) :
    ∃ coords : A.pt i → J → L, Injective coords ∧
      ∀ x k, logHeight₁ (coords x k) ≤ C + m * P.height i x (f.app i x) := by
  choose u hu he using normalized i hs.generated
  have inj : Injective (fun x => (u x).vals s) := by
    intro x y e
    have eq := (hs.lift _ (Generated.coords hs.generated (u y)) (hs.vanishes (u y))).unique e rfl
    rw [← hu x,← hu y,eq]
  refine ⟨_, inj, fun x j => ?_⟩
  refine (comp_one _ (he x) j).trans ?_
  have g : -C ≤ m * P.height i (u x).point (f.app i (u x).point) - logHeight ((u x).vals s) :=
    (abs_le.mp (h _ _)).1
  rw [hu x] at g
  rw [← sub_le_iff_le_add,← neg_sub, neg_le]
  exact g

private lemma finite_ht {E} (hs : Presents s E) (c : ℝ) :
    {x | P.height i x (f.app i x) ≤ c}.Finite := by
  obtain ⟨C,h⟩ := P.heightComparisonImpl i f m s hs.generated
  obtain ⟨_, inj, b⟩ := P.normalizedCoords i f m s hs C h
  refine Set.Finite.of_finite_image ?_ (inj.injOn)
  refine (Set.Finite.pi' (fun _ => _root_.NumberField.finite_setOfPred_logHeight₁_le L (C + m * c))).subset ?_
  rintro _ ⟨x,hx,rfl⟩ j
  exact (b x j).trans (add_le_add_right (mul_le_mul_of_nonneg_left hx (Nat.cast_nonneg _)) _)

theorem heightFacts_impl : P.HeightFacts i where
  finite := P.loc_fin i
  eq x := P.ht_eq i x rfl rfl
  add := P.ht_add i
  flip := P.ht_flip i
  adjoint := P.ht_adj i
  map := P.ht_map i
  northcott f h := by
    obtain ⟨m,_,n,s,E,hs⟩ := h
    exact P.finite_ht i f m s hs

end Biext
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common
