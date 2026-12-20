module
public import OAI.NumberTheory.BSD.C02.LA.Energy
public import OAI.NumberTheory.BSD.C02.LA.Splice

/-!
# Warm price and energy algebra

The energy condition is preserved under negligible price changes.
It is additive on products, using *actual finite* prices for all
contractions of free tensors before any limits.
-/

set_option autoImplicit false
@[expose] public noncomputable section

namespace OAI.NumberTheory.BSD.C02
open Filter Topology
open scoped Classical RankCircuits
open RankCircuits (Cp)

namespace Silk
open RankCircuits.Bose

variable {p : Nat.Primes} {t : ℕ+} (P : Bell.Rate p t)
    {x y : Silk Arena2 (Cp p)}

lemma Splice.warm (h : x.Splice y) : x.warm P = y.warm P := by
  obtain ⟨e,he,hv,hw⟩ := h.send BSD.C02.loc
  exact congrArg EReal.toReal (Device.price_eq _ e he hv hw)

lemma coe_warm (hx : x.val ≠ 0) :
    (x.warm P : EReal) = (x.send BSD.C02.loc).device.price P.P :=
  EReal.coe_toReal (P.P.sector_ne_top _ _ _) (mt P.P.sector_eq_bot.mp hx)

lemma warm_prod (hx : x.val ≠ 0) (hy : y.val ≠ 0) :
    (x.prod y).warm P = x.warm P + y.warm P := by
  rw [← EReal.toReal_coe (x.warm P + y.warm P), EReal.coe_add, coe_warm P hx, coe_warm P hy,
    ← Device.price_prod]
  unfold warm
  rw [send_prod]
  rfl

lemma warm_pi {I : Type} [Fintype I] [DecidableEq I] {f : I → Silk Arena2 (Cp p)}
    (hf : ∀ i, (f i).val ≠ 0) :
    (pi f).warm P = ∑ i, (f i).warm P := by
  let c : ℝ →+ EReal := ⟨⟨(↑), EReal.coe_zero⟩, EReal.coe_add⟩
  rw [← EReal.toReal_coe (∑ i, (f i).warm P)]
  change _ = (c _).toReal
  rw [map_sum]
  rw [warm, send_pi]
  refine congrArg _ ((P.P.sector_tpi
    (fun i => ((f i).send BSD.C02.loc).isScore)
    (fun i => (f i).val)).trans ?_)
  exact Finset.sum_congr rfl (fun i _ => (coe_warm P (hf i)).symm)

end Silk

namespace Note

variable {p : Nat.Primes} {A B : Row ℕ+} {M : Scale}

lemma contrast_prod {x y : Note p A} {a b : Note p B}
    (hx : x.Fits) (hy : y.Fits) (ha : a.Fits) (hb : b.Fits)
    (n d : ℕ+) (H : ℝ) {t : ℕ+} (P : Bell.Rate p t) :
    contrast (x.prod a) (y.prod b) n d H P = contrast x y n d H P + contrast a b n d H P := by
  have hn (S : Slot) : (Nat.card S : ℝ) ≠ 0 := by rw [Nat.card_eq_fintype_card]; positivity
  unfold contrast prod
  rw [(Silk.splice_cross_kron ..).warm P,
    Silk.warm_prod P ((hx.free n d t).cross_ne_zero (hy.free n d t) _)
      ((ha.free n d t).cross_ne_zero (hb.free n d t) _),
    show Nat.card ↥((A*B) n) = _ from Nat.card_prod _ _, Nat.cast_mul,
    Real.log_mul (hn _) (hn _)]
  ring

variable {x y : Note p A} {a b : Note p B} {D E : ℝ}

lemma Expands.prod {n d : ℕ+} {H u v : ℝ}
    (h : Expands x y n d H u) (k : Expands a b n d H v)
    (hx : x.Fits) (hy : y.Fits) (ha : a.Fits) (hb : b.Fits) :
    Expands (x.prod a) (y.prod b) n d H (u+v) := by
  intro ε hε
  filter_upwards [h _ (half_pos hε), k _ (half_pos hε)] with t ht kt P
  rw [contrast_prod hx hy ha hb, add_sub_add_comm]
  exact lt_of_le_of_lt (abs_add_le ..) ((add_lt_add (ht P) (kt P)).trans_eq (add_halves _))

lemma Energy.prod (h : Energy M x y D) (k : Energy M a b E)
    (hx : x.Fits) (hy : y.Fits) (ha : a.Fits) (hb : b.Fits) :
    Energy M (x.prod a) (y.prod b) (D+E) := by
  obtain ⟨e,he,C,hC⟩ := h
  obtain ⟨f,hf,C',hC'⟩ := k
  refine ⟨fun n => e n + f n, by simp only [add_div]; exact he.add hf, max C C', ?_⟩
  filter_upwards [hC,hC'] with n h h'
  refine ⟨add_nonneg h.1 h'.1, fun d H hH => ?_⟩
  obtain ⟨z,hz,bz⟩ := h.2 d H hH
  obtain ⟨w,hw,bw⟩ := h'.2 d H hH
  refine ⟨z+w, hz.prod hw hx hy ha hb, ?_⟩

  rw [mul_add, add_sub_add_comm, mul_add, add_mul, add_div]
  refine (abs_add_le ..).trans ((add_le_add bz bw).trans ?_)
  have := h.1
  have := h'.1
  gcongr
  · exact le_max_left ..
  · exact le_max_right ..

lemma Energy.nonneg (h : Energy M x y D) : 0 ≤ D := by
  obtain ⟨e,he,C,hC⟩ := h
  exact ge_of_tendsto he (hC.mono fun n hn => div_nonneg hn.1 (by positivity))

lemma Energy.congr (h : Energy M x y D)
    (hxy : ∀ᶠ n in divF, ∀ d H, 0 < H → ∀ ε, 0 < ε →
      ∀ᶠ t in divF, ∀ P : Bell.Rate p t,
        |contrast x y n d H P - contrast a b n d H P| ≤ ε) :
    Energy M a b D := by
  obtain ⟨e,he,C,hC⟩ := h
  refine ⟨e,he,C, ?_⟩
  filter_upwards [hC,hxy] with n hn h
  refine ⟨hn.1, fun d H hH => ?_⟩
  obtain ⟨z,hz,bz⟩ := hn.2 d H hH
  refine ⟨z, ?_, bz⟩
  intro ε hε
  filter_upwards [h d H hH _ (half_pos hε), hz _ (half_pos hε)] with t ht ht' P
  refine lt_of_le_of_lt (abs_sub_le _ (contrast x y n d H P.rate) _) ?_
  rw [abs_sub_comm (contrast a b n d H P.rate)]
  exact (add_lt_add_of_le_of_lt (ht P.rate) (ht' P)).trans_eq (add_halves _)

lemma Energy.congr_exact (h : Energy M x y D)
    (hxy : ∀ n d H {t} (P : Bell.Rate p t),
      contrast x y n d H P = contrast a b n d H P) :
    Energy M a b D :=
  h.congr (.of_forall fun n d H _ _ hε => .of_forall fun t P => by
    simpa only [hxy, sub_self, abs_zero] using hε.le)

lemma Energy.splice {x' y' : Note p A} (h : Energy M x y D)
    (hx : ∀ n d t, (x n d t).Splice (x' n d t))
    (hy : ∀ n d t, (y n d t).Splice (y' n d t)) :
    Energy M x' y' D :=
  h.congr_exact (fun n d H _ P =>
    congrArg (· - _) (((hx n d _).cross (hy n d _) H).warm P))

lemma Energy.reindex (h : Energy M x y D) (e : Row.Iso A B) :
    Energy M (x.reindex e) (y.reindex e) D := by
  apply h.congr_exact
  intro n d H t P
  unfold contrast Note.reindex
  rw [Silk.cross_reindex, Nat.card_congr (e n)]

lemma Funded.prod (hx : x.Funded M D) (ha : a.Funded M E) :
    (x.prod a).Funded M (D+E) where
  fits := hx.fits.prod ha.fits
  self := by
    simpa only [add_zero] using hx.self.prod ha.self hx.fits hx.fits ha.fits ha.fits
  left := (hx.left.prod ha.left hx.fits (fits_origin ..) ha.fits (fits_origin ..)).splice
    (fun _ _ _ => .refl _) (fun _ _ _ => Silk.splice_record_kron ..)
  right := (hx.right.prod ha.right (fits_origin ..) hx.fits (fits_origin ..) ha.fits).splice
    (fun _ _ _ => Silk.splice_record_kron ..) (fun _ _ _ => .refl _)

lemma Funded.reindex (hx : x.Funded M D) (e : Row.Iso A B) :
    (x.reindex e).Funded M D where
  fits := hx.fits.reindex e
  self := hx.self.reindex e
  left := (hx.left.reindex e).splice (fun _ _ _ => .refl _) (fun _ _ _ => Silk.splice_record_reindex ..)
  right := (hx.right.reindex e).splice (fun _ _ _ => Silk.splice_record_reindex ..)
    (fun _ _ _ => .refl _)

lemma Ray.at_one (hx : x.Ray M D) : x.Funded M D := by
  simpa only [dilate_one, one_pow, one_mul] using hx.funded 1 one_pos

end Note
end OAI.NumberTheory.BSD.C02
