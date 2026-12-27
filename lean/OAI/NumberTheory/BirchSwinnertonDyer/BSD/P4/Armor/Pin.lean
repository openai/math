module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Ports.Pin
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Ports.Base
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Armor.Trial
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Armor.Cancel

/-!
# Using bandwise pinning

1. Tape calculation: read scaled entries from a pinned band.
2. On a trial: learn joint scaled entries from facets after cutoff rise.
   Includes the fee bound needed in depth testing.
3. With full tower at 2 visible: cancel the scale.
-/

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Armor

open _root_.CategoryTheory CategoryTheory Limits Preadditive BSDSpec Laurent Ports
open _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound P3.Vol Trial
open scoped Weights

variable {P : Plaza} {L : Alphabet P} {C : Chamber L} {D : Dock C.Z}

namespace Pin

/-- In the given window, PIN reads any slot with the stated fee
and cost, from *any* tape input bounded below by the window. -/
lemma tape {U W : Reel C D} {f : Roll U W} {r t c : ℝ} {n : ℕ}
    (hf : Pinning f two r t c n) {k l : ℤ} (h : k ≤ l)
    (j : U.ι) (hj : U.d j ∈ Set.Ico k l) :
    ∃ (e : ℕ) (g : ∀ i, (W.slot i).Map (U.slot j)),
      (e : ℝ) ≤ c * (((l : ℝ)-k) / Real.exp r + (t-r) + 1) ∧
      (∀ i, W.d i ∈ Set.Ico k l → ∀ h : ℝ, 1 ≤ h →
        C.R.cost (((2:ℝ)^e)⁻¹ • (g i).arch) ((2 + (|r| + |t| + ell k + ell l + h))^n) ≤
          ENNReal.ofReal (Real.exp (-h))) ∧
      ∀ p m {Z : P.Δ} (x : Z ⟶ U.tape p m), Deep k x →
        (∑ i ∈ window W k l, (x ≫ f.map p m) ≫ W.read p m i ≫ (g i).red p m) =
          (2:ℕ)^e • (x ≫ U.read p m j) := by
  classical
  obtain ⟨e,he,g,hg,-,hw⟩ := hf.2 k l h _ _ (fun _ => mem_window) (fun _ => mem_window)
  refine ⟨e,g j,he,fun i hi => ?_,fun p m Z x hx => ?_⟩
  · simpa only [two, lg_eq_ell, Nat.cast_pow, Nat.cast_ofNat] using
      hw j (mem_window.mpr hj) i (mem_window.mpr hi)
  have fl : Sends (f.map p m) l l :=
    f.sends p m fun i j hj hi => hf.1 j i (hi.trans_le hj)
  calc
    _ = ∑ i ∈ window W k l, ∑ j' ∈ window U k l,
        x ≫ U.read p m j' ≫ (f.entry i j' ≫₉ g j i).red p m := by
      refine Finset.sum_congr rfl fun i hi => ?_
      rw [← Category.assoc, Category.assoc x, fl.sum hx (mem_window.mp hi).2]
      simp only [Roll.cell, sum_comp, Category.assoc, Grain.Map.red_chain]
    _ = ∑ j' ∈ window U k l,
        x ≫ U.read p m j' ≫ (∑ i ∈ window W k l, f.entry i j' ≫₉ g j i).red p m := by
      rw [Finset.sum_comm]
      simp only [Grain.Map.red_sum, comp_sum]
    _ = _ := by
      rw [Finset.sum_eq_single_of_mem j (mem_window.mpr hj)]
      · have : (∑ i ∈ window W k l, f.entry i j ≫₉ g j i) =
            (2:ℕ)^e • Grain.Map.id _ := by
          apply Grain.Map.arch_ext
          simpa [Overflow.delta] using hg j (mem_window.mpr hj) j (mem_window.mpr hj)
        rw [this, Grain.Map.red_nsmul, Grain.Map.red_id, comp_nsmul, comp_nsmul,
          Category.comp_id]
      · intro j' hj' ne
        have : (∑ i ∈ window W k l, f.entry i j' ≫₉ g j i) = 0 := by
          apply Grain.Map.arch_ext
          simpa [Overflow.delta, ne] using hg j' hj' j (mem_window.mpr hj)
        rw [this, Grain.Map.red_zero, comp_zero, comp_zero]

/-- Learn a slot on the window, scaled. -/
lemma scaled {I J : Type} {T : Trial I} {G : I → Grain C.R}
    {U W : I → Reel C D} {f : ∀ i, Roll (U i) (W i)} {x : Beam G U}
    {r t : I → ℝ} {c : ℝ} {n : ℕ} (hr : Poly T.u r) (ht : Poly T.u t)
    (hp : ∀ i, Pinning (f i) two (r i) (t i) c n) (hs : Sparse W)
    (hf : T.Faceted (x.post (fun i p m => (f i).map p m)))
    {a b : I → ℤ} (ha : T.lin a) (hb : T.lin b)
    (hx : ∀ i p m, T.see i p m → Deep (a i) (x i p m))
    (s : J → I) (j : ∀ i, (U (s i)).ι)
    (hj : ∀ i, (U (s i)).d (j i) ∈ Set.Ico (a (s i)) (b (s i))) :
    ∃ (e : J → ℕ) (F : ∀ i, (G (s i)).Map ((U (s i)).slot (j i))),
      (∀ i, (e i : ℝ) ≤ c * (((b (s i) : ℝ)-a (s i)) / Real.exp (r (s i)) +
        (t (s i)-r (s i)) + 1)) ∧
      Weight (fun i => T.u (s i)) (fun _ => 0) (fun i => ((2:ℝ)^e i)⁻¹ • (F i).arch) ∧
      ∀ i p m, T.see (s i) p m →
        (F i).red p m = (2:ℕ)^e i • (x (s i) p m ≫ (U (s i)).read p m (j i)) := by
  choose e g fee cost read using fun i =>
    tape (hp (s i)) ((hj i).1.trans (hj i).2.le) _ (hj i)
  obtain ⟨F,hw,he⟩ := hf.learn ha hb hs s g (fun i => ((2:ℝ)^e i)⁻¹) (by
    intro K ρ t' ht'
    let u i := |r i| + |t i| + ell (a i) + ell (b i)
    have pu : Poly T.u u := ((hr.abs.add ht.abs).add ha.moderate).add hb.moderate
    refine ScaledWeight.mono ?_ (pu.comp (fun i => s (ρ i)))
    apply weigh_iff.mp
    refine ⟨n,fun i h hh => ?_⟩
    rw [zero_add, abs_of_nonneg (show 0 ≤ u _ from by dsimp [u]; positivity)]
    exact cost _ _ (ht' i) h hh)
  exact ⟨e,F,fee,hw,fun i p m hn => (he i p m hn).trans (read i _ _ _ (hx _ _ _ hn))⟩

lemma red_killed {U : Grain C.R} {V : P.Δ} {p : Nat.Primes} {n : ℕ}
    (x : U.red p n ⟶ V) : (p : ℕ)^n • x = 0 := by
  rw [← cancel_epi (U.reduce p n), comp_nsmul, comp_zero]
  exact (U.modulus ..).mpr ⟨x,rfl⟩

lemma coprime_cancel {A : Type} [AddCommGroup A] {x y : A} {a b : ℕ}
    (h : Nat.Coprime a b) (ha : a • x = a • y) (hb : b • x = b • y) : x = y := by
  obtain ⟨r,s,h⟩ := h.isCoprime
  rw [← one_smul ℤ x, ← one_smul ℤ y, ← h]
  simp only [add_smul, mul_smul, Nat.cast_smul_eq_nsmul, ha, hb]

/-- Full tower at 2 implies divisibility of the lift, and then after
division also the right readout on that tower. -/
lemma divide {U W : Grain C.R} (F : U.Map W) (e : ℕ)
    (see : Nat.Primes → ℕ → Prop) (x : ∀ p n, U.red p n ⟶ W.red p n)
    (he : ∀ p n, see p n → F.red p n = (2:ℕ)^e • x p n)
    (hn : ∀ n, see two n)
    (hr : ∀ {m n} (h : m ≤ n), x two n ≫ W.cut two h = U.cut two h ≫ x two m) :
    ∃ g : U.Map W, g.arch = ((2:ℝ)^e)⁻¹ • F.arch ∧
      ∀ p n, see p n → x p n = g.red p n := by
  obtain ⟨g,ga,gred⟩ := divisible F two e
    ((he two e (hn e)).trans (red_killed _))
  have eq (p n) (h : see p n) : two.val^e • x p n = two.val^e • g.red p n :=
    ((gred p n).trans (he p n h)).symm
  refine ⟨g,by simpa [two] using ga,fun p m hm => ?_⟩
  by_cases hp : two = p
  · subst p
    have h : m ≤ m+e := Nat.le_add_right ..
    have := epi_of_epi_fac (U.reduce_cut two h)
    obtain ⟨f,mf,hf⟩ := exists_cut_mono W two h
    rw [← cancel_epi (U.cut two h), ← hr h, ← g.red_cut, ← cancel_mono f]
    simpa only [Category.assoc, hf, Nat.add_sub_cancel_left, comp_nsmul, Category.comp_id]
      using eq two _ (hn (m+e))
  · have h := (Nat.coprime_primes two.2 p.2).mpr fun e => hp (Subtype.ext e)
    exact coprime_cancel (h.pow e m) (eq p m hm)
      ((red_killed _).trans (red_killed _).symm)

lemma logpoly {I : Type} (T : Trial I) : Poly T.u (fun i => Real.log (T.f i)) := by
  refine poly_of_exp_le fun i => ?_
  have hi := T.one_real i
  rw [abs_of_nonneg (Real.log_nonneg hi), Real.exp_log (by positivity)]

lemma sparse {M : Menu} {S : Finset Nat.Primes} {K : Sky L} {s : Scene M S}
    (A : Shield D K s) (X : M.Entries S) (a : Test) (v : s.W.V)
    {I : Type} (r : I → ℝ) :
    Sparse (fun i => A.i.L X a (r i) v) := by
  apply Sparse.of_injective
  intro i
  obtain ⟨_,_,h⟩ := A.overflow X a
  obtain ⟨_,_,_,bij,-⟩ := h (r i)
  exact (bij v).1

end Pin

variable {K : Sky L} {M : Menu} {S : Finset Nat.Primes} {s : Scene M S}
variable (A : Shield D K s)

/-- Stage 1 (depth test): read a scaled slot with controlled fee. -/
public lemma pin_stage1 (hB : A.i.Bandwise s) (X : M.Entries S) :
    ∃ c : ℝ, 1 ≤ c ∧
    ∀ (a : Test) (v) (_ : s.range v two)
      {I : Type} (T : Trial I) {G : I → Grain C.R} {r : I → ℝ}
      (_ : ∀ i, Real.exp |r i| ≤ T.f i)
      (h : ∀ i, r i ≤ Real.log (T.f i))
      (x : Beam G (fun i => A.i.L X a (r i) v))
      (j : ∀ i, (A.i.L X a (r i) v).ι)
      (_ : ∀ i, |(A.i.L X a (r i) v).d (j i)| ≤ T.f i),
    (∀ i p n, T.see i p n → Deep (-(2 * T.f i)) (x i p n)) →
    T.Faceted (x.post (fun i p n => (A.i.lrise X a (h i) v).map p n)) →
    ∃ (e : I → ℕ) (F : ∀ i, (G i).Map ((A.i.L X a (r i) v).slot (j i))),
      (∀ i, (e i : ℝ) ≤ c * T.f i / Real.exp (r i)) ∧
      Weight T.u (fun _ => 0) (fun i => ((2:ℝ)^e i)⁻¹ • (F i).arch) ∧
      ∀ i p n, T.see i p n →
        (F i).red p n = (2:ℕ)^e i • (x i p n ≫ (A.i.L X a (r i) v).read p n (j i)) := by
  obtain ⟨c,hc,h⟩ := hB X
  refine ⟨5*c, by linarith, ?_⟩
  intro a v hv I T G r hr hle x j hj hx hf
  obtain ⟨n,h⟩ := h a v two hv
  obtain ⟨e,F,fee,hw,he⟩ := Pin.scaled (poly_of_exp_le hr) (Pin.logpoly T)
    (fun i => h _ _ (hle i)) (Pin.sparse A X a v _) hf (T.lin_f.const_mul 2).neg
    (T.lin_f.const_mul 2) hx (fun i => i) j (fun i => by
      have := abs_le.mp (hj i)
      have := T.one i
      constructor <;> omega)
  refine ⟨e,F,fun i => (fee i).trans ?_,hw,he⟩
  have hi := T.one_real i
  have h := Real.add_one_le_exp (Real.log (T.f i) - r i)
  rw [Real.exp_sub, Real.exp_log (by positivity)] at h
  push_cast
  rw [add_assoc]
  exact (mul_le_mul_of_nonneg_left (add_le_add le_rfl h) (by positivity)).trans (by ring_nf; exact le_rfl)

/-- Stage 2 (full tower at 2): descend facets through a rise. -/
public lemma pin_stage2 (hB : A.i.Bandwise s) (X : M.Entries S)
    (a : Test) (v) (hv : s.range v two)
    {I : Type} (T : Trial I) {G : I → Grain C.R} {r : I → ℝ}
    (hr : ∀ i, Real.exp |r i| ≤ T.f i)
    (h : ∀ i, r i ≤ Real.log (T.f i))
    (x : Beam G (fun i => A.i.L X a (r i) v))
    (hx : T.Bounded x)
    (hs : ∀ i n, T.see i two n)
    (hred : ∀ i {m n} (h : m ≤ n),
      x i two n ≫ (A.i.L X a (r i) v).reduce two h = (G i).cut two h ≫ x i two m)
    (hf : T.Faceted (x.post (fun i p n => (A.i.lrise X a (h i) v).map p n))) :
    T.Faceted x := by
  obtain ⟨c,-,hB⟩ := hB X
  obtain ⟨n,hB⟩ := hB a v two hv
  obtain ⟨k,hk,hx⟩ := hx
  intro d hd J ρ j hj
  -- Read on a window also covering the lower depth bound.
  obtain ⟨e,F,-,hw,he⟩ := Pin.scaled (poly_of_exp_le hr) (Pin.logpoly T)
    (fun i => hB _ _ (h i)) (Pin.sparse A X a v _) hf
    (hk.min hd.neg) (hd.add (T.lin_const 1))
    (fun i p n hn => (hx i p n hn).mono (min_le_left ..)) ρ j (fun i => by
      have := abs_le.mp (hj i)
      exact ⟨(min_le_right ..).trans this.1, this.2.trans_lt (lt_add_one _)⟩)
  choose g ga gred using fun i =>
    Pin.divide (F i) (e i) (T.see (ρ i))
      (fun p m => x (ρ i) p m ≫ (A.i.L X a (r (ρ i)) v).read p m (j i))
      (he i) (hs (ρ i)) (by
        intro m n h
        rw [Category.assoc, ← Reel.reduce_read, ← Category.assoc, hred, Category.assoc])
  exact ⟨g,hw.congr (fun i => (ga i).symm),gred⟩

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Armor
