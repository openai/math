module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Timepiece.Two.Pair
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Timepiece.Q.Squeeze
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Timepiece.Q.Beacon
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Refinement.Buoyancy

/-!
# Seam squeeze for panels

Proof of both clauses of `Squeeze`: for matched foci combine simultaneous
halo bounds and physical beacons; for apart foci the beacon can be made tall
on a tiny target halo and entirely invisible from the source.
-/

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Timepiece.Two
open _root_.CategoryTheory CategoryTheory SharedCat P2 Filter Topology
open Current Patch Patch.Space Cyc WeilGroup Q Common.Hodge
open scoped Cut NNReal

attribute [local irreducible] QSlot

variable {p : Nat.Primes} {σ : Bench p} (P P' : Panel σ)

/-! ## Reading beam factorizations -/

private lemma test_beam (m) (d : Cut σ.Tw) (a) (z) :
    testMap (beam (P.live m) d a) P.F z =
      (P.Box m).shift d (P.watch m a z) := by
  rw [beam, testMap_relax, testMap_ofNat, Map.comp_apply, P.watch_eq]
  rw [show Cut.ofLE d.2 = d from Subtype.ext (sub_zero _)]
  rfl

private lemma passage {m} {d d' : Cut σ.Tw} {a b}
    (h : Enters (beam (P.live m) d a) (beam (P.live m) d' b)) (z) :
    ∃ u, (P.Box m).shift d' (P.watch m b u) =
      (P.Box m).shift d (P.watch m a z) := by
  obtain ⟨f,e⟩ := h
  refine ⟨testMap f P.F z, ?_⟩
  rw [← test_beam, ← test_beam, ← e, testMap_relax (f.comp _), testMap_comp]
  have eq : Cut.ofLE (sub_add_cancel d.val d'.val).le = 0 :=
    Subtype.ext (sub_eq_zero.mpr (sub_add_cancel ..).symm)
  rw [eq]
  simp

private lemma calm : P.layer.Calm :=
  (P.M.pair_buoyant σ.n P.B σ.ne).toCalm

private lemma flip {R : Type*} [Ring R] (x y : R) (w : ℕ) :
    (x-y)^w = (y-x)^w ∨ (x-y)^w = -((y-x)^w) := by
  rw [← neg_sub y x]
  rcases Nat.even_or_odd w with h|h
  · exact .inl (h.neg_pow _)
  · exact .inr (h.neg_pow _)

private abbrev op (m) (z : Bi p) := P.watch m (P.layer.bi z)

private lemma read_source {m} {E : Cut Seam} {s} {t : Bi p} {X : P.Op m}
    (e : X = op P m t ∨ X = -op P m t)
    (h : Enters (beam (P.live m) 0 (P.layer.crop s t))
      (beam (P.live m) (σ.fee E) 1)) (z) :
    ∃ u, P.seam m E u = X (P.proj m s z) := by
  obtain ⟨u,hu⟩ := passage P h z
  rw [map_one, Map.one_apply, Layer.crop_eq, map_mul, Map.mul_apply,
    Space.shift_zero, Map.one_apply] at hu
  rcases e with rfl|rfl
  · exact ⟨u,hu⟩
  · exact ⟨-u, (_root_.map_neg _ _).trans (congrArg Neg.neg hu)⟩

private lemma read_target {m} {E : Cut Seam} {s} {t : Bi p} {X : P.Op m}
    (e : X = op P m t ∨ X = -op P m t)
    (h : Enters (beam (P.live m) (σ.fee E) (P.layer.proj s))
      (beam (P.live m) 0 (P.layer.bi t))) (z) :
    ∃ u, X u = P.seam m E (P.proj m s z) := by
  obtain ⟨u,hu⟩ := passage P h z
  rw [Space.shift_zero, Map.one_apply] at hu
  rcases e with rfl|rfl
  · exact ⟨u,hu⟩
  · refine ⟨-u, ?_⟩
    rw [Map.neg_apply, _root_.map_neg, neg_neg]
    exact hu

private lemma op_atom (A : Chart p) (i) (k) (w) (m) :
    op P m (atom A (amb p) i k w) =
      (P.scalar m .snd (AInf.teich (root k A.t)) -
        P.scalar m .fst (AInf.teich (i.hatTilt (root k A.t))))^w := by
  rw [op, atom, Chart.factor, map_pow, map_sub, map_pow, map_sub,
    Layer.bi_x, Layer.bi_y]
  rfl

/-! ## Focus moves local uniformity into events -/

private lemma covers {U : ℕ → Set (Pair p)} {a} (hu : Focus U a) {E : Seam} {K : EdgeProfile p}
    (h : ∀ᶠ a' in 𝓝 a, ∀ i, exposeAt a' E i ≤ K i) :
    ∀ᶠ t in atTop, K.Covers E (U t) := by
  filter_upwards [hu.near h] with t ht
  refine Eventually.of_forall fun z hz => ?_
  rw [density_eq]
  exact ht z hz

private lemma below {U : ℕ → Set (Pair p)} {a} (hu : Focus U a)
    (E : Cut Seam) {K : EdgeProfile p}
    (h : ∀ᶠ a' in 𝓝 a, ∀ i, K i ≤ exposeAt a' E.val i) :
    ∀ᶠ t in atTop, Layer.Below K E (U t) := by
  filter_upwards [hu.near h] with t ht
  refine Eventually.of_forall fun z hz => ?_
  rw [density_eq]
  exact ht z hz

/-! ## Carry the target halo to the source -/

section

variable {r s : GalAbs ℚ_[p]} {d : ℤ} {j i : WeilGroup p}

private lemma galaxies (hg : gal j = r/s) : gal (carry j s i) = r * gal i / s := by
  rw [carry_apply, map_mul, hg, conjugate_gal]
  simp only [div_eq_mul_inv]
  group

private lemma aligned {a b} (h : Coincides a b r s d)
    (hg : gal j = r/s) (hj : label a j = label b (1 : WeilGroup p)) (V : Set (WeilGroup p)) :
    address b '' V ⊆ address a '' (carry j s '' V) := by
  rintro _ ⟨k,hk,rfl⟩
  refine ⟨_,⟨_,hk,rfl⟩,TimeType.ext ?_ ?_⟩
  · have ht := congrArg TimeType.t hj
    simp [address, carry_deg, label, add_mul] at ht ⊢
    linarith
  · simp [address, galaxies hg, ← h.fst, ← h.snd]
    simp only [div_eq_mul_inv]
    group

private lemma orientation (A : Chart p) (hg : gal j = r/s) (hd : j.deg = d) (hi : i.deg = 0) (w m) :
    op P m (atom (translate s A) (amb p) (carry j s i) (-d) w) =
      (P.scalar m .snd (AInf.teich (s • (TiltInt.phi ^ d) A.t)) -
       P.scalar m .fst (AInf.teich (r • i.hatTilt A.t)))^w := by
  rw [op_atom, hatTilt_apply, hatTilt_apply, galaxies hg, carry_deg, hi, hd, translate_t,
    root, neg_neg, add_zero, zpow_neg _ d, ← RingAut.mul_apply, inv_mul_cancel, RingAut.one_apply]
  rw [← phi_smul, div_eq_mul_inv, mul_smul, inv_smul_smul, mul_smul, neg_zero, zpow_zero]
  rfl

end

/-! ## Picking strict intermediate bounds -/

private lemma slack_aux (x y q r θ : ℝ) (hy : 0 ≤ y) (hq : 0 < q) (hr : 0 < r)
    (hθ : 0 < θ) (h : r*y < θ*(q*x)) :
    ∃ c a b, 0 < c ∧ c < θ ∧ 0 ≤ a ∧ a < x ∧ y < b ∧ r*b < c*(q*a) := by
  have hx : 0 < x := pos_of_mul_pos_right
    (pos_of_mul_pos_right (lt_of_le_of_lt (by positivity) h) hθ.le) hq.le
  have ev : ∀ᶠ t in 𝓝 (0:ℝ), r*(y+t) < (θ-t)*(q*(x-t)) :=
    (isOpen_lt (by fun_prop) (by fun_prop)).mem_nhds (by simpa)
  have pos : ∀ᶠ t in 𝓝[>] (0:ℝ), 0 < t := self_mem_nhdsWithin
  obtain ⟨t,ht₀,ht,h₁,h₂⟩ := (pos.and ((ev.and
    ((eventually_lt_nhds hθ).and (eventually_lt_nhds hx))).filter_mono nhdsWithin_le_nhds)).exists
  exact ⟨_,_,_,sub_pos.mpr h₁,sub_lt_self _ ht₀,(sub_pos.mpr h₂).le,
    sub_lt_self _ ht₀,lt_add_of_pos_right _ ht₀,ht⟩

private lemma mass_lt {a b θ} {w w' : ℕ} (h : (w':ℝ) < θ * qx a / qx b * (w:ℝ))
    (A : Chart p) (i j : WeilGroup p) (s : GalAbs ℚ_[p]) (d)
    (hi : i.deg = 0) (hj : j.deg = d) :
    qx b * weight A i 0 w' < θ * (qx a * weight (translate s A) (carry j s i) (-d) w) := by
  rw [div_mul_eq_mul_div, lt_div_iff₀' (qx_pos b)] at h
  rw [Q.weight, Q.weight, carry_deg, hi, hj, add_zero, Chart.beta, Chart.beta, translate_wt]
  have e : scale p (-d) * scale p d = 1 := by rw [← scale_add]; simp [scale]
  rw [mul_assoc (w:ℝ), mul_assoc A.wt, e]
  simp only [scale, neg_zero, zpow_zero, mul_one, ← mul_assoc]
  exact mul_lt_mul_of_pos_right h A.pos

/-! ## Assemble -/

public theorem Panel.squeeze : P.Squeeze P' := by
  constructor
  · intro m m' U V a b r s d hu hv co θ hθ w w' hw hw' lt i hi A
    obtain ⟨j,hj,hg,join⟩ := co.witness
    obtain ⟨c,u,v,hc,hc',upos,h₁,h₂,h₃⟩ :=
      slack_aux _ _ _ _ _ (weight_nonneg ..) (qx_pos _) (qx_pos _) hθ
        (mass_lt lt A i j s d hi hj)
    have vpos := (weight_nonneg ..).trans h₂.le
    have pw := pow_dvd_pow p.val (Nat.sub_le σ.n 1)
    obtain ⟨N,hN⟩ := Layer.killed_exponent (P.live m) .fst
    obtain ⟨N',hN'⟩ := Layer.killed_exponent (P'.live m') .fst
    obtain ⟨K,hK⟩ := squeeze_upper (X := P.X) (calm P) _ _ _ _ (pw.trans hw) N upos h₁
    obtain ⟨K',hK'⟩ := squeeze_lower (X := P'.X) (calm P') _ _ _ _ (pw.trans hw') N' h₂
    obtain ⟨W,hW,hW'⟩ := pair_halo j s A i K K'
    obtain ⟨E,e,C,sun,moon⟩ :=
      pair_beacon hW' hW (aligned co hg join W) (measure_carry ..) vpos hc h₃
    let E' : Cut Seam := ⟨_,smul_nonneg hc.le e⟩
    refine ⟨⟨E,e⟩,E',c,hc,hc',rfl, ?_⟩
    filter_upwards [covers hu sun, below hv E' moon] with t source target
    constructor
    · refine read_source P ?_ (hK _ hW' _ hN _ C _ (hu.meas t) source)
      rw [orientation P A hg hj hi]
      exact flip ..
    · refine read_target P' ?_ (hK' _ hW _ hN' E' (C.smul _) _ (hv.meas t) target)
      rw [op_atom, Dop, one_smul, one_smul, zpow_zero, root, neg_zero, zpow_zero]
      exact flip ..
  · intro m m' U V a b hu hv disj c hc
    obtain ⟨A,hA⟩ := solo_beacon (a:=a) (b:=b) (p:=p)
      (by rintro ⟨i,h⟩; exact disj i h) hc
    obtain ⟨K,v,vpos,hK⟩ := lower_dark (X := P'.X) (calm P') A (P'.live m')
    obtain ⟨W,hW,E,e,C,sun,moon⟩ := hA K v vpos
    let E' : Cut Seam := ⟨_,smul_nonneg hc.le e⟩
    refine ⟨⟨E,e⟩,E',rfl, ?_⟩
    filter_upwards [covers hu (K:=0) sun, below hv E' moon] with t source target
    constructor
    · intro z
      obtain ⟨u,hu⟩ := passage P
        (upper_zero (X := P.X) (calm P) (P.live m) ⟨E,e⟩ C _ (hu.meas t) source) z
      rw [map_one, Map.one_apply, Space.shift_zero, Map.one_apply] at hu
      exact ⟨u,hu⟩
    · intro z
      rw [seam, proj_eq, ← test_beam, hK _ hW E' (C.smul _) _ (hv.meas t) target,
        testMap_zero, Map.zero_apply]

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Timepiece.Two
