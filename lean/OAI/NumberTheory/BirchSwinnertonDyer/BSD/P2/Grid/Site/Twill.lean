module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Grid.Site
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Canvas.Frame

/-!
# Adapted transformation: local values as weighted coefficient tests
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Grid

open Finset Real Canvas PowerSeries Matrix
namespace Site

variable {K : Type} [Fintype K] {P : K → Pencil} {F : Level} {L : Site F P} {β : Tilt K}

lemma value_zero (z) : L.Value β 0 z := fun _ ↦ by simp [(exp_pos _).le]

lemma Value.weight {s z} (h : L.Value β s z) {γ} (hle : ∀ k, β k ≤ γ k) :
    L.Value γ s z :=
  fun i ↦ (h i).trans (exp_le_exp.mpr (sub_le_sub_right (Tilt.dot_le hle i) _))

/-! ## Finite combinations of peaked sections -/

section

variable {I : Type} [Fintype I] {B : I → Sec P} {j : I → K → ℕ} {a : I → Qbar} {z : ℝ}
  (peaks : ∀ i, L.Peak β (B i) (β.dot (j i)) (j i))

include peaks

omit [Fintype I] in
private lemma strict {i} (h : L.S.abs (a i) ≤ exp (β.dot (j i) - z))
    {r} (ne : r ≠ j i) :
    L.S.abs (Sec.tay L.pt r (a i • B i)) < exp (β.dot r - z) := by
  rw [map_smul,smul_eq_mul,map_mul]
  exact (mul_lt_mul_of_le_of_lt_of_nonneg_of_pos h ((peaks i).strict r ne)
    (L.S.abs.nonneg _) (exp_pos _)).trans_eq (by rw [← exp_add]; congr 1; ring)

omit [Fintype I] in
private lemma at_peak (i : I) :
    L.S.abs (Sec.tay L.pt (j i) (a i • B i)) = L.S.abs (a i) := by
  rw [map_smul,smul_eq_mul,map_mul,(peaks i).unit,mul_one]

private lemma combo_top (inj : Function.Injective j)
    (h : ∀ i, L.S.abs (a i) ≤ exp (β.dot (j i) - z))
    {i} (eq : L.S.abs (a i) = exp (β.dot (j i) - z)) :
    L.S.abs (Sec.tay L.pt (j i) (∑ k, a k • B k)) = exp (β.dot (j i) - z) := by
  rw [map_sum, ← eq, ← at_peak peaks i]
  exact L.S.ultra.apply_sum_eq_of_lt (fun k => Sec.tay L.pt (j i) (a k • B k))
    L.S.abs.map_neg (mem_univ i)
    (fun k _ ne ↦ (strict peaks (h k) (inj.ne (Ne.symm ne))).trans_eq
      (eq.symm.trans (at_peak peaks i).symm))

private lemma combo_peak (inj : Function.Injective j)
    {i} (eq : L.S.abs (a i) = exp (β.dot (j i) - z))
    (h : ∀ k ≠ i, L.S.abs (a k) < exp (β.dot (j k) - z)) :
    L.Peak β (∑ k, a k • B k) z (j i) := by
  have b k := (em (k = i)).elim (fun e ↦ e ▸ eq.le) (fun e ↦ (h k e).le)
  refine ⟨combo_top peaks inj b eq, fun r ne ↦ ?_⟩
  rw [map_sum]
  refine L.S.sum_lt (exp_pos _) fun k _ ↦ ?_
  by_cases e : r = j k
  · rw [e,at_peak peaks]
    exact h k (fun w ↦ ne (w ▸ e))
  exact strict peaks (b k) e

private lemma combo_value (inj : Function.Injective j) :
    L.Value β (∑ k, a k • B k) z ↔
      ∀ i, L.S.abs (a i) ≤ exp (β.dot (j i) - z) := by
  classical
  constructor
  · intro h i
    by_cases hi : a i = 0
    · rw [hi,map_zero]; exact (exp_pos _).le
    let v k := β.dot (j k) + L.S.depth (a k)
    obtain ⟨k,hk,min⟩ := exists_min_image (univ.filter (a · ≠ 0)) v ⟨i,by simp [hi]⟩
    have b r : L.S.abs (a r) ≤ exp (β.dot (j r) - v k) := by
      by_cases hr : a r = 0
      · rw [hr,map_zero]; exact (exp_pos _).le
      rw [L.S.abs_eq hr,exp_le_exp, neg_le_sub_iff_le_add]
      exact min r (by simp [hr])
    have e := h (j k)
    rw [combo_top peaks inj b (by rw [L.S.abs_eq (mem_filter.mp hk).2]; simp [v]),
      exp_le_exp] at e
    exact (b i).trans (exp_le_exp.mpr (by linarith))
  · intro h r
    simp only [map_sum]
    refine L.S.sum_le (exp_pos _).le fun k _ ↦ ?_
    by_cases e : r = j k
    · rw [e,at_peak peaks]
      exact h k
    exact (strict peaks (h k) e).le

private lemma combo_index (inj : Function.Injective j) {r}
    (h : L.Peak β (∑ k, a k • B k) z r) :
    ∃ i, r = j i := by
  by_contra! ne
  refine lt_irrefl _ ((show L.S.abs (Sec.tay L.pt r _) < _ from ?_).trans_eq h.top.symm)
  rw [map_sum]
  exact L.S.sum_lt (exp_pos _) (fun k _ ↦ strict peaks ((combo_value peaks inj).mp h.value k) (ne k))

end

lemma Peak.prod {I : Type} {s : Finset I} {f : I → Sec P} {w : I → ℝ} {j : I → K → ℕ}
    (h : ∀ i ∈ s, L.Peak β (f i) (w i) (j i)) :
    L.Peak β (∏ i ∈ s, f i) (∑ i ∈ s, w i) (∑ i ∈ s, j i) := by
  classical induction s using Finset.induction_on with
  | empty => simpa using peak_one
  | @insert i s hi ih =>
    rw [prod_insert hi,sum_insert hi,sum_insert hi]
    exact (h i (by simp)).mul (ih (fun k hk ↦ h k (mem_insert_of_mem hk)))

variable [DecidableEq K]

private lemma tay_incl (k) (s : (P k).USec) (i : ℕ) :
    Sec.tay L.pt (Pi.single k i) (Sec.incl P k s) =
      coeff i ((P k).uExpansion (L.pt k) s) := by
  rw [← Sec.sum_uMon s]
  simp only [map_sum,map_smul,Sec.incl_uMon,Sec.tay_mon,Pencil.uExpansion_uMon]
  exact sum_congr rfl fun m _ ↦ by rw [prod_eq_single k] <;> simp +contextual

omit [DecidableEq K] in
private lemma tay_cross {k r α} (s : (P k).USec) (hr : r ≠ k) (ne : α r ≠ 0) :
    Sec.tay L.pt α (Sec.incl P k s) = 0 := by
  rw [← Sec.sum_uMon s]
  simp only [map_sum,map_smul,Sec.incl_uMon,Sec.tay_mon]
  refine sum_eq_zero fun m _ ↦ ?_
  rw [prod_eq_zero (mem_univ r) (by simp [hr,coeff_one,ne]),smul_zero]

lemma incl_peak {k d s j} (sp : Spike L.S (L.pt k) d s j) (hb : β.Small)
    (hp : β.Positive) :
    L.Peak β (Sec.incl P k s) (β k * j) (Pi.single k j) := by
  have g := sp.peak _ (hp k) (hb k)
  constructor
  · simpa only [tay_incl,Tilt.dot_single] using g.top
  · intro α ne
    by_cases h : ∀ r, r ≠ k → α r = 0
    · have eq : α = Pi.single k (α k) := by
        ext r; by_cases e : r = k <;> simp [e,h]
      rw [eq] at ne ⊢
      rw [tay_incl,Tilt.dot_single]
      exact g.strict _ (fun e ↦ ne (congrArg _ e))
    push Not at h
    obtain ⟨r,hr,e⟩ := h
    rw [tay_cross s hr e,map_zero]
    exact exp_pos _

/-! ## Adapted tensor basis -/

open Classical

omit [DecidableEq K] [Fintype K] in
def tag (L : Site F P) (k) (m) : (P k).HMon m → ℕ :=
  if h : _ then ((L.A k).basis h).J else 0

def num (L : Site F P) {n} (i : Frame P n) : K → ℕ :=
  fun k ↦ L.tag k _ (i k)

variable {n : K → ℕ} (hn : L.Gears n)

def blade (i : Frame P n) :=
  ∏ k, Sec.incl P k (((L.A k).basis (hn k)).B (i k))

include hn
section
omit [DecidableEq K] [Fintype K]

lemma tag_eq (k) : L.tag k (n k) = ((L.A k).basis (hn k)).J := _root_.dite_eq_left (hn k)

lemma tag_injective (k) : Function.Injective (L.tag k (n k)) := by
  rw [tag_eq hn]
  exact SpikeBasis.inj _

lemma tag_le (k i) : L.tag k (n k) i ≤ n k * (P k).deg := by
  rw [tag_eq hn]
  exact SpikeBasis.index_le ..

lemma num_injective : Function.Injective (L.num (n := n)) :=
  fun _ _ e ↦ funext fun k ↦ tag_injective hn k (congrFun e k)

end

omit hn [DecidableEq K] in
lemma level_incl {k} {s : (P k).USec} (hs : s.AtLevel F) :
    (Sec.incl P k s).AtLevel F := by
  rw [← s.sum_uMon,map_sum]
  refine Sec.AtLevel.sum fun m _ ↦ ?_
  rw [map_smul,Sec.incl_uMon]
  exact Sec.AtLevel.ofMon.smul (by rw [Sec.uni_apply]; exact hs _)

omit [DecidableEq K] in
lemma blade_level (i) : (blade hn i).AtLevel F :=
  Sec.AtLevel.prod (fun k ↦ (L.A k).level)
    (fun _ _ ↦ level_incl (SpikeBasis.clean _ _).level)

omit [DecidableEq K] in
lemma blade_entire (i) : (blade hn i).Entire :=
  Sec.entire_prod (fun _ _ ↦ Sec.entire_incl _ _ (SpikeBasis.clean _ _).entire)

omit hn in
private lemma sum_pi (n : K → ℕ) : ∑ k, Pi.single k (n k) = n := by
  ext k
  simp [sum_pi_single]

omit [DecidableEq K] in
lemma blade_pure (i) : (blade hn i).Pure n := by
  conv_rhs => rw [← sum_pi n]
  exact Sec.pure_prod (fun k _ ↦ Sec.pure_incl _ _ (SpikeBasis.clean _ _).pure)

omit [DecidableEq K] in
lemma blade_peak (hb : β.Small) (hp : β.Positive) (i) :
    L.Peak β (blade hn i) (β.dot (L.num i)) (L.num i) := by
  conv_rhs => rw [← sum_pi (L.num i)]
  exact Peak.prod (fun k _ ↦ by
    simp only [num,tag_eq hn]
    exact incl_peak (SpikeBasis.spike _ _) hb hp)

private lemma blade_value (hb : β.Small) (a : Frame P n → Qbar) (z) :
    L.Value β (∑ i, a i • blade hn i) z ↔
      ∀ i, L.S.abs (a i) ≤ exp (β.dot (L.num i) - z) := by
  constructor
  · intro h i
    refine Tilt.perturb hb _ fun γ hp hb' le ↦ ?_
    exact (combo_value (blade_peak hn hb' hp) (num_injective hn)).mp (h.weight le) i
  · intro h j
    refine Tilt.perturb hb _ fun γ hp hb' le ↦ ?_
    exact (combo_value (blade_peak hn hb' hp) (num_injective hn)).mpr
      (fun i ↦ (h i).trans (exp_le_exp.mpr (sub_le_sub_right (Tilt.dot_le le _) _))) j

def decode (L : Site F P) (n) : Matrix (Frame P n) (Frame P n) Qbar :=
  if h : L.Gears n then .of (fun i j ↦ restrict P n (blade h j) i) else 0

def encode (L : Site F P) (n) := (L.decode n)⁻¹

omit [DecidableEq K] in
lemma decode_apply (i j) : L.decode n i j = restrict P n (blade hn j) i := by
  simp [decode, hn]

lemma synthesis (a) : inflate P n (L.decode n *ᵥ a) = ∑ i, a i • blade hn i := by
  have p := Sec.pure_sum (fun i (_ : i ∈ univ) ↦ (blade_pure hn i).smul (a i))
  conv_rhs => rw [← inflate_restrict P n p]
  rw [map_sum]
  refine congrArg _ (funext fun i ↦ ?_)
  simp [mulVec,dotProduct,decode_apply hn,mul_comm]

private lemma det_unit : IsUnit (L.decode n).det := by
  rw [isUnit_iff_ne_zero, ne_eq, ← exists_mulVec_eq_zero_iff]
  rintro ⟨a,ne,e⟩
  refine ne (funext fun i ↦ ?_)
  change a i = 0
  by_contra hi
  have h := (blade_value hn Tilt.small_zero a (L.S.depth (a i)+1)).mp (by
    rw [← synthesis hn,e,map_zero]; exact value_zero _) i
  rw [Tilt.zero_dot,L.S.abs_eq hi,exp_le_exp] at h
  linarith

lemma decode_encode : L.decode n * L.encode n = 1 :=
  mul_nonsing_inv _ (det_unit hn)

lemma encode_decode : L.encode n * L.decode n = 1 :=
  nonsing_inv_mul _ (det_unit hn)

lemma expansion (x) :
    inflate P n x = ∑ i, (L.encode n *ᵥ x) i • blade hn i := by
  rw [← synthesis hn,mulVec_mulVec,decode_encode hn,one_mulVec]

lemma adapted (hb : β.Small) (x z) :
    L.Value β (inflate P n x) z ↔
      ∀ i, L.S.abs ((L.encode n *ᵥ x) i) ≤ exp (β.dot (L.num i) - z) := by
  rw [expansion hn,blade_value hn hb]

lemma adapted_peak (hb : β.Small) (hp : β.Positive) (x z i)
    (hi : L.S.abs ((L.encode n *ᵥ x) i) = exp (β.dot (L.num i) - z))
    (h : ∀ j ≠ i, L.S.abs ((L.encode n *ᵥ x) j) < exp (β.dot (L.num j) - z)) :
    L.Peak β (inflate P n x) z (L.num i) := by
  rw [expansion hn]
  exact combo_peak (blade_peak hn hb hp) (num_injective hn) hi h

lemma peak_bounded (hb : β.Small) (hp : β.Positive) {s z j}
    (p : Sec.Pure s n) (h : L.Peak β s z j) (k) : j k ≤ n k * (P k).deg := by
  rw [← inflate_restrict P n p, expansion hn] at h
  obtain ⟨i,rfl⟩ := combo_index (blade_peak hn hb hp) (num_injective hn) h
  exact tag_le hn k _

omit [DecidableEq K] in
lemma decode_ok (i j) : L.S.OK (L.decode n i j) := by
  rw [decode_apply hn]
  exact L.S.int_ok ⟨blade_level hn j _,blade_entire hn j _⟩

private lemma encode_f (i j) : L.encode n i j ∈ F.toIntermediateField := by
  let φ : F →+* Qbar := F.toIntermediateField.val.toRingHom
  let D : Matrix _ _ F := .of (fun i j ↦ ⟨_,(decode_ok hn i j).1⟩)
  have eq : φ.mapMatrix D = L.decode n := rfl
  have hd : IsUnit D.det := isUnit_iff_ne_zero.mpr (fun e ↦ (det_unit hn).ne_zero (by
    rw [← eq, ← RingHom.map_det,e,_root_.map_zero]))
  have eq' : L.encode n = φ.mapMatrix D⁻¹ := inv_eq_right_inv (by
    rw [← eq, ← _root_.map_mul,mul_nonsing_inv _ hd,_root_.map_one])
  rw [eq']
  exact (D⁻¹ i j).property

omit hn

section
omit [DecidableEq K]

lemma tay_mon (m α) : L.S.OK (Sec.tay L.pt α (Sec.ofMon P m)) := by
  rw [Sec.tay_mon]
  exact prod_induction _ _ (fun _ _ ↦ Spot.OK.mul) L.S.one_ok (fun i _ ↦ (L.A i).tame _ _)

lemma tay_abs {s : Sec P} {x : ℝ} (hx : 0 ≤ x) (h : ∀ m, L.S.abs (s.coeff m) ≤ x)
    (α) : L.S.abs (Sec.tay L.pt α s) ≤ x := by
  rw [← s.sum_ofMon,map_sum]
  exact L.S.sum_le hx fun m _ ↦ by
    rw [map_smul,smul_eq_mul,_root_.map_mul]
    exact (mul_le_of_le_one_right (L.S.abs.nonneg _) (tay_mon m α).2).trans (h m)

lemma tay_integral {s : Sec P} (hs : s.Entire) (α) :
    L.S.abs (Sec.tay L.pt α s) ≤ 1 :=
  tay_abs zero_le_one (fun m ↦ L.S.integral (hs m)) α

lemma tay_ok {s : Sec P} (hs : s.Entire) (hl : s.AtLevel F) (α) :
    L.S.OK (Sec.tay L.pt α s) := by
  rw [← s.sum_ofMon,map_sum]
  exact Spot.OK.sum fun m _ ↦ by
    rw [map_smul,smul_eq_mul]
    exact (L.S.int_ok ⟨hl m,hs m⟩).mul (tay_mon m α)

lemma value_integral {s : Sec P} (hs : s.Entire) : L.Value β s 0 :=
  fun α ↦ (tay_integral hs α).trans (one_le_exp_iff.mpr (by simpa using β.dot_nonneg α))

end

include hn

lemma encode_ok (i j) : L.S.OK (L.encode n i j) := by
  refine ⟨encode_f hn i j, ?_⟩
  have v : (inflate P n (Pi.single j 1)).Entire := by
    rw [entire_inflate]
    intro m
    by_cases hm : m = j
    · simpa [hm] using (isIntegral_one (R := ℤ) (B := Qbar))
    · simpa [hm] using (isIntegral_zero (R := ℤ) (B := Qbar))
  simpa using (adapted hn Tilt.small_zero _ _).mp (value_integral v) i

lemma encode_vec_ok {x} (h : ∀ i, L.S.OK (x i)) (i) :
    L.S.OK ((L.encode n *ᵥ x) i) :=
  Spot.OK.sum fun j _ ↦ (encode_ok hn i j).mul (h j)

lemma coeff_bound {s z} (p : Sec.Pure s n) (h : L.Value 0 s z) (m) :
    L.S.abs (s.coeff m) ≤ exp (-z) := by
  have e := (adapted hn Tilt.small_zero (restrict P n s) z).mp (by simpa [inflate_restrict P n p])
  rw [← inflate_restrict P n p, expansion hn]
  simp only [Sec.coeff_sum, Sec.coeff_smul,Finsupp.finsetSum_apply,Finsupp.smul_apply]
  exact L.S.sum_le (exp_pos _).le fun i _ ↦ by
    rw [smul_eq_mul,_root_.map_mul]
    exact (mul_le_of_le_one_right (L.S.abs.nonneg _) (L.S.integral (blade_entire hn i m))).trans
      (by simpa using e i)

omit hn [DecidableEq K] in
private lemma tay_cross' {s k α} (p : Sec.Pure (P := P) s n)
    (hk : n k = 0) (ne : α k ≠ 0) : Sec.tay L.pt α s = 0 := by
  rw [← s.sum_ofMon,map_sum]
  exact sum_eq_zero fun m hm ↦ by
    have e : m k = (P k).mOne :=
      ((P k).weight_eq_zero _).mp ((congrFun (p m ((s.mem_support m).mp hm)) k).trans hk)
    rw [map_smul,Sec.tay_mon,prod_eq_zero (mem_univ k) (by simp [e,coeff_one,ne]),smul_zero]

/-- Spectator reduction for a single participating marker. -/
lemma single_iff {s} (p : Sec.Pure s n) (k w z) :
    L.Value (Tilt.single k w) s z ↔
    ∀ j m, L.S.abs ((coeff j (Sec.jet P k (L.pt k) s)).coeff m) ≤ exp (w.val * j - z) := by
  constructor
  · intro h j m
    have g : L.Gears (Function.update n k 0) := by
      intro i; by_cases e : i = k
      · simp [e]
      · simpa [e] using hn i
    have pj := p.coeff_jet k (L.pt k) j
    rw [← neg_neg (w.val * j - z)]
    refine coeff_bound g pj (fun α ↦ ?_) m
    simp only [Tilt.zero_dot,zero_sub,neg_neg]
    by_cases ne : α k = 0
    · rw [Sec.tay_jet _ ne]
      simpa using h (Function.update α k j)
    · rw [tay_cross' pj (Function.update_self ..) ne,map_zero]
      exact (exp_pos _).le
  · intro h α
    simpa [Sec.tay_jet _ (Function.update_self ..)] using
      tay_abs (exp_pos _).le (h (α k)) (Function.update α k 0)

/-! A literal jet cut yields the value test by integrality. -/
omit hn in
lemma value_of_vanish {s} (hs : Sec.Entire (P := P) s) (k w) (t : ℝ)
    (h : ∀ j : ℕ, s.order k (L.pt k) ≤ j → t ≤ j) :
    L.Value (Tilt.single k w) s (w.val * t) := by
  intro α
  simp only [Tilt.single_dot]
  rcases lt_or_ge (α k : ℝ) t with g|g
  · have e : Sec.tay L.pt α s = 0 := by
      by_contra ne
      exact g.not_ge (h _ (Sec.order_le_of_tay _ ne k))
    rw [e,map_zero]; exact (exp_pos _).le
  exact (tay_integral hs α).trans (one_le_exp_iff.mpr
    (sub_nonneg.mpr (mul_le_mul_of_nonneg_left g w.property.1.le)))

end Site

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Grid
