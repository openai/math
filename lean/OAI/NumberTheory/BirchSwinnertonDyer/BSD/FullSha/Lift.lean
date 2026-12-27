module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.FullSha.At
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.ByPlace
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.FPlace.CardLocal
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.LocalDegree

/-!
# A controlled extension increasing residue degrees

For a prescribed trace t we adjoin a root α of
α^(2N) − t α^N + 1 = 0. Then away from N and poles of t,
inertia fixing t fixes α unless Δ(t)=t²−4 is small, and even
then its squares still fix. Meanwhile at selected ordinary
primes where t has the correct residue we ensure residue
degree divisible by N (base contains Nth roots of unity).
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.FullSha
open P2

namespace Above

variable {q : Nat.Primes} (u : Above q) {N : ℕ} {x y : Qbar}

private lemma not_zero (hq : ¬ q.val ∣ N) : N ≠ 0 := by
  rintro rfl
  exact hq (dvd_zero _)

lemma root_abs (hx : x^N = 1) (hn : N ≠ 0) : u.abs x = 1 := by
  apply pow_left_inj₀ (u.abs.nonneg _) zero_le_one hn |>.mp
  rw [← map_pow, hx, map_one, one_pow]

lemma abs_natCast_one (hq : ¬ q.val ∣ N) : u.abs (N : Qbar) = 1 := by
  let E := (Classical.ofNonempty : Level).toIntermediateField
  have hw : ¬ (u.place E).p.val ∣ N := by rwa [place_p]
  have : (u.place E).abs (N : E) = 1 := by
    change ‖algebraMap E (u.place E).Completion _‖ = _
    rw [map_natCast, Common.norm_nat_one _ hw]
  rw [u.abs_place E] at this
  simpa using this

lemma rigid (hq : ¬ q.val ∣ N) (hy : u.abs y = 1)
    (he : x^N = y^N) (hlt : u.abs (x - y) < 1) : x = y := by
  have : NeZero N := ⟨not_zero hq⟩
  have hy' : y ≠ 0 := by rintro rfl; simp at hy
  apply div_eq_one_iff_eq hy' |>.mp
  let := u.abs.toNormedField
  have : IsUltrametricDist Qbar := ⟨fun x y z => by
    rw [dist_eq_norm, dist_eq_norm, dist_eq_norm, ← sub_add_sub_cancel x y z]
    exact u.nonarch _ _⟩
  apply Common.root_eq_one (u.abs_natCast_one hq) _
  · rw [div_pow, he, div_self (pow_ne_zero _ hy')]
  · change u.abs _ < _
    rwa [div_sub_one hy', map_div₀, hy, div_one]

lemma near_pow (hn : N ≠ 0) (h : u.abs (x^N - y^N) < 1) :
    ∃ e : Qbar, e^N = 1 ∧ u.abs (x - e*y) < 1 := by
  have : NeZero N := ⟨hn⟩
  obtain ⟨z, hz⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot Qbar N
  rw [hz.pow_sub_pow_eq_prod_sub_mul x y (NeZero.pos _), map_prod] at h
  by_contra! h'
  apply h.not_ge
  exact Finset.one_le_prod₀ fun e he => h' e
    ((Polynomial.mem_nthRootsFinset (NeZero.pos _ ) _).mp he)

lemma fixes_of_near (hq : ¬ q.val ∣ N) (hy : u.abs y = 1)
    (h : u.abs (x^N - y^N) < 1) {σ : GQ} (hs : σ ∈ u.decomp)
    (hx : σ x = x) (hb : σ (y^N) = y^N)
    (he : ∀ e : Qbar, e^N = 1 → σ e = e) : σ y = y := by
  refine u.rigid hq hy (by rw [← map_pow, hb]) ?_
  obtain ⟨e, he1, hlt⟩ := u.near_pow (not_zero hq) h
  have hlt' := hlt
  rw [← u.abs_decomp hs, map_sub, hx, map_mul, he e he1] at hlt'
  have hdiff := u.sub_lt hlt hlt'
  rw [show x - e*y - (x - e*σ y) = e*(σ y - y) by ring, map_mul,
    u.root_abs he1 (not_zero hq), one_mul] at hdiff
  exact hdiff

end Above

namespace Seed

def Embrace (N : ℕ) (α t : Qbar) : Prop :=
  α^(2*N) - t * α^N + 1 = 0

def Rich {q : Nat.Primes} (u : Above q) (E : IntermediateField ℚ Qbar)
    (N : ℕ) (α : Qbar) : Prop :=
  ∀ σ ∈ E.fixingSubgroup, σ ∈ u.decomp → σ α = α →
    ∃ τ ∈ E.fixingSubgroup, τ ∈ u.decomp ∧ σ * (τ^N)⁻¹ ∈ u.inertia

def Deep {q : Nat.Primes} (u : Above q) (E : IntermediateField ℚ Qbar)
    (N : ℕ) (t : Qbar) : Prop :=
  1 ≤ u.abs (t^2 - 4) ∧ ∀ α, Embrace N α t → Rich u E N α

namespace Embrace

open Polynomial

def equation (N : ℕ) (t : Qbar) : Polynomial Qbar :=
  X^(2*N) - C t * X^N + 1

variable {N : ℕ} {α t : Qbar}

lemma iff_root : Embrace N α t ↔ (equation N t).IsRoot α := by
  simp [Embrace, equation, IsRoot]

lemma degree (hn : N ≠ 0) : (equation N t).natDegree = 2*N := by
  have : (C t * X^N).natDegree < 2*N :=
    natDegree_C_mul_X_pow_le _ _ |>.trans_lt (by omega)
  unfold equation
  have h : (X^(2*N) - C t * X^N).natDegree = 2*N := by
    rw [natDegree_sub_eq_left_of_natDegree_lt, natDegree_X_pow]
    rwa [natDegree_X_pow]
  rw [natDegree_add_eq_left_of_natDegree_lt, h]
  rw [h, natDegree_one]
  omega

lemma exists_embrace (hn : N ≠ 0) (t : Qbar) : ∃ α, Embrace N α t := by
  simp_rw [iff_root]
  apply IsAlgClosed.exists_root
  apply ne_of_gt
  rw [← natDegree_pos_iff_degree_pos, degree hn]
  omega

open scoped Classical in
lemma set_eq (hn : N ≠ 0) :
    {α | Embrace N α t} = ((equation N t).roots.toFinset : Set Qbar) := by
  classical
  have ne : equation N t ≠ 0 := fun h => by
    have := degree (t:=t) hn
    rw [h, natDegree_zero] at this
    omega
  ext x
  simp [iff_root, mem_roots ne]

lemma finite (hn : N ≠ 0) (t : Qbar) : {α | Embrace N α t}.Finite := by
  rw [set_eq hn]
  exact Finset.finite_toSet _

lemma ncard (hn : N ≠ 0) (t : Qbar) : {α | Embrace N α t}.ncard ≤ 2*N := by
  classical
  rw [set_eq hn, Set.ncard_coe_finset]
  exact (Multiset.toFinset_card_le _).trans ((card_roots' _).trans_eq (degree hn))

variable (h : Embrace N α t)
include h

lemma map (σ : GQ) : Embrace N (σ α) (σ t) := by
  unfold Embrace
  simpa using congrArg σ h

lemma eqn : (α^N)^2 - t * α^N + 1 = 0 := by rw [← pow_mul', h]

lemma power_ne : α^N ≠ 0 := fun hz => by simpa [hz] using h.eqn

lemma ne_zero (hn : N ≠ 0) : α ≠ 0 := by
  rintro rfl
  exact h.power_ne (zero_pow hn)

lemma trace : t = α^N + (α^N)⁻¹ := by
  field_simp [h.power_ne]
  linear_combination -h.eqn

lemma discriminant : t^2 - 4 = (α^N - (α^N)⁻¹)^2 := by
  rw [h.trace]
  field_simp [h.power_ne]
  ring

lemma factor {b : Qbar} (hb : b ≠ 0) :
    (α^N - b) * (α^N - b⁻¹) = (t - (b + b⁻¹))*α^N := by
  linear_combination h.eqn + mul_inv_cancel₀ hb

lemma power_or {σ : GQ} (ht : σ t = t) :
    σ (α^N) = α^N ∨ σ (α^N) = (α^N)⁻¹ := by
  rw [← sub_eq_zero, ← sub_eq_zero (b := (_^_)⁻¹), ← mul_eq_zero, map_pow,
    (h.map σ).factor h.power_ne, ht, ← h.trace, sub_self, zero_mul]

variable {q : Nat.Primes} {u : Above q} {σ : GQ}

lemma power_abs (ht : u.abs t ≤ 1) : u.abs (α^N) = 1 := by
  have hn : 0 < u.abs (α^N) := u.abs.pos h.power_ne
  rcases lt_trichotomy (u.abs (α^N)) 1 with hl | he | hg
  · have hc := u.sub_le ht hl.le
    rw [h.trace, add_sub_cancel_left, map_inv₀, inv_le_one₀ hn] at hc
    exact (hl.not_ge hc).elim
  · exact he
  · have hc := u.sub_le ht (show u.abs (α^N)⁻¹ ≤ 1 by
      rw [map_inv₀, inv_le_one₀ hn]; exact hg.le)
    rw [h.trace, add_sub_cancel_right] at hc
    exact (hg.not_ge hc).elim

lemma abs (hn : N ≠ 0) (ht : u.abs t ≤ 1) : u.abs α = 1 := by
  apply (pow_left_inj₀ (u.abs.nonneg _) zero_le_one hn).mp
  rw [← map_pow, h.power_abs ht, one_pow]

lemma fix_of_pow (hq : ¬ q.val ∣ N) (ht : u.abs t ≤ 1)
    (hs : σ ∈ u.inertia) (he : σ (α^N) = α^N) : σ α = α :=
  let ha := h.abs (Above.not_zero hq) ht
  u.rigid hq ha (by rw [← map_pow, he]) (hs.2 _ ha.le)

lemma square (hq : ¬ q.val ∣ N) (ht : u.abs t ≤ 1)
    (hs : σ ∈ u.inertia) (he : σ t = t) : (σ^2) α = α := by
  refine h.fix_of_pow hq ht (pow_mem hs _) ?_
  rw [sq]
  change σ (σ _) = _
  rcases h.power_or he with h' | h'
  · rw [h', h']
  · rw [h', map_inv₀, h', inv_inv]

lemma fix (hq : ¬ q.val ∣ N) (ht : u.abs t ≤ 1)
    (hd : 1 ≤ u.abs (t^2 - 4)) (hs : σ ∈ u.inertia) (he : σ t = t) : σ α = α := by
  refine h.fix_of_pow hq ht hs ?_
  rcases h.power_or he with e | e
  · exact e
  rw [h.discriminant, map_pow, ← e, ← neg_sub, AbsoluteValue.map_neg] at hd
  exact False.elim ((pow_lt_one₀ (u.abs.nonneg _)
    (hs.2 _ (h.power_abs ht).le) (by decide : 2 ≠ 0)).not_ge hd)

lemma fix_small (hq : ¬ q.val ∣ N) (hq' : 2 < q.val) (ht : u.abs t < 1)
    (hs : σ ∈ u.inertia) (he : σ t = t) : σ α = α := by
  refine h.fix hq ht.le ?_ hs he
  have h2 := u.abs_natCast_one (Nat.not_dvd_of_pos_of_lt (by decide) hq')
  norm_num at h2
  by_contra! hbad
  have hc := u.sub_lt (show u.abs (t^2) < 1 by
    rw [map_pow]; exact pow_lt_one₀ (u.abs.nonneg _) ht (by decide)) hbad
  rw [sub_sub_cancel, show (4 : Qbar) = 2^2 by norm_num, map_pow, h2, one_pow] at hc
  exact lt_irrefl _ hc

lemma fixes_standard (hq : ¬ q.val ∣ N) {z : Qbar} (hz : u.abs z = 1)
    (ht : u.abs t ≤ 1) (hlt : u.abs (t - (z^N + (z^N)⁻¹)) < 1)
    (hs : σ ∈ u.decomp) (he : ∀ e : Qbar, e^N = 1 → σ e = e)
    (hb : σ (z^N) = z^N) (ha : σ α = α) : σ z = z := by
  have hz0 : z ≠ 0 := by rintro rfl; simp at hz
  have hprod : u.abs ((α^N - z^N) * (α^N - (z⁻¹)^N)) < 1 := by
    rw [inv_pow, h.factor (pow_ne_zero _ hz0), map_mul, h.power_abs ht, mul_one]
    exact hlt
  rw [map_mul] at hprod
  rcases lt_or_ge (u.abs (α^N - z^N)) 1 with hl | hg
  · exact u.fixes_of_near hq hz hl hs ha hb he
  have hl' := (le_mul_of_one_le_left (u.abs.nonneg _) hg).trans_lt hprod
  apply inv_injective
  rw [← map_inv₀]
  exact u.fixes_of_near hq (by rw [map_inv₀, hz, inv_one]) hl' hs ha
    (by rw [inv_pow, map_inv₀, hb]) he

end Embrace

variable {q : Nat.Primes} {E : IntermediateField ℚ Qbar} [NumberField E] {N : ℕ}

private lemma rich_aux {F : Type} [NontriviallyNormedField F] [LocalFld F]
    (l : GalAbs F →* GQ) (hl : Continuous l)
    {z e : Qbar} (hz : z ≠ 0) (he : IsPrimitiveRoot e N)
    (hi : ∀ σ ∈ localInertia F, l σ z = z)
    (hf : l (localFrob F) z = z * e)
    (hfe : l (localFrob F) e = e)
    (σ : GalAbs F) :
    l σ (z^N) = z^N ∧
      (l σ z ≠ z ∨ localDegreeMap F σ ∈ Set.range (· ^ N)) := by
  refine (dense_localFrob_inertia F).induction_on σ ?_ ?_
  · have ho (b : Qbar) := stabilizer_isOpen_of_isIntegral (K := ℚ) b
    exact (((Subgroup.isClosed_of_isOpen _ (ho (z^N))).preimage hl).inter
      (((ho z).isClosed_compl.preimage hl).union
        ((isCompact_range (continuous_id'.pow N)).isClosed.preimage
          (localDegreeMap F).continuous)))
  rintro ⟨n, τ⟩
  have hz' : l (localFrob F ^ n * τ.val) z = z * e^n := by
    induction n with
    | zero => rw [pow_zero, one_mul, hi τ.val τ.property, pow_zero, mul_one]
    | succ n ih =>
      rw [pow_succ', mul_assoc, map_mul, AlgEquiv.mul_apply, ih,
        map_mul, hf, map_pow, hfe, mul_assoc, pow_succ']
  constructor
  · rw [map_pow, hz', mul_pow, pow_right_comm e, he.pow_eq_one, one_pow, mul_one]
  refine or_iff_not_imp_left.mpr (fun h => ?_)
  have hh : e^n = 1 := (mul_right_eq_self₀.mp (hz'.symm.trans (not_not.mp h))).resolve_right hz
  obtain ⟨m, rfl⟩ := he.dvd_of_pow_eq_one n hh
  rw [map_mul, localDegreeMap_eq_one_iff.mpr τ.property, mul_one, map_pow,
    localDegreeMap_frob, pow_mul']
  exact ⟨_, rfl⟩

variable {u : Above q} {w : FPlace E} {z : Qbar}

private lemma residue_card (hw : u.place E = w) :
    q.val ≤ w.q ∧ ¬ q.val ∣ w.q - 1 := by
  have hd : q.val ∣ w.q := by
    rw [← hw, FPlace.q_eq_p_pow, u.place_p E]
    exact dvd_pow_self _ (FPlace.inertiaDeg_pos _ _).ne'
  exact ⟨Nat.le_of_dvd w.q_pos hd,
    (Nat.dvd_sub_iff_right w.q_pos hd).not.mpr q.property.not_dvd_one⟩

open scoped LocalNorm in
private lemma standard_rich (hw : u.place E = w)
    (hq : ¬ q.val ∣ N) (hz : IsPrimitiveRoot z (N * (w.q - 1)))
    (hr : ∀ x : Qbar, x^N = 1 → x ∈ E)
    (σ : GQ) (hs : σ ∈ E.fixingSubgroup) (hd : σ ∈ u.decomp) :
    σ (z^N) = z^N ∧ (σ z = z →
      ∃ τ ∈ E.fixingSubgroup, τ ∈ u.decomp ∧ σ * (τ^N)⁻¹ ∈ u.inertia) := by
  obtain ⟨c, hc⟩ := GChart.exists_chart u hw
  have hq' : ¬ q.val ∣ N * (w.q - 1) := fun h =>
    (residue_card hw).2 ((q.property.dvd_mul.mp h).resolve_left hq)
  have hn := Above.not_zero hq'
  have hze := u.root_abs hz.pow_eq_one hn
  have he : IsPrimitiveRoot (z^(w.q - 1)) N :=
    hz.pow (Nat.pos_of_ne_zero hn) (mul_comm ..)
  let l := E.fixingSubgroup.subtype.comp (c.loc w)
  have hi : ∀ g ∈ localInertia w.Completion, l g z = z := by
    intro g hg
    refine u.rigid hq' hze (by rw [← map_pow, hz.pow_eq_one, map_one])
      (((hc.loc_mem_inertia g).mpr hg).2 _ hze.le)
  have hf : l (localFrob _) z = z * z^(w.q - 1) := by
    rw [← pow_succ', Nat.sub_add_cancel w.q_pos]
    refine u.rigid hq' (by rw [map_pow, hze, one_pow])
      (by rw [← map_pow, pow_right_comm z w.q, hz.pow_eq_one, map_one, one_pow]) ?_
    change u.abs ((c.loc w _).val z - _) < _
    rw [← hc.norm, map_sub, map_pow, GChart.embed_loc]
    have h := localFrob_spec w.Completion (c.embed w z) ((hc.norm z).trans_le hze.le)
    rwa [w.card_localRes] at h
  obtain ⟨g, hg⟩ := (hc.mem_loc ⟨σ,hs⟩).mpr hd
  have heq : l g = σ := congrArg Subtype.val hg
  rw [← heq]
  obtain ⟨h1,h2⟩ := rich_aux l (c.pullRaw.continuous.comp w.loc.continuous)
    (hz.ne_zero hn) he hi hf
    ((c.loc w _).property ⟨_, hr _ he.pow_eq_one⟩) g
  refine ⟨h1, fun hz' => ?_⟩
  obtain ⟨n, hn⟩ := h2.resolve_left (not_not.mpr hz')
  obtain ⟨k, rfl⟩ := localDegreeMap_surjective w.Completion n
  refine ⟨l k, (c.loc w k).property, hc.loc_mem k, ?_⟩
  rw [← map_pow, ← map_inv, ← map_mul]
  refine (hc.loc_mem_inertia _).mpr (localDegreeMap_eq_one_iff.mp ?_)
  beta_reduce at hn
  rw [map_mul, map_inv, map_pow, hn, mul_inv_cancel]

private lemma trace_discr {b : Qbar} (hb : IsPrimitiveRoot b N)
    (hn : 2 < N) (hq : ¬ q.val ∣ N) :
    1 ≤ u.abs ((b + b⁻¹)^2 - 4) := by
  have hb0 := hb.ne_zero (Above.not_zero hq)
  have hdiff : 1 ≤ u.abs (b - b⁻¹) := by
    by_contra! h
    have e : b = b⁻¹ :=
      u.rigid hq (by rw [map_inv₀, u.root_abs hb.pow_eq_one (Above.not_zero hq), inv_one])
        (by rw [inv_pow, hb.pow_eq_one, inv_one]) h
    have : b^2 = 1 := by
      rw [sq]
      nth_rw 2 [e]
      exact mul_inv_cancel₀ hb0
    exact hn.not_ge (Nat.le_of_dvd (by decide) (hb.dvd_of_pow_eq_one 2 this))
  rw [show (b + b⁻¹)^2 - 4 = (b - b⁻¹)^2 by field_simp; ring, map_pow]
  exact one_le_pow₀ hdiff

private lemma trace_abs {b : Qbar} (hb : u.abs b = 1) : u.abs (b + b⁻¹) ≤ 1 :=
  u.add_le hb.le (by rw [map_inv₀, hb, inv_one])

private lemma standard_deep (hw : u.place E = w)
    (hq : ¬ q.val ∣ N) (hq3 : 3 < q.val)
    (hz : IsPrimitiveRoot z (N * (w.q - 1)))
    (hr : ∀ x : Qbar, x^N = 1 → x ∈ E)
    {t : Qbar} (hlt : u.abs (t - (z^N + (z^N)⁻¹)) < 1) : Deep u E N t := by
  obtain ⟨hl,hq'⟩ := residue_card hw
  have hn := mul_ne_zero (Above.not_zero hq) (Above.not_zero hq')
  have hza := u.root_abs hz.pow_eq_one hn
  let a := z^N + (z^N)⁻¹
  have ha : u.abs a ≤ 1 := trace_abs (by rw [map_pow, hza, one_pow])
  have ht : u.abs t ≤ 1 := by simpa [a] using u.add_le hlt.le ha
  constructor
  · have hd : 1 ≤ u.abs (a^2 - 4) :=
      trace_discr (hz.pow (Nat.pos_of_ne_zero hn) rfl) (by omega) hq'
    by_contra! h
    apply hd.not_gt
    rw [show a^2 - 4 = (t^2 - 4) - (t - a)*(t + a) by ring]
    exact u.sub_lt h (lt_of_le_of_lt (u.mul_le le_rfl (u.add_le ht ha)) hlt)
  · intro α h σ hs hd hx
    obtain ⟨h1,h2⟩ := standard_rich hw hq hz hr σ hs hd
    exact h2 (h.fixes_standard hq hza ht hlt hd (fun e he => hs ⟨_,hr _ he⟩) h1 hx)

/-- A local residue target ensuring unramified and high residue degree
for adjunction of any embracing root. -/
lemma exists_deep (u : Above q) (hq : ¬ q.val ∣ N) (hq3 : 3 < q.val)
    (hr : ∀ x : Qbar, x^N = 1 → x ∈ E) :
    ∃ a : Qbar, u.abs a ≤ 1 ∧
      (∀ σ ∈ E.fixingSubgroup, σ ∈ u.decomp → σ a = a) ∧
      ∀ σ ∈ E.fixingSubgroup, ∀ t, (σ • u).abs (t - σ a) < 1 → Deep (σ • u) E N t := by
  have hn := mul_ne_zero (Above.not_zero hq)
    (Above.not_zero (residue_card (u := u) (E := E) rfl).2)
  have : NeZero (N * ((u.place E).q - 1)) := ⟨hn⟩
  obtain ⟨z, hz⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot Qbar (N * ((u.place E).q - 1))
  refine ⟨z^N + (z^N)⁻¹, trace_abs (by rw [map_pow, u.root_abs hz.pow_eq_one hn, one_pow]),
    fun σ hs hd => ?_, fun σ hs t ht => ?_⟩
  · rw [map_add, map_inv₀, (standard_rich rfl hq hz hr σ hs hd).1]
  · rw [map_add, map_inv₀, map_pow] at ht
    exact standard_deep (u.place_fix E hs) hq hq3 (hz.map_of_injective σ.injective) hr ht

end Seed
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.FullSha
