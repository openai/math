module
public import OAI.NumberTheory.BSD.RADCOM.C07.B.Switch
import OAI.NumberTheory.BSD.RADCOM.C03.Coh.Rational
import OAI.NumberTheory.BSD.RADCOM.C03.Coh.RatMul
import OAI.NumberTheory.BSD.RADCOM.C03.Coh.Linear
import OAI.NumberTheory.BSD.RADCOM.C04.Fan.KerBoolean
import OAI.NumberTheory.BSD.RADCOM.Cat.Projector
import OAI.NumberTheory.BSD.RADCOM.Cat.Tensor.Reg

/-!
## Recursive spectral splitting

Simultaneous spectral decomposition of finitely many commuting elements of
2-power order, as induction on predicates of idempotents.
-/

namespace OAI.NumberTheory.BSD.RADCOM.Switch
noncomputable section

variable {K R : Type*} [Field K] [CharZero K] [Ring R] [Algebra K R]


lemma split {p t : R} (hp : p * p = p) (hc : Commute t p)
    {y : K} (hy : y ≠ 0) (ht : t^2 * p = y^2 • p) :
    ∃ q r : R, q + r = p ∧ q * q = q ∧ r * r = r ∧ q * r = 0 ∧ r * q = 0 ∧
      p * q = q ∧ p * r = r ∧ t * q = y • q ∧ t * r = (-y) • r ∧
      (∀ a, Commute a p → Commute a t → Commute a q ∧ Commute a r) := by
  have avg (x : R) : (2⁻¹ : K) • (x + x) = x := by
    rw [← two_smul K x, smul_smul, inv_mul_cancel₀ (by norm_num), one_smul]
  let q := (2⁻¹ : K) • (p + y⁻¹ • (t * p))
  have qp : q * p = q := by
    unfold q
    rw [smul_mul_assoc, add_mul, hp, smul_mul_assoc, mul_assoc, hp]
  have cp (a) (h : Commute a p) (k : Commute a t) : Commute a q :=
    (h.add_right ((k.mul_right h).smul_right _)).smul_right _
  have pq : p * q = q := (cp _ (.refl _) hc.symm).eq.trans qp
  have tq : t * q = y • q := by
    unfold q
    rw [mul_smul_comm, mul_add, mul_smul_comm, ← mul_assoc, ← sq,
      ht, smul_smul, sq, inv_mul_cancel_left₀ hy, smul_comm y, smul_add y,
      smul_smul, mul_inv_cancel₀ hy, one_smul, add_comm]

  have qq : q * q = q := by
    change (2⁻¹ : K) • _ * q = _
    rw [smul_mul_assoc, add_mul, pq, smul_mul_assoc, mul_assoc, pq, tq,
      smul_smul, inv_mul_cancel₀ hy, one_smul, avg]
  refine ⟨q, p - q, by simp, qq, ?_, ?_, ?_, pq, ?_, tq, ?_, fun a h k =>
    ⟨cp _ h k, h.sub_right (cp _ h k)⟩⟩
  · rw [sub_mul, mul_sub, hp, pq, mul_sub, qp, qq, sub_self, sub_zero]
  · rw [mul_sub, qp, qq, sub_self]
  · rw [sub_mul, pq, qq, sub_self]
  · rw [mul_sub, hp, pq]
  · have dup : q + q = p + y⁻¹ • (t * p) := by unfold q; rw [← smul_add, avg]
    rw [mul_sub, tq, neg_smul, smul_sub]
    have h := congrArg (y • ·) dup
    rw [smul_add, smul_add, smul_smul _ y⁻¹, mul_inv_cancel₀ hy, one_smul] at h
    rw [eq_comm, add_comm, ← eq_sub_iff_add_eq] at h
    rw [h]
    abel

/-- To prove an additive property of 1, prove it on projectors
where each commuting operator acts as a scalar. -/
lemma simultaneous [IsAlgClosed K] {ι : Type*} [Finite ι] (n : ℕ)
    (d : ι → R) (comm : ∀ i j, Commute (d i) (d j))
    (ord : ∀ i, d i ^ (2^n : ℕ) = 1)
    (P : R → Prop)
    (add : ∀ q r, q * q = q → r * r = r → q * r = 0 → r * q = 0 →
      P q → P r → P (q + r))
    (base : ∀ p, p * p = p → ∀ z : ι → K,
      (∀ i, z i ^ (2^n : ℕ) = 1) → (∀ i, d i * p = z i • p) → P p) :
    P 1 := by
  classical
  cases nonempty_fintype ι
  let C (p : R) := ∀ i, Commute (d i) p
  let S (s : Finset ι) (p : R) :=
    ∀ j ∉ s, ∃ z : K, z ^ (2^n : ℕ) = 1 ∧ d j * p = z • p
  have keep {s p q} (hs : S s p) (e : p * q = q) : S s q := by
    intro j hj
    obtain ⟨z, hz, eq⟩ := hs j hj
    refine ⟨z, hz, ?_⟩
    rw [← e, ← mul_assoc, eq, smul_mul_assoc]
  suffices all : ∀ s p, p * p = p → C p → S s p → P p from
    all Finset.univ _ (mul_one _) (fun _ => .one_right _) (by simp [S])
  intro s
  induction s using Finset.induction_on with
  | empty =>
    intro p hp _ hs
    choose z oz ez using fun i => hs i (by simp)
    exact base _ hp z oz ez
  | @insert i s _ ih =>
    suffices one : ∀ m a : ℕ, m + a = n → ∀ z : K, z ^ (2^a : ℕ) = 1 →
        ∀ p, p * p = p → C p → S (insert i s) p →
          d i ^ (2^m : ℕ) * p = z • p → P p by
      exact fun p hp hc hs => one n 0 rfl 1 (one_pow _) _ hp hc hs (by simp [ord])
    intro m
    induction m with
    | zero =>
      intro a ha z oz p hp hc hs e
      apply ih _ hp hc
      intro j hj
      by_cases he : j = i
      · exact ⟨z, by simpa [show a = n by omega] using oz, by simpa [he] using e⟩
      · exact hs _ (by simp [he, hj])
    | succ m ih' =>
      intro a ha z oz p hp hc hs e
      obtain ⟨y, hy⟩ := IsAlgClosed.exists_pow_nat_eq z zero_lt_two
      have good {x : K} (h : x^2 = z) : x ^ (2^(a+1) : ℕ) = 1 := by
        rw [pow_succ', pow_mul, h, oz]
      have ny : y ≠ 0 := by
        intro he
        simpa [he] using good hy
      obtain ⟨q,r,qr,hq,hr,oq,or',pq,pr,eq,er,c⟩ :=
        split hp ((hc i).pow_left (2^m)) ny (by rw [← pow_mul, ← pow_succ, hy]; exact e)
      rw [← qr]
      have both j := c _ (hc j) ((comm j i).pow_right _)
      exact add _ _ hq hr oq or'
        (ih' (a+1) (by omega) y (good hy) _ hq (fun j => (both j).1) (keep hs pq) eq)
        (ih' (a+1) (by omega) (-y) (good (by simpa)) _ hr
          (fun j => (both j).2) (keep hs pr) er)

end
end OAI.NumberTheory.BSD.RADCOM.Switch

/-!
## Binary cost of a scalar switch
-/

noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.Switch
open Sheet Ob Arr Cut

variable {W : Coh} [W.Coords] {A : W.C.Ob}


/-- Pair the two quotient maps; the resulting integral map is
generically invertible at cost ≤ sum of the two quotient degrees. -/
lemma bit {U V : W.G.Cut} (hp : IsComplOn ⊥ (W.η.ob A).full U V)
    (hd : 0 ≤ W.d A) (hu : W.Reg A U) (hv : W.Reg A V)
    (x y : KB) :
    ∃ f, W.Rational A A f ∧ W.pole A A f ≤ W.qdeg A U + W.qdeg A V ∧
      (W.η.ob A).proj U ⊚ f = x • (W.η.ob A).proj U ∧
      (W.η.ob A).proj V ⊚ f = y • (W.η.ob A).proj V := by
  let u := (W.η.ob A).proj U
  let v := (W.η.ob A).proj V
  let q := u.pair v
  let q' := (x • u).pair (y • v)
  have iso : q.Iso := by
    unfold q u v
    constructor
    · rw [Mono, ker_pair (by wt), ker_proj hp.left.2, ker_proj hp.right.2, hp.inf]
    · rw [epi_pair (by wt), ker_proj hp.left.2, ker_proj hp.right.2, hp.sup]
      exact ⟨epi_proj .., epi_proj .., by rw [src_proj]⟩
  have h : W.Integral A (W.post A U ⊞ W.post A V) q :=
    hu.integral_proj.pair hv.integral_proj
  have h' : W.Integral A (W.post A U ⊞ W.post A V) q' :=
    (hu.integral_proj.smul _).pair (hv.integral_proj.smul _)
  have k := h.rational.inv iso
  let f := q.inv ⊚ q'
  refine ⟨f, k.comp h'.rational, (k.pole_precomp_le h').trans ?_, ?_⟩
  · rw [h.rational.pole_inv iso, h.pole_zero, zero_add, W.d_plus, hu.d_post, hv.d_post]
    exact sub_le_self _ hd
  have eq : (u ⊚ f).pair (v ⊚ f) = (x • u).pair (y • v) := by
    rw [← pair_comp (by wt)]
    change q ⊚ q.inv ⊚ q' = q'
    rw [← comp_assoc, iso.comp_inv, id_comp (by wt)]
  constructor
  · have e := congrArg (u.tgt.fst v.tgt ⊚ ·) eq
    rwₒ [fst_comp_pair, fst_comp_pair] at e
    exact e
  · have e := congrArg (u.tgt.snd v.tgt ⊚ ·) eq
    rwₒ [snd_comp_pair, snd_comp_pair] at e
    exact e

lemma higher {X : W.G.Ob} {U V : W.G.Cut} {f : W.G.Arr} {x : KB}
    (hx : X.proj U ⊚ f = x • X.proj U) (hu : U ≤ V) (hv : V ≤ X.full) :
    X.proj V ⊚ f = x • X.proj V := by
  rw [← outOf_comp (epi_proj X U) (f := X.proj V) (by wt)
    (by rw [ker_proj (hu.trans hv), ker_proj hv]; exact hu),
    comp_assoc, hx, comp_smul]

lemma scalar {ι : Type*} [Finite ι] {k : ι → W.G.Cut}
    (hp : KernelPart ⊥ (W.η.ob A).full k)
    (ha : W.Bundle A) (hd : 0 ≤ W.d A) {c : ℝ}
    (cost : ∀ S, W.Reg A (kerSet (W.η.ob A).full k S) ∧
      W.qdeg A (kerSet (W.η.ob A).full k S) ≤ c)
    (n : ℕ) (z : ι → KB) (hz : ∀ i, z i ^ (2^n : ℕ) = 1) :
    ∃ f, W.Rational A A f ∧ W.pole A A f ≤ 2 * n * c ∧
      ∀ i, (W.η.ob A).proj (k i) ⊚ f = z i • (W.η.ob A).proj (k i) := by
  classical
  induction n generalizing z with
  | zero =>
    refine ⟨_, (W.integral_id ha).rational, by simp [(W.integral_id ha).pole_zero], ?_⟩
    simp only [pow_zero, pow_one] at hz
    intro i
    rw [hz, one_smul, comp_id (by wt)]
  | succ n ih =>
    obtain ⟨y, hy⟩ := IsAlgClosed.exists_pow_nat_eq (-1 : KB) (show 0 < 2^n by positivity)
    have ny : y ≠ 0 := by
      rintro rfl
      simp at hy
    let S := {i | z i ^ (2^n : ℕ) = 1}
    let a (i) := if i ∈ S then 1 else y
    have na (i) : a i ≠ 0 := by unfold a; split <;> simp [ny]
    have lower (i) : (z i / a i) ^ (2^n : ℕ) = 1 := by
      rw [div_pow, div_eq_one_iff_eq (pow_ne_zero _ (na _))]
      unfold a
      split
      · rw [one_pow]
        assumption
      · rename_i h
        rw [hy]
        exact (sq_eq_one_iff.mp (by rw [← pow_mul, ← pow_succ, hz])).resolve_left h
    obtain ⟨f, hf, cf, ef⟩ := ih _ lower
    obtain ⟨g, hg, cg, eu, ev⟩ := bit (hp.compl S) hd (cost _).1 (cost _).1 1 y
    refine ⟨_, hf.comp hg, ?_, ?_⟩
    · apply ((hf.pole_comp hg).trans (add_le_add cf
        (cg.trans (add_le_add (cost S).2 (cost _).2)))).trans_eq
      push_cast
      ring
    intro i
    have eg : (W.η.ob A).proj (k i) ⊚ g = a i • (W.η.ob A).proj (k i) := by
      unfold a
      split
      · exact higher eu (kerSet_le _ _ ‹_›) (hp.mem i).2
      · exact higher ev (kerSet_le _ _ ‹_›) (hp.mem i).2
    rw [← comp_assoc, ef, smul_comp, eg, ← mul_smul, div_mul_cancel₀ _ (na i)]

end OAI.NumberTheory.BSD.RADCOM.Switch
end

/-!
## Spectral switch estimate
-/

noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.Switch
open Sheet Ob Arr Cut

variable {W : Coh} {A Y : W.C.Ob}


open OAI.NumberTheory.HeckeWeil.AR (len)

/-- Tensoring a rational map by an integral map costs at most
the original pole times the *image* rank of the integral map. -/
lemma pole_mul_integral [W.Strict] {f g : W.G.Arr}
    (hf : W.Rational A A f) (hg : W.Integral Y Y g) :
    W.pole (A * Y) (A * Y) (f * g) ≤ W.pole A A f * len g.im := by
  have tf := hf.on
  have tg := hg.on
  let i := (W.η.ob Y).incl g.im
  have hx := hg.rational.reg_im
  have hi : W.Integral (W.pre Y g.im) Y i := hx.integral_incl
  have eq : i ⊚ g.into i = g := comp_into (mono_incl ..) (by wt)
    (im_incl (by wt)).ge
  have ho : W.Integral Y (W.pre Y g.im) (g.into i) :=
    (hx.integral_incl_comp (by wt)).mp (eq.symm ▸ hg)
  have h := (hf.mul hi.rational).pole_precomp_le ((W.integral_id hf.left).mul ho)
  rwₒ [← comp_mul_comp, comp_id, eq] at h
  apply (h.trans (hf.pole_mul hi.rational)).trans_eq
  rw [hx.r_pre, hi.pole_zero, mul_zero, zero_add]

lemma len_add {p q : Y.End} (hp : p * p = p) (hq : q * q = q)
    (hpq : p * q = 0) (hqp : q * p = 0) :
    len (W.η.arr (p + q).arr).im =
      len (W.η.arr p.arr).im + len (W.η.arr q.arr).im := by
  have idem {r : Y.End} (hr : r * r = r) :
      (W.η.arr r.arr).Proj (W.η.ob Y) := by
    refine ⟨by wt, ?_⟩
    rwₒ [← Map.arr_compT, ← Hom.arr_mul, hr]
  have orth {r s : Y.End} (hrs : r * s = 0) :
      (W.η.arr s.arr).im ≤ (W.η.arr r.arr).ker := by
    rwₒ [← comp_eq_zero_iff, ← Map.arr_compT, ← Hom.arr_mul,
      hrs, Hom.arr_zero, Map.arr_zeroT]
    congr 1 <;> wt
  rwₒ [Hom.arr_add, Map.arr_addT,
    ((idem hp).on_im.add (idem hq).on_im (orth hpq) (orth hqp)).im,
    len_sup ((idem hp).disjoint.mono_right (orth hpq))]

lemma comap_eq {C : Sheet} {f g p : C.Arr} {x : C.Cut}
    (hf : f.tgt = p.src) (hg : g.tgt = p.src) (hx : p.ker ≤ x)
    (e : p ⊚ f = p ⊚ g) :
    f.comap x = g.comap x := by
  have h {a : C.Arr} (ha : a.tgt = p.src) :
      (p ⊚ a).comap (p.map x) = a.comap x := by
    rw [comap_comp ha, comap_map,
      sup_eq_right.mpr (le_inf hx p.ker_le_full),
      comap_inf, comap_full ha, inf_eq_left.mpr (comap_le_full ..)]
  rw [← h hf, ← h hg, e]

public theorem service : SpectralSwitch := by
  constructor
  intro W _ ι _ A Y ha hd hn k hp c cost n d comm ord
  let r (i) := (W.η.ob A).proj (k i)
  let P (p : Y.End) := ∃ f, W.Rational (A * Y) (A * Y) f ∧
    W.pole (A * Y) (A * Y) f ≤ 2 * n * c * len (W.η.arr p.arr).im ∧
    ∀ i, r i * (W.η.ob Y).id ⊚ f = r i * W.η.arr (d i * p).arr
  suffices ok : P 1 by
    obtain ⟨f, hf, cf, ef⟩ := ok
    rw [Hom.arr_one, Map.arr_idT, im_id] at cf
    refine ⟨f, hf, cf, fun i x hx => ?_⟩
    have tf := hf.on
    apply comap_eq (p := r i * (W.η.ob Y).id) (by wt) (by wt)
    · unfold r
      rwa [ker_mul_id, ker_proj (hp.mem i).2]
    · rwₒ [ef, mul_one, ← comp_mul_comp, comp_id, id_comp]
  apply simultaneous (K := KB) n d comm ord P
  · rintro p q h1 h2 h3 h4 ⟨f,hf,cf,ef⟩ ⟨g,hg,cg,eg⟩
    refine ⟨_, hf.add hg, ?_, ?_⟩
    · rw [len_add h1 h2 h3 h4, mul_add]
      exact (hf.pole_add hg).trans (add_le_add cf cg)
    intro i
    have tf := hf.on
    have tg := hg.on
    rwₒ [comp_add, ef, eg, mul_add, Hom.arr_add, Map.arr_addT, mul_add_arr]
  · intro p _ z hz ez
    obtain ⟨f, hf, cf, ef⟩ := scalar hp ha hd cost n z hz
    have hg := W.integral hn.bundle hn.bundle p.on rfl
    refine ⟨_, hf.mul hg.rational, (pole_mul_integral hf hg).trans
      (mul_le_mul_of_nonneg_right cf (Cut.len_nonneg _)), ?_⟩
    intro i
    have tf := hf.on
    unfold r
    rwₒ [← comp_mul_comp, ef, id_comp, ez, Hom.arr_smul, Map.arr_smulT,
      smul_mul_arr, mul_smul_arr]

end OAI.NumberTheory.BSD.RADCOM.Switch
end
