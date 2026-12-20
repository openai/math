module

public import OAI.NumberTheory.BSD.C06.Poly.Extend
public import OAI.NumberTheory.BSD.C12.QBasis

set_option autoImplicit false

noncomputable section
namespace OAI.NumberTheory.BSD.EP
public section

open scoped Quaternion

/-- A test with prescribed colors, label, and admissibility. -/
structure Test.Is (t : Test) (K : Set Color) (b : Scope) (c d : Color) (q : ℍ) : Prop where
  ok : OK K b {t}
  src : t.a.color = c
  dst : t.b.color = d
  label : (t.q : ℍ) = q

class TestAPI : Prop where
  readsOn {τ K b s P} (h : IsXP τ K b s P) (W : Width) :
    ReadsOn b s (fun t => P {t}) W (H s P W)
  H_e_in {τ K b s P} (h : IsXP τ K b s P) {c x y W}
    (hx : RealRowIn s c x) (hy : RealRowIn s c y) (hW : FMat.In W s) :
    -2 * (H s P W x.toQ y.toQ).re = (e x y • P ∅) W

  H_path {τ K b s P} (h : IsXP τ K b s P) {t v : Test} {x y W}
    (ht : OK K b {t}) (hv : OK K b {v})
    (hd : Disjoint t.scope v.scope) (hc : t.b.color = v.a.color)
    (hx : RealRowIn s t.a.color x) (hy : RealRowIn s v.b.color y) (hW : FMat.In W s) :
    -2 * ((v.q : ℍ) * (t.q : ℍ) * H s P W x.toQ y.toQ).re =
      ((e x t.a.row * e t.b.row v.a.row * e v.b.row y) • P {t, v}) W
  contraction {τ K b s P} (h : IsXP τ K b s P) {c d x x' y y' W}
    (hx : RealRowIn s c x) (hx' : RealRowIn s c x')
    (hy : RealRowIn s d y) (hy' : RealRowIn s d y') (hW : FMat.In W s)
    {t v : Fin 4 → Test}
    (ht : ∀ i, (t i).Is K b c d (qb i)) (hv : ∀ i, (v i).Is K b c d (qb i))
    (hd : ∀ i, Disjoint (t i).scope (v i).scope) :
    ((e x x' * e y y') • P ∅) W =
      -1 / 2 * ∑ i, (((t i).op x y * (v i).op x' y') • P {t i, v i}) W

namespace IsXP
export TestAPI (readsOn H_e_in H_path contraction)
end IsXP

variable {s b b' : Scope} {K : Set Color} {t : Test}
  {c d : Color} {q : ℍ} {x y : MarkRow}

lemma Colors.mem (h : Colors K s) (hx : RealRowIn s c x) (h0 : x ≠ 0) : c ∈ K := by
  obtain ⟨i, hi⟩ : x.support.Nonempty := by
    exact Finset.nonempty_iff_ne_empty.mpr (by simpa)
  have hn := Finsupp.mem_support_iff.mp hi
  have hc : i.color = c := by_contra fun hn' => hn (hx.1.cross hn')
  rw [← hc]
  apply h (hx.2 hi)
  cases hd : i.div
  · exact (hn (hx.1.divided hd)).elim
  · rfl

lemma fresh_is (hc : c ∈ K) (hd : d ∈ K) (b : Scope) (q : UQuat) :
    ∃ t : Test, t.Is K b c d q := by
  obtain ⟨t, ht, ha, hb, rfl⟩ := fresh c d q b
  exact ⟨t, ok_singleton.mpr ⟨ht, by rw [colors_test, ha, hb]; exact ⟨hc, hd⟩⟩,
         ha, hb, rfl⟩

lemma fresh_qb (hc : c ∈ K) (hd : d ∈ K) (b : Scope) (i : Fin 4) :
    ∃ t : Test, t.Is K b c d (qb i) :=
  fresh_is hc hd b (.mk _ (qb.norm_eq_one i))

lemma OK.disj_test (h : OK K b {t}) : Disjoint b t.scope :=
  (ok_singleton.mp h).1

lemma Test.Is.weaken (h : t.Is K b c d q) (hb : b' ⊆ b) : t.Is K b' c d q :=
  { h with ok := h.ok.weaken hb }

/-- Compare readings using fresh tests of any label. -/
lemma ext_test (hc : c ∈ K) (hd : d ∈ K) (b : Scope) {p r : ℍ}
    (h : ∀ (t : Test), OK K b {t} → t.a.color = c → t.b.color = d →
      -2 * ((t.q : ℍ) * p).re = -2 * ((t.q : ℍ) * r).re) : p = r := by
  apply qb_re_ext
  intro i
  obtain ⟨t, ht⟩ := fresh_qb hc hd b i
  rw [← ht.label]
  exact mul_left_cancel₀ (by norm_num) (h t ht.ok ht.src ht.dst)

variable {τ P : Family} {U V W : Width} [TestAPI]

lemma IsXP.reads (h : IsXP τ K b s P) (W : Width) :
    Reads s (fun t => P {t}) W (H s P W) :=
  ⟨_, h.readsOn W⟩

lemma IsXP.H_supp (h : IsXP τ K b s P) (W : Width) :
    (H s P W).On (s.filter fun i => i.div = true) :=
  (h.readsOn W).supp

lemma IsXP.H_on (h : IsXP τ K b s P) (W : Width) :
    (H s P W).On s :=
  fun _ hi => h.H_supp W (fun hi' => hi (Finset.mem_filter.mp hi').1)

lemma IsXP.H_spec_disj (h : IsXP τ K b s P)
    (dt : Disjoint b t.scope)
    (hx : RealRowIn s t.a.color x) (hy : RealRowIn s t.b.color y)
    (hW : W.In s) :
    -2 * ((t.q : ℍ) * H s P W x.toQ y.toQ).re = (t.op x y • P {t}) W := by
  rw [(h.readsOn W).spec t dt hx hy, hW.restrict_eq]

lemma IsXP.H_spec (h : IsXP τ K b s P)
    (ht : OK K b {t})
    (hx : RealRowIn s t.a.color x) (hy : RealRowIn s t.b.color y)
    (hW : W.In s) :
    -2 * ((t.q : ℍ) * H s P W x.toQ y.toQ).re = (t.op x y • P {t}) W :=
  h.H_spec_disj ht.disj_test hx hy hW

lemma IsXP.H_spec_add_diag (h : IsXP τ K b s P)
    (ht : OK K b {t})
    (hx : RealRowIn s t.a.color x) (hy : RealRowIn s t.b.color y)
    (hW : W.In s) (r z : ℝ) :
    -2 * ((t.q : ℍ) * H s P W x.toQ y.toQ).re =
      (t.op x y • P {t}) (W + t.diag r z) := by
  rw [h.H_spec ht hx hy hW, t.op_apply_add_diag hx.1 hy.1]

lemma IsXP.H_spec_is (h : IsXP τ K b s P)
    (ht : t.Is K b c d q)
    (hx : RealRowIn s c x) (hy : RealRowIn s d y)
    (hW : W.In s) :
    -2 * (q * H s P W x.toQ y.toQ).re = (t.op x y • P {t}) W := by
  rcases ht with ⟨ht, rfl, rfl, rfl⟩
  exact h.H_spec ht hx hy hW

/-- Identify `H` by singleton evaluations. -/
lemma IsXP.H_ext (h : IsXP τ K b s P) {g : QPair}
    (supp : g.On (s.filter fun i => i.div = true))
    (spec : ∀ (t : Test), OK K b {t} → ∀ ⦃x y : MarkRow⦄,
      RealRowIn s t.a.color x → RealRowIn s t.b.color y →
      -2 * ((t.q : ℍ) * g x.toQ y.toQ).re = (t.op x y • P {t}) (W.restrict s s)) :
    H s P W = g := by
  ext1 i j
  by_cases hi : i ∈ (s.filter fun i => i.div = true)
  · by_cases hj : j ∈ (s.filter fun j => j.div = true)
    · obtain ⟨hi, di⟩ := Finset.mem_filter.mp hi
      obtain ⟨hj, dj⟩ := Finset.mem_filter.mp hj
      unfold QPair.entry
      rw [← i.toQ_row, ← j.toQ_row]
      apply ext_test (h.colors hi di) (h.colors hj dj) b
      intro t ht ha hb
      have hx := RealRowIn.axis hi ha.symm di
      have hy := RealRowIn.axis hj hb.symm dj
      rw [spec t ht hx hy, (h.readsOn W).spec t ht.disj_test hx hy]
    · unfold QPair.entry
      apply star_injective
      rw [QPair.herm, QPair.herm]
      exact (h.H_supp W hj i).trans (supp hj i).symm
  · rw [supp hi, h.H_supp W hi]

lemma IsXP.H_restrict (h : IsXP τ K b s P) (W : Width) :
    H s P (W.restrict s s) = H s P W := by
  symm
  exact h.H_ext (h.H_supp _) fun _ ht _ _ hx hy => h.H_spec ht hx hy .restrict

lemma IsXP.H_project (h : IsXP τ K b s P) (W : Width) :
    H s P (projectWidth W) = H s P W := by
  apply h.H_ext (h.H_supp _)
  intro t ht x y hx hy
  rw [(h.readsOn W).spec t ht.disj_test hx hy, ← cut_apply, ← cut_apply, Poly.project]

lemma IsXP.H_e (h : IsXP τ K b s P)
    (hx : RealRowIn s c x) (hy : RealRowIn s c y) (W : Width) :
    -2 * (H s P W x.toQ y.toQ).re = (e x y • P ∅) W := by
  rw [← h.H_restrict W, h.H_e_in hx hy .restrict, h.on_empty.op _ W]

lemma IsXP.H_diag (h : IsXP τ K b s P)
    (hx : RealRowIn s c x) (W : Width) :
    (H s P W).diag x.toQ = (u x • P ∅) W := by
  apply mul_left_cancel₀ (show (-2 : ℝ) ≠ 0 by norm_num)
  rw [QPair.diag, h.H_e hx hx, e_self, mul_smul, neg_smul, two_smul, Poly.neg_apply,
    Poly.add_apply, neg_mul, two_mul]

lemma IsXP.H_self (h : IsXP τ K b s P)
    (hx : RealRowIn s c x) (W : Width) :
    H s P W x.toQ x.toQ = ((u x • P ∅) W : ℍ) := by
  rw [QPair.self_eq_diag, h.H_diag hx]

lemma IsXP.H_self_axis (h : IsXP τ K b s P)
    {i : Axis} (hi : i ∈ s) (di : i.div = true) (W : Width) :
    H s P W i.qrow i.qrow = ((u i.row • P ∅) W : ℍ) := by
  rw [← i.toQ_row, h.H_self (.axis hi rfl di)]

lemma IsXP.H_congr {τ' P' : Family}
    (h : IsXP τ K b s P) (h' : IsXP τ' K b s P')
    (eq : ∀ (t : Test), OK K b {t} → P {t} = P' {t}) :
    H s P = H s P' := by
  funext W
  apply h.H_ext (h'.H_supp _)
  intro t ht x y hx hy
  rw [eq t ht, (h'.readsOn W).spec t ht.disj_test hx hy]

lemma IsXP.H_shift (h : IsXP τ K b s P) (hv : V.In s) (W : Width) :
    H s (shift V • P) W = H s P (V + W) := by
  apply (h.op (.shift hv)).H_ext (h.H_supp _)
  intro t ht x y hx hy
  rw [(h.readsOn _).spec t ht.disj_test hx hy, Pi.smul_apply, smul_comm, shift_apply]
  have e : (V + W).restrict s s = V.restrict s s + W.restrict s s := by
    ext i j : 1
    simp only [FMat.restrict_apply, FMat.add_apply]
    split <;> simp
  rw [e, hv.restrict_eq]

lemma IsXP.H_affine (h : IsXP τ K b s P) (hx : SqRow x) (hs : x.support ⊆ s)
    (W : Width) (r : ℝ) :
    H s P (W + r • FMat.outer x) = H s P W + r • H s (u x • P) W := by
  have hv : (r • FMat.outer x).In s := .smul (.outer hs) _
  rw [add_comm, ← h.H_shift hv, shift_smul_outer hx, add_smul, one_smul,
    smul_assoc, H_add, H_smul]

omit [TestAPI] in
private lemma rad_of_entries {g : QPair} (hg : g.On s) {v : QRow}
    (he : ∀ j ∈ s, g v j.qrow = 0) (z : QRow) : g v z = 0 := by
  rw [← QRow.sum_support z, g.sum_right]
  apply Finset.sum_eq_zero
  intro j _
  have h : g v j.qrow = 0 := by
    by_cases hj : j ∈ s
    · exact he j hj
    · rw [← g.herm, ← QRow.sum_support v, g.sum_right]
      rw [Finset.sum_eq_zero, star_zero]
      intro i _
      rw [g.smul_right, ← QPair.entry, hg hj, zero_mul]
  rw [g.smul_right, h, zero_mul]

lemma IsXP.H_u_rad (h : IsXP τ K b s P)
    (hx : RealRowIn s c x) (W : Width) (z : QRow) :
    H s (u x • P) W x.toQ z = 0 := by
  by_cases h0 : x = 0
  · rw [h0, MarkRow.toQ_zero, QPair.zero_left]
  have k := h.op (.u hx.2)
  apply rad_of_entries (k.H_supp W) _ z
  intro j hj
  obtain ⟨hj, dj⟩ := Finset.mem_filter.mp hj
  rw [← j.toQ_row]
  apply ext_test (h.colors.mem hx h0) (h.colors hj dj) b
  rintro t ht rfl hb
  rw [(k.readsOn W).spec t ht.disj_test hx (.axis hj hb.symm dj),
    Pi.smul_apply, ← mul_smul, mul_comm _ (u x), Test.op, ← mul_assoc,
    u_mul_e hx.1 t.real_a, zero_mul, zero_smul, Poly.zero_apply]
  rw [mul_zero, Quaternion.re_zero, mul_zero]

lemma IsXP.H_add_sq (h : IsXP τ K b s P)
    (hx : RealRowIn s c x) (W : Width) (r : ℝ) (z : QRow) :
    H s P (W + r • FMat.outer x) x.toQ z = H s P W x.toQ z := by
  rw [h.H_affine hx.1.sqRow hx.2, QPair.add_apply, QPair.smul_apply,
    h.H_u_rad hx, smul_zero, add_zero]

end
end OAI.NumberTheory.BSD.EP
