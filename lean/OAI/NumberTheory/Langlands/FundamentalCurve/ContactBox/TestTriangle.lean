module

public import OAI.NumberTheory.Langlands.FundamentalCurve.ContactBox.Glimmer
import OAI.NumberTheory.Langlands.Profile.Continuous

/-!
# Triangle comparison

Instead of iterated limits of tests we add an auxiliary chip and use rank
proportionality across intersection with its probe. We can test `x` in the
meet of product kernels by choosing a sufficiently thin probe *after*
taking all limits of the given tests. The modular staircase transfers a
probe through intermediate packets. It shows probe overlap with the join
of `x` and target kernel can't be too big; but target alone saturates the
overlap bound on a wide enough rectangle.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.ContactBox

open Set Function _root_.MeasureTheory Filter TimeGroup _root_.Topology
open Street

variable {K : Type} [Group K] [TopologicalSpace K] [MeasurableSpace K]
    [BorelSpace K] [IsTopologicalGroup K]

namespace Light

section
omit [BorelSpace K] [IsTopologicalGroup K]

omit [Group K] in
lemma tsupport_nsmul (F : Light K) (n : ℕ) : tsupport (n • F) ⊆ tsupport F :=
  closure_mono fun z hz he => hz (by rw [nsmul_apply,he,mul_zero])

def Corner (P Q R : Light K) : Prop :=
  ∀ a ∈ tsupport P, ∀ b ∈ tsupport Q,
    P a < R (a*b) ∧ Q b < scale a * R (a*b)

variable {P Q R F : Light K}

omit [Group K] in
lemma Under.le (h : P.Under Q) : P ≤ Q := by
  rw [le_iff]
  intro z
  by_cases hz : P z = 0
  · rw [hz]; exact Q.nonneg z
  exact (h z (subset_closure hz)).le

omit [Group K] in
lemma Under.nsmul (h : P.Under Q) (n : ℕ) : (n • P).Under (n • Q) := by
  cases n with
  | zero =>
    intro z hz
    rw [zero_smul] at hz
    change z ∈ tsupport (0 : TimeGroup K → ℝ) at hz
    simp at hz
  | succ n =>
    intro z hz
    simp only [nsmul_apply]
    exact mul_lt_mul_of_pos_left (h z (tsupport_nsmul _ _ hz)) (by positivity)

lemma Corner.clears (h : P.Corner Q R) {n : ℕ} (hf : (n+1) • R ≤ F)
    {l} (hl : l < n) :
    ((l+1) • P).Clears F ((n-l) • Q) := by
  intro a ha b hb
  obtain ⟨ha',hb'⟩ := h a (tsupport_nsmul _ _ ha) b (tsupport_nsmul _ _ hb)
  rw [le_iff] at hf
  refine lt_of_lt_of_le ?_ (hf _)
  rw [nsmul_apply,nsmul_apply,nsmul_apply,mul_div_assoc,show n+1=(l+1)+(n-l) by omega,
      Nat.cast_add (l+1) _,add_mul]
  exact add_lt_add
    (mul_lt_mul_of_pos_left ha' (by positivity))
    (mul_lt_mul_of_pos_left ((div_lt_iff₀' (scale_pos _)).mpr hb')
      (by exact_mod_cast Nat.sub_pos_of_lt hl))

end
variable [T2Space K] [CompactSpace K] {P Q R : Light K}
lemma Corner.more (h : P.Corner Q R) : ∃ C, P.Under C ∧ C.Corner Q R := by
  have o : IsOpen {p : ℝ × TimeGroup K | ∀ b ∈ tsupport Q,
      P p.2 + p.1 < R (p.2*b) ∧ Q b < scale p.2 * R (p.2*b)} := by
    apply isOpen_iff_mem_nhds.mpr; intro x hx
    refine tube Q.compact (p := fun (p : ℝ × TimeGroup K) b =>
        P p.2 + p.1 < R (p.2*b) ∧ Q b < scale p.2 * R (p.2*b)) (x := x) ?_ hx
    rw [ofPred_and]
    exact (isOpen_lt (by fun_prop) (by fun_prop)).inter
      (isOpen_lt (by fun_prop) (by fun_prop))
  obtain ⟨u,v,hu,hv,hu',hv',e⟩ :=
    generalized_tube_lemma (isCompact_singleton (x := (0:ℝ))) P.compact o (by
      rintro ⟨t,a⟩ ⟨rfl,ha⟩ b hb
      simpa using h a ha b hb)
  obtain ⟨d,hd,hd'⟩ := (eventually_mem_nhdsWithin.and
    (mem_nhdsWithin_of_mem_nhds (hu.mem_nhds (hu' rfl)) :
      ∀ᶠ t in 𝓝[>] (0:ℝ), t ∈ u)).exists
  have dpos : 0 < d := hd
  obtain ⟨B,b,s,n,c⟩ := Profile.exists_bump P.compact hv hv' (NNReal.mk d dpos.le)
  refine ⟨P+⟨B,b⟩,?_,?_⟩
  · intro z hz; change P z < P z + B z; rw [c z hz]
    exact lt_add_of_pos_right _ dpos
  · intro a ha q hq
    have av : a ∈ v := (tsupport_add P B ha).elim (fun z => hv' z) (fun z => s z)
    have both := e (mk_mem_prod hd' av) q hq
    exact ⟨lt_of_le_of_lt (add_le_add le_rfl (n a)) both.1,both.2⟩

end Light

variable [T2Space K] [CompactSpace K] [SecondCountableTopology K]

omit [SecondCountableTopology K] in
lemma Light.Under.clears {P F : Light K} (h : P.Under F) :
    ∀ᶠ A in dim K, (A.val.right 1).Clears F P :=
  F.ray.clears (by simpa)

variable {S : Site K} {I : Type} [Fintype I]

def Illuminated (L : Lab S I) :=
  ∀ w v, 0 < v → Nonempty (Torch L w v)

namespace Lab

variable {i j k : I} {P Q R : Light K} {L : Lab S I} {n : ℕ}

lemma corner_bound (hL : Illuminated L)
    (hp : i = j → P.Away) (hq : j = k → Q.Away) (hr : i = k → R.Away)
    (h : P.Corner Q R) {w : Shape I} {x : (L.B.b w).L}
    (hx : ∀ l, l ≤ n → x ≤ (L.test i j (l • P) * L.test j k ((n-l) • Q)).ker w) :
    rk (x ⊔ (L.test i k ((n+1) • R)).ker w) ≤
      w.vol / w i * S.cost i k ((n+1) • R) := by
  apply (div_le_iff₀' (div_pos w.vol_pos (w.pos i))).mp
  apply le_of_forall_gt_imp_ge_of_dense
  intro t ht
  have hr' : i = k → ((n+1) • R).Away := fun e => (hr e).nsmul _
  obtain ⟨F,hf,rf,s⟩ := S.exists_more _ hr' ht
  obtain ⟨B,b,c⟩ := h.more
  have Qry := F.ray.query_eventually S (i := i) (j := k) (by simpa)
    (t := t) (by simpa)
  have d : ∀ᶠ A in dim K, i = k → Disjoint (tsupport (A.val.right 1)) (tsupport F) := by
    by_cases he : i = k
    · simpa [he,Light.ray] using F.ray.disjoint (by simpa using hf he)
    · simp [he]
  have C : ∀ᶠ A in dim K, ∀ l : Fin (n+1), (A.val.right 1).Clears
      (l.val • B) (l.val • P) :=
    eventually_all.mpr fun l => (b.nsmul l.val).clears
  obtain ⟨A,q,d',a,cr⟩ := (Qry.and (d.and (C.and rf.clears))).exists
  obtain ⟨v,vA,vB,vp⟩ := (show ∃ v : ℝ, (A.val.right 1).mass + F.mass ≤ v ∧
      (n • B).mass ≤ v ∧ 0 < v from
    ((eventually_ge_atTop _).and ((eventually_ge_atTop _).and (eventually_gt_atTop _))).exists)
  obtain ⟨T⟩ := hL w v vp
  refine le_trans ((div_le_iff₀' (div_pos w.vol_pos (w.pos i))).mpr ?_) q
  refine T.query_bound hp hq hr' ?_ vA d' cr (fun l => l • B) ?_ (zero_smul ..) vB
    (fun l hl => a ⟨l,by omega⟩) (fun l hl => c.clears rf.le hl) hx
  · rw [show A.val.right 1 = A.val by ext; simp]
    exact A.pos
  · intro m n le z
    change (m • B) z ≤ (n • B) z
    rw [Light.nsmul_apply,Light.nsmul_apply]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast le) (B.nonneg _)

lemma corner_test (hL : Illuminated L)
    (hp : i = j → P.Away) (hq : j = k → Q.Away) (hr : i = k → R.Away)
    (h : P.Corner Q R) (w : Shape I) :
    (⨅ l : Fin (n+1),
      (L.test i j P ^ l.val * L.test j k Q ^ (n-l.val)).ker w) ≤
    (L.test i k R ^ (n+1)).ker w := by
  let x : L.B.Mark := Finset.univ.inf fun l : Fin (n+1) =>
    (L.test i j P ^ l.val * L.test j k Q ^ (n-l.val)).kerMark
  suffices x ≤ (L.test i k R ^ (n+1)).kerMark by
    simpa [x,Finset.inf_eq_iInf] using this w
  rw [← L.test_nsmul hr]
  have hx (l : ℕ) (hl : l ≤ n) :
      x ≤ (L.test i j (l • P) * L.test j k ((n-l) • Q)).kerMark := by
    refine le_trans (Finset.inf_le (Finset.mem_univ (⟨l,by omega⟩ : Fin (n+1))))
      (Action.ker_mul (L.test_nsmul hp l).ge (L.test_nsmul hq _).ge
        ((L.tests_commute ..).pow_left _) (L.tests_commute ..))
  refine Mark.le_eventually _ _ i fun w => ?_
  filter_upwards [L.test_eventually ((n+1) • R)
    (fun a : i = k => (hr a).nsmul _) w] with s e hs
  apply sup_eq_right.mp
  apply Eq.symm
  apply eq_of_le_of_rk_ge le_sup_right
  exact (corner_bound hL hp hq hr h (fun l hl => hx l hl _)).trans (e hs).ge

end Lab

end OAI.NumberTheory.Langlands.FundamentalCurve.ContactBox
