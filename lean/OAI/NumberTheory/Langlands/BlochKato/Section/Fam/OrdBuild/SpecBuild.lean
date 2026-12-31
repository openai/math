module

public import OAI.NumberTheory.Langlands.BlochKato.Section.Fam.OrdinaryAPI

/-!
# Specialization in ordinary windows
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.Section

namespace Fam.OrdBuild

variable {D : DivSys} {F : Fam D}
variable {d : D} {o : F.Model} {H : F.Model → ℝ}

theorem spec_top {M N : F.Model} (h : M ≤ N) : M.spec N ⊤ = N :=
  le_antisymm (Model.spec_le h) ((Model.le_def ..).mpr
    (by simpa using (Model.inf_rep_le_spec (M := M) (N := N) (x := ⊤))))

variable [F.Sound] [BasicAPI]

theorem spec_twist (M N : F.Model) (x d) :
    twist d (M.spec N x) = (twist d M).spec (twist d N) x := by
  apply Model.ext
  rw [← F.basic.turn_model, Model.val_spec, ← F.basic.turn_zero,
    ← F.basic.turn_add, add_zero, F.basic.turn_sup, F.basic.turn_inf,
    F.basic.turn_rep, F.basic.turn_model, F.basic.turn_model, Model.val_spec]

section Axis

variable [AxisAPI]

omit [BasicAPI] in
theorem charges_spec (M N : F.Model) (i x) :
    (M.spec N x).charges i - M.charges i =
      (F.beta i (N.val ⊓ F.rep x) M.val).toReal := by
  rw [F.ax.charges_sub (M.le_spec ..), Model.val_spec,
    (F.beta i).congr_left (F.beta_bd ..) ((F.beta i).zero (F.le_bd _)),
    sup_comm, Gap.sup]

theorem spec_charges {x} (hx : F.Actual x) (M : F.Model) {d} (hd : 0 ≤ d) (i) :
    (M.spec (twist d M) x).charges i = M.charges i + D.deg d i * rk x := by
  rw [← sub_eq_iff_eq_add', charges_spec, F.basic.beta_spec i hd M hx,
    ENNReal.toReal_ofReal (mul_nonneg (D.deg_nonneg hd i) (rk_nonneg _))]

theorem isHeight (hd : 0 ≤ d) (o : F.Model) {i} (h : 0 < D.deg d i) :
    F.IsHeight d o (F.axisHeight d o i) where
  nonneg := hd
  origin := by simp [axisHeight]
  mono _ _ e := div_le_div_of_nonneg_right (sub_le_sub_right (F.ax.charges_mono e i) _) h.le
  mod_add {M N} _ _ := by
    have e := congrFun (F.ax.charges_modular M N) i
    simp only [Pi.add_apply] at e
    unfold axisHeight
    rw [← add_div, ← add_div]
    congr 1
    linarith
  spec _ _ ht _ hx := by
    rw [axisHeight, spec_charges hx _ (smul_nonneg ht hd), axisHeight,
      map_smul, Pi.smul_apply, smul_eq_mul]
    field_simp
    ring

end Axis

/-- The validity proof with an arbitrary visibility predicate, to share
between global and localized heights. -/
private theorem build (S : F.Model → Prop)
    (hd : 0 ≤ d) (ho : H o = 0)
    (closed : ({ F.ordinary d o H with Sees := S }).Closed)
    (seen : ∀ M, S M → ∀ t : ℝ, S (twist (t • d) M))
    (mono : ∀ {M N}, S M → S N → M ≤ N → H M ≤ H N)
    (modl : ∀ {M N}, S M → S N → H (M ⊔ N) + H (M ⊓ N) = H M + H N)
    (spec : ∀ {M}, S M → ∀ {t : ℝ}, 0 ≤ t → ∀ {x}, F.Actual x →
      H (M.spec (twist (t • d) M) x) = H M + t * rk x)
    (bounds : ∀ M, S M → ∃ a b : ℝ,
      H (twist (a • d) o) = H (twist (a • d) o ⊓ M) ∧ H M = H (M ⊓ twist (b • d) o)) :
    ({ F.ordinary d o H with Sees := S }).Valid := by
  let R := { F.ordinary d o H with Sees := S }
  change R.Valid
  have orig : S o := by simpa using
    (show S (twist ((0:ℝ) • d) o) from closed.sees_base 0)
  have pos {M} (h : S M) {t : ℝ} (ht : 0 ≤ t) : H (twist (t • d) M) = H M + t := by
    simpa [spec_top (twist_ge (smul_nonneg ht hd) M), F.basic.rk_top] using spec h ht F.actual_top

  have base (a : ℝ) : H (twist (a • d) o) = a := by
    rcases le_total 0 a with ha|ha
    · rw [pos orig ha, ho, zero_add]
    · have e := pos (seen _ orig a) (neg_nonneg.mpr ha)
      rw [neg_smul, twist_neg, ho] at e
      linarith
  have strip {a b : ℝ} (h : a ≤ b) {x} (hx : F.Actual x) :
      H (R.strip a b x) = a + (b-a) * rk x := by
    have e := spec (seen _ orig a) (sub_nonneg.mpr h) hx
    rw [base, ← twist_add, ← add_smul, sub_add_cancel] at e
    exact e
  have same {x y} (e : x = y) : R.Same x y := by simp [Scope.Same, Scope.gapAt, e]
  refine { toClosed := closed
           height_mono := mono
           height_mod := modl
           height_base := base
           slide_ge := ?_
           slide_gap := ?_
           slide_slide := ?_
           slide_base := ?_
           height_strip := strip
           strip_gap := ?_
           strip_clip := ?_
           slide_strip := ?_
           rk_top := F.basic.rk_top
           dense := ?_
           bounded := ?_
           slide_onto := ?_ }
  · intro M _ t ht
    rw [Scope.gapAt, inf_eq_left.mpr, sub_self]
    exact twist_ge (smul_nonneg ht hd) M
  · intro M N h k t ht
    change H (twist _ _) - H (twist _ _ ⊓ twist _ _) = H M - H (M ⊓ N)
    rw [← OrderIso.map_inf, pos h ht, pos (closed.sees_inf h k) ht, add_sub_add_right_eq_sub]

  · intros
    exact same (by simp [R, ← twist_add, add_smul, add_comm])
  · intros
    exact same (by simp [R, ← twist_add, add_smul, add_comm])
  · rintro a b h x y (hx : F.Actual x) (hy : F.Actual y)
    have k : H (R.strip a b (x ⊓ y)) ≤ H (R.strip a b x ⊓ R.strip a b y) :=
      mono (closed.sees_strip h (hx.inf hy))
        (closed.sees_inf (closed.sees_strip h hx) (closed.sees_strip h hy))
        (le_inf (Model.spec_mono le_rfl le_rfl inf_le_left) (Model.spec_mono le_rfl le_rfl inf_le_right))
    refine (sub_le_sub_left k (H (R.strip a b x))).trans ?_
    rw [strip h hx, strip h (hx.inf hy), gap]
    exact le_of_eq (by ring)
  · intro a b u v h k j x _
    have m {a b : ℝ} (h : a ≤ b) : twist (a • d) o ≤ twist (b • d) o :=
      twist_mono (smul_le_smul_of_nonneg_right h hd) o
    exact same (Model.spec_clip (m h) (m k) (m j))
  · intros
    exact same (by simp [R, spec_twist, ← twist_add, add_smul, add_comm])
  · rw [← metric_eq_ranked]
    exact F.dense_gen.mono (Set.range_subset_iff.mpr F.actual_gen)
  · intro M h
    obtain ⟨a,b,h,k⟩ := bounds M h
    exact ⟨a,b,sub_eq_zero.mpr h,sub_eq_zero.mpr k⟩
  · intro M h t _
    exact ⟨_, seen _ h (-t), same (by simp [R])⟩

theorem valid_total (h : F.IsGlobalHeight d o H) : (F.totalScope d o H).Valid := by
  refine build (fun _ => True) h.nonneg h.origin ?_ (by intros; trivial)
    (fun _ _ k => h.mono k) (fun _ _ => h.mod_add ..) (fun _ => h.spec _) ?_
  · constructor <;> intros <;> trivial
  · intro M _
    obtain ⟨a,ha⟩ := h.lower M
    obtain ⟨b,hb⟩ := h.upper M
    exact ⟨a,b,ha,hb⟩

theorem valid (h : F.IsHeight d o H) : (F.ordinary d o H).Valid := by
  have seen (M) (k : Near d o M) (t : ℝ) := k.trans (.step h.nonneg t _)
  have base (t : ℝ) := Near.step h.nonneg t o
  refine build (Near d o) h.nonneg h.origin ?_ seen h.mono h.mod_add h.spec ?_
  · change (F.ordinary d o H).Closed
    constructor
    · simpa using fun {M N} (i : Near d o M) (j : Near d o N) => i.inf j h.nonneg
    · simpa using fun {M N} (i : Near d o M) (j : Near d o N) => i.sup j h.nonneg
    · exact base
    · exact fun k _ _ => seen _ k _
    · intro a b k x _
      exact ⟨(base a).1.trans (.of_le (Model.le_spec ..)), (LeOff.of_le (Model.spec_le
        (twist_mono (smul_le_smul_of_nonneg_right k h.nonneg) o))).trans (base b).2⟩
  · intro M k
    obtain ⟨a,_,u,v⟩ := k.bound h.nonneg
    exact ⟨-a,a, by rw [neg_smul, inf_eq_left.mpr (le_twist_iff.mp u)], by rw [inf_eq_left.mpr v]⟩

end Fam.OrdBuild

end OAI.NumberTheory.Langlands.BlochKato.Section
