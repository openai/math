module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Oscillator.Process
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Literal.Helpers
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Oscillator.Endpoint

/-! Cap monotonicity, damping and unit gates. -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Oscillator

open OC Literal Filter

variable {p : ℕ} [Fact p.Prime] {s : Scale} {N L : Type} {D : ProbeData.{1}}

namespace Gate

@[simp] lemma legal_one (t : ℝ) (M : Osc p L) : (one (s := s) t).Legal M :=
  ⟨fun x ↦ Empty.elim x, fun x ↦ Empty.elim x, rfl,
    .of_forall fun _ _ _ _ _ ↦ Osc.here_one,
    (tame_const 1).mono (.of_forall fun _ _ ⟨_, _, _, _, h⟩ ↦ h)⟩

@[simp] lemma fits_one (t : ℝ) (f : Frame s) (M : Osc p L) :
    (one t).Fits f M 0 := by
  intro c hc
  refine .of_forall fun i l j y x ↦ gauss_one.mono ?_
  simpa [total, one] using
    mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hc.le)
      (Nat.cast_nonneg (f.k i))

end Gate

namespace Frame

variable {f : Frame s} {M : Osc p L} {T : Stamp s p N L} {c : Caps} {d : Penalty}
  {t : ℝ} {b : Budget s (QpBar p)}

lemma entriesGate_one (l : L) (a : T.tag.Val) (i : s.ι)
    (y : f.Indices M.dom c.2 i × T.rack.dst.Row i)
    (x : f.Indices M.dom c.1 i × T.rack.src.Row i) :
    f.entriesGate M c T (.one t) l (a, ()) i (y, ()) (x, ()) =
      f.entries M c T l a i y x := by
  exact congrArg (f.kernel M c l i y.1 x.1) (mul_one _)

lemma valid_of_one
    (h : Valid b (f.src M d c T ⊗ᵦ .one) (f.dst M d c T ⊗ᵦ .one)
      (T.tag ⊗ₜₛ (Gate.one (s := s) (p := p) (L := L) t).tag)
      (f.entriesGate M c T (.one t))) :
    Valid b (f.src M d c T) (f.dst M d c T) T.tag (f.entries M c T) := by
  refine ⟨by simpa using h.grade, fun l a ↦ ?_⟩
  exact ((h.runs l (a, ())).pull (Iso.right _).symm.route
    (Iso.right _).symm.route).congr (.of_forall fun i y x ↦
      entriesGate_one (t := t) l a i y x)

lemma eq_of_one [Finite L] [Helpers] {r : Reader s (QpBar p) N D}
    (law : r.Law b)
    (h : Valid b (f.src M d c T) (f.dst M d c T) T.tag (f.entries M c T)) :
    f.capGate r M d c T (.one t) = f.cap r M d c T := by
  refine (Helpers.iso law h (.right _) (.right _) (.prodPUnit _) ?_ ?_ ?_).2
  · simp [Gate.one, Gate.tag]
  · intro u
    exact add_zero _
  · exact fun l a ↦ .of_forall fun i y x ↦
      entriesGate_one (t := t) l a.1 i y.1 x.1

end Frame

namespace Penalty

/-- Fully damped at all oscillators. -/
def Full (d : Penalty) (M : Osc p L) := ∀ o ∈ M.dom, (d o).isSome

/-- Fill in any missing thresholds beyond these caps. -/
def fill (d : Penalty) (c : Caps) : Penalty :=
  fun o ↦ some ((d o).getD (max (c.1 o) (c.2 o)))

lemma full_fill (d : Penalty) (c : Caps) (M : Osc p L) :
    Full (fill d c) M := fun _ _ ↦ rfl

/-- a yields lower scores than b. -/
def Lower (M : Osc p L) (a b : Penalty) : Prop :=
  ∀ o ∈ M.dom, ∀ x, 0 ≤ x →
    (M.port o).powerScore (a o) x ≤ (M.port o).powerScore (b o) x

/-- a yields lower scores than b up to the given caps. -/
def Below (M : Osc p L) (c : Caps) (a b : Penalty) : Prop :=
  ∀ o ∈ M.dom, ∀ x ∈ Set.Icc (0:ℝ) (max (c.1 o) (c.2 o) : ℕ),
    (M.port o).powerScore (a o) x ≤ (M.port o).powerScore (b o) x

lemma Lower.below {M : Osc p L} {a b : Penalty} (h : Lower M a b) {c : Caps} :
    Below M c a b := fun o ho x hx ↦ h o ho x hx.1

variable {M : Osc p L} {d : Penalty}

lemma Below.refl {c : Caps} : Below M c d d := fun _ _ _ _ ↦ le_rfl

lemma lower_noPenalty (hm : M.Valid) : Lower M d noPenalty :=
  fun _ ho _ _ ↦ (hm.good _ ho).powerScore_le ..

lemma lower_fill (hm : M.Valid) (c : Caps) : Lower M (fill d c) d := by
  intro o ho x _
  simp only [fill]
  cases d o
  · exact (hm.good _ ho).powerScore_le ..
  · exact le_rfl

lemma below_fill (c : Caps) : Below M c d (fill d c) := by
  intro o ho x hx
  simp only [fill]
  cases d o
  · exact (Port.powerScore_eq hx.2).ge
  · exact le_rfl

lemma lower_eq {d' : Penalty} (h : ∀ o ∈ M.dom, d o = d' o) : Lower M d d' :=
  fun o ho x _ ↦ by rw [h o ho]

end Penalty

namespace Frame

variable {f : Frame s} {r : Reader s (QpBar p) N D} [Finite L]
variable {M : Osc p L} {T : Stamp s p N L} {G : Gate s p L}

variable {c c' : Caps} {d d' : Penalty}

lemma cap_le : f.cap r M d c T ≤ f.damp r M d T :=
  le_iSup (fun c ↦ f.cap r M d c T) _

lemma capGate_le : f.capGate r M d c T G ≤ f.dampGate r M d T G :=
  le_iSup (fun c ↦ f.capGate r M d c T G) _

private lemma read_mono (law : r.Law (localBudget f p))
    {A B A' B' : Bundle s} {T : Tag N}
    {g : Entries (QpBar p) L A B T} {h : Entries (QpBar p) L A' B' T}
    (vg : Valid (localBudget f p) A B T g) (i : Route A' A) (j : Route B' B)
    (si : ∀ k a, A'.score k a ≤ A.score k (i.row k a))
    (sj : ∀ k b, B'.score k b ≤ B.score k (j.row k b))
    (eq : ∀ l t k b a, h l t k b a = g l t k (j.row k b) (i.row k a)) :
    r.read A' B' T h ≤ r.read A B T g := by
  classical
  have aux := law.thin (U := T) vg i j some (fun _ ↦ True)
    ⟨by simp, by simp⟩ (by simp) 0 (by
      rintro x hx l t _ ⟨⟩
      exact .of_forall fun k b a _ ↦
        le_trans (add_le_add (add_le_add (si k a) (sj k b)) le_rfl)
          (le_add_of_nonneg_right hx.le))
  let := Fintype.ofFinite T.Val
  have he : h = (fun l t k b a ↦ g l t k (j.row k b) (i.row k a)) :=
    funext fun _ ↦ funext fun _ ↦ funext fun _ ↦ funext fun _ ↦ funext fun _ ↦ eq ..
  rw [he]
  simpa [finsum_eq_sum_of_fintype] using aux

variable [Process]
variable (law : r.Law (localBudget f p))
include law

lemma capGate_mono_of (hm : M.Valid) (ht : T.Legal M) (hg : G.Legal M)
    (h₁ : ∀ o ∈ M.dom, c.1 o ≤ c'.1 o) (h₂ : ∀ o ∈ M.dom, c.2 o ≤ c'.2 o)
    (hd : Penalty.Below M c d d') :
    f.capGate r M d c T G ≤ f.capGate r M d' c' T G := by
  let u : Route (f.lhs M d c) (f.lhs M d' c') := f.restrict M d c.1 true d' c'.1 h₁
  let v : Route (f.rhs M d c) (f.rhs M d' c') := f.restrict M d c.2 false d' c'.2 h₂
  refine read_mono law (Process.validGate f d' c' hm ht hg)
    ((u.pair (.refl _)).pair (.refl _)) ((v.pair (.refl _)).pair (.refl _)) ?_ ?_ ?_
  · intro i a
    simp only [Frame.src, Bundle.score_pair]
    refine add_le_add ?_ le_rfl
    exact add_le_add (f.score_restrict M d c.1 true d' c'.1 h₁ i a.1.1 fun o ho x hx ↦
      hd o ho x ⟨hx.1, hx.2.trans (Nat.cast_le.mpr (le_max_left ..))⟩) le_rfl
  · intro i b
    simp only [Frame.dst, Bundle.score_pair]
    refine add_le_add ?_ le_rfl
    exact add_le_add (f.score_restrict M d c.2 false d' c'.2 h₂ i b.1.1 fun o ho x hx ↦
      hd o ho x ⟨hx.1, hx.2.trans (Nat.cast_le.mpr (le_max_right ..))⟩) le_rfl
  · intro l t i y x
    unfold entriesGate kernel
    rw [← f.foot_restrict M d c.1 true d' c'.1 h₁ i x.1.1,
      ← f.foot_restrict M d c.2 false d' c'.2 h₂ i y.1.1]
    rfl

lemma capGate_mono (hm : M.Valid) (ht : T.Legal M) (hg : G.Legal M)
    (hc : c ≤ c') :
    f.capGate r M d c T G ≤ f.capGate r M d c' T G :=
  capGate_mono_of law hm ht hg (fun _ _ ↦ hc.1 _) (fun _ _ ↦ hc.2 _) .refl

lemma capGate_below (hm : M.Valid) (ht : T.Legal M) (hg : G.Legal M)
    (h : Penalty.Below M c d d') :
    f.capGate r M d c T G ≤ f.capGate r M d' c T G :=
  capGate_mono_of law hm ht hg (fun _ _ ↦ le_rfl) (fun _ _ ↦ le_rfl) h

lemma dampGate_lower (hm : M.Valid) (ht : T.Legal M) (hg : G.Legal M)
    (h : Penalty.Lower M d d') :
    f.dampGate r M d T G ≤ f.dampGate r M d' T G :=
  iSup_mono fun _ ↦ capGate_below law hm ht hg h.below

lemma dampGate_le_quote (hm : M.Valid) (ht : T.Legal M) (hg : G.Legal M) :
    f.dampGate r M d T G ≤ f.quoteGate r M T G :=
  dampGate_lower law hm ht hg (Penalty.lower_noPenalty hm)

lemma capGate_fill (hm : M.Valid) (ht : T.Legal M) (hg : G.Legal M) :
    f.capGate r M (Penalty.fill d c) c T G = f.capGate r M d c T G :=
  le_antisymm (capGate_below law hm ht hg (Penalty.lower_fill hm c).below)
    (capGate_below law hm ht hg (Penalty.below_fill c))

variable [Helpers]

lemma capGate_one (hm : M.Valid) (ht : T.Legal M) (t : ℝ) :
    f.capGate r M d c T (.one t) = f.cap r M d c T :=
  eq_of_one law (Process.valid f d c hm ht)

lemma dampGate_one (hm : M.Valid) (ht : T.Legal M) (t : ℝ) :
    f.dampGate r M d T (.one t) = f.damp r M d T :=
  iSup_congr fun _ ↦ capGate_one law hm ht t

lemma cap_mono_of (hm : M.Valid) (ht : T.Legal M)
    (h₁ : ∀ o ∈ M.dom, c.1 o ≤ c'.1 o) (h₂ : ∀ o ∈ M.dom, c.2 o ≤ c'.2 o)
    (hd : Penalty.Below M c d d') :
    f.cap r M d c T ≤ f.cap r M d' c' T := by
  rw [← capGate_one law hm ht 0, ← capGate_one law hm ht 0]
  exact capGate_mono_of law hm ht (Gate.legal_one 0 M) h₁ h₂ hd

lemma cap_mono (hm : M.Valid) (ht : T.Legal M)
    (hc : c ≤ c') :
    f.cap r M d c T ≤ f.cap r M d c' T :=
  cap_mono_of law hm ht (fun _ _ ↦ hc.1 _) (fun _ _ ↦ hc.2 _) .refl

lemma cap_below (hm : M.Valid) (ht : T.Legal M)
    (h : Penalty.Below M c d d') :
    f.cap r M d c T ≤ f.cap r M d' c T :=
  cap_mono_of law hm ht (fun _ _ ↦ le_rfl) (fun _ _ ↦ le_rfl) h

lemma damp_lower (hm : M.Valid) (ht : T.Legal M)
    (h : Penalty.Lower M d d') :
    f.damp r M d T ≤ f.damp r M d' T :=
  iSup_mono fun _ ↦ cap_below law hm ht h.below

lemma damp_le_quote (hm : M.Valid) (ht : T.Legal M) :
    f.damp r M d T ≤ f.quote r M T :=
  damp_lower law hm ht (Penalty.lower_noPenalty hm)

lemma cap_fill (hm : M.Valid) (ht : T.Legal M) :
    f.cap r M (Penalty.fill d c) c T = f.cap r M d c T :=
  le_antisymm (cap_below law hm ht (Penalty.lower_fill hm c).below)
    (cap_below law hm ht (Penalty.below_fill c))

lemma damp_congr (hm : M.Valid) (ht : T.Legal M)
    (hd : ∀ o ∈ M.dom, d o = d' o) :
    f.damp r M d T = f.damp r M d' T :=
  le_antisymm (damp_lower law hm ht (Penalty.lower_eq hd))
    (damp_lower law hm ht (Penalty.lower_eq fun _ h ↦ (hd _ h).symm))

lemma damp_finite (hm : M.Valid) (ht : T.Legal M) (hd : Penalty.Full d M)
    (bg : D.Fam L) :
    (f.damp r M d T).eval bg < ⊤ := by
  rw [← dampGate_one law hm ht 0]
  obtain ⟨C, hC⟩ := Process.growth law hm ht d hd 0 0 bg
  exact lt_of_le_of_lt (hC _ rfl (Gate.legal_one 0 M) (Gate.fits_one 0 f M))
    (EReal.coe_lt_top _)

end Frame
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Oscillator
