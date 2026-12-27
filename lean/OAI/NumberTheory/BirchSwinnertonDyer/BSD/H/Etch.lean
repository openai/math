module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.BoxDefs
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Zoom.Zoom
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Tests


@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.H

open MeasureTheory Filter

abbrev Etch (p : Nat.Primes) (D : Type) [AddCommGroup D] :=
  Tests p D Plane

variable {p : Nat.Primes} {D E L : Type} [AddCommGroup D] [AddCommGroup E]
variable {A B : BandAlg (CPlus p)} {P : Page} {q : Plane}

/-- Digit depth condition invariant under replacements agreeing mod p^k. -/
lemma Listener.gDepth_congr {k : ℕ} {x y : L → Ink p}
    (l : Listener L A) (h : ∀ d, (p : Ink p)^k ∣ x d - y d)
    {b : ℝ} :
    A.GDepth P q k b (l.font x) ↔ A.GDepth P q k b (l.font y) := by
  apply BandAlg.GDepth.iff_of_sub
  rw [← map_sub]
  exact .of_total (l.depth_font _ (fun d => .of_pow_dvd (h d)))

namespace Tests


/-- Passes the tests at this frequency. -/
def Pass (e : Etch p D) (P : Page) (q : Plane) (l : Listener D A) : Prop :=
  ∀ i : e.ι, A.GDepth P q (e.row i).k (e.threshold i q) (l.font (e.row i).read)

lemma Pass.refine_listener {e : Etch p D} {l : Listener D A} {l' : Listener D B}
    (h : e.Pass P q l) (r : l'.Refines l) : e.Pass P q l' :=
  fun i => r.gDepth (h i)

lemma Pass.add {e : Etch p D} {l : Listener L A} {f g : L → D}
    (h : e.Pass P q (l.comp f)) (h' : e.Pass P q (l.comp g)) :
    e.Pass P q (l.comp (f+g)) := by
  intro i
  have a := (h i).add (h' i)
  simp only [Listener.comp_font] at a ⊢
  rw [← map_add] at a
  refine (l.gDepth_congr ?_).mpr a
  intro d
  rw [Pi.add_apply, Pi.add_apply, ← sub_sub]
  exact (e.row i).read_add _ _

lemma Pass.neg {e : Etch p D} {l : Listener L A} {f : L → D}
    (h : e.Pass P q (l.comp f)) :
    e.Pass P q (l.comp (-f)) := by
  intro i
  have a := (h i).neg
  simp only [Listener.comp_font] at a ⊢
  rw [← map_neg] at a
  refine (l.gDepth_congr ?_).mpr a
  intro d
  have r := (e.row i).read_add (-f d) (f d)
  rw [neg_add_cancel, sub_sub] at r
  have t := dvd_sub (e.row i).read_zero r
  simpa using t

variable (e e' : Etch p D) {l : Listener D A} {l' : Listener D B}

@[simp] lemma pass_empty : (empty : Etch p D).Pass P q l :=
  fun i => Empty.elim i

@[simp] lemma pass_single (r : DRow p D) (f : Plane → ℝ) :
    (single r f).Pass P q l ↔ A.GDepth P q r.k (f q) (l.font r.read) := by
  simp [Pass,single]

@[simp] lemma pass_concat :
    (e.concat e').Pass P q l ↔ e.Pass P q l ∧ e'.Pass P q l := by
  simp [Pass,concat]

@[simp] lemma pass_many {I : Type} [Finite I] (e : I → Etch p D) :
    (many e).Pass P q l ↔ ∀ i, (e i).Pass P q l := by
  exact ⟨fun h i j => h ⟨i,j⟩, fun h u => h _ _⟩

@[simp] lemma pass_comp (f : E →+ D) (l : Listener E A) :
    (e.comp f).Pass P q l ↔ e.Pass P q (l.comp f) := by
  simp only [Pass,Listener.comp_font]
  rfl

lemma pass_boost (t : Plane → ℝ) :
    (e.boost t).Pass P q l ↔
      ∀ i, A.GDepth P q (e.row i).k (e.threshold i q + t q) (l.font (e.row i).read) :=
  Iff.rfl

/-- Etch condition almost everywhere on a shell. -/
def gaze (e : Etch p D) (P : Page) (s : Shell p) : Gaze (CPlus p) D :=
  fun _ l => ∀ᵐ q ∂s.μ, e.Pass P q l

variable (P) (s : Shell p)

lemma gaze_iff :
    e.gaze P s _ l ↔
    ∀ i, ∀ᵐ q ∂s.μ,
      A.GDepth P q (e.row i).k (e.threshold i q) (l.font (e.row i).read) :=
  ae_all_iff

lemma persistent : (e.gaze P s).Persistent := by
  intro _ _ _ _ r h
  filter_upwards [h] with q h using h.refine_listener r

@[simp] lemma gaze_empty : (empty : Etch p D).gaze P s = ⊤ := by
  apply Gaze.ext; simp [gaze]

@[simp] lemma gaze_single (r : DRow p D) (f : Plane → ℝ) :
    (single r f).gaze P s =
      fun A l => ∀ᵐ q ∂s.μ, A.GDepth P q r.k (f q) (l.font r.read) := by
  ext; simp [gaze]

@[simp] lemma gaze_concat :
    (e.concat e').gaze P s = e.gaze P s ⊓ e'.gaze P s := by
  apply Gaze.ext; simp [gaze, eventually_and]

@[simp] lemma gaze_many {I : Type} [Finite I] (e : I → Etch p D) :
    (many e).gaze P s = ⨅ i, (e i).gaze P s := by
  apply Gaze.ext; simp [gaze]

@[simp] lemma gaze_comp (f : E →+ D) :
    (e.comp f).gaze P s = (e.gaze P s).pull f := by
  apply Gaze.ext; simp [gaze]

lemma gaze_add (f g : L → D) :
    (e.gaze P s).pull f ⊓ (e.gaze P s).pull g ≤ (e.gaze P s).pull (f+g) := by
  intro _ _ h
  filter_upwards [h.1,h.2] with q h h'
  exact Pass.add h h'

lemma gaze_le_neg (f : L → D) : (e.gaze P s).pull f ≤ (e.gaze P s).pull (-f) := by
  intro _ _ h
  filter_upwards [h] with q h using Pass.neg h

@[simp] lemma gaze_neg (f : L → D) : (e.gaze P s).pull (-f) = (e.gaze P s).pull f :=
  le_antisymm (by simpa only [neg_neg] using e.gaze_le_neg P s (-f)) (e.gaze_le_neg P s f)

variable {P s}

lemma move {d : Base} (r : Listener.Moves (Base.plane d) l l')
    (h : (e.boost (pitch d)).gaze P s _ l) :
    e.gaze P s _ l' := by
  filter_upwards [h] with q h
  rw [pass_boost] at h
  intro i
  simpa [pitch] using r.gDepth (h i)

lemma move_back {d : Base} (r : Listener.Moves (Base.plane (-d)) l' l)
    (h : e.gaze P s _ l') :
    (e.boost (pitch d)).gaze P s _ l := by
  filter_upwards [h] with q h
  rw [pass_boost]
  intro i
  simpa [pitch, inner_neg_left] using r.gDepth (h i)

/-! ## Regularity for charging and pricing -/

structure Nice (e : Etch p D) (s : Shell p) : Prop where
  lower (i : e.ι) : LowerSemicontinuousOn (e.threshold i) s.region
  int (i : e.ι) : Integrable (e.threshold i) s.μ

namespace Nice

variable {e e'} {f : Plane → ℝ}

lemma empty : (empty : Etch p D).Nice s :=
  ⟨fun i => Empty.elim i, fun i => Empty.elim i⟩

lemma single (r : DRow p D)
    (low : LowerSemicontinuousOn f s.region) (int : Integrable f s.μ) :
    (single r f).Nice s :=
  ⟨fun _ => low, fun _ => int⟩

lemma concat (h : e.Nice s) (h' : e'.Nice s) :
    (e.concat e').Nice s :=
  ⟨fun | .inl _ => h.lower _ | .inr _ => h'.lower _,
   fun | .inl _ => h.int _ | .inr _ => h'.int _⟩

lemma many {I : Type} [Finite I] {e : I → Etch p D} (h : ∀ i, (e i).Nice s) :
    (many e).Nice s :=
  ⟨fun i => (h i.1).lower i.2, fun i => (h i.1).int i.2⟩

lemma comp (h : e.Nice s) (f : E →+ D) : (e.comp f).Nice s :=
  ⟨h.lower,h.int⟩

lemma basis (g : Bits.Format p D)
    (low : LowerSemicontinuousOn f s.region) (int : Integrable f s.μ) :
    (basis g f).Nice s :=
  ⟨fun _ => low, fun _ => int⟩

lemma boost (h : e.Nice s)
    (low : LowerSemicontinuousOn f s.region) (int : Integrable f s.μ) :
    (e.boost f).Nice s :=
  ⟨fun i => (h.lower i).add low, fun i => (h.int i).add int⟩

variable [Finite D]

lemma full (low : LowerSemicontinuousOn f s.region) (int : Integrable f s.μ) :
    (full p D f).Nice s := by
  unfold Tests.full
  split
  · exact .basis _ low int
  · exact .empty

lemma full_pitch (d : Base) : (Tests.full p D (pitch d)).Nice s :=
  .full (continuous_pitch d).continuousOn.lowerSemicontinuousOn (s.integrable_pitch _)

lemma shift (h : e.Nice s)
    (low : LowerSemicontinuousOn f s.region) (int : Integrable f s.μ) :
    (e.shift f).Nice s :=
  (h.boost low int).concat (.full low int)

lemma shift_pitch (h : e.Nice s) (d : Base) : (e.shift (pitch d)).Nice s :=
  h.shift (continuous_pitch d).continuousOn.lowerSemicontinuousOn (s.integrable_pitch _)

end Nice

/-! ## Frobenius shifts to a common shell -/

lemma pass_nonpos (h : ∀ i, e.threshold i q ≤ 0) :
    e.Pass P q l :=
  fun _ => .nonpos (h _)

lemma gaze_global_iff (h : ∀ q, q ∉ s.region → ∀ i, e.threshold i q ≤ 0) :
    e.gaze P s _ l ↔ ∀ᵐ q ∂Lam, e.Pass P q l := by
  rw [gaze, s.ae_iff]
  exact ⟨fun t => t.mono fun q g => by
    by_cases m : q ∈ s.region
    · exact g m
    · exact pass_nonpos _ (h _ m), fun t => t.mono fun _ g _ => g⟩

end Tests

lemma Listener.gDepth_dilate_iff (l : Listener L A)
    (x : L → Ink p) (k : ℕ) (b : ℝ) (j : ℤ) :
    A.GDepth P ((p:ℝ)^j • q) k b (l.font x) ↔
    A.GDepth P q k ((p:ℝ)^(-j)*b) (l.font (fun d => Font.phi (-j) (x d))) := by
  rw [← BandAlg.GDepth.phi (-j), smul_smul, ← zpow_add₀ (Ink.p_pos p).ne',
    neg_add_cancel, zpow_zero, one_smul, l.phi_font]

lemma Shell.ae_gDepth_iff (s : Shell p) (l : Listener L A) (P : Page)
    (x : L → Ink p) (k : ℕ) (f : Plane → ℝ)
    (J : Set ℤ)
    (h : ∀ j ∉ J, ∀ q ∈ s.region, f ((p:ℝ)^j • q) ≤ 0) :
    (∀ᵐ q ∂Lam, A.GDepth P q k (f q) (l.font x)) ↔
      ∀ j ∈ J, ∀ᵐ q ∂s.μ, A.GDepth P q k ((p:ℝ)^(-j)*f ((p:ℝ)^j • q))
        (l.font (fun d => Font.phi (-j) (x d))) := by
  rw [s.ae_shell_iff]
  simp only [← l.gDepth_dilate_iff]
  constructor
  · exact fun h j _ => h j
  intro g j
  by_cases m : j ∈ J
  · exact g _ m
  exact s.ae_region.mono fun q hq => .nonpos (h j m q hq)

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.H
