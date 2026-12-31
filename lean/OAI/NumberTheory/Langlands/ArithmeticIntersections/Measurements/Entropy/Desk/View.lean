module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy.Desk.Signal
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Window

/-!
# Local views of the raster

A raster is a family of pads indexed by the scales. A view singles
out one prime, one sample at each scale. Thus a raster displays a
window state. We can measure the cost of adding another state, and
arguing over all views at a prime gives uniform estimates there.

-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy

variable {lens : Unit} [Observer lens]

namespace Desk

open Filter
open scoped Topology

set_option autoImplicit false

open scoped ENNReal RealInnerProductSpace
variable [VerticalSystem] {V : Venue} {L M : Type} [Finite L] [Finite M]

/-- Raster, e.g. centered at a station. -/
abbrev Raster (V : Venue) (L : Type) [Finite L] := Scale → Pad V L

def Raster.pull (s : Raster V L) (f : M → L) : Raster V M :=
  fun σ => (s σ).pull f

def Raster.vert (s : Raster V L) (t : Scale → ℝ) : Raster V L :=
  fun σ => (s σ).vert (t σ)

def still (a : Pad V L) : Raster V L := fun _ => a

/- "still" here not Drift.still, which is for actors. -/

/-- One view per sample pattern at one prime. -/
structure View (V : Venue) where
  p : Nat.Primes
  i : Scale → V.cross.sample p

/-- A diagonal view. -/
structure DView (V : Venue) where
  p : Nat.Primes
  i : Scale → V.B.sample p

abbrev DView.view (d : DView V) : View V :=
  ⟨d.p,fun σ => (d.i σ,d.i σ,0)⟩

namespace View

def ul := Scale.lex_code.choose
def pattern := Scale.lex_code.choose_spec.choose

omit [VerticalSystem] in
lemma pattern_map : ul.map pattern = Scale.lex :=
  Scale.lex_code.choose_spec.choose_spec.1

omit [VerticalSystem] in
lemma often {P : Scale → Prop} :
    (∀ᶠ n in (ul : Filter ℕ), P (pattern n)) ↔ ∀ᶠ σ in through, P σ := by
  unfold through
  rw [← pattern_map]
  rfl


variable (w : View V) (r s t : Raster V L)

def window : Window w.p V.N where
  c n := V.cross.loc _ (w.i (pattern n))
  U := ul
  hU := Scale.lex_code.choose_spec.choose_spec.2

def showAt (σ) := s σ w.p (w.i σ)

def screen : w.window.State L := fun n => w.showAt s (pattern n)

def gap := w.window.gap (w.screen s) (w.screen t)

structure Covers (c : ℝ) : Prop where
  nonneg : 0 ≤ c
  le : gap w s t ≤ ENNReal.ofReal c

abbrev Free := w.Covers s t 0

lemma oftenU {P : Scale → Prop} :
    (∀ᶠ n in (w.window.U : Filter ℕ), P (pattern n)) ↔ ∀ᶠ σ in through, P σ := often

lemma tends_gap :
    Tendsto (fun σ => (w.showAt s σ).gap (w.showAt t σ)) through (𝓝 (w.gap s t)) :=
  fun _ h => often.mp (State.tendsto_gap _ (w.screen s) (w.screen t) h)

lemma gap_sup : w.gap r (s ⊔ t) ≤ w.gap r s + w.gap r t := by
  have h := State.gapLim_sup_le ul (w.screen r) (w.screen s) (w.screen r) (w.screen t)
  rw [sup_idem] at h
  exact h

lemma gap_triangle : w.gap r t ≤ w.gap r s + w.gap s t := w.window.gap_triangle ..

lemma gap_mono {s s' t t' : Raster V L} (hs : s ≤ s') (ht : t ≤ t') :
    w.gap s' t ≤ w.gap s t' :=
  State.gapLim_mono (fun _ => hs ..) (fun _ => ht ..)


lemma gap_vert (u) : w.gap (s.vert u) (t.vert u) = w.gap s t :=
  tendsto_nhds_unique ((w.tends_gap ..).congr fun _ => Scene.gap_vertState ..) (w.tends_gap ..)

lemma free_iff : w.Free s t ↔ w.window.Free (w.screen s) (w.screen t) := by
  change _ ↔ w.gap s t = 0
  exact ⟨fun h => by simpa using h.le, fun e => ⟨le_rfl,by simp [e]⟩⟩

variable {r s t}

lemma free_of_eventually (h : ∀ᶠ σ in through, t σ ≤ s σ) : w.Free s t :=
  (w.free_iff ..).mpr (.of_eventually ((often.mpr h).mono fun _ hh => hh ..))

lemma free (h : t ≤ s) : w.Free s t := w.free_of_eventually (.of_forall h)

variable {w} {c d : ℝ}

namespace Covers

lemma mono {s' t'} (h : w.Covers s t c) (hs : s ≤ s') (ht : t' ≤ t) : w.Covers s' t' c :=
  ⟨h.nonneg, (w.gap_mono hs ht).trans h.le⟩

lemma weaken (h : w.Covers s t c) (le : c ≤ d) : w.Covers s t d :=
  ⟨h.nonneg.trans le, h.le.trans (ENNReal.ofReal_le_ofReal le)⟩

lemma add (h : w.Covers r s c) (k : w.Covers s t d) : w.Covers r t (c+d) :=
  ⟨add_nonneg h.nonneg k.nonneg, ((w.gap_triangle ..).trans (add_le_add h.le k.le)).trans_eq
    (ENNReal.ofReal_add h.nonneg k.nonneg).symm⟩


lemma before (h : w.Covers s t c) (k : w.Free r s) : w.Covers r t c := by
  simpa using k.add h

lemma after (h : w.Covers r s c) (k : w.Free s t) : w.Covers r t c := by
  simpa using h.add k

lemma sup (h : w.Covers r s c) (k : w.Covers r t d) : w.Covers r (s ⊔ t) (c+d) :=
  ⟨add_nonneg h.nonneg k.nonneg, ((w.gap_sup ..).trans (add_le_add h.le k.le)).trans_eq
    (ENNReal.ofReal_add h.nonneg k.nonneg).symm⟩

lemma keep (h : w.Covers r s c) : w.Covers r (r ⊔ s) c := by
  simpa using (w.free le_rfl).sup h

lemma vert (h : w.Covers s t c) (u) : w.Covers (s.vert u) (t.vert u) c :=
  ⟨h.nonneg, by simpa [gap_vert] using h.le⟩

lemma pull (h : w.Covers s t c) (f : M → L) : w.Covers (s.pull f) (t.pull f) c :=
  ⟨h.nonneg, (w.window.gap_pull ..).trans h.le⟩

lemma iSup {J : Type*} [Finite J] {s : J → Raster V L} {f : J → ℝ}
    (h : ∀ j, w.Covers r (s j) (f j)) :
    w.Covers r (⨆ j, s j) (∑ᶠ j, f j) := by
  classical
  have aux (l : Finset J) : w.Covers r (l.sup s) (∑ j ∈ l, f j) := by
    induction l using Finset.induction_on with
    | empty => simpa using w.free (bot_le (a := r))

    | insert j l hj ih =>
      rw [Finset.sup_insert,Finset.sum_insert hj]
      exact (h j).sup ih
  let := Fintype.ofFinite J
  rw [finsum_eq_sum_of_fintype]
  simpa [Finset.sup_eq_iSup] using aux Finset.univ

lemma eventually (h : w.Covers s t c) (ε) (he : 0 < ε) :
    ∀ᶠ σ in through, (w.showAt t σ).val ≤ (w.showAt s σ).val.shift (c+ε : ℝ) := by
  have lt : w.gap s t < ENNReal.ofReal (c+ε) :=
    h.le.trans_lt (ENNReal.ofReal_lt_ofReal_iff (add_pos_of_nonneg_of_pos h.nonneg he)
      |>.mpr (by linarith))
  filter_upwards [(w.tends_gap s t).eventually (ge_mem_nhds lt)] with σ hs
  exact (Probe.gap_le_ofReal_iff (add_nonneg h.nonneg he.le)).mp hs

lemma heat {w : DView V} (h : w.view.Covers s t c) (hs : ∀ σ, (s σ).Nice) (ht : ∀ σ, (t σ).Nice) :
    Reaches through (fun σ => (s σ).heat w.p (w.i σ) - (t σ).heat w.p (w.i σ)) (-c) := by
  intro ε he
  filter_upwards [h.eventually _ he] with σ hi
  have k : ((t σ).pack w.p (w.i σ)).price ≤ ((s σ).pack w.p (w.i σ)).price + (c+ε : ℝ) := by
    simpa [showAt,Pad.pack,DView.view] using Probe.price_mono hi
  rw [(ht σ).sample_eq, (hs σ).sample_eq, ← EReal.coe_add, EReal.coe_le_coe_iff] at k
  linarith

end Covers

lemma uniform {p : Nat.Primes} {P : Scale → V.cross.sample p → Prop}
    (h : ∀ i : Scale → V.cross.sample p, ∀ᶠ σ in through, P σ (i σ)) :
    ∀ᶠ σ in through, ∀ j, P σ j := by
  have := (V.cross.mean p).nonempty
  have pick (σ) : ∃ j, P σ j → ∀ k, P σ k := by
    by_cases a : ∀ k, P σ k
    · exact ⟨Classical.ofNonempty, fun _ => a⟩
    push Not at a
    obtain ⟨j,hj⟩ := a
    exact ⟨j,fun hj' => (hj hj').elim⟩
  choose i hi using pick
  exact (h i).mono hi

lemma uniform_gap (p : Nat.Primes)
    (h : ∀ i, (View.mk p i).Covers s t c) (ε) (he : 0 < ε) :
    ∀ᶠ σ in through, ∀ j, (t σ p j).val ≤ (s σ p j).val.shift (c+ε : ℝ) :=
  uniform (fun i => (h i).eventually ε he)

/-- Unfreeze across a fresh scale: uniform freeness at each frozen value suffices. -/
lemma thaw (w : View V) (n : ℕ) {s : Scale → ℝ → Pad V L} (hs : Scale.Uses n s)
    (a : Pad V L) (h : ∀ w : View V, ∀ d, w.Free (fun σ => s σ d) (still a)) :
    w.Free (fun σ => s σ (σ n)) (still a) := by
  refine ⟨le_rfl, ?_⟩
  simp only [ENNReal.ofReal_zero]
  apply ENNReal.le_of_forall_pos_le_add
  intro ε he _

  rw [zero_add, ← ENNReal.ofReal_coe_nnreal]
  apply le_of_tendsto (w.tends_gap ..)
  have u : ∀ᶠ σ in through, ∀ j,
      (a w.p j).val ≤ (s σ (σ n) w.p j).val.shift (0 + ε : ℝ) := by
    apply (Scale.eventually_fresh n
      (P := fun σ d => ∀ j, (a w.p j).val ≤ (s σ d w.p j).val.shift (0+ε : ℝ))
      (by intro σ δ k; dsimp only; rw [hs k])).mpr
    exact .of_forall fun k => uniform_gap w.p (fun _ => h _ k) ε he
  simp only [zero_add] at u
  exact u.mono fun _ hu => Probe.gap_le_ofReal (hu _)

end View

variable (s t : Raster V L)

lemma Raster.pull_sup (f : M → L) :
    (s ⊔ t).pull f = s.pull f ⊔ t.pull f :=
  funext fun _ => Pad.pull_sup ..

lemma Raster.vert_sup (u) :
    (s ⊔ t).vert u = s.vert u ⊔ t.vert u :=
  funext fun _ => Pad.vert_sup ..

lemma Raster.vert_pull (f : M → L) (u) :
    (s.pull f).vert u = (s.vert u).pull f :=
  funext fun _ => Pad.vert_pull ..

lemma Raster.vert_neg (u) : (s.vert u).vert (-u) = s :=
  funext fun _ => by simp [Raster.vert,Pad.vert_vert]

lemma Raster.neg_vert (u) : (s.vert (-u)).vert u = s :=
  funext fun _ => by simp [Raster.vert,Pad.vert_vert]


lemma View.covers_vert_iff (w : View V) (u c) :
    w.Covers s (t.vert u) c ↔ w.Covers (s.vert (-u)) t c :=
  ⟨fun h => by simpa [Raster.vert_neg] using h.vert (-u),
   fun h => by simpa [Raster.neg_vert] using h.vert u⟩

end Desk

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy
