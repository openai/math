module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.RankSlope.Stage

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.RankSlope

open Classical

variable {F V : Type} [Field F] [AddCommGroup V] [Module F V]
variable {A B C D : Submodule F V} {x y : V} {w u : List V} {e : V ≃ₗ[F] V}
variable {f g : Two V} {i r b : List V} {k : ℕ}
variable {p : Phase}

namespace Nonsplit

/- The two spans overlap nontrivially over A.
Choose a point of the overlap by using coefficients on the ordered blue word. -/

def lin : List F → List V → V
  | [], _ => 0
  | _ :: _, [] => 0
  | c :: cs, x :: w => c • x + lin cs w

lemma lin_map (cs : List F) (b : List V) (e : V ≃ₗ[F] V) :
    lin cs (b.map e) = e (lin cs b) := by
  induction cs generalizing b with
  | nil => simp [lin]
  | cons c cs ih => cases b <;> simp [lin, ih]

lemma lin_exists (h : x ∈ span A b) : ∃ cs : List F, x - lin cs b ∈ A := by
  induction b generalizing x with
  | nil =>
    rw [span_nil] at h
    exact ⟨[], by simpa [lin]⟩
  | cons y b ih =>
    rw [span_cons', mem_span_singleton_iff] at h
    obtain ⟨c,hc⟩ := h
    obtain ⟨cs,hcs⟩ := ih hc
    exact ⟨c :: cs, by rwa [lin, ← sub_sub]⟩

def test (A D : Submodule F V) (b : List V) (cs : List F) : Prop :=
  lin cs b ∈ span A b ∧ lin cs b ∈ D ∧ lin cs b ∉ A

def point (A D : Submodule F V) (b : List V) : V :=
  lin (epsilon (test A D b)) b

lemma point_image (e : V ≃ₗ[F] V) (A D : Submodule F V) (b : List V) :
    point (image e A) (image e D) (b.map e) = e (point A D b) := by
  have t : test (image e A) (image e D) (b.map e) = test A D b := by
    ext cs
    simp [test, lin_map, ← image_span]
  unfold point
  rw [t, lin_map]

def pick (A : Submodule F V) (w b : List V) := point A (exterior A w b) b

lemma pick_map (he : Fix e A) (w b : List V) :
    pick A (w.map e) (b.map e) = e (pick A w b) := by
  unfold pick
  rw [exterior_map he, ← point_image, he.image]

lemma pick_mem (h : ¬ Split A w b) :
    pick A w b ∈ span A b ∧ pick A w b ∈ exterior A w b ∧ pick A w b ∉ A := by
  obtain ⟨x,⟨hd,hc⟩,ha⟩ := exists_notMem (lt_of_le_of_ne (le_common A w b) (Ne.symm h))
  obtain ⟨cs,hcs⟩ := lin_exists hc
  change test A (exterior A w b) b (epsilon _)
  refine epsilon_spec ⟨cs,?_,?_,?_⟩
  · simpa using (span A b).sub_mem hc (le_span _ _ hcs)
  · simpa using (exterior A w b).sub_mem hd (le_exterior _ _ _ hcs)
  · intro he; exact ha (by simpa using A.add_mem hcs he)

lemma pick_valid (h : ¬ Split A w b) (hab : A ≤ B) (hw : Valid A B w) (hb : Valid A B b) :
    Valid A B (pick A w b :: w) :=
  hw.cons (hb.span_le hab (pick_mem h).1) (pick_mem h).2.2

lemma pick_tight (h : ¬ Split A w b) (t : Tight A B (pick A w b :: w) b) :
    Tight A B w b := by
  obtain ⟨hc,hd,-⟩ := pick_mem h
  constructor
  · exact t.full.trans (by
      rw [span_cons']
      exact span_singleton_le.mpr ⟨le_rfl, exterior_le _ _ _ hd⟩)
  intro v tv
  refine (t.faces (tv.cons _)).trans (sup_le ?_ le_sup_right)
  rw [span_cons']
  exact span_singleton_le.mpr ⟨le_sup_left,
    (show span A b ≤ span A v ⊔ span A b from le_sup_right) hc⟩

def correction (A : Submodule F V) (f : Two V) : Two V :=
  fun w b ↦ tot f (pick A w b :: w) b

lemma not_split (bad : p.bad = true) (eq : phase A w b = p) : ¬ Split A w b := by
  rw [← phase_good, eq, bad]
  decide

lemma small (s : Stage A B k f p) (bad : p.bad = true) :
    Small A B (mask A p (correction A f)) := by
  apply small_mask
  · intro b l x y r
    dsimp only [correction, pick]
    rw [exterior_perm A b ((List.Perm.swap y x r).append_left l)]
    exact s.small.cob.alt b (_ :: l) x y r
  · intro e he he' w b hw hb eq
    unfold correction
    rw [pick_map he, ← List.map_cons]
    exact s.small.cob.inv he he' (pick_valid (not_split bad eq) s.le hw hb) hb
  · intro w b hw hb eq n
    have h := not_split bad eq
    exact pick_tight h (s.small.cob.support (pick_valid h s.le hw hb) hb n)

lemma phase_eq (h : ¬ Split A w b) (e : exterior A u b = exterior A w b) :
    phase A u b = phase A w b := by
  have h' : ¬ Split A u b := by unfold Split; rw [e]; exact h
  rw [phase_nonsplit h',phase_nonsplit h,e]

variable [FiniteDimensional F V]

lemma phase_lt (h : ¬ Split A w b) (lt : exterior A u b < exterior A w b) :
    phase A u b < phase A w b := by
  rw [phase_nonsplit h]
  by_cases h' : Split A u b
  · rw [phase_split h']
    exact Prod.Lex.right _ (Prod.Lex.right _ (Prod.Lex.left _ _ (by decide)))
  rw [phase_nonsplit h']
  exact Prod.Lex.right _ (Prod.Lex.right _ (Prod.Lex.right _ (rank_lt lt)))

lemma solved (s : Stage A B k f p) (bad : p.bad = true) : Solved A B k f p := by
  refine ⟨_, small s bad, ?_⟩
  intro w b hw hb l eq _
  have h := not_split bad eq
  have hw' := pick_valid h s.le hw hb
  -- Closedness plus insertion.
  have e := s.red_closed hw' hb (by simp; omega) (by rw [← eq]; rfl)
  rw [δ_cons, sub_eq_zero] at e
  refine Eq.trans (δ_congr ?_) e.symm
  intro u t
  -- On faces retaining exterior, the phase and insertion are unchanged.
  rcases (exterior_mono A b t.sublist).eq_or_lt with eqD|lt
  · rw [mask, _root_.ite_eq_left ((phase_eq h eqD).trans eq)]
    unfold correction pick
    rw [eqD]
  -- If exterior shrinks, both terms vanish.
  rw [mask, _root_.ite_eq_right ((phase_lt h lt).trans_eq eq).ne]
  symm
  refine s.earlier (hw'.face (t.cons _)) hb (by simp only [List.length_cons, t.length, l])
    ((phase_lt h ?_).trans_eq eq)
  unfold exterior
  rw [outer_cons, _root_.ite_eq_left (pick_mem h).1]
  exact lt

end Nonsplit

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.RankSlope
