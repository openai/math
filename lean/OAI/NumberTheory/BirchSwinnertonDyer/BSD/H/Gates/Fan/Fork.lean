module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Gates.Fan
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Gates.Span

@[expose] public section
noncomputable section

/-!
# Single-slot forks

A common sign or binning operation across one slot.
 -/

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Gates.Fan

variable {W : Type} [CommRing W] {α : Type}

/-- Bound on slopes for one slot on one line. -/
def Wall (s : Scene W α) (i : Slot) (l : Line) (a b : ℝ) :=
  ∀ t ∈ s.tests, ∀ j, Zone l (t (s.data i j)) a b

abbrev Holds (s : Scene W α) (i : Slot) (l : Line) (I : Span) :=
  Wall s i l I.a I.b

def Bounded (s : Scene W α) (i : Slot) (T : ℝ) :=
  ∀ l, Wall s i l (-T) T

variable {s s' s'' : Scene W α} {i : Slot} {l : Line}

lemma Wall.rev {a b} (h : Wall s i l a b) : Wall s i l.rev (-b) (-a) :=
  fun t ht j => (h t ht j).rev

lemma Wall.mono {a b c d} (h : Wall s i l a b) (hca : c ≤ a) (hbd : b ≤ d) :
    Wall s i l c d :=
  fun t ht j => (h t ht j).mono hca hbd

lemma Wall.paired {T a b} (h : Wall s i l a b) (hb : Bounded s i T) (p) :
    Wall s i (l.paired p) a T :=
  fun t ht j => ⟨(h t ht j).1.transfer rfl rfl,(hb _ t ht j).2⟩

lemma Bounded.mono {T U} (h : Bounded s i T) (e : T ≤ U) : Bounded s i U :=
  fun l => (h l).mono (neg_le_neg e) e

/-- Propagation of walls from one scene to the next on a given axis. -/
def Keep (s t : Scene W α) (i : Slot) (k : Fin 7) :=
  ∀ ⦃l : Line⦄, l.axis = k → ∀ ⦃a b⦄, Wall s i l a b → Wall t i l a b

lemma Keep.refl {k} : Keep s s i k := fun _ _ _ _ => id

lemma Keep.trans {k} (h : Keep s s' i k) (g : Keep s' s'' i k) :
    Keep s s'' i k :=
  fun _ e _ _ v => g e (h e v)

lemma Wall.keep {a b} (h : Wall s i l a b) (g : Keep s s' i l.axis) :
    Wall s' i l a b := g rfl h

lemma Bounded.keep {T} (h : Bounded s i T) (g : ∀ k, Keep s s' i k) :
    Bounded s' i T :=
  fun _ => (h _).keep (g _)

/-- Preservation off one slot-axis pair. -/
def Off (s t : Scene W α) (i : Slot) (k : Fin 7) :=
  ∀ j p, j ≠ i ∨ p ≠ k → Keep s t j p

lemma compatible {l k : Line} (h : k.axis ≠ l.axis) : Compat {l,k} :=
  compat_insert (compat_singleton _) (by simpa)

def Scene.setSlot (s : Scene W α) (u : Set (Test W))
    (i : Slot) (v : α → W) : Scene W α :=
  ⟨s.tests ∩ u, Function.update s.data i v⟩

@[simp] lemma Scene.setSlot_here (s : Scene W α) (u i v) :
    (s.setSlot u i v).data i = v := Function.update_self ..

lemma Scene.setSlot_there (s : Scene W α) (u v) {j} (h : j ≠ i) :
    (s.setSlot u i v).data j = s.data j :=
  Function.update_of_ne h _ _

lemma Scene.setSlot_vec (s : Scene W α) (u i v t q) :
    (s.setSlot u i v).vec t q = Function.update (s.vec t q) i (t (v (q i))) := by
  funext j
  by_cases h : j = i
  · subst j; simp [Scene.vec]
  · simp [Scene.vec,h,s.setSlot_there u v h]

lemma Scatter.slot {u : Set (Test W)} {ι : Type} [Fintype ι] {v : ι → α → W}
    (sum : ∀ t ∈ u, ∀ a, ∑ b, t (v b a) = t (s.data i a))
    (pr : ∀ t ∈ u, ∀ b, Projected (fun a => t (s.data i a)) (fun a => t (v b a))) :
    Scatter u s (fun b => s.setSlot u i (v b)) := by
  refine ⟨fun _ => Set.Subset.rfl, ?_, ?_⟩
  · intro t ht b j
    by_cases h : j = i
    · subst j; simp only [Scene.setSlot_here]; exact pr t ht.2 b
    · simp only [Scene.setSlot_there _ _ _ h]; exact .refl _
  · intro t ht F q
    simp only [Scene.setSlot_vec]
    rw [← F.map_update_sum, sum t ht.2]
    change F (Function.update (s.vec t q) i (s.vec t q i)) = _
    simp

lemma Wall.slot {u : Set (Test W)} {v : α → W} {a b}
    (h : ∀ t ∈ s.tests ∩ u, ∀ c, Zone l (t (v c)) a b) :
    Wall (s.setSlot u i v) i l a b := by
  intro t ht c
  rw [Scene.setSlot_here]
  exact h t ht c

lemma Off.slot {u : Set (Test W)} {v : α → W}
    (h : ∀ t ∈ u, ∀ c k, Compat {l,k} → ∀ a b, Zone k (t (s.data i c)) a b →
      Zone k (t (v c)) a b) :
    Off s (s.setSlot u i v) i l.axis := by
  rintro j p hj k rfl a b hw
  by_cases e : j = i
  · subst j
    have hp := hj.resolve_left (not_not.mpr rfl)
    exact .slot fun t ht c => h t ht.2 c k (compatible hp) _ _ (hw t ht.1 c)
  · intro t ht c
    rw [s.setSlot_there _ _ e]
    exact hw t ht.1 c

variable [Shop W] [Fintype α] {M : Clock W} {B : α → ℝ} {d : ℕ}

lemma Fit.slot (h : Fit M B d s) {u} {v} (f : ∀ a, M.Fits d (v a) (B a)) :
    Fit M B d (s.setSlot u i v) := by
  refine ⟨h.card,fun j a => ?_⟩
  by_cases e : j = i
  · subst j; rw [Scene.setSlot_here]; exact f a
  · rw [s.setSlot_there _ _ e]; exact h.fits j a

open Filter

lemma Fit.sign (h : Fit M B d s) (i : Slot) (l : Line) :
    Spread M B d (d+2) s (fun s' =>
      Off s s' i l.axis ∧ Bounded s' i (M (d+2)) ∧
        ∃ p, Wall s' i (l.dir p) (1 / M (d+2)) (M (d+2))) := by
  have buy (a) := ((h.fits i a).mono (show d ≤ d+1 by omega)).sign
    l (show d+1 < d+2 by omega)
  refine (Clock.Run.many buy (by omega) (by omega) h.card).map ?_
  intro u hu
  choose w ew v f c using hu
  have split (a t) (ht : t ∈ u) := c a t (ew a ht)
  refine ⟨Deck.of Bool,fun p => s.setSlot u i (fun a => v a p), ?_,?_,?_⟩
  · change (Fintype.card Bool : ℝ) ≤ _
    simpa using (le_div_iff₀ (M.pos d)).mpr (M.step_two (show d < d+2 by omega))
  · refine Scatter.slot (fun t ht a => (split a t ht).sum) ?_
    intro t ht p I
    obtain ⟨_,hp⟩ := (eventually_all.mpr (fun a => (split a t ht).proj I p)).exists
    exact ⟨_,.signCut _ _ _ (Set.mem_univ _),hp⟩
  · intro p
    refine ⟨(h.mono (by omega)).slot (fun a => f a p),
      Off.slot (fun t ht a _ hl _ _ hz => (split a t ht).zone hl hz p),
      fun k => Wall.slot (fun t ht a => (split a t ht.2).short p k), p,
      Wall.slot fun t ht a => ?_⟩
    exact ⟨(split a t ht.2).dir p, ((split a t ht.2).short p _).2⟩

lemma Fit.negative (h : Fit M B d s) (i : Slot) (l : Line) :
    Spread M B d (d+2) s (fun s' =>
      Off s s' i l.axis ∧ Bounded s' i (M (d+2)) ∧
        ∃ p, Wall s' i (l.paired p) (-M (d+2)) (-(1 / M (d+2)))) :=
  (h.sign i l.other).map (by
    rintro s' ⟨o,b,p,v⟩
    refine ⟨o,b,p,fun t ht a => ⟨(b _ t ht a).1,?_⟩⟩
    exact (v t ht a).1.rev.transfer (by simp) rfl)

lemma Fit.trim (h : Fit M B d s) {I : Span}
    (w : Holds s i l I) (hw : I.bound (M d)) :
    Spread M B d (d+2) s (fun s' =>
      Off s s' i l.axis ∧ Bounded s' i (M (d+2)) ∧
      ∃ J : Span, J.sub I ∧ J.width ≤ 1 / M d ∧ Holds s' i l J) := by
  obtain ⟨m,hc,fw⟩ := Mesh.fine hw
  have buy (a) := ((h.fits i a).mono (show d ≤ d+1 by omega)).slice
    l m.g m.pos (by linarith) (show d+1 < d+2 by omega)
  refine (Clock.Run.many buy (by omega) (by omega) h.card).map ?_
  intro u hu
  choose v ev F f c using hu
  have sl (a t) (ht : t ∈ u) := c a t (ev a ht)
  refine ⟨Deck.of m.Index,
    (fun j : m.Index => s.setSlot u i (fun a => F a j)), ?_,?_,?_⟩
  · change (Fintype.card m.Index : ℝ) ≤ _
    rw [m.card, Nat.cast_mul, Nat.cast_ofNat]
    exact hc.trans ((le_div_iff₀ (M.pos _)).mpr
      ((mul_le_mul_of_nonneg_left (M.mono (show d ≤ d+1 by omega)) (M.nn _)).trans
      (M.step_mul (by omega))))
  · refine Scatter.slot (ι := m.Index) ?_ ?_
    · intro t ht a
      exact (Finset.sum_attach (bins m.n) (fun b => t (F a b))).trans (sl a t ht).sum
    · intro t ht j I
      obtain ⟨_,hp⟩ := (eventually_all.mpr (fun a => (sl a t ht).proj I j)).exists
      exact ⟨_,.piece _ _ _ _ _ (Set.mem_univ _),hp⟩
  · intro (j : m.Index)
    refine ⟨(h.mono (by omega)).slot (fun a => f a j),
      Off.slot (fun t ht a _ hl _ _ hz => (sl a t ht).zone hl hz j),
      fun k => Wall.slot (fun t ht a => (sl a t ht.2).short m.pos j k),
      m.cell j, m.sub j, fw j, Wall.slot fun t ht a => ?_⟩
    exact (sl a t ht.2).cell m.mono
      (by rw [m.left,m.right]; exact w t ht.1 a) j

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Gates.Fan
