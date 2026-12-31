module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Elementary.Extend
import OAI.NumberTheory.Langlands.RectangularProfile

/-!
# Elementary wires extracted from full MDS stations
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Station.Atlasing

open Set _root_.MeasureTheory Elementary
open scoped NNReal

variable {G ι : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [MeasurableSpace G] [BorelSpace G] [CompactSpace G]

private theorem kappa_le {δ : ℝ} (hδ : 0 < δ) {J : Arc} (h : Narrow δ J) (C : Patch G) :
    (TimeGroup.kappa G).real (rect J C) ≤ 2 * δ := by
  rcases isEmpty_or_nonempty J.set with hem|hne
  · have e : rect J C = ∅ := eq_empty_of_forall_notMem fun x hx => hem.false ⟨_, hx.1⟩
    rw [e, measureReal_empty]
    positivity
  obtain ⟨⟨x, hx⟩⟩ := hne
  let A : Set (TimeGroup G) := TimeGroup.rect (x-δ) (x+δ) univ
  have s : rect J C ⊆ A := by
    intro y hy
    refine ⟨?_, trivial⟩
    have hy : y.1.toAdd ∈ J.set := hy.1
    constructor <;> linarith [h _ hy _ hx, h _ hx _ hy]
  have hf : TimeGroup.kappa G A ≠ ⊤ := by simp [A, TimeGroup.kappa_rect]
  refine (measureReal_mono s hf).trans ?_
  rw [TimeGroup.kappa_real_rect]
  simp
  constructor <;> linarith

def span (A : ℝ) : ℝ := 1 / (|A| + 1)

theorem span_pos (A : ℝ) : 0 < span A := by unfold span; positivity

variable (G) in
def allows (n : ℕ) (J : Arc) (a : ℝ≥0) : Prop :=
  ∀ C : Patch G, (strip J C a).mass ≤ stationSize n

variable (G) in
theorem available (n : ℕ) {A : ℝ} {J : Arc} (h : Narrow (span A) J)
    {a : ℝ≥0} (ha : ↑a ≤ A) : allows G n J a := by
  intro C
  erw [strip, Profile.mass_strip]
  calc
    _ ≤ 2 * span A * (|A| + 1) := by
      gcongr
      · have := span_pos A
        positivity
      · exact kappa_le (span_pos A) h C
      · linarith [le_abs_self A]
    _ = 2 := by rw [mul_assoc, span, div_mul_cancel₀ _ (by positivity), mul_one]
    _ ≤ _ := by unfold stationSize; exact_mod_cast le_max_left 2 n

variable [LinearOrder ι] {K : WordKit} {D : Station G ι K} (m : D.MDS)

include m in
theorem place_le (n : ℕ) (i : ι) {J J' : Arc} {C C' : Patch G} {a a' : ℝ≥0}
    (j : J.set ⊆ J'.set) (c : C.set ⊆ C'.set) (le : a ≤ a') :
    D.slot n (place i J C a) ≤ D.slot n (place i J' C' a') := by
  rw [← sup_eq_right, ← m.sup]
  congr 1
  apply sup_eq_right.mpr
  intro y r
  rw [place_apply, place_apply]
  split
  · next h =>
    rw [ite_eq_left (show Has i J' C' y r from ⟨h.1, j h.2.1, c h.2.2⟩)]
    exact le
  · split <;> simp

def wire (n : ℕ) :
    Elementary.Wire G ι (K.sys (stationWord n)) (stationSize n) where
  scalar f := D.slot n (inflate G f)
  scalar_sup f g := by rw [inflate_sup, m.sup]
  scalar_len f := by rw [m.len, inflate_mass]
  allows _ := allows G n
  narrow A := ⟨span A, span_pos _, fun _ _ h _ l => available G n h l⟩
  X i J C a := D.slot n (place i J C a)
  full _ := by rw [inflate_strip]; rfl
  len h C := by rw [m.len, place, MP.mass_single, min_eq_right (h C)]
  nest_arc _ _ j _ := place_le m n _ j Subset.rfl le_rfl
  nest_patch _ _ _ c := place_le m n _ Subset.rfl c le_rfl
  nest_age _ _ le _ := place_le m n _ Subset.rfl Subset.rfl le
  cover {i J a} _ C := by
    have e : (⊤ : Patch G).set = C.set ∪ Cᶜ.set := (union_compl_self _).symm
    rw [← m.sup, ← (place_patch i J a e disjoint_compl_right).1]

theorem cell_eq (n : ℕ) (i : ι) (c : Cell G) (a : ℝ) :
    (wire m n).cell i c a = D.slot n (.single i (c.strip a)) := by
  rw [strip_cell]; rfl

/-- Shrink the list of "good cells" for availability. -/
def trimmed (D : Station G ι K) : Station G ι K :=
 { D with
    good := fun n A c => D.good n A c ∧ Narrow (span A) (arc c)
    fine := fun n A x => by
      obtain ⟨U, hU, h⟩ := D.fine n A x
      obtain ⟨V, hV, g⟩ := narrow_fine (span_pos A) x
      refine ⟨_, Filter.inter_mem hU hV, fun c hc => ?_⟩
      exact ⟨h _ (hc.trans inter_subset_left), g _ (hc.trans inter_subset_right)⟩
    early := fun h n s t _ hs ht gs gt => D.early h n s t hs ht gs.1 gt.1
    late := fun h n s t _ hs ht gs gt => D.late h n s t hs ht gs.1 gt.1
    weak := fun n c hc => D.weak n c hc.1 }

structure Nice (D : Station G ι K) : Prop where
  complete (n : ℕ) : CompleteSpace ((K.sys (stationWord n)).pred Mat.one)
  semicontinuous (j n) : LowerSemicontinuous
    (fun p : (K.sys (stationWord n)).pred Mat.one => D.gauge j (stationWord n) p)

variable (h : Nice D)

/-- Restrict full-profile slots to elementary data. -/
def input : Input G ι K where
  toStationBase := (trimmed D).toStationBase
  wire := wire m
  complete := h.complete
  semicontinuous := h.semicontinuous
  available g _ _ l := available G _ g.2 l
  fresh n _ _ hij _ _ _ _ := D.fresh n _ hij
  early hij n s t _ hs ht gs gt c _ hd hm := by
    rw [cell_eq, cell_eq]
    exact D.early hij n s t hs ht gs.1 gt.1 c hd hm
  late hij n s t _ hs ht gs gt c _ hd hm := by
    rw [cell_eq, cell_eq]
    exact D.late hij n s t hs ht gs.1 gt.1 c hd hm
  weak n c hc ε hε := by
    simp only [cell_eq]
    exact D.weak n c hc.1 ε hε

theorem expansion : Expansion (input m h) (trimmed D) :=
  ⟨rfl, fun _ _ => rfl, fun _ _ _ _ _ _ => rfl⟩

/-! Restriction in epochs -/

variable {κ : Type} [LinearOrder κ]

def restrict (D : Station G ι K) (e : κ ↪o ι) : Station G κ K where
  good := D.good
  fine := D.fine
  gauge i := D.gauge (e i)
  horizon j i := D.horizon (e j) (e i)
  scale hij := D.scale (e.strictMono hij)
  rect hij := D.rect (e.strictMono hij)
  depth hij := D.depth (e.strictMono hij)
  pays j _ _ i c d hi hd hc := D.pays _ (e ∘ i) c d (fun k => e.strictMono (hi k)) hd
    (fun _ _ hn he => hc hn (e.injective he))
  slot n f := D.slot n (f.mapDomain e)
  fresh n f i j hij := by
    rw [Finsupp.mapDomain_single]
    exact D.fresh n f (e.strictMono hij)
  early hij n s t _ hs ht gs gt c _ hd hm := by
    simp only [Finsupp.mapDomain_single]
    exact D.early (e.strictMono hij) n s t hs ht gs gt c hd hm
  late hij n s t _ hs ht gs gt c _ hd hm := by
    simp only [Finsupp.mapDomain_single]
    exact D.late (e.strictMono hij) n s t hs ht gs gt c hd hm
  weak n c hc ε hε := by
    simp only [Finsupp.mapDomain_single]
    exact (D.weak n c hc ε hε).mono (fun _ h j => h (e j))

include m in
theorem restrict_mds (e : κ ↪o ι) : (restrict D e).MDS where
  sup n f g := by simp only [restrict, MP.mapDomain_sup _ _ e.injective, m.sup]
  len n f := by simp only [restrict, m.len, MP.mass_mapDomain]

include h in
theorem restrict_nice (e : κ ↪o ι) : Nice (restrict D e) where
  complete := h.complete
  semicontinuous _ := h.semicontinuous _

def restrictInput (e : κ ↪o ι) : Input G κ K :=
  input (restrict_mds m e) (restrict_nice h e)

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Station.Atlasing
