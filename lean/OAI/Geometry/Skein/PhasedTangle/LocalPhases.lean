import OAI.Topology.HermitianLine.LocalFrames

/-!
Local phase functions determine a Hermitian line on the interior of a tangle domain.
-/

namespace OAI.Geometry.Skein.PhasedTangle

noncomputable section

open Set Function Filter _root_.Topology OAI.Topology.HermitianLine

structure LocalPhases where
  charts : Set ℕ
  charts_nonempty : charts.Nonempty
  sections : ℕ → Circle

instance : One LocalPhases :=
  ⟨⟨{0}, ⟨0, rfl⟩, 1⟩⟩

def LocalPhases.index (w : LocalPhases) : ℕ := w.charts_nonempty.choose

theorem LocalPhases.index_mem (w : LocalPhases) : w.index ∈ w.charts :=
  w.charts_nonempty.choose_spec

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

abbrev sectionOf (B : X → LocalPhases) (n : ℕ) : X → Circle := fun x => (B x).sections n

def line (B : X → LocalPhases) : Line X :=
  Line.model fun x => sectionOf B (B x).index

theorem line_index (B : X → LocalPhases) (s : Set X) (x : X) :
    (line B).SectionWithinAt (sectionOf B (B x).index) s x := rfl

theorem line_const (b : LocalPhases) : line (fun _ : X => b) = 1 :=
  Line.eqOn_univ.mp fun x _ =>
    (line_index _ _ x).symm.trans <| Line.within_one.mpr continuousWithinAt_const

theorem line_one : line (1 : X → LocalPhases) = 1 := line_const 1

def RegularAt (B : X → LocalPhases) (s : Set X) (x : X) : Prop :=
  ∀ n ∈ (B x).charts,
    {y | n ∈ (B y).charts} ∈ 𝓝[s] x ∧
    (line B).SectionWithinAt (sectionOf B n) s x

def Regular (B : X → LocalPhases) (s : Set X) : Prop :=
  ∀ x ∈ s, RegularAt B s x

theorem regular_const (b : LocalPhases) (s : Set X) : Regular (fun _ => b) s :=
  fun _ _ _ hn => ⟨univ_mem' (fun _ => hn), by rw [line_const, Line.within_one]; exact continuousWithinAt_const⟩

variable {B C : X → LocalPhases} {s t : Set X} {x : X} {f : Y → X} {y : Y} {v : Set Y}

theorem Regular.locallyTrivial (h : Regular B s) : (line B).LocallyTrivialOn s := by
  intro x hx
  refine ⟨sectionOf B (B x).index, _, inter_mem self_mem_nhdsWithin (h x hx _ (B x).index_mem).1,
    fun z hz => (h z hz.1 _ hz.2).2.mono inter_subset_left⟩

theorem view_line_congr (hx : x ∈ s) (e : B =ᶠ[𝓝[s] x] C) :
    Line.view s x (line B) = Line.view s x (line C) :=
  (line_index B s x).symm.trans <|
    (line_index C s x).congr' hx (e.mono <| fun _ he => by
      simp only [sectionOf, he, e.eq_of_nhdsWithin hx])

theorem view_line_comp (B : X → LocalPhases) (hf : ContinuousWithinAt f v y) :
    Line.view v y (line (B ∘ f)) = Line.view v y ((line B).pull f) :=
  ((line_index _ v y).symm.trans ((line_index B univ _).pull hf (mapsTo_univ ..)))

theorem line_comp (B : X → LocalPhases) (hf : ContinuousOn f v) :
    (line (B ∘ f)).EqOn ((line B).pull f) v :=
  fun _ hy => view_line_comp _ (hf _ hy)

theorem RegularAt.comp (h : RegularAt B s (f y)) (hf : Tendsto f (𝓝[v] y) (𝓝[s] (f y))) :
    RegularAt (B ∘ f) v y := by
  intro n hn
  obtain ⟨hn, h⟩ := h n hn
  refine ⟨hf hn, ?_⟩
  rw [Line.SectionWithinAt, view_line_comp B (hf.mono_right nhdsWithin_le_nhds)]
  exact h.pull' hf

theorem RegularAt.enlarge (h : RegularAt B s x) (hs : s ∈ 𝓝[t] x) : RegularAt B t x :=
  h.comp (f := id) (tendsto_id'.mpr (nhdsWithin_le_of_mem hs))

theorem RegularAt.congr (h : RegularAt B s x) (hx : x ∈ s)
    (e : B =ᶠ[𝓝[s] x] C) : RegularAt C s x := by
  intro n hn
  obtain ⟨hn, h⟩ := h n (e.eq_of_nhdsWithin hx ▸ hn)
  constructor
  · filter_upwards [hn, e] with y hy he
    exact he ▸ hy
  · rw [Line.SectionWithinAt, ←view_line_congr hx e]
    exact h.congr' hx (e.mono fun _ he => congrArg (·.sections n) he.symm)

theorem Regular.comp (h : Regular B s) (hf : ContinuousOn f v) (hm : MapsTo f v s) :
    Regular (B ∘ f) v :=
  fun _ hy => (h _ (hm hy)).comp ((hf _ hy).tendsto_nhdsWithin hm)

theorem Regular.congr (h : Regular B s) (e : EqOn B C s) : Regular C s :=
  fun _ hx => (h _ hx).congr hx (mem_of_superset self_mem_nhdsWithin e)

end

end OAI.Geometry.Skein.PhasedTangle
