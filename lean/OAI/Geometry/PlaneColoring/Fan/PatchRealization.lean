module

public import OAI.Geometry.PlaneColoring.Fan.StrictBeamCuts

/-! # Patches

We use a weak notion of connectedness of a filter germ (two-set
closed cover property). This unifies ordinary cells/genuine beams,
open bins (joins of beams), and ultralimit test beams. The thin cell
need not contain a sector, but any filter set contains a connected set
accumulating at the vertex, which suffices for most purposes. -/

@[expose] public section
noncomputable section
namespace OAI.Geometry.PlaneColoring.Fan
open Set Filter _root_.Topology
open scoped InnerProductSpace

structure Patch (x : ℂ) (l : Filter ℂ) : Prop where
  tends : l ≤ 𝓝[≠] x
  accum {s : Set ℂ} : s ∈ l → ∃ K ⊆ s, IsPreconnected K ∧ x ∈ closure K
  conn (a b : Set ℂ) : IsClosed a → IsClosed b → a ∪ b = univ →
    (∃ᶠ z in l, z ∈ a) → (∃ᶠ z in l, z ∈ b) → ∃ᶠ z in l, z ∈ a ∧ z ∈ b

namespace Patch

variable {x : ℂ} {l : Filter ℂ}

lemma neBot (h : Patch x l) : l.NeBot := by
  constructor
  intro e
  obtain ⟨K,hK,-,hx⟩ := h.accum (show ∅ ∈ l by simp [e])
  simp [subset_empty_iff.mp hK] at hx

lemma of_nice [l.NeBot] (h : Nice l) (hl : l ≤ 𝓝[≠] x) : Patch x l where
  tends := hl
  accum hs := by
    obtain ⟨U,hU,sub,-,hc⟩ := h _ hs
    have freq := (eventually_mem_set.mpr hU).frequently
    exact ⟨U, sub, hc, mem_closure_iff_frequently.mpr
      (freq.filter_mono (hl.trans nhdsWithin_le_nhds))⟩
  conn a b ha hb cov fa fb := by
    intro he
    obtain ⟨U,hU,sub,-,hc⟩ := h _ he
    obtain ⟨y,ya,yU⟩ := (fa.and_eventually (eventually_mem_set.mpr hU)).exists
    obtain ⟨z,zb,zU⟩ := (fb.and_eventually (eventually_mem_set.mpr hU)).exists
    obtain ⟨_,hu,hab⟩ := isPreconnected_closed_iff.mp hc a b ha hb
      (by simp [cov]) ⟨y,yU,ya⟩ ⟨z,zU,zb⟩
    exact sub hu hab

lemma of_beam (x θ) : Patch x (beam x θ) :=
  of_nice (nice_beam _ _) (beam_le_nhdsNE _ _)

lemma half (x θ t u) : Patch x (Cut.half x θ t u) :=
  of_nice (Cut.nice_half _ _ _ _) ((Cut.half_le ..).trans (beam_le_nhdsNE _ _))

lemma thin (x θ) : Patch x (Cut.thin x θ) :=
  of_nice (Cut.nice_thin _ _) ((Cut.thin_le ..).trans (beam_le_nhdsNE _ _))

end Patch

variable {x : ℂ} {I : Set ℝ} {P : ℂ → Prop}

def wedge (x : ℂ) (I : Set ℝ) : Filter ℂ := ⨆ θ : I, beam x θ

lemma beam_le_wedge {θ} (x : ℂ) (h : θ ∈ I) : beam x θ ≤ wedge x I :=
  le_iSup (fun t : I => beam x t) ⟨θ,h⟩

lemma frequently_wedge :
    (∃ᶠ z in wedge x I, P z) ↔ ∃ θ ∈ I, ∃ᶠ z in beam x θ, P z := by
  simp only [wedge,frequently_iSup,Subtype.exists, exists_prop]

lemma wedge_singleton (x θ) : wedge x {θ} = beam x θ := by
  apply le_antisymm _ (beam_le_wedge x (mem_singleton θ))
  apply iSup_le
  rintro ⟨_,h⟩
  obtain rfl := mem_singleton_iff.mp h
  exact le_rfl

lemma wedge_broad (x : ℂ) (h : I.Nonempty) : Broad x (wedge x I) :=
  fun _ hs => ⟨_,beam_le_wedge x h.some_mem hs⟩

lemma wedge_patch (x : ℂ) (h : IsConnected I) : Patch x (wedge x I) where
  tends := iSup_le fun _ => beam_le_nhdsNE _ _
  accum hs := by
    obtain ⟨_,h'⟩ := wedge_broad x h.nonempty _ hs
    exact (Patch.of_beam _ _).accum h'
  conn a b ha hb cov fa fb := by
    let S := fun s : Set ℂ => {θ | ∃ᶠ z in beam x θ, z ∈ s}
    have hc (s) : IsClosed (S s) := Cover.isClosed_freq_beam _ _
    have hs : I ⊆ S a ∪ S b := by
      intro θ _
      have : ∀ᶠ z in beam x θ, z ∈ a ∨ z ∈ b := .of_forall fun z =>
        show z ∈ a ∪ b by rw [cov]; trivial
      exact frequently_or_distrib.mp this.frequently
    obtain ⟨θ,hθ,fa,fb⟩ := isPreconnected_closed_iff.mp h.isPreconnected
      (S a) (S b) (hc a) (hc b) hs (frequently_wedge.mp fa) (frequently_wedge.mp fb)
    exact frequently_wedge.mpr ⟨_,hθ,(Patch.of_beam x θ).conn a b ha hb cov fa fb⟩

def scan (x : ℂ) (u : Ultrafilter ℝ) (f : ℝ → ℝ) : Filter ℂ :=
  (u : Filter ℝ).bind fun t => beam x (f t)

variable {u : Ultrafilter ℝ} {f : ℝ → ℝ}

lemma mem_scan {s : Set ℂ} :
    s ∈ scan x u f ↔ ∀ᶠ t in (u : Filter ℝ), s ∈ beam x (f t) := Iff.rfl

lemma frequently_scan :
    (∃ᶠ z in scan x u f, P z) ↔ ∀ᶠ t in (u : Filter ℝ), ∃ᶠ z in beam x (f t), P z := by
  rw [scan, frequently_bind, Ultrafilter.frequently_iff_eventually]

lemma scan_broad (x u f) : Broad x (scan x u f) := by
  intro s hs
  obtain ⟨_,h⟩ := (mem_scan.mp hs).exists
  exact ⟨_,h⟩

lemma scan_patch (x u f) : Patch x (scan x u f) where
  tends _ hs := mem_scan.mpr (.of_forall fun _ => beam_le_nhdsNE _ _ hs)
  accum hs := by
    obtain ⟨_,h⟩ := scan_broad _ _ _ _ hs
    exact (Patch.of_beam _ _).accum h
  conn a b ha hb cov fa fb := frequently_scan.mpr <|
    ((frequently_scan.mp fa).and (frequently_scan.mp fb)).mono
      fun _ h => (Patch.of_beam _ _).conn a b ha hb cov h.1 h.2

/-! ### Patch data -/

def Seen (H : Cover) (l : Filter ℂ) (a : Color) :=
  ∃ᶠ z in l, z ∈ H a

def Runs (H : Cover) (x : ℂ) (l : Filter ℂ) (a : Color) :=
  ∃ᶠ z in l, z ∈ connectedComponentIn (H a) x

def Meets (H : Cover) (l : Filter ℂ) (p : Palette) :=
  ∃ᶠ z in l, PairHas p (H.Edge z)

def Mixed (H : Cover) (l : Filter ℂ) :=
  ∃ a b, a ≠ b ∧ Seen H l a ∧ Seen H l b

variable {H : Cover} {l : Filter ℂ} {a b : Color} {p : Palette}

lemma Seen.mem (h : Seen H l a) (hl : l ≤ 𝓝[≠] x) : a ∈ H.M x :=
  H.mem_M.mpr <| isClosed_iff_frequently.mp (H.closed a) _
    (Frequently.filter_mono h (hl.trans nhdsWithin_le_nhds))

lemma Runs.seen (h : Runs H x l a) : Seen H l a :=
  Frequently.mono h fun _ hz => connectedComponentIn_subset _ _ hz

lemma Runs.through (h : Runs H x l a) (hl : l ≤ 𝓝[≠] x) : H.Through x a :=
  Cover.freq_beam_of_nhdsNE (Frequently.filter_mono h hl)

lemma Meets.freq (h : Meets H l p) (e : p = {a,b}) :
    ∃ᶠ z in l, H.Edge z a b :=
  Frequently.mono h fun _ hz => hz.getEdge e

lemma Meets.seen (h : Meets H l p) (e : p = {a,b}) : Seen H l a :=
  (h.freq e).mono fun _ hz => H.mem_M.mp hz.left

lemma Meets.card (h : Meets H l p) : p.card = 2 := by
  obtain ⟨_,hw⟩ := Frequently.exists h
  exact hw.card

lemma Meets.edge (h : Meets H l p) (hl : l ≤ 𝓝[≠] x) : PairHas p (H.Edge x) := by
  obtain ⟨a,b,ne,e⟩ := Finset.card_eq_two.mp h.card
  exact ⟨_,_,ne,e,isClosed_iff_frequently.mp (H.isClosed_edge _ _) _
    ((h.freq e).filter_mono (hl.trans nhdsWithin_le_nhds))⟩

lemma eventually_seen (H : Cover) (l : Filter ℂ) :
    ∀ᶠ z in l, ∀ a ∈ H.M z, Seen H l a := by
  apply eventually_all.mpr
  intro a
  by_cases h : Seen H l a
  · exact .of_forall fun _ _ => h
  exact (not_frequently.mp h).mono fun _ hn hm => False.elim (hn (H.mem_M.mp hm))

lemma eventually_mem_of_unique (h : ∀ b, Seen H l b → b = a) :
    ∀ᶠ z in l, a ∈ H.M z := by
  filter_upwards [eventually_seen H l] with z hz
  obtain ⟨b,hb⟩ := H.cover z
  rwa [← h b (hz b (H.mem_M.mpr hb)), H.mem_M]

namespace Patch

lemma exists_seen (hl : Patch x l) (H : Cover) : ∃ a, Seen H l a := by
  have := hl.neBot
  exact frequently_exists.mp (Eventually.of_forall H.cover).frequently

lemma runs (hl : Patch x l) (h : ∀ b, Seen H l b → b = a) : Runs H x l a := by
  intro hn
  obtain ⟨K,hK,hc,hx⟩ := hl.accum ((eventually_mem_of_unique h).and hn)
  have hs : K ⊆ H a := fun _ hz => H.mem_M.mp (hK hz).1
  obtain ⟨z,hz⟩ := closure_nonempty_iff.mp ⟨_,hx⟩
  exact (hK hz).2 (hc.closure.subset_connectedComponentIn hx
    (closure_minimal hs (H.closed a)) (subset_closure hz))

lemma partner (hl : Patch x l) (hm : Mixed H l) (ha : Seen H l a) :
    ∃ b, b ≠ a ∧ Meets H l {a,b} := by
  let S := ⋃ b, ⋃ (_ : b ≠ a), H b
  have hc : IsClosed S := isClosed_iUnion_of_finite fun _ =>
    isClosed_iUnion_of_finite fun _ => H.closed _
  have mem {b} (ne : b ≠ a) : H b ⊆ S := subset_biUnion_of_mem (s := {b | b ≠ a}) ne
  have cov : H a ∪ S = univ := by
    apply eq_univ_of_forall
    intro z
    obtain ⟨b,hb⟩ := H.cover z
    by_cases e : b = a
    · exact .inl (e ▸ hb)
    exact .inr (mem e hb)
  have fb : ∃ᶠ z in l, z ∈ S := by
    obtain ⟨b,c,ne,hb,hc⟩ := hm
    by_cases e : b = a
    · subst b; exact Frequently.mono hc fun _ hz => mem (Ne.symm ne) hz
    exact Frequently.mono hb fun _ hz => mem e hz
  have f : ∃ᶠ z in l, ∃ b, H.Edge z a b := by
    apply (hl.conn _ _ (H.closed a) hc cov ha fb).mono
    rintro z ⟨za,zb⟩
    simp only [S,mem_iUnion] at zb
    obtain ⟨c,ne,zc⟩ := zb
    rw [← H.mem_M] at za zc
    exact H.exists_edge (Finset.one_lt_card.mpr ⟨_,zc,_,za,ne⟩) za
  obtain ⟨b,hb⟩ := frequently_exists.mp f
  obtain ⟨_,he⟩ := hb.exists
  exact ⟨b,he.ne.symm,hb.mono fun _ hz => ⟨_,_,he.ne,rfl,hz⟩⟩

end Patch

lemma Broad.solid (hl : Broad x l) (h : ∀ b, Seen H l b → b = a) : H.Solid x a :=
  let ⟨_,hs⟩ := hl _ (eventually_mem_of_unique h)
  Cover.solid_of_beam hs

end OAI.Geometry.PlaneColoring.Fan
