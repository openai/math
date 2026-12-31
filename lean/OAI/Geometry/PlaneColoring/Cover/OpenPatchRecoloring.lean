module

public import OAI.Geometry.PlaneColoring.Cover.BlockerProperties

/-!
# Perturbing the cover on open patches

For using persistence properties. Each step: paint **one** open patch with
one color. To preserve the desired property under this operation (even
repeatedly), work in a fixed set and in a fixed tube in the cover space.
See `InPaintTube.repaint`.
-/

@[expose] public section

noncomputable section

open Filter Set _root_.Topology

namespace OAI.Geometry.PlaneColoring.Cover

variable (H : Cover) {x y : ℂ} {a b : Color} {K L U P : Set ℂ}

/-- Typical smallness argument for a patch. -/
lemma half_disk {z : ℂ} (hx : x ∈ Metric.ball z (1/2)) (hy : y ∈ Metric.ball z (1/2)) :
    dist x y < 1 := by
  have h := add_lt_add (Metric.mem_ball.mp hx) (Metric.mem_ball.mp hy)
  rw [add_halves] at h
  exact (dist_triangle_right x y z).trans_lt h

/-- Key properties of the result of painting `P` with `a`. -/
structure Repainted (H G : Cover) (a : Color) (P : Set ℂ) : Prop where
  filled : P ⊆ interior (G a)
  shrink {b : Color} (hne : b ≠ a) : G b ⊆ H b
  agree : AgreeOff (closure P) G H

/-- If we paint over `b` on `U`, no `b` remains there. -/
lemma Repainted.erase {H G : Cover} (h : Repainted H G a P) (hne : b ≠ a)
    (ho : IsOpen U) (hP : U ∩ interior (H b) ⊆ P) : G b ⊆ Uᶜ := by
  rw [← G.regular]
  refine closure_minimal (fun x hx hxU => hne (G.unique hx (h.filled (hP ?_)))) ho.isClosed_compl
  exact ⟨hxU, interior_mono (h.shrink hne) hx⟩

private lemma disjoint_lift (ho : IsOpen L) (hd : Disjoint K L) :
    Disjoint (interior (closure K)) (interior (closure L)) :=
  (((hd.closure_left ho).mono_left interior_subset).closure_right isOpen_interior).mono_right
    interior_subset

private lemma proper_lift (ho : IsOpen K) (hp : ∀ x ∈ K, ∀ y ∈ K, dist x y ≠ 1)
    (hx : x ∈ interior (closure K)) (hy : y ∈ interior (closure K)) : dist x y ≠ 1 := by
  intro hd
  let f := Homeomorph.addRight (y - x)
  have he : f x = y := add_sub_cancel x y
  have dis : Disjoint K (f ⁻¹' K) := by
    rw [disjoint_left]
    intro z hz hz'
    apply hp z hz (f z) hz'
    change dist z (z + (y - x)) = 1
    rw [dist_comm, dist_eq_norm, add_sub_cancel_left, ← dist_eq_norm, dist_comm, hd]
  have h := disjoint_lift (ho.preimage f.continuous) dis
  rw [← Homeomorph.preimage_closure, ← Homeomorph.preimage_interior] at h
  exact disjoint_left.mp h hx (show f x ∈ _ by rwa [he])

private lemma retained (hx : x ∈ H a) (hc : IsClosed K) (hout : x ∉ K) :
    x ∈ closure (interior (H a) \ K) :=
  mem_closure_iff_frequently.mpr
    ((H.frequently_interior hx).and_eventually (hc.isOpen_compl.eventually_mem hout))

private lemma exists_repainted (ho : IsOpen P)
    (hp : ∀ x ∈ P, ∀ y ∈ P, dist x y ≠ 1)
    (hs : ∀ x ∈ P, ∀ y ∈ interior (H a), dist x y ≠ 1) :
    ∃ G, Repainted H G a P := by
  let Q (c : Color) := {_x | c = a} ∩ P ∪ (interior (H c) \ closure P)
  have oq (c : Color) : IsOpen (Q c) :=
    (isOpen_const.inter ho).union (isOpen_interior.sdiff isClosed_closure)
  have sub : P ⊆ Q a := fun _ hx => .inl ⟨rfl, hx⟩
  have agree (x : ℂ) (hx : x ∉ closure P) (c : Color) :
      x ∈ closure (Q c) ↔ x ∈ H c := by
    constructor
    · have h : Q c ⊆ closure P ∪ H c :=
        union_subset_union (inter_subset_right.trans subset_closure) (sdiff_subset.trans interior_subset)
      exact fun hc => (closure_minimal h (isClosed_closure.union (H.closed c)) hc).resolve_left hx
    · exact fun hc => closure_mono subset_union_right (H.retained hc isClosed_closure hx)
  refine ⟨⟨fun c => closure (Q c), ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, agree⟩⟩
  · intro x
    by_cases hx : x ∈ closure P
    · exact ⟨a, closure_mono sub hx⟩
    obtain ⟨c,hc⟩ := H.cover x
    exact ⟨c, (agree x hx c).mpr hc⟩
  · exact fun c => Subset.antisymm (closure_minimal interior_subset isClosed_closure)
      (closure_mono ((oq c).subset_interior_iff.mpr subset_closure))
  · intro x c d hc hd
    by_contra hne
    have h : Disjoint (Q c) (Q d) := by
      rw [disjoint_left]
      rintro z (hz|hz) (hz'|hz')
      · exact hne (Eq.trans hz.1 (Eq.symm hz'.1))
      · exact hz'.2 (subset_closure hz.2)
      · exact hz.2 (subset_closure hz'.2)
      · exact hne (H.unique hz.1 hz'.1)
    exact disjoint_left.mp (disjoint_lift (oq d) h) hc hd
  · intro x y c
    refine proper_lift (oq c) ?_
    rintro z (hz|hz) w (hw|hw)
    · exact hp z hz.2 w hw.2
    · exact hs z hz.2 w ((show c = a from hz.1) ▸ hw.1)
    · rw [dist_comm]; exact hs w hw.2 z ((show c = a from hw.1) ▸ hz.1)
    · exact H.proper hz.1 hw.1
  · exact ho.subset_interior_iff.mpr (sub.trans subset_closure)
  · intro b hne
    refine closure_minimal (show Q b ⊆ H b from ?_) (H.closed b)
    rintro z (hz|hz)
    · exact absurd hz.1 hne
    · exact interior_subset hz.1

/-- Agreement with the original cover off a fixed closed set, and
current regions within a fixed closed tube. -/
def InPaintTube (H : Cover) (B : Set ℂ) (V : Color → Set ℂ) (K : Cover) : Prop :=
  AgreeOff (closure B) K H ∧ ∀ c, K c ⊆ closure (V c)

variable {B : Set ℂ}

lemma InPaintTube.repaint {H K : Cover} {V : Color → Set ℂ} (h : InPaintTube H B V K)
    (a : Color) (P : Set ℂ)
    (ho : IsOpen P) (hsub : P ⊆ B ∩ V a)
    (hp : ∀ x ∈ P, ∀ y ∈ P, dist x y ≠ 1)
    (hs : ∀ x ∈ P, ∀ y ∈ interior (K a), dist x y ≠ 1) :
    ∃ G, Repainted K G a P ∧ InPaintTube H B V G := by
  obtain ⟨G, r⟩ := K.exists_repainted ho hp hs
  refine ⟨G, r, ?_, ?_⟩
  · intro x hx c
    have hout : x ∉ closure P := fun hxP =>
      hx (closure_mono (hsub.trans inter_subset_left) hxP)
    exact (r.agree x hout c).trans (h.1 x hx c)
  intro c
  by_cases e : c = a
  · subst c
    intro x hx
    by_cases hxP : x ∈ closure P
    · exact closure_mono (hsub.trans inter_subset_right) hxP
    exact h.2 a ((r.agree x hxP a).mp hx)
  · exact (r.shrink e).trans (h.2 c)

private lemma open_contains_tube {W : Set Cover} (hw : IsOpen W) (h : H ∈ W) :
    ∃ V : Color → Set ℂ, (∀ a, IsOpen (V a)) ∧ (∀ a, H a ⊆ V a) ∧
      ∀ K : Cover, (∀ a, K a ⊆ V a) → K ∈ W := by
  change TopologicalSpace.GenerateOpen _ W at hw
  induction hw with
  | basic _ hb =>
    obtain ⟨a, B, hB, rfl⟩ := hb
    refine ⟨fun b => if b = a then Bᶜ else univ, ?_, ?_, ?_⟩
    · intro b
      dsimp only
      split
      · exact hB.isClosed.isOpen_compl
      · exact isOpen_univ
    · intro b
      dsimp only
      split
      · subst b
        exact disjoint_left.mp h
      · exact subset_univ _
    · intro K hK
      exact disjoint_left.mpr (show K a ⊆ Bᶜ by simpa only [ite_true] using hK a)
  | univ =>
    exact ⟨fun _ => univ, fun _ => isOpen_univ, fun _ => subset_univ _, fun _ _ => trivial⟩
  | inter _ _ _ _ ih jh =>
    obtain ⟨V, oV, hV, hV'⟩ := ih h.1
    obtain ⟨T, oT, hT, hT'⟩ := jh h.2
    exact ⟨fun a => V a ∩ T a, fun a => (oV a).inter (oT a),
      fun a => subset_inter (hV a) (hT a), fun K hK =>
      ⟨hV' K (fun a => (hK a).trans inter_subset_left),
        hT' K (fun a => (hK a).trans inter_subset_right)⟩⟩
  | sUnion S _ ih =>
    obtain ⟨s, hs, hs'⟩ := h
    obtain ⟨V, oV, hV, hV'⟩ := ih s hs hs'
    exact ⟨V, oV, hV, fun K hK => ⟨s, hs, hV' K hK⟩⟩

/-- Set up an invariant for repainting. -/
lemma paint_tube {R : Cover → Prop}
    (h : ∀ᶠ G in 𝓝 H, AgreeOff (closure B) G H → R G) :
    ∃ V : Color → Set ℂ, (∀ c, IsOpen (V c)) ∧ (∀ c, H c ⊆ V c) ∧
      InPaintTube H B V H ∧ (∀ G, InPaintTube H B V G → R G) := by
  obtain ⟨_, hsub, ho, hm⟩ := mem_nhds_iff.mp h
  obtain ⟨W, oW, hW, hW'⟩ := H.open_contains_tube ho hm
  choose V oV hV hcl using fun c => normal_exists_closure_subset (H.closed c) (oW c) (hW c)
  exact ⟨V, oV, hV, ⟨fun _ _ _ => .rfl, fun c => (hV c).trans subset_closure⟩,
    fun G g => hsub (hW' G (fun c => (g.2 c).trans (hcl c))) g.1⟩

lemma eventually_unit_free (hc : IsClosed K)
    (h : ¬ ∃ y, dist x y = 1 ∧ y ∈ K) :
    ∀ᶠ z in 𝓝 x, ∀ y ∈ K, dist z y ≠ 1 := by
  have hs : ({x} : Set ℂ) ×ˢ Metric.sphere (0 : ℂ) 1 ⊆ {p | p.1 + p.2 ∉ K} := by
    rintro ⟨x', v⟩ ⟨(rfl : x' = x), hv⟩ ha
    refine h ⟨_, ?_, ha⟩
    simpa using hv
  obtain ⟨U, V, oU, -, hU, hV, hsub⟩ := generalized_tube_lemma isCompact_singleton
    (isCompact_sphere _ _) (hc.isOpen_compl.preimage (continuous_fst.add continuous_snd)) hs
  filter_upwards [oU.mem_nhds (hU (mem_singleton x))] with z hz y hy hd
  have hv : y - z ∈ V := hV (by rwa [Metric.mem_sphere, dist_zero_right, ← dist_eq_norm, dist_comm])
  exact (@hsub (z,y-z) ⟨hz,hv⟩) (show z + (y-z) ∈ K by rwa [add_sub_cancel])

lemma eventually_no_contact
    (h : ¬ ∃ y, dist x y = 1 ∧ a ∈ H.M y) :
    ∀ᶠ z in 𝓝 x, ∀ y ∈ H a, dist z y ≠ 1 := by
  simp only [H.mem_M] at h
  exact eventually_unit_free (H.closed a) h

end OAI.Geometry.PlaneColoring.Cover
