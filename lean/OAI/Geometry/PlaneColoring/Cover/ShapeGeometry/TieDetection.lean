module

public import OAI.Geometry.PlaneColoring.Cover.ShapeGeometry.PaletteTests
public import OAI.Geometry.PlaneColoring.Cover.ShapeGeometry.ReturnDetection
public import OAI.Geometry.PlaneColoring.Cover.KnotRules

/-!
# An analytic marker for an N tie

By the intrinsic test each wide diagonal has positive witnesses; even
the cold conditions on a proposed location are Borel. The marker is
defined on all covers and decoded only in covers modeling the signature
rules.
-/

@[expose] public section
noncomputable section

open Set Filter _root_.Topology

namespace OAI.Geometry.PlaneColoring.Cover.ShapeGeometry.Marker

private def Cold (H : Cover) (x y : ℂ) (s : ℝ) : Prop :=
  ∀ p, H.Blocker x p → Disjoint p (H.M y) → ¬(∃ᶠ u in 𝓝 s, H.Reading x u p)

private def Test (H : Cover) (x : ℂ) (d : Palette) (t : ℝ) : Prop :=
  let y := x + ray t
  (¬H.Crown y ∧ H.Live y d ∧ ¬(∀ᶠ s in 𝓝 t, d ⊆ H.M (x + ray s))) ∨
  (H.Crown y ∧ H.Blocker y d ∧ Cold H x y (t+1) ∧ Cold H x y (t-1))

private lemma wide_iff (H : Cover) (x d) : H.WideTest x d ↔ ∃ t, Test H x d t := by
  constructor
  · rintro ⟨_,(⟨a,b,t,rfl,c⟩ | ⟨a,b,t,rfl,c⟩)⟩
    · exact ⟨t,.inl ⟨a,b,c⟩⟩
    · exact ⟨t,.inr ⟨a,b,c _ (.inl rfl), c _ (.inr rfl)⟩⟩
  · rintro ⟨t,(⟨a,b,c⟩ | ⟨a,b,c,d⟩)⟩
    · exact ⟨_,.inl ⟨a,b,t,rfl,c⟩⟩
    · refine ⟨_,.inr ⟨a,b,t,rfl,?_⟩⟩
      rintro _ (rfl|rfl)
      · exact c
      · exact d

def Links (H : Cover) (x y : ℂ) : Prop :=
  H.Crown x ∧ ∃ d, (H.Blocker x d ∧ H.WideTest x d) ∧ H.M x \ d ⊆ H.M y

def Tie (H : Cover) (x y : ℂ) : Prop :=
  dist x y = 1 ∧ Links H x y ∧ Links H y x

private lemma links_iff (H : Cover) [H.SignatureRules] (x y) :
    Links H x y ↔ H.Crown x ∧ H.narrow x ⊆ H.M y := by
  unfold Links narrow
  apply and_congr_right
  intro c
  simp_rw [c.wide_test_iff, exists_eq_left]

lemma tie_iff (H : Cover) [H.SignatureRules] (x y) : Tie H x y ↔ H.NTie x y := by
  simp_rw [Tie, links_iff]
  exact ⟨fun ⟨d,⟨a,b⟩,c,e⟩ => ⟨⟨a,c,d⟩,b,e⟩,
    fun t => ⟨t.dist_eq,⟨t.leftC,t.left_sub⟩,t.rightC,t.right_sub⟩⟩

section Seen
variable {X : Type*} [MeasurableSpace X] {H : X → Cover} {x y : X → ℂ}
  (h : Measurable H) (hx : Measurable x)
include h hx

private lemma cold (hy : Measurable y) {s : X → ℝ} (hs : Measurable s) :
    Measurable fun i => Cold (H i) (x i) (y i) (s i) := by
  apply Measurable.forall
  intro p
  exact (blocker_test h hx p).imp ((via_M h hy (Disjoint p)).imp (freq_test h hx hs p).not)

private lemma test {t : X → ℝ} (ht : Measurable t) (d) :
    Measurable fun i => Test (H i) (x i) d (t i) :=
  let hy := hx.add (continuous_ray.measurable.comp ht)
  let c := crown_test h hy
  .or (.and c.not (.and (live_test h hy d) (cover_test h hx ht d).not))
    (.and c (.and (blocker_test h hy d) (.and (cold h hx hy (ht.add measurable_const))
      (cold h hx hy (ht.sub measurable_const)))))

variable [TopologicalSpace X] [PolishSpace X] [BorelSpace X]

private lemma seen_wide (d : Palette) : Seen fun i => (H i).WideTest (x i) d := by
  simp_rw [wide_iff]
  exact .proj (.borel (test (h.comp measurable_fst) (hx.comp measurable_fst) measurable_snd d))

private lemma seen_links (hy : Measurable y) :
    Seen fun i => Links (H i) (x i) (y i) := by
  refine .and (.borel (crown_test h hx)) (.ex fun d =>
    .and (.and (.borel (blocker_test h hx d)) (seen_wide h hx d)) (.borel ?_))
  exact (measurable_of_countable (fun t : Palette × Palette => t.1 \ d ⊆ t.2)).comp
    ((test_M h hx).prodMk (test_M h hy))

lemma seen_tie (hy : Measurable y) : Seen fun i => Tie (H i) (x i) (y i) :=
  .and (.borel ((hx.dist hy).eq measurable_const))
    (.and (seen_links h hx hy) (seen_links h hy hx))

end Seen

section Shift
variable (H : Cover) (z : ℂ)

private lemma shift_M (x) : (H.shift z).M x = H.M (x+z) := by ext; simp [mem_M]

private lemma slide (x : ℂ) (t) : x + ray t + z = x + z + ray t := add_right_comm ..

private lemma shift_read (x t p) :
    (H.shift z).Reading x t p ↔ H.Reading (x+z) t p := by
  simp_rw [Reading, shift_M, slide z]

private lemma shift_block (x p) :
    (H.shift z).Blocker x p ↔ H.Blocker (x+z) p := by simp_rw [Blocker, Letter, shift_read]

private lemma shift_crown (x) :
    (H.shift z).Crown x ↔ H.Crown (x+z) := by simp_rw [Crown, D, shift_M, shift_block]

private lemma shift_wide (x d) :
    (H.shift z).WideTest x d ↔ H.WideTest (x+z) d := by
  simp only [wide_iff, Test, Cold, shift_crown, dict_live, shift_block, shift_read,
    shift_M, slide z]

lemma shift_tie (x y) : Tie (H.shift z) x y ↔ Tie H (x+z) (y+z) := by
  simp only [Tie, Links, dist_add_right, shift_crown, shift_block, shift_wide, shift_M]

end Shift
end OAI.Geometry.PlaneColoring.Cover.ShapeGeometry.Marker
