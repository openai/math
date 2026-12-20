module
public import OAI.NumberTheory.BSD.RADCOM.C08.Split.Correct
import OAI.NumberTheory.BSD.RADCOM.C08.Split.PairVenue
import OAI.NumberTheory.BSD.RADCOM.C08.Split.Arena
import OAI.NumberTheory.BSD.RADCOM.C08.Split.Good

/-!
# Synchronization

We realize an exchangeable bipartite law as a joint label in an arena,
by commutation from the test condition. Apply alignability; resulting
equivariant labels descend. Restrict to the good vertices.
-/

noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Split
open Sheet Venue Exchange Label MeasureTheory

section

variable {C : Sheet} [C.Tensor] [C.Rectangle] [C.Length] [C.ProductLength] [C.Complete]
  {B H : C.Ob} {K : Type} [MeasurableSpace K]

private theorem via_col {ι : Type} {V : Venue C ι}
    (x y z : V.Patch B) (u v : V.Patch H)
    (d : x ♢ y) (e : u ♢ v) (f : z ♢ u ⋈ v) (g : x ⋈ y ♢ z ⋈ (u ⋈ v))
    {T : Label (B * B * H).End K} (ht : TestCol T) :
    ((x ⋈ z ⋈ u).incl.lab T).Commutes ((y ⋈ z ⋈ v).incl.lab T) := by
  rw [← Patch.test₁ d e f g, ← Patch.test₂ d e f g, Slot.comp_lab, Slot.comp_lab]
  exact Slot.lab_commutes _ ht

namespace Arena

variable (A : Arena B H) {T : Label (B * B * H).End K}

private def entry (T : Label (B * B * H).End K) (i k : ℕ) : Label A.V.obj.End K :=
  (A.r i ⋈ A.c k ⋈ A.h i k).incl.lab T

private theorem commute (ht : Test T) :
    Pairwise fun i j : ℕ × ℕ => (A.entry T i.1 i.2).Commutes (A.entry T j.1 j.2) := by
  rintro ⟨i, k⟩ ⟨j, l⟩ e
  change (A.entry T i k).Commutes (A.entry T j l)
  by_cases p : i = j
  · subst j
    have : k ≠ l := by simpa using e
    have h := via_col (A.c k) (A.c l) (A.r i) (A.h i k) (A.h i l)
      (by wt) (by wt) (by wt) (by wt) ht.row
    rwₒ [← Slot.comp_lab, Patch.revTest, ← Slot.comp_lab, Patch.revTest] at h
    exact h
  by_cases q : k = l
  · subst l
    exact via_col (A.r i) (A.r j) (A.c k) (A.h i k) (A.h j k)
      (by wt) (by wt) (by wt) (by wt) ht.col
  exact Patch.commutes (by wt) T T

variable [MetricSpace K] [CompactSpace K] [BorelSpace K]

private def joint (T : Label (B * B * H).End K) : Label A.V.obj.End (Grid K) :=
  Label.pi fun i => A.entry T i.1 i.2

private theorem coord_joint (ht : Test T) (i : ℕ × ℕ) :
    (A.joint T).coord i = A.entry T i.1 i.2 :=
  coord_pi (A.commute ht) i

omit [MetricSpace K] [CompactSpace K] [BorelSpace K] in
private theorem meas_shift (p q) : Measurable (shift (K := K) p q) :=
  Measurable.of_eval fun _ => measurable_pi_apply _

private theorem equiv (ht : Test T) (p q : Equiv.Perm ℕ) :
    (A.motion p q).RelLab (A.joint T) ((A.joint T).map (shift p q)) := by
  apply Shift.RelLab.pi
  intro i
  have e : ((A.joint T).map (shift p q)).coord i =
      (A.joint T).coord (p i.1, q i.2) :=
    (A.joint T).map_map (measurable_pi_apply i) (meas_shift p q)
  rw [e, A.coord_joint ht, A.coord_joint ht]
  have h := (A.motion p q).relLab_cylinder (A.r i.1 ⋈ A.c i.2 ⋈ A.h i.1 i.2) T
  simp only [Shift.move_join, move_r, move_c, move_h] at h
  exact h

private theorem symm (ht : Test T) : SymGrid (A.joint T).prob :=
  fun p q _ _ => ⟨meas_shift p q, by
    rw [← Label.prob_map _ (meas_shift p q), ← (A.equiv ht p q).prob]⟩

private theorem equiv_map (ht : Test T) (p q : Equiv.Perm ℕ)
    {G : Type} [MeasurableSpace G] {u v : Grid K → G}
    (hu : Measurable u) (hv : Measurable v)
    (eqn : ∀ᵐ x ∂(A.joint T).prob, u (shift p q x) = v x) :
    (A.motion p q).RelLab ((A.joint T).map u) ((A.joint T).map v) := by
  rw [Label.ae_prob] at eqn
  rw [← (A.joint T).map_congr (hu.comp (meas_shift p q)) hv eqn,
    ← Label.map_map _ hu (meas_shift p q)]
  exact (A.equiv ht p q).map hu

private theorem compare {X : C.Ob} (x : A.V.Patch X) (L M : Label X.End K)
    {u v : Grid K → K} (hu : Measurable u) (hv : Measurable v)
    (hl : x.incl.lab L = (A.joint T).map u) (hm : x.incl.lab M = (A.joint T).map v) :
    L.Commutes M ∧ meanDist L M = ∫ t, dist (u t) (v t) ∂(A.joint T).prob := by
  have h : L.Commutes M := by
    rw [← x.incl.lab_commutes_iff A.V.pos, hl, hm]
    exact (A.joint T).commutes_map _ _
  refine ⟨h, ?_⟩
  rw [meanDist, ← x.incl.prob_lab _ A.V.pos, x.incl.lab_pair h, hl, hm,
    Label.pair_map_map _ hu hv, Label.prob_map _ (hu.prodMk hv),
    integral_map (hu.prodMk hv).aemeasurable continuous_dist.aestronglyMeasurable]

variable [Group K] [IsTopologicalGroup K]

private theorem meas_link (i j k) : Measurable (Exchange.link (K := K) i j k) :=
  (measurable_pi_apply _).mul (measurable_pi_apply _).inv

private theorem link_eq (ht : Test T) {i j : ℕ} (_ : i ≠ j) (k : ℕ) :
    (A.r i ⋈ A.r j ⋈ (A.c k ⋈ (A.h i k ⋈ A.h j k))).incl.lab (Split.link T) =
      (A.joint T).map (Exchange.link i j k) := by
  have m : Measurable (fun x : K × K => x.1 * x.2⁻¹) := measurable_fst.mul measurable_snd.inv
  rwₒ [Split.link, Slot.lab_map _ _ m, Slot.lab_pair _ ht.col, ← Slot.comp_lab,
    ← Slot.comp_lab, Patch.test₁, Patch.test₂]
  change ((A.entry T i k).pair (A.entry T j k)).map _ = _
  have e (i) : (A.joint T).map (fun t => t (i, k)) = A.entry T i k :=
    A.coord_joint ht (i, k)
  rw [← e, ← e, Label.pair_map_map _ (measurable_pi_apply _) (measurable_pi_apply _)]
  exact Label.map_map _ m ((measurable_pi_apply _).prodMk (measurable_pi_apply _))

private theorem rectangle (ht : Test T) :
    rectComm (Split.link T) ∧ Split.defect (Split.link T) = Exchange.defect (A.joint T).prob := by
  have d : (0 : ℕ) ≠ 1 := by decide
  apply A.compare
    (A.r 0 ⋈ A.r 1 ⋈ (A.c 0 ⋈ (A.h 0 0 ⋈ A.h 1 0)) ⋈ (A.c 1 ⋈ (A.h 0 1 ⋈ A.h 1 1)))
    _ _ (meas_link 0 1 0) (meas_link 0 1 1)
  · rwₒ [← Slot.comp_lab, Patch.right, A.link_eq ht d]
  · rwₒ [← Slot.comp_lab, Patch.mid, A.link_eq ht d]

private theorem correct [C.Ab] [Splitting C] (ht : Test T) {ε : ℝ}
    [IsProbabilityMeasure (A.joint T).prob] (h : Alignment (A.joint T).prob ε) :
    Corrected ε (Split.link T) := by
  obtain ⟨G, g⟩ := A.point (fun i => (A.joint T).map (h.g i))
    (fun p q hp hq i => A.equiv_map ht p q (h.meas_g i) (h.meas_g _) (h.eq_g p q hp hq i))
  obtain ⟨Z, z⟩ := A.pair (fun i j => (A.joint T).map (h.z i j))
    (fun p q hp hq i j => A.equiv_map ht p q (h.meas_z i j) (h.meas_z _ _) (h.eq_z p q hp hq i j))

  have d : (0 : ℕ) ≠ 1 := by decide
  obtain ⟨comm, dist_eq⟩ := A.compare (T := T)
    (A.r 0 ⋈ A.r 1 ⋈ (A.c 0 ⋈ (A.h 0 0 ⋈ A.h 1 0)))
    ((Slot.right _ (colHost B H)).lab Z) _
    (h.meas_z 0 1) (meas_link 0 1 0) (by rwₒ [← Slot.comp_lab, Patch.right, z])
    (A.link_eq ht d 0)

  obtain ⟨D, f, Y, hf, m, e, hw, hc⟩ := good_cocycle A.r (fun _ _ => A.rr)
    Z G (A.joint T) h.z h.g h.meas_z h.meas_g z g (h.cocycle 0 1 2)
  refine ⟨Z, comm, dist_eq.le.trans h.close, D, f, Y, hf, m, ?_, hw, hc⟩
  rw [e]
  apply mul_le_mul_of_nonneg_right _ B.rk_nonneg
  have hn : MeasurableSet {x | h.g 0 x = false} :=
    (measurableSet_singleton false).preimage (h.meas_g 0)
  rw [show {x | h.g 0 x = true} = {x | h.g 0 x = false}ᶜ by ext; simp, probReal_compl_eq_one_sub hn]
  exact sub_le_sub_left h.bad 1

end Arena
end

public theorem correctTask [VenueTask] : CorrectTask where
  correct := by
    intro C _ _ _ _ _ _ _ tail K _ _ _ _ _ _ align ε he
    obtain ⟨δ, hd, fix⟩ := align ε he
    refine ⟨δ, hd, ?_⟩
    intro B H hb hh T ht
    obtain ⟨A⟩ := Arena.nonempty tail hb hh
    obtain ⟨comm, e⟩ := A.rectangle ht
    refine ⟨comm, fun h => ?_⟩
    have : Nontrivial A.V.obj.End := ⟨1, 0, fun h => A.V.pos.ne' (by
      rw [← Ob.Hom.rr_one, h]; simp)⟩
    obtain ⟨a⟩ := fix _ inferInstance (A.symm ht) (e.ge.trans h)
    exact A.correct ht a

end OAI.NumberTheory.BSD.RADCOM.Split
