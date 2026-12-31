module

public import OAI.NumberTheory.Langlands.AG.EulerOn
public import OAI.NumberTheory.Langlands.AG.ChowSquare

/-!
# Cycle Euler cut
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits

namespace OAI.NumberTheory.Langlands.AG

open Space

variable {k : Type} [Field k] [ChowBM k] [Biv (Space k)] [Orientation k]
variable {X Y : Space k} {E : QC X} {r : ℕ}

namespace Cy

/-- Euler cut on cycles, specified in expected dimension. -/
def eCut (s : E.Sec) : Cy X →ₗ[ℚ] Cy X :=
  (push s.zeros.ι).comp (cut (euler s))

variable [CycleAPI k] [FlatAPI k] [Good X] [Good Y] {f : Y ⟶ X} {z : Cy X} {i : ℤ}

lemma classMap_eCut [EulerAPI k] (he : E.HasRank r) (s : E.Sec) (z : Cy X) :
    classMap X (eCut s z) = (chern E r).eval (classMap X z) := by
  have h := s.zeros_proper he
  have := h.rep.source
  rw [eCut, LinearMap.comp_apply, classMap_push h, classMap_cut, ← EulerAPI.top he s,
    Op.post_eval _ h (.id _)]

variable [TotalChowAPI k]

lemma eCut_graded (he : E.HasRank r) (s : E.Sec) (hi : z ∈ graded X i) :
    eCut s z ∈ graded X (i-r) := by
  have h := s.zeros_proper he
  have := h.rep.source
  exact push_graded h (cut_graded (euler_degree he s) hi)

lemma eCut_supported (he : E.HasRank r) (s : E.Sec)
    {S : Set X.Pt} (hS : IsClosed S) (hz : z ∈ supported S) :
    eCut s z ∈ supported (S ∩ s.zeroSet) := by
  have := (s.zeros_proper he).rep.source
  exact push_supported (fun y hy => ⟨hy,y,rfl⟩) (cut_supported _ hS hz)

lemma carrier_eCut (he : E.HasRank r) (s : E.Sec) (z : Cy X) :
    carrier (eCut s z) ⊆ carrier z ∩ s.zeroSet :=
  (carrier_subset ((closed_carrier z).inter (s.isClosed_zeroSet he.isBundle))).mpr
    (eCut_supported he s (closed_carrier z) (supported_carrier z))

lemma zeros_dimLE (he : E.HasRank r) {s : E.Sec} {S : Set X.Pt}
    (h : S ∩ s.zeroSet ⊆ dimLE X i) :
    ptMap s.zeros.ι ⁻¹' S ⊆ dimLE _ i := by
  intro y hy
  change iDim y ≤ i
  rw [← (s.zeros_proper he).iDim y]
  exact h ⟨hy,y,rfl⟩

lemma eCut_push_of (hf : BProper f) (he : E.HasRank r) (s : E.Sec)
    {S : Set X.Pt} {w : Cy Y} (hi : w ∈ graded Y i)
    (hS : IsClosed S) (hw : w ∈ supported (ptMap f ⁻¹' S))
    (l : S ∩ s.zeroSet ⊆ dimLE X (i-r)) :
    eCut s (push f w) = push f (eCut (s.pull f) w) := by
  have h := s.zeros_proper he
  have p := s.zerosMap_pb f
  have := h.rep.source
  have := (h.base p).rep.source
  simp only [eCut, LinearMap.comp_apply]
  rw [cut_push p hf (euler_degree he s) hi hS hw (zeros_dimLE he l),
    euler_base he, ← push_comp (hf.base p.flip) h, p.w, push_comp (h.base p) hf]

lemma eCut_push (hf : BProper f) (he : E.HasRank r) (s : E.Sec)
    {w : Cy Y} (hi : w ∈ graded Y i)
    (l : carrier w ∩ (s.pull f).zeroSet ⊆ dimLE Y (i-r)) :
    eCut s (push f w) = push f (eCut (s.pull f) w) := by
  apply eCut_push_of hf he s hi (CycleAPI.closedMap hf _ (closed_carrier w))
  · exact supported_mono (Set.subset_preimage_image _ _) (supported_carrier w)
  · rw [← Set.image_inter_preimage]
    exact dimLE_image (s.zeroSet_pull f ▸ l) f

lemma cut_eCut {α : Op f} {d : ℤ} (ha : α.HasDegree d)
    (he : E.HasRank r) (s : E.Sec) (hi : z ∈ graded X i)
    (l : ptMap f ⁻¹' (carrier z ∩ s.zeroSet) ⊆ dimLE Y (i-r-d)) :
    cut α (eCut s z) = eCut (s.pull f) (cut α z) := by
  have h := s.zeros_proper he
  have p := s.zerosMap_pb f
  have := h.rep.source
  have := (h.base p).rep.source
  have hu : ptMap (s.zerosMap f) ⁻¹' ptMap s.zeros.ι ⁻¹' carrier z ⊆ dimLE _ (i-r-d) := by
    intro y hy
    change iDim y ≤ _
    rw [← (h.base p).iDim y, ← mem_dimLE]
    apply l
    rw [Set.mem_preimage, ← ptMap_comp, ← p.w, ptMap_comp]
    exact ⟨hy, _, rfl⟩
  simp only [eCut, LinearMap.comp_apply]
  rw [cut_push' p.flip ha h (cut_graded (euler_degree he s) hi) (fun _ h =>
      hu (carrier_cut _ _ h)),
    ← cut_interchange p (euler_degree he s) ha hi hu, euler_base he]

lemma eCut_eCut (he : E.HasRank r) (s : E.Sec)
    {F : QC X} {a : ℕ} (hf : F.HasRank a) (t : F.Sec)
    (hi : z ∈ graded X i)
    (l : carrier z ∩ s.zeroSet ∩ t.zeroSet ⊆ dimLE X (i-r-a)) :
    eCut s (eCut t z) = eCut t (eCut s z) := by
  have h := t.zeros_proper hf
  have := h.rep.source
  change eCut s (push _ (cut (euler t) z)) = push _ (cut (euler t) _)
  rw [cut_eCut (euler_degree hf t) he s hi (zeros_dimLE hf l)]
  apply eCut_push_of h he s (cut_graded (euler_degree hf t) hi)
    ((closed_carrier z).inter (t.isClosed_zeroSet hf.isBundle))
  · exact fun y hy => ⟨cut_supported _ (closed_carrier z) (supported_carrier z) hy,y,rfl⟩
  · rwa [Set.inter_right_comm, sub_right_comm]

open locus

omit [Good X] [ChowBM k] [Biv (Space k)] [Orientation k]
  [CycleAPI k] [FlatAPI k] [TotalChowAPI k] in
lemma _root_.OAI.NumberTheory.Langlands.AG.locus.inter_pb (S T : Set X.Pt) :
    IsPullback (sub (Set.inter_subset_right (s := S) (t := T)))
      (sub Set.inter_subset_left) (incl T) (incl S) := by
  refine isPullback_of_app rfl ?_ ?_
  · intro _ _ _ e _
    have v := congrArg Subtype.val e
    exact Subtype.ext v
  · rintro A ⟨x,hx⟩ ⟨y,hy⟩ (e : x = y)
    subst y
    exact ⟨⟨x,fun p => ⟨hy p,hx p⟩⟩,rfl,rfl⟩

lemma rep_eCut (he : E.HasRank r) (s : E.Sec)
    {S T : Set X.Pt} [Good (locus S)] (hS : IsClosed S) (hT : IsClosed T)
    (hs : s.zeroSet ⊆ T) (hz : z ∈ supported S) :
    rep (S ∩ T) (eCut s z) = (eulerOn s T).act (inter_pb S T) (rep S z) := by
  have h := s.zeros_proper he
  have := h.rep.source
  have l : Set.MapsTo (ptMap s.zeros.ι) (ptMap s.zeros.ι ⁻¹' S) (S ∩ T) :=
    fun y hy => ⟨hy,hs ⟨y,rfl⟩⟩
  have t : IsPullback (incl _) (map s.zeros.ι l) (s.zerosIn hs)
      (sub Set.inter_subset_right) :=
    .of_bot (locus.pb s.zeros.ι S) rfl (inter_pb S T)
  rw [eCut, LinearMap.comp_apply, rep_push h (hS.preimage (continuous_ptMap _))
    (hS.inter hT) l (cut_supported _ hS hz),
    rep_cut_act _ hS hz rfl (locus.pb _ _),
    eulerOn_of _ hs,
    Op.post_act _ (s.zerosIn_proper he hs) (proper hT).rep _ t
      (show _ = preMap s.zeros.ι S from rfl) (locus.pb _ _)]

end Cy
end OAI.NumberTheory.Langlands.AG
