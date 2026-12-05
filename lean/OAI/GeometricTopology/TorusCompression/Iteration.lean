module

public import OAI.GeometricTopology.TorusCompression.Height

namespace OAI

@[expose] public section

namespace GeometricTopology.TorusCompression
open Function Set Filter Topology TopologicalSpace Metric TorusEmbedding TorusSubdivision _root_.OAI.GeometricTopology.Shrinking InvarianceOfDomain Cut
open scoped InvarianceOfDomain.Point TorusSubdivision
set_option autoImplicit false
noncomputable section

variable {p : TorusParametrization} {H : InvariantCondition} {δ : ℝ}

/-- Useful target for the heights theorem in the smooth actor. Height here counts finitely many
genuine pivotal profiles, regardless of any need to *use a different number* of growth stages to
carry descendants into each seat. One wall marker over every cut, links & height implicit through
actual Pose tests, with enough vertical room **inside again**, and pith-tests at the outgoing ports.
No demand yet on the widths any of these profiles will occupy and *in particular* no chart mesh
assumption. -/
structure ReplacementStep (H : InvariantCondition) (p : TorusParametrization)
    (U : Set ComplexPlanePair) (n : ℕ) where
  V : Set ComplexPlanePair
  lo : ℝ
  hi : ℝ
  pos : 0<lo
  inner : lo<hi
  top : hi ≤ 1
  Index : Type
  [fin : Finite Index]
  cut : Cut (p.scale hi (pos.trans inner) top) Index
  exterior_subset_attachment : cut.K \ U ⊆ attachingImage (p.scale hi (pos.trans inner) top)
  iterated : IteratedCut n cut
  child : Index → Set ComplexPlanePair
  ready Index : ReplacementSupport cut.K U H (cut.childEmbeddings Index) (child Index)
  disjoint_children : Pairwise (Disjoint on child)
  admissible : (p.scale lo pos (le_trans inner.le top)).AdmissibleRegion V
  region_subset : V ⊆ U
  closure_disjoint : Disjoint (closure V) cut.boundary
  disjoint_child : ∀ Index, Disjoint V (child Index)
  admissible_inner : H.condition (p.scale lo pos (inner.le.trans top)) V

attribute [instance] ReplacementStep.fin
variable {n : ℕ} {U : Set ComplexPlanePair} (x : ReplacementStep H p U n)
include x
theorem exists_replacement (δ : ℝ) (w : 0<δ)
    (h : OscillationBound (id : OpenSolidTorus → OpenSolidTorus) (δ/2) n) : Nonempty
    (IteratedReplacement p U H δ) := by
 let q := x.cut
 have R := x.pos.trans x.inner
 obtain ⟨C, j, k, e⟩ := x.iterated.exists_small_child_tori id _ δ h continuousOn_id (half_lt_self w)
 obtain ⟨s,m,v,l⟩:= ((show ∀ᶠ s in 𝓝[<] (1:ℝ), x.lo/x.hi < s from nhdsWithin_le_nhds
   (Ioi_mem_nhds (by simpa [div_lt_iff₀ R] using x.inner))).and ((j _ (isClosed_closure (s := x.V)).isOpen_compl x.closure_disjoint.symm.le_compl_right).and self_mem_nhdsWithin)).exists
 -- self_mem s<1
 obtain ⟨t, h, L⟩ := exists_between (show s<1 from l)
 obtain ⟨y, a', b⟩ := exists_between L
 let I : HeightInterval := ⟨t, y, a'⟩
 let a : RadiusProfile I := {
                      r := id,
                      continuousOn := continuousOn_id,
                      strictMonoOn := strictMono_id.strictMonoOn _,
                      pos := (div_pos x.pos R).trans (m.trans h),
                      bound := b }
 obtain ⟨p', g⟩ := v I a h
 have Q z y t : radialPoint (p.scale x.hi R x.top) z y (a.r t) = radialPoint p z y ((rescaleProfile a x.hi R x.top).r t) := by dsimp only [radialPoint, polarPoint, torusPoint, rescaleProfile]; rw [mul_smul]; rfl
 let G : BandReplacement p U H (rescaleProfile a x.hi R x.top) δ := {
  Index := x.Index
  tori := C
  K := p'.patch
  child := q.childEmbeddings
  profiles := fun _ => a
  patch := {
   identification := p'.identification
   outer_boundary := fun w y s z => Q w y s ▸ p'.attach w y s z
   child_boundary := p'.plug
   outside_subset := by rintro z ⟨f, v⟩; obtain ⟨x, y, s, r', m⟩ := p'.intersection_subset ⟨f, x.exterior_subset_attachment ⟨p'.patch_subset f, v⟩⟩; exact ⟨x, y, s, r', m.trans (Q _ _ _)⟩ }
  diameter_bound := e
  has_plug := k
  supports := x.child
  supported i := { (x.ready i) with exists_embedding S o T := by obtain ⟨A, h, v, t⟩ := (x.ready i).exists_embedding S o T; exact ⟨A, h, v, t.mono_right p'.patch_subset⟩ }
  disjoint_supports := x.disjoint_children }
 refine ⟨⟨_, _, G, x.lo, x.pos, ?_, _, x.region_subset, x.admissible,?_, x.admissible_inner⟩⟩
 · change x.lo<x.hi*t; exact (div_lt_iff₀ R).mp (m.trans h) |>.trans_le (mul_comm ..).le
 refine disjoint_union_right.mpr ⟨Disjoint.mono subset_closure g disjoint_compl_right, disjoint_iUnion_right.mpr x.disjoint_child⟩

omit x in
/-- Finitary height criterion; no bound on travel of the tails or branching. -/
def AdmitsArbitraryDepth (H : InvariantCondition) :=
    ∀ p U, p.AdmissibleRegion U → H.condition p U → ∃ᶠ n in atTop, Nonempty (ReplacementStep H p U n)
omit x in

theorem attachingRegion_condition (h : AdmitsArbitraryDepth H) : H.AdmitsIteratedReplacement := by
 intro p U s t δ w; obtain ⟨n, H, k⟩ := ((h p U s t).and_eventually (eventually_oscillationBound (h := id (α := OpenSolidTorus)) continuous_id (δ := δ/2) (half_pos w))).exists
 exact H.elim fun H => exists_replacement H _ w k

end
end GeometricTopology.TorusCompression

end

end OAI
