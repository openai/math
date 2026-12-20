module
import Mathlib.Analysis.Convex.Measure
import OAI.NumberTheory.RankCircuits.Momentum.Absolute
public import OAI.NumberTheory.RankCircuits.Prism
public import OAI.NumberTheory.BSD.RADCOM.C02.Market.Backend
public import OAI.NumberTheory.BSD.RADCOM.C02.Fan.Arrangement
public import OAI.NumberTheory.RankCircuits.Sharp.Protocols.PowerTag
import OAI.NumberTheory.RankCircuits.W.Tag
import OAI.NumberTheory.RankCircuits.W.Mesh

/-!
# Cone support and separation
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.Rostrum.Bureau

open OAI.NumberTheory.RankCircuits DeskTheory Spectrum Sharp Real NumberField Fan
open Filter Topology
open scoped RealInnerProductSpace

variable {K F : Type} [Field K] [NumberField K] [Field F] [NumberField F]
variable {D : Deck} {A : Setup K D.S} {μ : Means D.S K} {P : Prizes D K μ}
variable {α β : Type} {σ : F →+* K} {b : OAI.NumberTheory.RankCircuits.Band} {m : ℕ}

variable {x : Desk A α} {f : α → 𝓞 F} {C : Set Base}

def view (x : Desk A α) (v : FinPlace K) (U : Set Base) :
    (α → 𝓞 F) →+ Over F (W v.1 (x.world v).M.A) :=
  ((x.world v).M.oe D.frm U).comp ((x.world v).signal.toAddMonoidHom)

def Quiet (x : Desk A α) (C : Set Base) (f : α → 𝓞 F) : Prop :=
  ∀ v U, IsCell U → PosBand U → Disjoint U C → view x v U f = 0

lemma Quiet.mono {C' : Set Base} (h : Quiet x C f) (hc : C ⊆ C') :
    Quiet x C' f :=
  fun v U hU hP hd => h v U hU hP (hd.mono_right hc)

lemma Quiet.sub {g : α → 𝓞 F} (h : Quiet x C f) (k : Quiet x C g) :
    Quiet x C (f - g) := by
  intro v U hU hP hd
  rw [map_sub, h v U hU hP hd, k v U hU hP hd, sub_zero]

lemma Quiet.sum {I : Type} [Fintype I] {f : I → α → 𝓞 F} (h : ∀ i, Quiet x C (f i)) :
    Quiet x C (∑ i, f i) := by
  intro v U hU hP hd
  rw [map_sum]
  exact Finset.sum_eq_zero fun i _ => h i v U hU hP hd

lemma view_zero (x : Desk A α) (f : α → 𝓞 F) (v : FinPlace K) (U : Set Base) :
    view x v U f = 0 ↔
    ∀ i, (x.world v).proj D.frm U
      ((fun a => (((RingOfIntegers.basis F).repr a i : ℤ) : Ainf v.1)) ∘ f) = 0 := by
  rw [show view x v U f = (x.world v).M.oe D.frm U ((x.world v).signal f) from rfl]
  constructor
  · intro h i
    have := congrArg (Over.coord (RingOfIntegers.basis F) i) h
    rw [map_zero, Model.coord_oe, World.coord_signal] at this
    exact this
  · intro h
    apply Over.ext (RingOfIntegers.basis F)
    intro i
    rw [map_zero, Model.coord_oe, World.coord_signal]
    exact h i
lemma Quiet.of_vanish (h : x.Vanish f) : Quiet x C f :=
  fun v U hU hP _ => (view_zero ..).mpr fun _ => h v D.frm U hU hP _

lemma Quiet.carry (h : Quiet x C f) {y : Desk A β} {g : β → 𝓞 F}
    (hy : x.Carries f y g) : Quiet y C g :=
  fun v U hU hP hd => (view_zero ..).mpr fun i =>
    (hy v).zero D.frm U hU hP.hBd _ ((view_zero ..).mp (h v U hU hP hd) i)

lemma view_empty (x : Desk A α) (f : α → 𝓞 F) (v : FinPlace K) :
    view x v ∅ f = 0 :=
  (view_zero ..).mpr fun _ => (x.world v).M.wact.empty D.frm _

lemma view_cut (x : Desk A α) (f : α → 𝓞 F) (v : FinPlace K)
    {U : Set Base} {n : Base} (h : IsCut U n 0) :
    view x v (U ∩ half n 0) f + view x v (U ∩ half (-n) (-0)) f = view x v U f := by
  apply Over.ext (RingOfIntegers.basis F)
  intro i
  rw [map_add]
  simp only [view, AddMonoidHom.coe_comp, Function.comp_apply, Model.coord_oe]
  exact (x.world v).M.wact.cut D.frm h _

/-- If the rejected side of every wall vanishes, the projection onto any
positive-band cell is already on a subcell in the chamber. -/
private lemma focus (x : Desk A α) (f : α → 𝓞 F) (v : FinPlace K)
    {N : Finset Base} (hn : 0 ∉ N)
    (hz : ∀ n ∈ N, ∀ U, IsCell U → PosBand U → (∀ q ∈ U, 0 ≤ ⟪n,q⟫) → view x v U f = 0)
    {U} (hU : IsCell U) (hP : PosBand U) :
    ∃ V ⊆ U, V ⊆ Fan.chamber N ∧ IsCell V ∧ view x v U f = view x v V f := by
  classical
  induction N using Finset.induction_on generalizing U with
  | empty =>
    exact ⟨U, subset_rfl, fun _ h => ⟨hP.fst_pos h, by simp⟩, hU, rfl⟩
  | @insert n N _ ih =>
    have hc : IsCut U n 0 :=
      ⟨hU, fun h => hn (h ▸ Finset.mem_insert_self ..), fun h => (hP.zero_notMem h).elim⟩
    obtain ⟨V, hV, hVN, hVc, he⟩ := ih
      (fun h => hn (Finset.mem_insert_of_mem h))
      (fun m hm => hz m (Finset.mem_insert_of_mem hm))
      hc.left (hP.mono Set.inter_subset_left)
    refine ⟨V, hV.trans Set.inter_subset_left, ?_, hVc, ?_⟩
    · intro q h
      refine ⟨(hVN h).1, fun m hm => ?_⟩
      rcases Finset.mem_insert.mp hm with rfl|h'
      · exact (hV h).2
      · exact (hVN h).2 _ h'
    · rw [← view_cut _ _ _ hc, he, hz n (Finset.mem_insert_self ..) _ hc.flip.left
        (hP.mono Set.inter_subset_left), add_zero]
      intro q h
      have := mem_half.mp h.2
      rw [inner_neg_left, neg_lt_neg_iff] at this
      exact this.le

lemma Quiet.of_chamber (f : α → 𝓞 F) {N : Finset Base} (hn : 0 ∉ N)
    (h : Chamber x D.frm N) : Quiet x (Fan.chamber N) f := by
  intro v U hU hP hd
  obtain ⟨V,hV,hVN,_,he⟩ := focus x f v hn (fun n hn U hU hP hp =>
    (view_zero ..).mpr fun i => h.wall n hn v U hU hP hp
      (fun a => (((RingOfIntegers.basis F).repr (f a) i : ℤ) : Ainf v.1))) hU hP
  rw [he, Set.subset_empty_iff.mp (hd hV hVN), view_empty]

section
variable {I : Type} [Fintype I] {N : I → Finset Base} (hn : ∀ i, 0 ∉ N i)
  (hd : Pairwise fun i j => Disjoint (Fan.chamber (N i)) (Fan.chamber (N j)))
  {f : I → α → 𝓞 F} (hf : ∀ i, Quiet x (Fan.chamber (N i)) (f i))
include hn hd hf

private lemma isolate (i : I) (v : FinPlace K) {U} (hU : IsCell U) (hP : PosBand U) :
    ∃ V ⊆ U, IsCell V ∧ view x v U (f i) = view x v V (∑ j, f j) := by
  obtain ⟨V,hV,hVN,hVc,he⟩ := focus x (f i) v (hn i) (fun n hn U hU hP hp =>
    hf i v U hU hP (Set.disjoint_left.mpr fun q h h' => (h'.2 n hn).not_ge (hp q h))) hU hP
  refine ⟨V,hV,hVc,?_⟩
  rw [he, map_sum, Finset.sum_eq_single_of_mem i (Finset.mem_univ _)]
  exact fun j _ hj => hf j v V hVc (hP.mono hV) ((hd hj.symm).mono_left hVN)

lemma quiet_isolate (hs : Quiet x C (∑ j, f j)) (i : I) : Quiet x C (f i) := by
  intro v U hU hP hdis
  obtain ⟨V,hV,hVc,he⟩ := isolate hn hd hf i v hU hP
  rw [he, hs v V hVc (hP.mono hV) (hdis.mono_left hV)]
lemma tag_isolate [PrismAPI] [IsGalois ℚ F] (hs : PowerTag σ b m x (∑ j, f j)) (i : I) :
    PowerTag σ b m x (f i) := by
  intro v G c hc
  have ec : (x.world v).M.oe G (G.slab c) ((x.world v).signal (f i)) =
      view x v (D.frm.slab c) (f i) := by
    apply Over.ext (RingOfIntegers.basis F)
    intro k
    simp only [view, AddMonoidHom.coe_comp, Function.comp_apply, Model.coord_oe]
    exact (x.world v).M.wact.cross_eq (G.slab_tandem D.frm c) _
  have hU := D.frm.slab_cell c
  obtain ⟨V,hV,hVc,he⟩ := isolate hn hd hf i v hU ⟨c.a,c.b,c.pos,subset_rfl⟩
  unfold World.Tag
  rw [ec,he]
  exact (hs v D.frm c hc).subcell hU hVc hV

end

open MeasureTheory Momentum

lemma convex_chamber (N : Finset Base) : Convex ℝ (Fan.chamber N) := by
  simp only [Fan.chamber, Set.ofPred_and, Set.ofPred_forall]
  refine Convex.inter (convex_halfSpace_gt ⟨fun _ _ => rfl, fun _ _ => rfl⟩ _) ?_
  exact convex_iInter fun n => convex_iInter fun _ => convex_halfSpace_lt (innerₗ Base n).isLinear _

lemma convex_wedge (a : Ap) (ι : Tilt) : Convex ℝ (a.wedge ι) := by
  simp only [Ap.wedge, Set.ofPred_and]
  conv => rhs; lhs; arg 1; ext; rw [← sub_neg]
  conv => rhs; rhs; arg 1; ext; rw [← sub_neg]
  exact Convex.inter
    (convex_halfSpace_lt ((a.left • innerₗ Base (r ι)) - innerₗ Base (z ι)).isLinear 0)
    (convex_halfSpace_lt (innerₗ Base (z ι) - (a.right • innerₗ Base (r ι))).isLinear 0)

lemma Quiet.paid [PrismAPI] [IsGalois ℚ F]
    (o : Office A P) (v : FinPlace K)
    (h : Quiet x C f) (ht : PowerTag σ b m x f)
    (hc : Convex ℝ C)
    (B : Set Base) (hB : ∀ q ∈ C, q ∈ B → q.fst ∈ b) :
    Paid D (v.2.comp σ) m C B ((o.toPkg x).state v) (f ∘ (o.toPkg x).read) := by
  apply o.paid
  · have hae : ∀ᵐ q ∂Λ Base, q ∉ frontier C :=
      ae_iff.mpr (by simpa using ac_Λ Base (hc.addHaar_frontier volume))
    filter_upwards [hae] with q hq _ hqc
    refine ⟨(closure C)ᶜ, isClosed_closure.isOpen_compl.mem_nhds ?_, fun U hU hi hp =>
      h v U hi hp (Set.disjoint_left.mpr fun _ hu hc' => hU hu (subset_closure hc'))⟩
    exact fun h' => hq ⟨h',fun hi => hqc (interior_subset hi)⟩
  · refine ae_of_all _ fun q _ hqc hqb => ?_
    obtain ⟨c,hc,hq⟩ := OAI.NumberTheory.RankCircuits.Band.exists_inside (hB q hqc hqb)
    exact ⟨D.frm.slab c, (D.frm.slab_cell c).isOpen.mem_nhds hq, fun U hU hi _ =>
      (ht v D.frm c hc).subcell (D.frm.slab_cell c) hi hU⟩

end OAI.NumberTheory.BSD.RADCOM.Rostrum.Bureau
