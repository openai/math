module

public import OAI.DifferentialTopology.Handles.TowerCollars

namespace OAI

@[expose] public section

/-! Perturbing caps. -/

open Set Function Filter Topology TopologicalSpace Metric Module
open scoped ContDiff
set_option autoImplicit false
noncomputable section
namespace DifferentialTopology.Handles

lemma _root_.OAI.DifferentialTopology.GeneralPosition.only {X Y : Type}
    [TopologicalSpace X][SmoothRetract X][TopologicalSpace Y][SmoothRetract Y]
    {f : X → Y} {K L M : Set X} {T : Set (ParametrizedMap Y)}
    (h : GeneralPosition f K L T) (d : K ∩ L ⊆ M) : GeneralPosition f K M T :=
 ⟨h.smoothAt, fun _ i n => h.immersive _ i (fun l => n (d ⟨i, l⟩)),
    fun _ i _ j n => h.transversePairs _ i _ j (fun l => n (d ⟨i, l⟩)),
    fun _ i _ j _ k n => h.avoidsTriples _ i _ j _ k (fun l => n (d ⟨i, l⟩)),
    fun _ i n => h.transverseFamily _ i (fun l => n (d ⟨i, l⟩)),
    fun _ i n => h.avoidsSharedValues _ i (fun l => n (d ⟨i, l⟩))⟩

variable {I : Type} {d : I → ambientSelfMap} {V : Set complexTwoSpace} {r : ℝ}
def boundaryParameters (I : Type) (r : ℝ) : Set (I× ℂ) := univ ×ˢ closedUnitAnnulus r
def PreservesBoundaryCollars (d : I → ambientSelfMap) (r : ℝ) (V : Set complexTwoSpace) :
    Prop :=∀ p ∈ boundaryParameters I r,∀ q ∈ boundaryParameters I r,
    evaluateDiskFamily d p ∈ V → evaluateDiskFamily d p = evaluateDiskFamily d q → p = q

lemma framedDisk_samples (t :∀ i, FramedDisk (d i) V)
    [TopologicalSpace I][SmoothRetract I][DiscreteTopology I]
    {p : I× ℂ}
    (m : p ∈ diskParameters univ) :
   ImmersionAt (evaluateDiskFamily d) p := by
 rcases p with ⟨i, x⟩
 exact immersionAt_discrete_slice_iff.mpr ((t i).thickening m.2).immersionAt

/-- Rel given collars, bring caps in an open set simultaneously into
general position. -/
lemma PreservesBoundaryCollars.perturb [Finite I]
   (h : PreservesBoundaryCollars d r V) (a : 0<r) (v : r<1)
   (o : IsOpen V)
   (t :∀ i, FramedDisk (d i) V) :
 ∃ g, GenericDiskFamily g univ V ∧ (∀ i, SameBoundaryGerm (g i) (d i)) ∧ (∀ i, FramedDisk (g i) V) := by
 let : TopologicalSpace I :=⊥
 let : DiscreteTopology I := ⟨rfl⟩
 let := discreteRetract I

 have u := diskParameters_compact (A := (univ : Set I))
 have w : boundaryParameters I r ⊆ diskParameters univ := prod_mono Subset.rfl (closedAnnulus_subset_disk _)
 have y : GenericImmersion (evaluateDiskFamily d) (boundaryParameters I r) V := ⟨fun _ m => framedDisk_samples t (w m), fun p i q j n u e => (n <| h p i q j u e).elim⟩
 have sky (p) (z : p ∈ diskParameters univ) := (framedDisk_samples t z).smoothAt
 let L : Set (I× ℂ) := {u|r ≤‖u.2‖}
 obtain ⟨b, j,-, l⟩ := trivialMeridian ((isClosed_le continuous_const continuous_snd.norm : IsClosed L).isOpen_compl)
 obtain ⟨S, _, _, _, n, c⟩ := exists_perturbationFamily (I× ℂ) (Ambient complexTwoSpace)
 have g := near_generalPosition u countable_empty sky c j l
 let f := perturbation (evaluateDiskFamily d) n b
 have s (p) (z : p ∈ diskParameters (univ : Set I)) : SmoothAt f (0, p) := (regularPerturbation_zero (sky _ z) (c.smoothAt p) (j p)).smoothAt

 let G (i : I) (q : S×complexTwoSpace) := d i q.2 + (f (q.1, i, q.2.1) - diskMap (d i) q.2.1)
 have e (i x) : G i (0, x) = d i x := by simp[G, f, evaluateDiskFamily]
 have M(i:I) : ∀ᶠu in 𝓝 (0:S), ∀x∈zeroSlice closedUnitDisk, LocalDiffeoAt (fun v=>G i (u,v)) x:=by
    apply (isCompact_zeroSlice isCompact_closedUnitDisk).eventually_uniform_on_compact
    intro x m
    have k := (t i).localDiffeoAt x m
    have y := s (i, x.1) ⟨trivial, m.1⟩
    have z := ((t i).thickening m.1).immersionAt.smoothAt
    have sf : SmoothAt (G i) (0, x) := by
       have sk := k.smoothAt
       apply ((SmoothAt.snd _).thenComp sk).add
       have yn : SmoothAt (fun q : S×complexTwoSpace => f (q.1, i, q.2.1)) (0, x) :=
         ((SmoothAt.fst ((0 : S), x)).mk ((SmoothAt.const ((0 : S), x) i).mk ((SmoothAt.snd _).thenComp (SmoothAt.fst _)))).thenComp (g := f) y
       exact yn.sub (((SmoothAt.snd ((0 : S), x)).thenComp (SmoothAt.fst _)).thenComp (g := diskMap (d i)) z)
    have h : LocalDiffeoAt (fun v => G i (0, v)) x := by rw[funext (e i)]; exact k
    exact (h.track sf).near.mono (fun w y => y.of_track (x := w.2))
 have y0 := (perturbedMap_closeness sky c (fun x _ => j x))
 have d1 : r ≠ 0 := a.ne'
 have p0 := (isCompact_univ (X := I)).prod (isCompact_closedDisk r)
 have q : MapsTo (evaluateDiskFamily d) (univ ×ˢ closedDisk r) V := fun p e => (t p.1).image p.2 ((closedDisk_mem.mp e.2).trans_lt v)
 have z : univ ×ˢ closedDisk r ⊆ diskParameters (univ : Set I) := fun _ e => ⟨trivial, mem_closedUnitDisk_iff.mpr <| (closedDisk_mem.mp e.2).trans v.le⟩

 obtain ⟨u, ⟨mu, ax⟩, G0⟩ :=
   (((eventually_all.mpr M).and (y0.eventually (compactOpenNhds_open p0 z o q))).filter_mono inf_le_left |>.and g).exists
 let H (i : I) (x) := G i (u, x)
 have E : evaluateDiskFamily H = perturbedMap (evaluateDiskFamily d) n b u := by funext p; simp[evaluateDiskFamily, H, G, diskMap, f, perturbation_apply]
 have l0 : EqOn b 0 L := fun p h => not_not.mp fun ne => l.le (@mem_support .. |>.mpr ne) h
 have cl : FixedFirstJet (perturbedMap (evaluateDiskFamily d) n b u) (evaluateDiskFamily d) (boundaryParameters I r) := by
    -- The perturbation fixes the prescribed samples.
    have a' p (m : p ∈ boundaryParameters I r) : RegularPerturbation (evaluateDiskFamily d) n b u p :=
      ⟨y.immersionAt _ m|>.smoothAt, c.smoothAt _, j _,
       by rw[ambientPerturbation_of_cutoff_zero _ _ _ (l0 m.2.1)]; exact SmoothAt.smooth_retract _,
       by rw[ambientPerturbation_of_cutoff_zero _ _ _ (l0 m.2.1)]; exact surjectiveDifferential_retract _⟩

    exact ⟨fun p m => (a' p m).smooth_perturbedMap, fun _ m => perturbedMap_of_cutoff_zero _ _ _ (l0 m.2.1), fun p m => (a' p m).differential_of_cutoff_zero (l0 m.2.1)⟩

 have sb : diskParameters (univ : Set I) ∩ L ⊆ boundaryParameters I r := fun _ m => ⟨trivial, m.2, mem_closedUnitDisk_iff.mp m.1.2⟩
 have k := GenericImmersion.of_general_position cl (G0.only sb) y dimension_indexed_planes
 rw [←E] at k cl ax
 refine ⟨H, k.of_generic_immersion (fun _ e => mu _ _ ⟨e.2, rfl⟩),?_,?_⟩

 · intro i
   refine eventually_nhdsSet_iff_forall.mpr ?_
   intro x m
   filter_upwards[continuousAt_fst.norm.tendsto (Ioi_mem_nhds ((attachingCircle_iff.mp m).1.symm ▸ v))]
      with q e
   have m : f (u, i, q.1) = diskMap (d i) q.1 := perturbedMap_of_cutoff_zero _ _ u (l0 (x := (i, q.1)) (show r ≤‖q.1‖ from le_of_lt e))
   dsimp [H, G]; rw[m, sub_self, add_zero]
 intro i
 refine ⟨mu i, fun x h =>?_⟩
 rcases le_total ‖x‖ r with d|d
 · exact ax (x := (i, x)) ⟨trivial, closedDisk_mem.mpr d⟩
 change evaluateDiskFamily H (i, x) ∈ V; rw [cl.eqOn ⟨trivial, d, h.le⟩]; exact (t i).image x h

end DifferentialTopology.Handles

end

end

end OAI
