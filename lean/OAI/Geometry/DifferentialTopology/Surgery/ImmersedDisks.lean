import OAI.Geometry.DifferentialTopology.Circle

/-!
Disk families in general position have ordinary double points. Relative perturbations and normal
thickenings preserve the fixed boundary data.
-/

namespace OAI.Geometry.DifferentialTopology.Surgery

open Set Function Filter _root_.Topology TopologicalSpace Metric Module
open scoped ContDiff

noncomputable section

abbrev ComplexPlanePair := ℂ × ℂ

def closedUnitDisk : Set ℂ := closedBall 0 1

@[simp] lemma mem_closedUnitDisk {z} : z ∈ closedUnitDisk ↔ ‖z‖ ≤ 1 := mem_closedBall_zero_iff

@[simp] lemma plane_localDim (z : ℂ) : localDim z = 2 :=
  Eq.trans (localDim_low z) Complex.finrank_real_complex

@[simp] lemma complexPlanePair_localDim (w : ComplexPlanePair) : localDim w = 4 := by
  simp [localDim_split]

lemma complexPlanePair_hasDimension : HasDimension ComplexPlanePair 4 := complexPlanePair_localDim

lemma isCompact_closedUnitDisk : IsCompact closedUnitDisk := isCompact_closedBall ..

abbrev ChartMap := ComplexPlanePair → ComplexPlanePair

def coreDisk (d : ChartMap) : ℂ → ComplexPlanePair := fun z => d (z, 0)

variable {I : Type}

def indexedDisks (A : Set I) : Set (I× ℂ) := A ×ˢ closedUnitDisk

def diskMap (d : I→ChartMap) : I× ℂ → ComplexPlanePair := fun s => coreDisk (d s.1) s.2

def diskUnion (d : I→ChartMap) (A : Set I) : Set ComplexPlanePair := (diskMap d) '' indexedDisks A

def OrdinaryDoublePoint (d : I→ChartMap) (A : Set I) (p q : I× ℂ) :=
   TransverseAt (coreDisk (d p.1)) (coreDisk (d q.1)) p.2 q.2 ∧
   ∀ r ∈ indexedDisks A, diskMap d r = diskMap d p → (r = p ∨ r = q)

structure GenericDisks (d : I→ChartMap) (A : Set I) (V : Set ComplexPlanePair) : Prop where
   regular : ∀p ∈ indexedDisks A, RegularAt (d p.1) (p.2, 0)
   ordinary : ∀ {p q}, p ∈ indexedDisks A→q ∈ indexedDisks A→p ≠ q→diskMap d p ∈ V→diskMap d p = diskMap d q→
       OrdinaryDoublePoint d A p q

def InteriorIn (d : I→ChartMap) (A : Set I) (V : Set ComplexPlanePair) :=
   ∀p ∈ indexedDisks A, diskMap d p ∈ V → ‖p.2‖ < 1

variable {d : I→ChartMap} {A B : Set I} {U V : Set ComplexPlanePair}

lemma indexedDisks_mono (h : A ⊆ B) : indexedDisks A ⊆ indexedDisks B := prod_mono h le_rfl

lemma diskUnion_mono (d : I→ChartMap) (h : A ⊆ B) : diskUnion d A ⊆ diskUnion d B :=
  image_mono (indexedDisks_mono h)

lemma diskUnion_eq (d : I→ChartMap) (A : Set I) :
    diskUnion d A=⋃i ∈ A, coreDisk (d i) '' closedUnitDisk := by
 ext; simp [diskUnion, diskMap, indexedDisks, and_assoc]

lemma GenericDisks.mono (b : GenericDisks d A V) (h : B ⊆ A) (l : U ⊆ V) : GenericDisks d B U := by
 refine ⟨fun _ k => b.regular _ (indexedDisks_mono h k), ?_⟩
 intro p q i j n u e
 have t := b.ordinary (indexedDisks_mono h i) (indexedDisks_mono h j) n (l u) e
 exact ⟨t.1, fun r k => t.2 r (indexedDisks_mono h k)⟩

lemma immersionAt_firstAxis (z : ℂ) : ImmersionAt (fun x : ℂ => (x, (0 : ℂ))) z :=
 (show SmoothLeftInverseAt _ Prod.fst
     z from ⟨by fun_prop, by fun_prop, Eventually.of_forall fun _ => rfl⟩).immersionAt

lemma GenericDisks.immersionAt (b : GenericDisks d A V) {i z} (x : i ∈ A) (y : z ∈ closedUnitDisk) :
    ImmersionAt (coreDisk (d i)) z :=
 (immersionAt_firstAxis z).compWith (b.regular (i, z) ⟨x, y⟩).toImmersionAt

lemma GenericDisks.cont (b : GenericDisks d A V) {i} (x : i ∈ A) :
    ContinuousOn (coreDisk (d i)) closedUnitDisk :=
 fun _ y => (b.immersionAt x y).smoothAt.cont.continuousWithinAt

lemma GenericDisks.dim_le [Countable I] (b : GenericDisks d A V) :
    SmoothDimLE 2 (diskUnion d A) := by
 rw[diskUnion_eq]
 exact smoothDimLE_biUnion (to_countable A) fun _ i => smoothDimLE_source _
    (fun _ j => (b.immersionAt i j).smoothAt) (by simp)

lemma GenericDisks.compact [Finite I] (b : GenericDisks d A V) : IsCompact (diskUnion d A) := by
 rw[diskUnion_eq]
 exact (toFinite A).isCompact_biUnion fun _ i => isCompact_closedUnitDisk.image_of_continuousOn
   (b.cont i)

variable {f g : I→ChartMap}

def SameGermAt (d f : I→ChartMap) (p : I× ℂ) := f p.1 =ᶠ[𝓝 (p.2, (0 : ℂ))] d p.1

lemma SameGermAt.eq {p} (e : SameGermAt d f p) : diskMap f p = diskMap d p :=
 (show _ =ᶠ[𝓝 (p.2, (0 : ℂ))] _ from e).eq_of_nhds

lemma SameGermAt.eventuallyEq_core {p} (e : SameGermAt d f p) :
    coreDisk (f p.1)=ᶠ[𝓝 p.2] coreDisk (d p.1) :=
 EventuallyEq.comp_tendsto e (continuousAt_id.prodMk_nhds continuousAt_const)

/-- Change supported over V. -/
structure RelativeReplacement (d f : I→ChartMap) (A : Set I) (V : Set ComplexPlanePair) : Prop where
 agrees_outside_source : ∀p ∈ indexedDisks A, diskMap d p ∉ V→SameGermAt d f p
 agrees_outside_target : ∀p ∈ indexedDisks A, diskMap f p ∉ V→SameGermAt f d p

lemma RelativeReplacement.self (d : I→ChartMap) (A : Set I) (V : Set ComplexPlanePair) :
    RelativeReplacement d d A V :=
 ⟨fun _ _ _ => .rfl, fun _ _ _ => .rfl⟩

lemma RelativeReplacement.symm (t : RelativeReplacement d f A V) : RelativeReplacement f d A V :=
 ⟨t.agrees_outside_target, t.agrees_outside_source⟩

lemma RelativeReplacement.mono (t : RelativeReplacement d f A V) (h : B ⊆ A) (l : V ⊆ U) :
    RelativeReplacement d f B U :=
 ⟨fun _ i v => t.agrees_outside_source _ (indexedDisks_mono h i) (compl_subset_compl.mpr l v),
 fun _ i v => t.agrees_outside_target _ (indexedDisks_mono h i) (compl_subset_compl.mpr l v)⟩

lemma RelativeReplacement.mem_iff (t : RelativeReplacement d f A V) {p : I× ℂ}
    (i : p ∈ indexedDisks A) :
 diskMap f p ∈ V ↔ diskMap d p ∈ V :=
  not_iff_not.mp
    ⟨fun
      u => by rwa[ (t.agrees_outside_target p i u).eq], fun u => by rwa[(t.agrees_outside_source p i u).eq]⟩

lemma RelativeReplacement.trans (t : RelativeReplacement d f A V)
    (s : RelativeReplacement f g A V) :
    RelativeReplacement d g A V :=
 ⟨fun p i v => EventuallyEq.trans (s.agrees_outside_source p i ((t.mem_iff i).not.mpr v))
     (t.agrees_outside_source p i v),
  fun p i v => EventuallyEq.trans (t.agrees_outside_target p i ((s.mem_iff i).not.mp v)) (s.agrees_outside_target p i v)⟩

lemma RelativeReplacement.mem_unmoved (t : RelativeReplacement d f A V) {x} (v : x ∉ V)
    (i : x ∈ diskUnion f A) :
    x ∈ diskUnion d A := by
 obtain ⟨p, m, rfl⟩ := i
 exact ⟨p, m, (t.agrees_outside_target p m v).eq⟩

lemma RelativeReplacement.avoid (t : RelativeReplacement d f A V) {P} (l : Disjoint P V)
    (h : Disjoint P (diskUnion d A)) :
    Disjoint P (diskUnion f A) :=
 disjoint_left.mpr fun _ i j => disjoint_left.mp h i (t.mem_unmoved (disjoint_left.mp l i) j)

lemma RelativeReplacement.ordinaryDoublePoint (t : RelativeReplacement d f A V)
   {p q : I× ℂ}(i : p ∈ indexedDisks A)(j : q ∈ indexedDisks A)
   (v : diskMap f p ∉ V)(e : diskMap f p = diskMap f q)
   (a : diskMap d p = diskMap f p→diskMap d p = diskMap d q→OrdinaryDoublePoint d A p q) :
   OrdinaryDoublePoint f A p q := by
 have g := t.agrees_outside_target p i v
 have h := t.agrees_outside_target q j (e ▸ v)
 have b:=a g.eq (g.eq.trans <| e.trans h.eq.symm)
 exact ⟨b.1.congr g.eventuallyEq_core.symm h.eventuallyEq_core.symm,
   fun _ k x=>b.2 _ k ((t.agrees_outside_target _ k (x ▸ v)).eq.trans <| x.trans g.eq.symm)⟩

lemma RelativeReplacement.replace (t : RelativeReplacement d f A V) (a : GenericDisks d A U)
    (b : GenericDisks f A V) :
    GenericDisks f A U :=
 ⟨b.regular, fun {p _} i j n u e => by
     by_cases v : diskMap f p ∈ V
     · exact b.ordinary i j n v e
     exact t.ordinaryDoublePoint i j v e fun h => a.ordinary i j n (h ▸ u)⟩

lemma RelativeReplacement.eq_off_support {i z} (t : RelativeReplacement d f A V)
  (h : i ∈ A)(s : ‖z‖ = 1)
  (v : coreDisk (d i) z ∉ V) :
    coreDisk (f i) z = coreDisk (d i) z :=
 (t.agrees_outside_source (i, z) ⟨h, mem_closedUnitDisk.mpr s.le⟩ v).eq

lemma closedUnitDisk_nhds {z : ℂ} (h : ‖z‖ < 1) : closedUnitDisk∈𝓝 z :=
  closedBall_mem_nhds_of_mem (mem_ball_zero_iff.mpr h)

end

end OAI.Geometry.DifferentialTopology.Surgery

namespace OAI.Geometry.DifferentialTopology.Surgery

open Set Function Filter _root_.Topology TopologicalSpace Metric Module
open scoped ContDiff

noncomputable section

variable {X : Type}
 [TopologicalSpace X] [SmoothRetract X]

variable {K L : Set X} {V : Set ComplexPlanePair}
   {f g : X→ComplexPlanePair}

structure GenericImmersion (f : X→ComplexPlanePair) (K : Set X) (V : Set ComplexPlanePair) :
    Prop where
 immersion : ∀x ∈ K, ImmersionAt f x
 transverse : ∀x ∈ K, ∀y ∈ K, x ≠ y→f x ∈ V→f x = f y→TransverseAt f f x y ∧ (∀z ∈ K, f z = f x→z = x ∨ z = y)

lemma GenericImmersion.transfer (b : GenericImmersion g L V) (j : AgreesToFirstOrder f g L) :
    GenericImmersion f L V := by
 refine ⟨fun _ i => j.immersionAt i (b.immersion _ i), ?_⟩
 intro x p y q n u e
 obtain ⟨i, r⟩ := b.transverse x p y q n (j.eqOn p ▸ u)
    ((j.eqOn p).symm.trans (e.trans (j.eqOn q)))
 exact ⟨((i.congr_left_jet (j.smoothAt _ p) (j.eqOn p) (j.jet _ p)).swap.congr_left_jet
       (j.smoothAt _ q) (j.eqOn q) (j.jet _ q)).swap, fun z k t =>
        r z k ((j.eqOn k).symm.trans (t.trans (j.eqOn p)))⟩

variable {N : Set (TestMap ComplexPlanePair)}

lemma GenericImmersion.clamped (j : AgreesToFirstOrder f g L) (m : GeneralPosition f K L N)
   (b : GenericImmersion g L V)(d : HasDimension X 2) : GenericImmersion f K V := by
 have nss : ∀x : X, localDim x = 2 := d
 have t := b.transfer j
 have h : ∀x ∈ K, ∀y ∈ K, x ≠ y→f x ∈ V→f x = f y→TransverseAt f f x y := by
   intro x p y q n u e
   by_cases i : x ∈ L
   · by_cases w : y ∈ L
     · exact (t.transverse _ i _ w n u e).1
     exact (m.transverse_self _ q _ p w n.symm (by simp[nss]) e.symm).swap
   exact m.transverse_self _ p _ q i n (by simp[nss]) e
 refine ⟨m.immersion_of_dim j b.immersion d complexPlanePair_localDim le_rfl, ?_⟩
 intro x p y q n v e
 refine ⟨h _ p _ q n v e, ?_⟩
 intro z a eq
 by_contra! r
 have t1 : x ∈ L := not_not.mp fun w => m.no_triple _ p _ q _ a w n r.1.symm
      (by simp[nss]) (h _ q _ a r.2.symm (e ▸ v) (by rw[eq, e])) e
 have t2 : y ∈ L := not_not.mp fun w => m.no_triple _ q _ p _ a w n.symm r.2.symm
      (by simp[nss]) (h _ p _ a r.1.symm v eq.symm) e.symm
 have t3 : z ∈ L := not_not.mp fun w => m.no_triple _ a _ p _ q w r.1 r.2
      (by simp[nss]) (h _ p _ q n v e) eq
 exact ((t.transverse _ t1 _ t2 n v e).2 _ t3 eq).elim r.1 r.2

lemma frequently_genericImmersion (k : IsCompact K) (l : IsCompact L)
 (a : ContinuousOn f K)(d : HasDimension X 2)(m : GenericImmersion g L V)(e : EqOn g f (L∩K)) :
 ∃ᶠh in compactOpenNhds K f, AgreesToFirstOrder h g L ∧ GenericImmersion h K V :=
 (generalPosition_position k l countable_empty a (fun _ i => (m.immersion _ i).smoothAt) e).mono
   fun _ q =>
     ⟨q.1, GenericImmersion.clamped q.1 q.2 m d⟩

section
variable {I : Type} {A : Set I} {d : I→ChartMap}

variable [TopologicalSpace I][SmoothRetract I][DiscreteTopology I]

lemma indexedDisks_hasDimension : HasDimension (I× ℂ) 2 :=
  fun x => by rw[localDim_split, hasDimension_discreteRetract, plane_localDim]

lemma GenericImmersion.genericDisks (c : GenericImmersion (diskMap d) (indexedDisks A) V)
   (h : ∀p ∈ indexedDisks A, RegularAt (d p.1) (p.2, 0)) : GenericDisks d A V :=
 ⟨h, fun {p q} i j n u v => by
     obtain ⟨a, b⟩ := c.transverse _ i _ j n u v
     have z := smoothInverseAt_mk p.1 p.2
     have w := smoothInverseAt_mk q.1 q.2
     exact ⟨(show TransverseAt ((diskMap d)∘fun u => (p.1, u)) ((diskMap d)∘fun u => (q.1, u)) _ _ from ((a.precomp_left z.smoothAt z.regularAt.surjectiveDeriv).swap.precomp_left w.smoothAt w.regularAt.surjectiveDeriv).swap), b⟩⟩

lemma GenericDisks.genericImmersion (b : GenericDisks d A V) :
    GenericImmersion (diskMap d) (indexedDisks A) V := by
 refine ⟨fun p i => discreteRetract_immersionAt.mpr (show ImmersionAt
       (coreDisk (d p.1)) p.2 from b.immersionAt i.1 i.2),
    fun p i q j n u e => ?_⟩
 obtain ⟨a, t⟩ := b.ordinary i j n u e
 have z : ∀s : I× ℂ, SmoothInverseAt Prod.snd (fun x => (s.1, x)) s :=
   fun s => (smoothInverseAt_mk ..).flip
 have w : ∀s, diskMap d=ᶠ[𝓝 s] coreDisk (d s.1) ∘ Prod.snd :=
    fun s => ((z s).left.mono fun _ h => congr_arg (diskMap d) h.symm)
 exact ⟨((a.precomp_left (z p).smoothAt (z p).regularAt.surjectiveDeriv).swap.precomp_left
       (z q).smoothAt (z q).regularAt.surjectiveDeriv).swap.congr (w _) (w _), t⟩

variable {R : I× ℂ → ComplexPlanePair}

lemma GenericImmersion.generic_of_clamped (c : GenericImmersion R (indexedDisks A) V)
    (h : ∀u ∈ indexedDisks A, RegularAt (d u.1) (u.2, 0))
    (m : AgreesToFirstOrder (diskMap d) R (indexedDisks A)) : GenericDisks d A V :=
 GenericImmersion.genericDisks (c.transfer m) h

omit [SmoothRetract I] [DiscreteTopology I] in
lemma indexedDisks_compact [Finite I] : IsCompact (indexedDisks A) :=
  (toFinite A).isCompact.prod isCompact_closedUnitDisk

end

lemma closedUnitDisk_homotopicOn : HomotopicOn (fun _ => 0) id closedUnitDisk closedUnitDisk := by

 refine ⟨fun w=>w.1 • w.2,by fun_prop,fun w i=> ?_, fun _ _=>zero_smul ..,fun _ _=>one_smul ..,
    fun _ _ _ _ h => h.elim⟩
 rw [mem_closedUnitDisk, norm_smul, Real.norm_eq_abs, abs_of_nonneg i.1.1]
 exact (mul_le_of_le_one_left (norm_nonneg _) i.1.2).trans (mem_closedUnitDisk.mp i.2)

lemma exists_thickening {f : ℂ→ComplexPlanePair} (a : ∀x ∈ closedUnitDisk, ImmersionAt f x) :
 ∃d : ChartMap, ∀x ∈ closedUnitDisk, ThickeningAt d f x :=
 frame_thickeningAt _ isCompact_closedUnitDisk a (by simp) closedUnitDisk_homotopicOn

end

end OAI.Geometry.DifferentialTopology.Surgery

/-! Adding auxiliary disks to the system. -/

namespace OAI.Geometry.DifferentialTopology.Surgery

open Set Function Filter _root_.Topology TopologicalSpace Metric Module
open scoped ContDiff

noncomputable section

variable {I : Type} {A : Set I} {d : I→ChartMap} {U V : Set ComplexPlanePair}

section
variable [TopologicalSpace I][DiscreteTopology I]
         {R : I× ℂ→ComplexPlanePair}

lemma locally_constant_index {p : I× ℂ} :
   ∀ᶠq in 𝓝[indexedDisks A] p, q.1 = p.1 :=
  Eventually.filter_mono nhdsWithin_le_nhds (continuousAt_fst.eventually
      (show ∀ᶠx in 𝓝 p.1,x=p.1 by simp))

lemma continuity_indexedDisks (t : ∀i ∈ A, ContinuousOn (fun z => R (i, z)) closedUnitDisk) :
  ContinuousOn R (indexedDisks A) := by
 intro x i
 refine ContinuousWithinAt.congr_of_eventuallyEq (f := fun p => R (x.1, p.2)) ?_ ?_ ?_
 · exact ((t x.1 i.1).comp continuousOn_snd (fun _ j => j.2)) _ i
 · exact locally_constant_index.mono (by rintro ⟨i, y⟩ e; simp_all)
 · rfl

variable [SmoothRetract I]

lemma GenericImmersion.attach (b : GenericDisks d A V)
  (m : AgreesToFirstOrder R (diskMap d) (indexedDisks A))
  (t : GenericImmersion R (indexedDisks univ) V) :
  ∃g : I→ChartMap, EqOn g d A ∧ GenericDisks g univ V ∧
   EqOn (diskMap g) R (indexedDisks univ) := by
 classical
 choose h a using fun i : I => exists_thickening (fun z y =>
      discreteRetract_immersionAt.mp (t.immersion (i, z) ⟨trivial, y⟩))
 let g i := if i ∈ A then d i else h i
 have hd : ∀p, p ∈ indexedDisks (univ : Set I)→
      (RegularAt (g p.1) (p.2, 0) ∧ diskMap g p = R p ∧ ambientDeriv (diskMap g) p = ambientDeriv R p) := by
    intro p v
    by_cases i : p.1 ∈ A
    · have j : p ∈ indexedDisks A := ⟨i, v.2⟩
      have j' : diskMap g=ᶠ[𝓝 p] diskMap d :=
        (continuousAt_fst.eventually (show ∀ᶠk in 𝓝 p.1, k ∈ A by simp[i])).mono
          fun _ e=>by simp [diskMap,g,e]
      exact ⟨by simpa [g,i] using b.regular _ j,
          j'.eq_of_nhds.trans (m.eqOn j).symm, (ambientDeriv_congr j').trans (m.jet _ j).symm⟩

    have w := a p.1 _ v.2
    have e : diskMap g =ᶠ[𝓝 p] R := by
       filter_upwards[(smoothInverseAt_mk p.1 p.2).right,
          continuousAt_snd.eventually w.restrict_zero]
       rintro ⟨k, u⟩ j f
       have k' : p.1 = k := congr_arg Prod.fst j
       subst k
       simpa[diskMap, coreDisk, g, i] using f
    exact ⟨by simpa[g, i] using w.regularAt, e.eq_of_nhds, ambientDeriv_congr e⟩
 have cl : AgreesToFirstOrder (diskMap g) R (indexedDisks univ) :=
    ⟨fun _ j => (discreteRetract_immersionAt.mpr ((immersionAt_firstAxis _).compWith (hd _ j).1.toImmersionAt)).smoothAt,
       fun _ j => (hd _ j).2.1, fun _ j => (hd _ j).2.2⟩
 exact ⟨_, fun _ j => ite_eq_left j,
      t.generic_of_clamped (fun _ j => (hd _ j).1) cl, cl.eqOn⟩

end

/-- Put an enlarged family of disks in general position. -/
lemma GenericDisks.assemble [Finite I]
  (b : GenericDisks d A V)
  {R : I× ℂ→ComplexPlanePair}{goal : I→(ℂ→ComplexPlanePair)→Prop}
  (e : EqOn R (diskMap d) (indexedDisks A))
  (c : ∀i, ContinuousOn (R ∘ fun z => (i, z)) closedUnitDisk)
  (s : ∀i, ∀ᶠt in compactOpenNhds closedUnitDisk (R ∘ fun z => (i, z)), goal i t) :
 ∃g : I→ChartMap, EqOn g d A ∧ GenericDisks g univ V ∧ ∀i, goal i (coreDisk (g i)) := by
 let : TopologicalSpace I:=⊥
 let : DiscreteTopology I := ⟨rfl⟩
 let := discreteRetract I
 have m := frequently_genericImmersion indexedDisks_compact indexedDisks_compact
    (continuity_indexedDisks (A := univ) (R := R) fun i _ => c i)
    indexedDisks_hasDimension b.genericImmersion (fun _ j => (e j.1).symm)
 have r(i) := (tendsto_precomp (f := R) (K := indexedDisks univ) (fun z : ℂ => (i, z))
     (by fun_prop) (fun _ v=>⟨trivial,v⟩)).eventually (compactOpenNhds_eventually_eventually (s i))
 obtain ⟨h, ⟨l, q⟩, t⟩ := (m.and_eventually (eventually_all.mpr r)).exists
 obtain ⟨g, z, d, w⟩ := q.attach b l
 exact ⟨_, z, d, fun i =>
   center_of ((t i).filter_mono (compactOpenNhds_mono le_rfl
       (fun _ k => w (x := (i, _)) ⟨trivial, k⟩)))⟩

variable {J : Type} {r : J→I} {c : J→ChartMap}

def reindexDisks (r : J→I) (p : J× ℂ) : I× ℂ := (r p.1, p.2)

lemma indexedDisks_cast (r : J→I) :
    indexedDisks (range r) = reindexDisks r '' indexedDisks univ := by
 ext x; rcases x with ⟨x, z⟩; simp [indexedDisks, range, reindexDisks, and_comm]

lemma GenericDisks.pullback (b : GenericDisks d A V) (h : Injective r)
  (m : range r ⊆ A)(t : d ∘ r = c) : GenericDisks c univ V := by
 subst c
 have w :=
   fun {p} (i : p ∈ indexedDisks univ) => show reindexDisks r p ∈
     indexedDisks A from ⟨m (mem_range_self _), i.2⟩
 have k : Injective (reindexDisks r) :=
   fun _ _ e => Prod.ext (h (Prod.mk.inj e).1) (Prod.mk.inj e).2
 refine ⟨fun _ i => b.regular _ (w i), ?_⟩
 intro p q i j n v e
 have y := b.ordinary (w i) (w j) (mt (fun e => k e) n) v e
 exact ⟨y.1, fun _ l f => (y.2 _ (w l) f).imp (@k _ _) (@k _ _)⟩

/-- Reindex along an injection. -/
lemma GenericDisks.reindex (b : GenericDisks c univ V) (e : d∘r = c) :
  GenericDisks d (range r) V := by
 subst c
 constructor
 · rw[indexedDisks_cast]; rintro _ ⟨_, i, rfl⟩; exact b.regular _ i
 rintro p q i j
 rw[indexedDisks_cast] at i j
 obtain ⟨p, i, rfl⟩ := i; obtain ⟨q, j, rfl⟩ := j
 intro n v u
 have x := b.ordinary i j (mt (congr_arg _) n) v u
 refine ⟨x.1, ?_⟩
 rw [indexedDisks_cast]
 rintro _ ⟨_, t, rfl⟩ z
 exact (x.2 _ t z).imp (congr_arg _) (congr_arg _)

lemma GenericDisks.add_disks [Finite I][Finite J] (b : GenericDisks d univ V)
 {r : J→ℂ→ComplexPlanePair}{goal : J→(ℂ→ComplexPlanePair)→Prop}
 (t : ∀j, ContinuousOn (r j) closedUnitDisk)
 (s : ∀j, ∀ᶠf in compactOpenNhds closedUnitDisk (r j), goal j f) :
 ∃g : I⊕J→ChartMap, g ∘Sum.inl = d ∧ GenericDisks g univ V ∧ ∀j,
   goal j (coreDisk (g (.inr j))) := by
 let y : I⊕J→ChartMap := Sum.elim d (fun _ _ => 0)
 let A := range (Sum.inl (β := J) (α := I))
 let R : I⊕J→ℂ→ComplexPlanePair := Sum.elim (coreDisk ∘ d) r
 have e : GenericDisks y A V := b.reindex rfl
 have w' : ∀i, ∀ᶠf in compactOpenNhds closedUnitDisk (uncurry R ∘ fun z => (i, z)),
    Sum.elim (α := I) (fun _ _ => True) goal i f := by
   rintro (i|j)
   · exact Eventually.of_forall fun _ => trivial
   exact s j
 obtain ⟨g, z, a, k⟩ := e.assemble (R := uncurry R) (by
   unfold A;rw [indexedDisks_cast]
   rintro _ ⟨_, _, rfl⟩;rfl)
   (Sum.rec (fun _ => b.cont (mem_univ _)) t) w'
 exact ⟨_, funext fun _ => z (mem_range_self _), a, fun j => k (.inr j)⟩

lemma diskUnion_reindex (r : J→I) (d : I→ChartMap) :
  diskUnion d (range r) = diskUnion (d ∘ r) univ := by
 unfold diskUnion;rw[indexedDisks_cast, image_image];rfl

lemma edgeless_reindex (r : J→I) (d : I→ChartMap) :
  InteriorIn d (range r) V ↔ InteriorIn (d∘r) univ V := by
 unfold InteriorIn
 rw [indexedDisks_cast, forall_mem_image]
 rfl

lemma relativeReplacement_reindex (r : J→I) (d h : I→ChartMap) :
    RelativeReplacement d h (range r) V ↔ RelativeReplacement (d∘r) (h∘r) univ V := by
 have k {a t : I→ChartMap}(w : RelativeReplacement a t (range r) V) :
    ∀p ∈ indexedDisks univ, diskMap (a∘r) p ∉ V→SameGermAt (a∘r) (t∘r) p := fun u m =>
         w.agrees_outside_source (reindexDisks r u) ⟨mem_range_self _, m.2⟩
 have j {a t : I→ChartMap}(w : RelativeReplacement (a∘r) (t∘r) univ V) :
    ∀p ∈ indexedDisks (range r), diskMap a p ∉ V→SameGermAt a t p := by
      rw[indexedDisks_cast];rintro _ ⟨_, m, rfl⟩;exact w.agrees_outside_source _ m
 exact ⟨fun t => ⟨k t, k t.symm⟩, fun t => ⟨j t, j t.symm⟩⟩

end

end OAI.Geometry.DifferentialTopology.Surgery
