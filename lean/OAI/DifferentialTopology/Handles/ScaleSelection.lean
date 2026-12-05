module

public import OAI.DifferentialTopology.Handles.DisjointCopies

/-! Selection of scales for disjoint translates of meridian supports. -/

namespace OAI

@[expose] public section

open Set Function Filter Topology TopologicalSpace Metric Module
open scoped ContDiff
set_option autoImplicit false
noncomputable section
namespace DifferentialTopology.Handles

/-- Two opposite offsets indexed by a Boolean. -/
def signedValue : ℝ → Bool → ℝ := fun x =>
 fun v => if v then x else -x

@[simp] lemma signedValue_true (x) : signedValue x true = x := rfl
@[simp] lemma signedValue_false (x) : signedValue x false =-x := rfl
lemma signedValue_pos_eq {x y} {u v : Bool} (s : 0<x) (t : 0<y)
    (e : signedValue x u = signedValue y v) : x = y ∧ u = v := by
 cases u<;>cases v<;>simp at *<;>linarith

namespace CollaredTower
variable {V D W T R : Set complexTwoSpace} {t : CollaredTower V} {q : HeightTranslation} {P : circleMap}

lemma disjointCopies_of_disjoint_translates {x : ℝ → complexTwoSpace}
    {L : ℝ → Set complexTwoSpace} {U : Set ℝ}
 (o : U ∈ 𝓝[>] 0) (pos : U ⊆ Ioi 0)
 (l :∀ δ ∈ U, MeridianNeighborhood V W (x δ) (L δ) (fun i => q.shift (signedValue δ i) ∘ P))
 (a : U.PairwiseDisjoint L)
 (c :∀ δ ∈ U, x δ ∈ R ∧ L δ ⊆ D ∧ Disjoint (L δ) t.collar.support)
 (f :∀ δ ∈ U,∀ i, L δ ∩ q.shift (signedValue δ i) '' T = range (q.shift (signedValue δ i) ∘ P))
 (y :∀ δ ∈ U,∀ i, Disjoint (q.shift (signedValue δ i) '' T) t.collar.support)
 (k :∀ δ ∈ U,∀ r ∈ U, δ ≠ r → ∀ i, Disjoint (L δ) (q.shift (signedValue r i) '' T)) :
 t.DisjointCopies W R T D P q := by
 intro J _ A h
 set M := U ∩ A ∩ {x|-x ∈ A}
 have m : M.Infinite := by
   obtain ⟨r, i, j⟩ := (nhdsGT_basis (0 : ℝ)).mem_iff.mp
    (show M ∈ 𝓝[>] 0 from inter_mem (inter_mem o (nhdsWithin_le_nhds h))
      (nhdsWithin_le_nhds ((continuous_neg.tendsto' _ _ neg_zero) h)))
   exact (Ioo_infinite i).mono j
 obtain ⟨d, b, w⟩ := exists_distinct_representatives (s := (univ : Set J)) finite_univ (fun _ _ => m) finite_empty
 have p j : d j ∈ U := (w j trivial).1.1.1
 have n j : 0<d j := pos (p j)
 refine ⟨fun i => signedValue (d i.1) i.2, x ∘ d, L ∘ d,
    ⟨fun _ => l _ (p _), fun i j n => a (p _) (p _) (fun w => n (b trivial trivial w)),
     fun _ _ => f _ (p _) _, fun j i n => k _ (p _) _ (p _) (fun w => n (b trivial trivial w))⟩,
     fun i j h =>?_, fun i => ⟨?_,?_, y _ (p _) _⟩, fun j => c _ (p _)⟩
 · exact Prod.ext (b trivial trivial (signedValue_pos_eq (n _) (n _) h).1) (signedValue_pos_eq (n _) (n _) h).2
 · obtain ⟨i, _|_⟩ := i; exact (w _ trivial).1.2; exact (w _ trivial).1.1.2
 obtain ⟨i, _|_⟩ := i; simp[(n i).ne']; exact (n i).ne'

end CollaredTower

variable {W A L V : Set complexTwoSpace} {f : coordinatePlane → complexTwoSpace} {p : Bool → circleMap} {x : complexTwoSpace}

lemma TrivialBoundaryTransport.rotate_parameter {u : circleMap}
    (h : TrivialBoundaryTransport L u) (a : ℝ) : TrivialBoundaryTransport L
    (fun v => u (circleParam a * v)) := by
 have w : HomotopicOn (fun v => u (circleParam a * v)) u univ L :=
    (HomotopicOn.intro (f:=u) (U:=L) (g:=fun v=>u (circleParam a * v))
     (fun z => u (circleParam (z.1*a) * z.2)) ((h.continuous.comp (by fun_prop)).continuousOn)
     (fun _ _ => h.mapsInto _) (fun _ _ => by simp) (fun _ _ => by simp)).swap
 exact TrivialBoundaryTransport.of_homotopic w h

lemma TransverseSquare.finiteDisjointSupports_center {c : unitCircle → ℝ → complexTwoSpace}
    (e :∀ z, f z = c (circleParam z.1) z.2)
    (l : TrivialBoundaryTransport A (fun v => c v halfInterval.lowerEndpoint))
    (r : TrivialBoundaryTransport A (fun v => c v halfInterval.upperEndpoint)) :
    KillsMeridianAt A f := by
 refine finiteDisjointSupports_cylinder (c := fun v => c (circleParam (-1/2)*v)) ?_ (TrivialBoundaryTransport.rotate_parameter l _) (TrivialBoundaryTransport.rotate_parameter r _)
 intro v; rw[e, shiftedCircleParam,←circleParam_add]
 ring_nf

lemma MeridianNeighborhood.meridianNeighborhood_of_extension {c : unitCircle → ℝ → complexTwoSpace}
  (o : IsOpen V) (a : IsOpen (V\W)) (s : RegularSheetPoint W x)
  (d : IsCompact L) (w : HasInessentialNeighborhood V L)
  (h : TransverseSquare W x f)
  (e :∀ z, f z = c (circleParam z.1) z.2)
  (u : MapsTo f centeredSquare L)
  (y : L ∩ W ⊆ f '' centeredSquare)
  (lo : (fun v => c v halfInterval.lowerEndpoint) = p false)
  (hi : (fun v => c v halfInterval.upperEndpoint) = p true) :
  MeridianNeighborhood V W x L p := by
 refine ⟨d, w, fun K m k b v z => h.meridianSupport s o a (u.mono_right m) k b
    (fun _ i => y ⟨by_contra fun n => disjoint_left.mp v ⟨i.1, n⟩ i.2, i.2⟩) (TransverseSquare.finiteDisjointSupports_center e ?_ ?_)⟩
 · exact lo ▸ z _
 exact hi ▸ z _

/-- Cylinder notation. -/
def cylinderOver (I : Set ℝ) : Set (unitCircle×ℝ) := univ ×ˢ I
def circleAtHeight (c : unitCircle×ℝ → complexTwoSpace) (t : ℝ) : circleMap := fun v => c (v, t)
lemma compact_band (a b : ℝ) : IsCompact (cylinderOver (Icc a b)) := isCompact_univ.prod isCompact_Icc

lemma mapsTo_band {X : Type}[TopologicalSpace X] {K : Set X} {a b : ℝ}
   {u : X → unitCircle} {f g : X → ℝ}
   (t : ContinuousOn u K)
   (h : ContinuousOn f K) (i : ContinuousOn g K)
   (m : MapsTo f K (Icc a b)) (n : MapsTo g K (Icc a b)) :
   HomotopicOn (fun x => (u x, f x)) (fun x => (u x, g x)) K (cylinderOver (Icc a b)) := by
 refine HomotopicOn.intro (fun z => (u z.2, f z.2 + z.1*(g z.2-f z.2))) ?_
    (fun _ l => ⟨trivial, (convex_Icc _ _).add_smul_sub_mem (m l.2) (n l.2) l.1⟩)
    (by intro; simp)
    (by intro; simp)
 have r : MapsTo Prod.snd (timeInterval ×ˢ K) K := fun _ l => l.2
 exact ContinuousOn.prodMk (t.comp continuous_snd.continuousOn r)
   ((h.comp continuous_snd.continuousOn r).add (continuous_fst.continuousOn.mul
    ((i.comp continuous_snd.continuousOn r).sub (h.comp continuous_snd.continuousOn r))))

variable {c : unitCircle×ℝ → complexTwoSpace} {a b t r : ℝ}
lemma follow_cylinderOver
   (u : t ∈ Icc a b) (l : r ∈ Icc a b)
   (h : ContinuousOn c (cylinderOver (Icc a b))) :
   HomotopicOn (circleAtHeight c t) (circleAtHeight c r) univ (c '' cylinderOver (Icc a b)) := by
 exact (mapsTo_band continuousOn_id continuousOn_const continuousOn_const (fun _ _ => u)
   (fun _ _ => l)).join h (mapsTo_image ..)

lemma band_inessentialNeighborhood
   (o : IsOpen V)
   (u : t ∈ Icc a b)
   (i : InjOn c (cylinderOver (Icc a b)))
   (h : ContinuousOn c (cylinderOver (Icc a b)))
   (m : MapsTo c (cylinderOver (Icc a b)) V)
   (v : TrivialBoundaryTransport V (circleAtHeight c t)) :
   HasInessentialNeighborhood V (c '' cylinderOver (Icc a b)) := by
 have q := (mapsTo_band (K := cylinderOver (Icc a b)) continuous_fst.continuousOn
      continuous_snd.continuousOn continuousOn_const
    (fun _ i => i.2) (fun _ _ => u)).join h m
 exact HasInessentialNeighborhood.of_homotopic_image (compact_band _ _) o i q ((v.inessentialNeighborhood o <|
    fun j k e => Prod.mk.inj (i ⟨trivial, u⟩ ⟨trivial, u⟩ e)|>.1).smaller (by
     rintro _ ⟨z, _, rfl⟩
     exact ⟨z.1, rfl⟩))

lemma cylinderOver_parametrizedDimension (h :∀ x ∈ cylinderOver (Icc a b), SmoothAt c x) :
    CountablyParametrized 2 (c '' cylinderOver (Icc a b)) := by
 refine countablyParametrized_source _ h ?_
 rintro ⟨x, y⟩ _
 simp [localDim_split, localDim_eq_finrank, size_unitCircle]

lemma halfOpenBand_hasInessentialNeighborhoods (e : a ≤ b)
   (o : IsOpen V)
   (i : InjOn c (cylinderOver (Icc a b)))
   (h : ContinuousOn c (cylinderOver (Icc a b)))
   (m : MapsTo c (cylinderOver (Ioc a b)) V)
   (v : TrivialBoundaryTransport V (circleAtHeight c b)) :
   HasInessentialNeighborhoods V (c '' cylinderOver (Ioc a b)) := by
 intro X f k
 have g : cylinderOver (Ioc a b) ⊆ cylinderOver (Icc a b) := prod_mono Subset.rfl Ioc_subset_Icc_self
 set B := cylinderOver (Icc a b) ∩ c ⁻¹' X
 rcases X.eq_empty_or_nonempty with rfl|⟨x, w⟩
 · exact HasInessentialNeighborhood.smaller (v.inessentialNeighborhood o (fun x y h => Prod.mk.inj (i ⟨trivial, e, le_rfl⟩ ⟨trivial, e, le_rfl⟩ h) |>.1)) (empty_subset _)
 obtain ⟨z, e, rfl⟩ := f w
 have q : IsCompact B := (compact_band a b).of_isClosed_subset
     (h.preimage_isClosed_of_isClosed (compact_band a b).isClosed k.isClosed) inter_subset_left
 obtain ⟨y, d, j⟩ := q.exists_isMinOn (show B.Nonempty from ⟨z, g e, w⟩) continuous_snd.continuousOn
 obtain ⟨_, u, h'⟩ := f d.2
 rw[i (g u) d.1 h'] at u
 have p : cylinderOver (Icc y.2 b) ⊆ cylinderOver (Ioc a b) := fun _ t => ⟨trivial, lt_of_lt_of_le u.2.1 t.2.1, t.2.2⟩
 refine HasInessentialNeighborhood.smaller (band_inessentialNeighborhood o
     (show b ∈ Icc y.2 b from ⟨u.2.2, le_rfl⟩) (i.mono (p.trans g)) (h.mono (p.trans g)) (m.mono_left p) v) ?_
 intro v n; obtain ⟨_, a, rfl⟩ := f n; exact ⟨_, ⟨trivial, j ⟨g a, n⟩, a.2.2⟩, rfl⟩

end DifferentialTopology.Handles

end

end

end OAI
