module

public import OAI.NumberTheory.Langlands.AG.Higher.Badge
public import OAI.NumberTheory.Langlands.AG.Higher.Fuel
import OAI.NumberTheory.Langlands.AG.UniversallyClosed
import OAI.NumberTheory.Langlands.AG.Space.External
import OAI.NumberTheory.Langlands.AG.Smooth

/-!
# Sparks and gluing

Spark gives the required excision, support and high-open claims, and
transfers to proper images along maps that are onto in higher Chow.
`Wind` projections (smooth and satisfying homotopy invariance) shift
Spark iff. Gluing for Wind reduces local-trivial bundle proof to affine.
Thus the four proclamations Lock, Seal, Breeze, Bridge imply Fuel
(by `forge`) using also the calibration theorem of Caliber.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.AG.Higher
open _root_.CategoryTheory Space

open scoped RatTopology
variable {k : Type} [Field k] [ChowBM k] [Biv (Space k)] [Orientation k] [Desk k]
section
open _root_.Topology CycleAPI
variable {X Y Z : Space k} [Good X] [Good Y] [Good Z] {f : X ⟶ Y} {g : Z ⟶ Y}
  {m i : ℤ} {t : ℕ}

/-- Proper image of a space with fuel, if onto in higher Chow. -/
lemma Spark.send_onto (hf : BProper f)
    (h : ∀ t, (script X i).Onto (script Y i) (send f) t)
    (hx : Spark X m i) : Spark Y m i := by
  simpa using (pin_send hf).pass (by simpa using h) hx

lemma Spark.send_both [Seal k] (hf : BProper f)
    (h : BijK f) : Spark X m i ↔ Spark Y m i := by
  simpa using (pin_send hf).iff_of (m:=m) (i:=i) (by
    intro a t; rw [add_zero]
    exact (bij_send hf h a).equi (script_laws _ _) _)

namespace Door

section
variable [Lock k] [Seal k] (d : Door f g)
include d

lemma badge_exit :
    badge Z i t ≤ (badge Y i t).map (back g _) ⊔ (script Z i).b t :=
  (pin_back d.op.bsmooth).badge_up ((d.strip _).high (script_laws _ _).bottom)

/-- Lift all middle homology to badges, when the open has fuel. -/
lemma exit (hz : Spark Z m i) (ht : i+t ≤ m) :
    (script Z i).z t ≤ (badge Y i t).map (back g _) ⊔ (script Z i).b t :=
  (hz.mid ht).trans (sup_le d.badge_exit le_sup_right)

lemma support (hz : Spark Z m i) (ht : i+t < m) :
    (script X i).Equi (script Y i) (send f) t := by
  apply (d.strip i).support (hz.low ht)
  intro z h
  obtain ⟨_,⟨x,hx,rfl⟩,y,hy,rfl⟩ := Submodule.mem_sup.mp (d.exit hz (by omega) h)
  exact ⟨x,badged _ _ _ hx,by simpa⟩

lemma excise (hx : Spark X m i) (hz : Spark Z m i) : Spark Y m i where
  low ht y hy := by
    obtain ⟨x,xc,v⟩ := (d.support hz ht).onto hy
    simpa using ((script Y i).b _).add_mem v ((d.strip i).left.b (hx.low ht xc))
  mid {t} ht y hy := by
    obtain ⟨_,⟨w,wj,rfl⟩,n,hn,e⟩ := Submodule.mem_sup.mp
      (d.exit hz ht ((d.strip i).right.z hy))
    have b : back g _ (y-w) ∈ (script _ i).b _ := by rw [map_sub,← e]; simpa
    obtain ⟨x,h,p⟩ := (d.strip i).exact_mid
      (((script Y i).z _).sub_mem hy (badged _ _ _ wj)) b
    obtain ⟨u,hu,v,hv,rfl⟩ := Submodule.mem_sup.mp (hx.mid ht h)
    exact Submodule.mem_sup.mpr ⟨_, (badge Y i t).add_mem wj
      (show send f _ u ∈ badge Y i t from
        (pin_send d.proper).badge_map (add_zero _) hu), _,
      ((script Y i).b t).add_mem p ((d.strip i).left.b hv),
      by rw [map_add]; abel⟩

omit [Seal k] in
lemma high (h : dimSet (Set.range (ptMap g))ᶜ ≤ dimBound (i-1)) (hy : Spark Y m i) :
    Spark Z m i := by
  have p : Set.range (ptMap f) ⊆ dimLE _ (i-1) :=
    d.pair.symm ▸ mass_int.mp (mass_le_int.mpr h)
  have q : Thin (X:=X) Set.univ (i-1) := (thin_tr (S:=Set.univ) .univ).mpr fun x _ =>
    show iDim x ≤ i-1 by rw [← d.inj.small.dim]; exact p (Set.mem_range_self x)
  have c (t) : (script X i).chain t = ⊥ := by
    apply chain_void
    intro x
    have t : iDim x ≤ i-1+(t-1) := (thin_tr (S:=Set.univ) .univ).mp
      ((q.cross (thin_simplex k t)).sub fun _ _ => ⟨trivial,trivial⟩) (Set.mem_univ x)
    omega
  have j : Pin Y Z 0 (back g) := pin_back d.op.bsmooth
  simpa using j.pass (fun t => by rw [add_zero]; exact (d.strip i).high (c _)) hy

end
end Door

variable {d : ℕ}

/-- Homotopy invariant projection. -/
def Wind (f : X ⟶ Y) (d : ℕ) : Prop :=
  ∀ i t, (script Y i).Equi (script X (i+d)) (back f) t

namespace Wind

lemma spark [Seal k] (h : Wind f d) (p : BSmooth f d) :
    Spark X (m+d) (i+d) ↔ Spark Y m i :=
  ((pin_back p).iff_of h).symm

lemma comp {g : Y ⟶ Z} {a} (p : BSmooth f d) (q : BSmooth g a)
    (h : Wind f d) (j : Wind g a) : Wind (f ≫ g) (d+a) := by
  intro i t
  rw [show i + ↑(d+a) = i+a+d by omega]
  exact (j i t).comp (h _ _) (back_map (p.comp q) (by omega))
    (fun x _ => back_back p q rfl x)

lemma iso (f : X ⟶ Y) [IsIso f] : Wind f 0 := by
  intro i t
  rw [Nat.cast_zero,add_zero]
  have p := BSmooth.iso f
  have q := BSmooth.iso (inv f)
  refine Tape.Bij.equi ⟨back_map p (by simp), ?_, ?_⟩ (script_laws _ _) _
  · intro n x _ e
    rw [← back_id x, ← back_back q p (IsIso.inv_hom_id _),e,map_zero]
  · intro n y hy
    exact ⟨_,back_chain q (by simp) hy,by rw [back_back p q (IsIso.hom_inv_id _),back_id]⟩

lemma via_iso (p : BSmooth f d) (h : Wind f d) (e : Z ≅ X) : Wind (e.hom ≫ f) d := by
  simpa using comp (BSmooth.iso _) p (iso e.hom) h

lemma empty (p : BSmooth f d) [IsEmpty Y.Pt] : Wind f d := by
  have : IsEmpty X.Pt := ⟨fun x => isEmptyElim (ptMap f x)⟩
  intro i t
  refine ⟨back_map p rfl,
    fun hx _ => (spark_void (i+t+1) i).low (by omega) hx, ?_⟩
  intro y hy
  refine ⟨0,Submodule.zero_mem _,?_⟩
  rw [map_zero,sub_zero]
  exact (spark_void (i+d+t+1) _).low (by omega) hy

lemma glue [Lock k] {X' Y' Z' : Space k} [Good X'] [Good Y'] [Good Z']
    {a : Y' ⟶ Y} {b : X' ⟶ X} {c : Z' ⟶ Z} {f' : X' ⟶ Y'} {g' : Z' ⟶ Y'}
    (l : Door f g) (p : BSmooth a d) (sq : IsPullback b f' f a)
    (rt : IsPullback c g' g a) (hb : Wind b d) (hc : Wind c d) : Wind a d := by
  have o := l.base sq rt
  intro i t
  refine (l.strip i).five (o.strip (i+d)) (hb i) (back_map p rfl) (hc i) ?_ ?_ t
  · intro n x _
    exact back_send sq.flip l.proper p x
  · intro n x _
    rw [back_back (p.base rt.flip) l.op.bsmooth rt.w,back_back o.op.bsmooth p rfl]

end Wind

/-- All pullbacks over a piece have Wind. -/
def Swirl (f : X ⟶ Y) (d : ℕ) (u : Set Y.Pt) : Prop :=
  ∀ {S T : Space k} [Good S] [Good T] {a : T ⟶ X} {b : T ⟶ S} {c : S ⟶ Y},
    IsPullback a b f c → (∀ x, ptMap c x ∈ u) → Wind b d

variable [Lock k]

omit [Good X] [Good Y] in
lemma Swirl.union (p : BSmooth f d) {u v} (op : IsOpen u) (l : Swirl f d u)
    (r : Swirl f d v) : Swirl f d (u ∪ v) := by
  intro S T _ _ a b c sq h
  let w := ptMap c ⁻¹' u
  have o : IsOpen w := op.preimage (continuous_ptMap _)
  let g := locus.incl w
  let j := locus.incl wᶜ
  have hdoor : Door j g := by
    have := Door.outside (openImm_onSet o)
    rw [range_ptMap_onSet] at this
    exact this
  have := PlotAPI.locus_good o.isLocallyClosed
  have := PlotAPI.locus_good o.isClosed_compl.isLocallyClosed
  refine Wind.glue hdoor (p.base sq) (pb.isPullback _ _) (pb.isPullback _ _) ?_ ?_
  · apply r (((pb.isPullback j b).flip).paste_horiz sq)
    intro x
    rw [ptMap_comp]
    exact (h _).resolve_left (show ptMap j x ∈ wᶜ from (range_ptMap_onSet wᶜ).le (Set.mem_range_self x))
  · apply l (((pb.isPullback g b).flip).paste_horiz sq)
    intro x
    rw [ptMap_comp]
    exact (show ptMap g x ∈ w from (range_ptMap_onSet w).le (Set.mem_range_self x))

omit [Good X] in
lemma Swirl.cover (p : BSmooth f d)
    (h : ∀ y : Y.Pt, ∃ u, IsOpen u ∧ y ∈ u ∧ Swirl f d u) : Swirl f d Set.univ := by
  classical
  choose u o m s using h
  obtain ⟨t,ht⟩ := (TopologicalSpace.NoetherianSpace.isCompact Set.univ).elim_finite_subcover
    u o fun y _ => Set.mem_iUnion.mpr ⟨y,m y⟩
  rw [ht.antisymm (Set.subset_univ _)]
  clear ht
  induction t using Finset.induction_on with
  | empty =>
    simp only [Finset.notMem_empty,Set.iUnion_false,Set.iUnion_empty]
    intro S T _ _ a b c sq r
    have : IsEmpty S.Pt := ⟨r⟩
    exact Wind.empty (p.base sq)
  | insert x t _ ih =>
    rw [Finset.set_biUnion_insert]
    exact union p (o x) (s x) ih

end

variable {X Y Z T B : Space k}

omit [ChowBM k] [Biv (Space k)] [Orientation k] [Desk k] in
private lemma focus {U : Space k} {j : U ⟶ Y} {f : X ⟶ Y} {g : Z ⟶ X}
    {p : Z ⟶ U} (sq : IsPullback g p f j) (o : OpenImm j)
    {a : T ⟶ X} {b : T ⟶ B} {c : B ⟶ Y}
    (s : IsPullback a b f c) (h : ∀ x, ptMap c x ∈ Set.range (ptMap j)) :
    ∃ (d : B ⟶ U) (e : T ⟶ Z), IsPullback e b p d := by
  obtain ⟨d,rfl⟩ := o.exists_lift c (Set.range_subset_iff.mpr h)
  let m : a ≫ f = (b ≫ d) ≫ j := s.w.trans (Category.assoc ..).symm
  exact ⟨d,sq.lift _ _ m,.of_right (by simpa using s) (sq.lift_snd _ _ m) sq⟩


variable {f : X ⟶ Y} {ι : Type} [Finite ι]

lemma Hut.bsmooth [QP X] [QP Y] (h : Hut f ι) : BSmooth f (Nat.card ι) := by
  refine (QPFlatAPI.smooth _ _).mpr ⟨inferInstance,Locally.of_local ?_ ?_,?_⟩
  · exact representable _
  · intro x; obtain ⟨U,j,g,o,w,sq⟩ := h (ptMap f x)
    refine ⟨_,g,o.base sq.flip,?_,?_⟩
    · rw [Door.pt_eq sq.flip]; exact w
    · rw [sq.w]; exact ((aff_smooth U ι).comp o.bsmooth).smooth
  · intro K hf T a b c s
    let := hf.toField
    let y := (ptSpec K).symm (Classical.ofNonempty)
    obtain ⟨U,j,g,o,w,sq⟩ := h (ptMap c y)
    obtain ⟨d,e,s⟩ := focus sq o s (fun x => (show x=y from
      (ptSpec _).injective (Subsingleton.elim _ _)).symm ▸ w)
    have := o.bsmooth.qp
    exact (aff_smooth _ _).fibers hf s


variable (k) in
/-- The two remaining homotopy and transfer inputs. -/
class Breeze : Prop where
  plane_wind (X : Space k) [Good X] (ι : Type) [Finite ι] :
    Wind (prod.fst : X ×ₛ plane k ι ⟶ X) (Nat.card ι)

variable (k) in
class Bridge : Prop where
  onto {X Y : Space k} [Good X] [Good Y] {f : X ⟶ Y} :
    Covered f → ∀ i t, (script X i).Onto (script Y i) (send f) t

lemma Hut.swirl [Breeze k] [Lock k] [QP X] [QP Y] (h : Hut f ι) :
    Swirl f (Nat.card ι) Set.univ := by
  refine Swirl.cover h.bsmooth fun y => ?_
  obtain ⟨U,j,g,o,w,sq⟩ := h y
  refine ⟨_,o.isOpen,w,?_⟩
  intro B T _ _ a b c s r
  obtain ⟨d,e,p⟩ := focus sq o s r
  have q : IsPullback (prod.map d (𝟙 (plane k ι))) prod.fst (AffSpace.π U ι) d :=
    (prod.map_fst_pb d (plane k ι)).flip
  rw [← p.isoIsPullback_hom_snd _ _ q]
  exact Wind.via_iso (plane_board k ι).fst (Breeze.plane_wind _ _) _


variable (k) [Lock k] [Seal k] [Breeze k] [Bridge k]

theorem forge (h : (folio k).Ordinary) : Nonempty (Fuel k) := by
  exact ⟨{
    book := folio k
    ordinary := h
    ok := Spark
    mono h hx := hx.mono h
    zero i := spark_zero _ i
    empty hx m i := spark_void m i
    perfect h _ _ := Spark.send_both (pe_rad h).1 (pe_rad h).2
    excise {X} _ {s} _ _ hs := by
      have := PlotAPI.locus_good hs.isLocallyClosed
      have := PlotAPI.locus_good hs.isOpen_compl.isLocallyClosed
      have d := Door.close (CycleAPI.bproper_locus hs) (app_injective _)
      have r : Set.range (ptMap (locus.incl s)) = s := range_ptMap_onSet s
      rw [r] at d
      exact d.excise
    cover h := Spark.send_onto ((ChowModelAPI.proper_good _).mpr h.uc) (Bridge.onto h _)
    high op :=
      have := PlotAPI.locus_good op.isOpen.isClosed_compl.isLocallyClosed
      (Door.outside op).high
    hut h sq _ _ := (h.swirl sq (fun _ => trivial)).spark (h.bsmooth.base sq)
    prod X _ ι _ m i := by
      let e : AffSpace (pt k) ι ×ₛ X ≅ X ×ₛ plane k ι :=
        { hom := prod.lift prod.snd (prod.fst ≫ (plane.aff k ι).inv)
          inv := prod.lift (prod.snd ≫ (plane.aff k ι).hom) prod.fst
          hom_inv_id := rfl
          inv_hom_id := rfl }
      clear_value e
      rw [Spark.send_both (.iso e.hom) (show BijK e.hom from (move e).bijective)]
      exact (Breeze.plane_wind X ι).spark (plane_board k ι).fst
    support h := by
      have := ClosedImm.mono h
      have p := ChowModelAPI.proper_closed h
      have := PlotAPI.locus_good (CycleAPI.closedMap p).isClosed_range.isOpen_compl.isLocallyClosed
      exact (Door.close p (app_injective _)).support
  }⟩
