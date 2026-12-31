module

public import OAI.NumberTheory.Langlands.AG.HigherAPI
import OAI.NumberTheory.Langlands.AG.Higher.Exists
import OAI.NumberTheory.Langlands.AG.LES.DeltaAPI
import OAI.NumberTheory.Langlands.AG.ExactPair.Image
import OAI.NumberTheory.Langlands.AG.MorphismsAtlas
import OAI.NumberTheory.Langlands.AG.ChartFin
import OAI.NumberTheory.Langlands.AG.FlatProjection
import OAI.NumberTheory.Langlands.AG.QCFlat
import OAI.NumberTheory.Langlands.PushExact
import OAI.NumberTheory.Langlands.AG.Cocycle

/-!
# Proof closure for higher pushforward API

* Existence and uniqueness via bar and dimension shifting in `Higher.Exists`.
* Base change, projection and composition by comparison of LES.
* Cohomological dimension bound via supports.
-/

open CategoryTheory CategoryTheory.Limits

noncomputable section
namespace OAI.NumberTheory.Langlands.AG

namespace Higher

open Space QC

variable {k : Type} [CommRing k] {X Y T P : Space k}
  [QcSepScheme X] [QcSepScheme Y] [QcSepScheme T] [QcSepScheme P]

section Flat

variable {a : P ⟶ X} {b : P ⟶ T} {f : X ⟶ Y} {g : T ⟶ Y}

private lemma flat_zero (sq : IsPullback a b f g) (hg : Flat g) :
    Nonempty (push f ⋙ pull g ≅ pull a ⋙ push b) := by
  have h (M) : IsIso ((pullPushNat sq.toCommSq).app M) :=
    isIso_pullPushMap_flat (shortOver f) sq (shortOver b) hg
  have := NatIso.isIso_of_isIso_app (pullPushNat sq.toCommSq)
  exact ⟨asIso (pullPushNat _)⟩

private lemma flat (sq : IsPullback a b f g) (hg : Flat g) (i : ℕ) :
    Nonempty (rpush f i ⋙ pull g ≅ pull a ⋙ rpush b i) := by
  have ha := hg.base sq.flip
  have := hg.leftExact
  have := ha.leftExact
  obtain ⟨e⟩ := flat_zero sq hg
  refine compare ((les f).postcomp (pull g)) ((les b).precomp (pull a))
    ((vanish_affine f).post _) ?_ e i
  -- Pull of j_* is pushed from the base-changed j.
  intro Z _ j hz M
  have sq' := pb.isPullback j a
  obtain ⟨e'⟩ := flat_zero sq' ha
  exact LES.acyclic_of_iso (H := rpush b) (e'.app M)
    (vanish b _ ((hz.affine_to j).base sq')
      ((hz.affine_to (j ≫ f)).base (sq'.paste_vert sq)) _)

end Flat

private lemma projection_zero (f : X ⟶ Y) (N : QC Y) (h : N.IsFlat) :
    Nonempty (push f ⋙ tensorRight N ≅ tensorRight ((pull f).obj N) ⋙ push f) := by
  have h' (M) : IsIso ((projectionNat f N).app M) := h.isIso_projectionMap f M
  have := NatIso.isIso_of_isIso_app (projectionNat f N)
  exact ⟨asIso (projectionNat f N)⟩

private lemma projection (f : X ⟶ Y) (N : QC Y) (h : N.IsFlat) (i : ℕ) :
    Nonempty (rpush f i ⋙ tensorRight N ≅ tensorRight ((pull f).obj N) ⋙ rpush f i) := by
  have := h.tensorRight_leftExact
  have := (h.pull f).tensorRight_leftExact
  obtain ⟨e⟩ := projection_zero f N h
  refine compare ((les f).postcomp (tensorRight N))
    ((les f).precomp (tensorRight ((pull f).obj N))) ((vanish_affine f).post _) ?_ e i
  intro Z _ j hz M
  obtain ⟨e'⟩ := projection_zero j _ (h.pull f)
  exact LES.acyclic_of_iso (H := rpush f) (e'.app M) (vanish_affine f j hz _)

section Cover

-- Kernel and cokernel of the unit vanish upon restriction to the open,
-- and vanish where M vanishes.
private lemma away (i : Y ⟶ X) (hi : Flat i) (j : T ⟶ X)
    (M : QC X)
    (h : IsIso ((pull i).map ((pullPushAdj j).unit.app M)) ∨
      IsZero ((pull i).obj M)) :
    IsZero ((pull i).obj (kernel ((pullPushAdj j).unit.app M))) ∧
    IsZero ((pull i).obj (cokernel ((pullPushAdj j).unit.app M))) := by
  have := hi.leftExact
  let u := (pullPushAdj j).unit.app M
  have : IsIso ((pull i).map u) := by
    obtain h|h := h
    · exact h
    have sq := pb.isPullback j i
    obtain ⟨e⟩ := flat_zero sq hi
    have z : IsZero ((pull i).obj ((push j).obj ((pull j).obj M))) := by
      apply IsZero.of_iso _ (e.app _)
      exact (push _).map_isZero (((pull _).map_isZero h).of_iso (pullComm sq.toCommSq M))
    exact ⟨0, h.eq_of_src _ _, z.eq_of_src _ _⟩
  exact ⟨(isZero_kernel_of_mono ((pull i).map u)).of_iso (PreservesKernel.iso _ _),
    (isZero_cokernel_of_epi ((pull i).map u)).of_iso (PreservesCokernel.iso _ _)⟩

private lemma onOpen (j : T ⟶ X) (hj : Affine j) (hm : Mono j) (M : QC X) :
    IsIso ((pull j).map ((pullPushAdj j).unit.app M)) := by
  have := isIso_pushCounit hj ((pull j).obj M)
  exact isIso_of_comp_hom_eq_id (pushCounit j ((pull j).obj M)) ((pullPushAdj j).left_triangle_components M)

private lemma cd_cover (f : X ⟶ Y) {ι : Type} [Finite ι] {U : ι → Space k}
    (j : ∀ i, U i ⟶ X) (ha : ∀ i, IsAffine (U i)) (ho : ∀ i, OpenImm (j i))
    (hc : ∀ p : X.Pt, ∃ i, p ∈ Set.range (ptMap (j i)))
    {n : ℕ} (hn : Nat.card ι ≤ n) (M : QC X) : IsZero ((rpush f n).obj M) := by
  classical
  let _ := Fintype.ofFinite ι
  have (i : ι) := (ha i).qcSepScheme
  suffices h : ∀ s : Finset ι, ∀ (n : ℕ) (_ : s.card ≤ n) (M : QC X),
      (∀ i ∉ s, IsZero ((pull (j i)).obj M)) → IsZero ((rpush f n).obj M) from
    h Finset.univ n (by simpa [Nat.card_eq_fintype_card] using hn) M (by simp)
  intro s
  induction s using Finset.induction_on with
  | empty =>
    intro n _ M hM
    apply (rpush f n).map_isZero
    rw [IsZero.iff_id_eq_zero]
    exact (ZarJoint.of_open ho hc).fpqc.qc_ext fun i => (hM i (by simp)).eq_of_src _ _
  | @insert k s hk ih =>
    rintro (_|n) h M hM <;> rw [Finset.card_insert_of_notMem hk] at h
    · omega
    let u := (pullPushAdj (j k)).unit.app M
    have both (i : ι) (hi : i ∉ s) :
        IsZero ((pull (j i)).obj (kernel u)) ∧ IsZero ((pull (j i)).obj (cokernel u)) := by
      apply away (j i) ((ho i).locally _) (j k) M
      by_cases e : i = k
      · subst i
        exact .inl (onOpen _ ((ha k).affine_to _) (ho k).mono _)
      · exact .inr (hM i (by simp [e,hi]))
    refine (les f).isZero_mid (ExactPair.kernel u).image_right
      (ih _ (by omega) _ fun i hi => (both i hi).1) ?_
    exact (les f).isZero_left (ExactPair.cokernel u).image_left
      (vanish_affine f (j k) (ha k) _ n) (ih _ (by omega) _ fun i hi => (both i hi).2)

end Cover

private lemma scale (f : X ⟶ Y) (i : ℕ) (M : QC X) (s : (unit Y).Sec) :
    (rpush f i).map ((s.pullUnit f).scaleEnd M) = s.scaleEnd ((rpush f i).obj M) := by
  refine (les f).map_action (effaceable f) (s.pullUnit f).scaleEnd s.scaleEnd
    (fun u => (s.pullUnit f).scaleEnd_naturality u) (fun u => s.scaleEnd_naturality u) ?_ i M
  intro N
  rw [rpush_zero]
  apply push_ext
  rw [pushCounit_naturality, s.pull_scaleEnd]
  exact (s.pullUnit f).scaleEnd_naturality _

public theorem api : HigherAPI where
  hasHigher := exists_higher
  les_coh X := (les (toPt X)).postcomp (evalPt _)
  acyclic_iff M := by
    constructor
    · intro h i
      rw [IsZero.iff_id_eq_zero]
      apply (evalPt _).map_injective
      exact (h i).eq_of_src _ _
    · exact fun h i => (evalPt _).map_isZero (h i)
  acyclicOver_affine := affine _
  rpush_scale := scale
  affine_comp := by
    intro k _ X Y Z _ _ _ f hf g i
    have := hf.preservesFiniteColimits_push
    exact compare (les _) ((les g).precomp (push f)) (vanish_affine _)
      ((vanish_affine g).push f) (pushComp f g) i
  comp_affine := by
    intro k _ X Y Z _ _ _ f g hg i
    have := hg.preservesFiniteColimits_push
    exact compare (les _) ((les f).postcomp (push g)) (vanish_affine _)
      ((vanish_affine f).post _) (pushComp f g) i
  leray := leray
  flat := flat
  projection := projection
  cd_cover := cd_cover
  cd := by
    intro k _ X Y _ _ f
    obtain ⟨n,c,hc⟩ := Chart.fin_cover X
    exact ⟨_, fun i hi => cd_cover f (fun j => (c j).ι)
      (fun _ => .spec _) (fun j => (c j).openImm)
      (by simpa only [Chart.range_ptMap] using hc) hi⟩

end Higher
end OAI.NumberTheory.Langlands.AG
