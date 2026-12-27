module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.LocalLen.Euler
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.LocalLen.Nil
public import Mathlib.CategoryTheory.ObjectProperty.Extensions
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.SlotExact
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.LocalLen.EulerCell

/-!
# WorksOn, extension closure, slot LES
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.LocalLen

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits BSD.SharedCat

variable {C : Type*} [Category* C] [Abelian C]
  (L : LocalLen C)

attribute [local instance] Abelian.hasFiniteBiproducts

section

variable {X Y Z U V : C} {f : X ⟶ Y} {g : Y ⟶ Z}

lemma ok_kernel (h : ExactPair f g) [Mono f] (hy : L.ok Y) (hz : L.ok Z) :
    L.ok X :=
  (L.ok.prop_of_isLimit_kernelFork h.isKernel hy hz :)

lemma ok_cokernel (h : ExactPair f g) [Epi g] (hx : L.ok X) (hy : L.ok Y) :
    L.ok Z :=
  (L.ok.prop_of_isColimit_cokernelCofork h.isCokernel hx hy :)

lemma ok_extension (ext : L.ok.IsClosedUnderExtensions)
    {i : U ⟶ X} {j : Z ⟶ V}
    (hi : ExactPair i f) (h : ExactPair f g) (hj : ExactPair g j)
    (hu : L.ok U) (hx : L.ok X) (hz : L.ok Z) (hv : L.ok V) :
    L.ok Y := by
  have h1 : ExactPair i (factorThruImage f) := by
    rwa [← exactPair_comp_mono_iff (image.ι f), image.fac]
  have h2 : ExactPair (image.ι g) j := by
    rwa [← exactPair_epi_comp_iff (factorThruImage g), image.fac]
  have hs : IsSES (image.ι f) (factorThruImage g) := by
    refine ⟨?_,inferInstance,inferInstance⟩
    rwa [← exactPair_epi_comp_iff (factorThruImage f), image.fac,
      ← exactPair_comp_mono_iff (image.ι g), image.fac]
  exact L.ok.prop_X₂_of_shortExact hs.shortExact
    (L.ok_cokernel h1 hu hx) (L.ok_kernel h2 hz hv)

end

section

variable {A B D : ℤ → C} {f : ∀ i, A i ⟶ B i} {g : ∀ i, B i ⟶ D i}
  (ext : L.ok.IsClosedUnderExtensions) (s : LES f g)

include ext s

lemma ok_left (hb : ∀ i, L.ok (B i)) (hd : ∀ i, L.ok (D i)) (i) :
    L.ok (A i) :=
  L.ok_extension ext (s.exact₃' (i-1) i (by omega))
    (s.exact₁' _ i (by omega)) (s.exact₂ i) (hb _) (hd _) (hb _) (hd _)

lemma ok_middle (ha : ∀ i, L.ok (A i)) (hd : ∀ i, L.ok (D i)) (i) :
    L.ok (B i) :=
  L.ok_extension ext (s.exact₁' (i-1) i (by omega)) (s.exact₂ i)
    (s.exact₃ i) (hd _) (ha _) (hd _) (ha _)

lemma ok_right (ha : ∀ i, L.ok (A i)) (hb : ∀ i, L.ok (B i)) (i) :
    L.ok (D i) :=
  L.ok_extension ext (s.exact₂ i) (s.exact₃ i) (s.exact₁ i)
    (ha _) (hb _) (ha _) (hb _)

omit ext in
lemma tri (ha : ∀ i, L.ok (A i)) (hb : ∀ i, L.ok (B i)) (hd : ∀ i, L.ok (D i)) :
    SlotStat.Tri (fun i => L.len (A i)) (fun i => L.len (B i)) (fun i => L.len (D i)) :=
  ⟨L.len_les_le₁ s ha hb hd,L.len_les_le₂ s ha hb hd,L.len_les_le₃ s ha hb hd⟩

end

variable {T : Type*} [AddCommGroup T] [Preorder T] [IsOrderedAddMonoid T]

lemma euler_slot (R : ChDiagram T C) (ps d) :
    (L.slotStat R).euler ps d = L.euler (((slot ps).obj R).obj d) := rfl

lemma euler_nil (R : ChDiagram T C) (d) :
    (L.slotStat R).euler [] d = L.euler (R.obj d) :=
  finsum_congr fun _ => congrArg ((-1 : ℝ)^_ * ·) (L.betti_nil ..)

variable {R R' : ChDiagram T C}

lemma WorksOn.of_iso {L : LocalLen C} (hw : L.WorksOn R) (e : R ≅ R') :
    L.WorksOn R' :=
  fun ps d k => L.ok.prop_of_iso
    (HomologicalComplex.homologyMapIso (((slot ps).mapIso e).app d) k) (hw ..)

lemma betti_iso (e : R ≅ R') (ps d k) :
    (L.slotStat R).betti ps d k = (L.slotStat R').betti ps d k :=
  L.iso (HomologicalComplex.homologyMapIso (((slot ps).mapIso e).app d) k)

lemma WorksOn.slot {L : LocalLen C} (hw : L.WorksOn R) (ps) :
    L.WorksOn ((slot ps).obj R) :=
  fun qs d k => L.ok.prop_of_iso
    (HomologicalComplex.homologyMapIso ((Slot.appendIso qs ps R).app d) k) (hw ..)

lemma betti_append (R : ChDiagram T C) (ps qs) :
    (L.slotStat R).betti (ps ++ qs) = (L.slotStat ((slot qs).obj R)).betti ps :=
  funext fun d => funext fun k =>
    L.iso (HomologicalComplex.homologyMapIso ((Slot.appendIso ps qs R).app d) k)

lemma betti_perm (R : ChDiagram T C) {ps qs} (h : List.Perm ps qs) :
    (L.slotStat R).betti ps = (L.slotStat R).betti qs :=
  funext fun d => funext fun k =>
    L.iso (HomologicalComplex.homologyMapIso (((Slot.perm h).app R).app d) k)

lemma worksOn_of_closed (ext : L.ok.IsClosedUnderExtensions)
    (h : ∀ d k, L.ok ((R.obj d).homology k)) :
    L.WorksOn R := by
  intro ps
  induction ps with
  | nil =>
    intro d k
    exact L.ok.prop_of_iso (HomologicalComplex.homologyMapIso
      (((Slot.nil.app R).app d).symm) k) (h ..)
  | cons p ps ih =>
    intro d k
    exact L.ok_right ext (Slot.consLES p ps R d) (ih _) (ih _) k

lemma worksOn_iff_of_closed (ext : L.ok.IsClosedUnderExtensions) :
    L.WorksOn R ↔ ∀ d k, L.ok ((R.obj d).homology k) :=
  ⟨WorksOn.nil,L.worksOn_of_closed ext⟩

private lemma bounded (hb : ∀ d, (R.obj d).CohBounded) (ps d) :
    (((slot ps).obj R).obj d).CohBounded := by
  induction ps generalizing d with
  | nil => exact (hb d).iso (((Slot.nil.app R).app d).symm)
  | cons p ps ih => exact (Slot.consLES p ps R d).cohBounded₃ (ih _) (ih _)

variable {L}

lemma tri_cons (hw : L.WorksOn R) (p : Cut T) (ps d) :
    SlotStat.Tri ((L.slotStat R).betti ps (d-p)) ((L.slotStat R).betti ps d)
      ((L.slotStat R).betti (p::ps) d) :=
  L.tri (Slot.consLES p ps R d) (hw _ _) (hw _ _) (hw _ _)

lemma tri_add (hw : L.WorksOn R) (p q : Cut T) (ps d) :
    SlotStat.Tri ((L.slotStat R).betti (p::ps) (d-q))
      ((L.slotStat R).betti ((p+q)::ps) d)
      ((L.slotStat R).betti (q::ps) d) := by
  rw [show p::ps = [p] ++ ps from rfl, show (p+q)::ps = [p+q] ++ ps from rfl,
    show q::ps = [q] ++ ps from rfl, L.betti_append, L.betti_append, L.betti_append]
  exact L.tri (Slot.addLES p q (p+q) _ rfl d) (hw.slot ps _ _) (hw.slot ps _ _) (hw.slot ps _ _)

lemma euler_cons (hw : L.WorksOn R) (hb : ∀ d, (R.obj d).CohBounded)
    (p : Cut T) (ps d) :
    (L.slotStat R).euler (p::ps) d =
      (L.slotStat R).euler ps d - (L.slotStat R).euler ps (d-p) := by
  rw [eq_sub_iff_add_eq,add_comm]
  exact (L.euler_les (Slot.consLES p ps R d) (hw _ _) (hw _ _) (hw _ _)
    (bounded hb _ _) (bounded hb _ _)).symm

lemma WorksOn.isLES (hw : L.WorksOn R) (hb : ∀ d, (R.obj d).CohBounded) :
    (L.slotStat R).IsLES where
  nonneg _ _ _ := L.nonneg (hw ..)
  perm := L.betti_perm R
  cons := tri_cons hw
  euler_cons := euler_cons hw hb
  add := tri_add hw
  zero ps d k := by
    have : IsIso (Slot.up 0 d) := by
      rw [show Slot.up 0 d = eqToHom (sub_zero d) from Subsingleton.elim ..]
      infer_instance
    have hi := (Slot.consLES 0 ps R d).quasiIso_f_iff.mp (by infer_instance)
    exact L.zero (hi k).isZero_homology

lemma betti_crt_one (hw : L.WorksOn R) (p q : Cut T) (d)
    (h : (((slot [p,q]).obj R).obj d).Acyclic) (k) :
    (L.slotStat R).betti [p+q] d k = (L.slotStat R).betti [p] d k + (L.slotStat R).betti [q] d k :=
  (L.iso (Slot.crt p q (p+q) R rfl d h k)).trans (L.len_biprod (hw ..) (hw ..))

lemma betti_crt (hw : L.WorksOn R) (p q : Cut T) (ps d)
    (h : (((slot (p::q::ps)).obj R).obj d).Acyclic) (k) :
    (L.slotStat R).betti ((p+q)::ps) d k =
      (L.slotStat R).betti (p::ps) d k + (L.slotStat R).betti (q::ps) d k := by
  rw [show p::ps = [p] ++ ps from rfl, show (p+q)::ps = [p+q] ++ ps from rfl,
    show q::ps = [q] ++ ps from rfl, L.betti_append, L.betti_append, L.betti_append]
  apply betti_crt_one (hw.slot ps)
  let e := (Slot.appendIso [p,q] ps R).app d
  exact fun i => (exactAt_iff_of_quasiIsoAt e.hom i).mp (h i)

lemma betti_le_cons (hw : L.WorksOn R) (p : Cut T) (ps k)
    (h : ∀ d : T, HomologicalComplex.homologyMap (((slot ps).obj R).map (homOfLE
      (show d ≤ d + p.val from le_add_of_nonneg_right p.2))) k = 0) (d : T) :
    (L.slotStat R).betti ps d k ≤ (L.slotStat R).betti (p::ps) d k := by
  have hh (x y : T) (he : x+p.val = y) (f : x ⟶ y) :
      HomologicalComplex.homologyMap (((slot ps).obj R).map f) k = 0 := by
    subst y
    exact h x
  let s := Slot.consLES p ps R d
  have := (s.exact₂ k).mono_iff.mpr (hh _ _ (sub_add_cancel d _) _)
  exact @LocalLen.len_mono _ _ _ L _ _ _ this (hw ..) (hw ..)

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.LocalLen
