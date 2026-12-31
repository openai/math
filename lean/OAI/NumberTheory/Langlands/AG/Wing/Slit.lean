module

public import OAI.NumberTheory.Langlands.AG.Wing.Stem.Petals
public import OAI.NumberTheory.Langlands.AG.QC.Sec.Zeros
public import OAI.NumberTheory.Langlands.AG.MorphismsClosed
import OAI.NumberTheory.Langlands.AG.Section

/-! # Sections cutting out the joint -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.AG.Wing

open _root_.CategoryTheory Space QC

variable {k : Type} [CommRing k] {X D U V : Space k} {M N : QC X}

/-- Presents the zero locus functor. -/
structure Cuts (s : M.Sec) (i : D ⟶ X) : Prop where
  mono : Mono i
  factors {Y : Space k} (f : Y ⟶ X) : (∃ g, g ≫ i = f) ↔ s.pull f = 0

namespace Cuts

variable {s : M.Sec} {i : D ⟶ X}

lemma zero (h : Cuts s i) : s.pull i = 0 :=
  (h.factors i).mp ⟨𝟙 _, Category.id_comp _⟩

lemma iso (h : Cuts s i) : ∃ e : D ≅ s.zeros.space, e.hom ≫ s.zeros.ι = i := by
  have := h.mono
  obtain ⟨b, e⟩ := (h.factors s.zeros.ι).mpr (Sec.ext fun _ x => x.2)
  let a := s.zeros.lift i fun x => congrArg (fun t => Sec.eval t x) h.zero
  have d : a ≫ s.zeros.ι = i := rfl
  have hab : a ≫ b = 𝟙 _ := by rw [← cancel_mono i, Category.assoc, e, d, Category.id_comp]
  have hba : b ≫ a = 𝟙 _ := by
    rw [← cancel_mono s.zeros.ι, Category.assoc, d, e, Category.id_comp]
  exact ⟨⟨a, b, hab, hba⟩, d⟩

lemma range (h : Cuts s i) : s.zeroSet = Set.range (ptMap i) := by
  obtain ⟨e, he⟩ := h.iso
  rw [← he, show ptMap (e.hom ≫ s.zeros.ι) = ptMap s.zeros.ι ∘ (ptHomeo e) from
    funext (ptMap_comp _ _), Set.range_comp, (ptHomeo e).surjective.range_eq, Set.image_univ]
  rfl

lemma closed {L : Line X} {t : L.sheaf.Sec} (h : Cuts t i) : ClosedImm i := by
  obtain ⟨e, he⟩ := h.iso
  rw [← he]
  exact (ClosedImm.of_isIso _).comp (L.closedImm_secZeros _)

lemma map (h : Cuts s i) (e : M ≅ N) : Cuts (s.map e.hom) i := by
  refine ⟨h.mono, fun f => (h.factors f).trans ?_⟩
  change _ ↔ Sec.map ((QC.pull f).mapIso e).hom (s.pull f) = 0
  constructor
  · intro h
    rw [h, Sec.map_zero_sec]
  · intro h
    rw [← Sec.map_inv_hom ((QC.pull f).mapIso e) (s.pull f), h, Sec.map_zero_sec]

lemma restrict (h : Cuts s i) {u : U ⟶ X} [Mono u] {j : D ⟶ U} (e : j ≫ u = i) :
    Cuts (s.pull u) j := by
  subst i
  have := h.mono
  refine ⟨mono_of_mono j u, fun f => ?_⟩
  change _ ↔ s.pull (f ≫ u) = 0
  simp_rw [← h.factors, ← Category.assoc, cancel_mono]

lemma square (h : Cuts s i) {u : U ⟶ X} {j : V ⟶ U} (h' : Cuts (s.pull u) j) :
    ∃ a, IsPullback a j i u := by
  obtain ⟨a, e⟩ := (h.factors (j ≫ u)).mpr h'.zero
  have := h.mono
  have := h'.mono
  refine ⟨a, .mk' e (fun _ _ _ _ w => (cancel_mono j).mp w) ?_⟩
  intro Z f g fg
  obtain ⟨b, hb⟩ := (h'.factors g).mpr ((h.factors (g ≫ u)).mp ⟨f, fg⟩)
  refine ⟨b, ?_, hb⟩
  rw [← cancel_mono i, Category.assoc, e, ← Category.assoc, hb, fg]

end Cuts

namespace Stem

variable {ι : Type} (u : Stem X ι)

lemma cuts_q : Cuts (ProjSpace.coord u.C none) u.dq :=
  ⟨inferInstance, u.factors_dq⟩

lemma cuts_s : Cuts u.stamp.sec u.ds := by
  refine ⟨inferInstance, ?_⟩
  intro Y f
  have e {A} (y : Y A) : u.stamp.sec.eval (f.app y) = 0 ↔
      u.ideal.zeros.mem ((f ≫ u.s).app y) := by
    rw [← u.stamp.zeros_mem_iff, u.ideal_stamp]
    rfl
  constructor
  · rintro ⟨g, rfl⟩
    refine Sec.ext fun A y => ?_
    exact (e y).mpr (u.d.app (g.app y)).2
  · intro h
    let c := u.ideal.zeros.lift (f ≫ u.s) fun y => (e y).mp (congrArg (fun t => t.eval y) h)
    exact ⟨_, u.ds_isPullback.lift_fst f c rfl⟩

end Stem

end OAI.NumberTheory.Langlands.AG.Wing
