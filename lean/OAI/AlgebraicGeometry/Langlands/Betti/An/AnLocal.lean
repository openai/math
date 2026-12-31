module

public import OAI.AlgebraicGeometry.Langlands.Betti.An
public import OAI.NumberTheory.Langlands.AG.SpaceOpen

/-!
# Analytic tests and Zariski opens; merging tests
-/

@[expose] public section

noncomputable section

namespace OAI.AlgebraicGeometry.Langlands.Betti.An

open NumberTheory.Langlands

open EtaleTheory _root_.CategoryTheory AG Space
open Filter Topology

variable {X Y Z : Over (spec ℂ)} {T : Type} [TopologicalSpace T]
  {R : Regular T} {p : T → An X} {t : T} {A : CommAlgCat.{0} ℤ}

/-- Universal test algebra of functions regular on a specified subset. -/
def testRing (R : Regular T) (S : Set T) : Subring (T → ℂ) where
  carrier := {f | ∀ s ∈ S, R.atPt f s}
  add_mem' hf hg s hs := R.add (hf s hs) (hg s hs)
  zero_mem' s _ := R.const _ s
  neg_mem' hf s hs := R.neg (hf s hs)
  mul_mem' hf hg s hs := R.mul (hf s hs) (hg s hs)
  one_mem' s _ := R.const _ s

abbrev testAlg (R : Regular T) (S : Set T) := CommAlgCat.of ℤ (testRing R S)

variable {S : Set T}

def evalTest (s : T) : testAlg R S ⟶ complexTest :=
  CommAlgCat.ofHom (((Pi.evalRingHom (fun _ => ℂ) s).comp (testRing R S).subtype).toIntAlgHom)

def buildTest (v : T → (A ⟶ complexTest)) (h : ∀ s ∈ S, ∀ a, R.atPt (fun u => v u a) s) :
    A ⟶ testAlg R S :=
  CommAlgCat.ofHom {
    __ := (RingHom.pi (fun u => (v u).hom.toRingHom)).codRestrict (testRing R S) (fun _ s hs => h s hs _)
    commutes' z := by
      ext u; exact (v u).hom.commutes z
  }


lemma test_unit (a : testRing R S) (h : ∀ s, a.val s ≠ 0) : IsUnit a := by
  apply IsUnit.of_mul_eq_one
    (⟨a.val⁻¹, fun s hs => R.inv (a.property s hs) (h s)⟩ : testRing R S)
  ext s
  exact mul_inv_cancel₀ (h s)

lemma test_family (hS : S ∈ 𝓝 t) (x : X.left (testAlg R S))
    (h : ∀ s ∈ S, X.left.map (evalTest s) x = (p s).val) : FamilyAt R p t :=
  ⟨_,x,evalTest,eventually_mem_set.mpr hS |>.mono fun s hs => ⟨h s hs, fun a => a.property s hs⟩⟩

open Classical in
lemma exists_test_lift (v : T → (A ⟶ complexTest)) (t : T) (hS : IsOpen S)
    (hv : ∀ s ∈ S, ∀ a, R.atPt (fun u => v u a) s) :
    ∃ b : A ⟶ testAlg R S, ∀ s, b ≫ evalTest s = v (if s ∈ S then s else t) := by
  refine ⟨buildTest (fun s => v (if s ∈ S then s else t)) ?_, fun _ => rfl⟩
  intro s hs a
  apply R.congr (hv s hs a)
  filter_upwards [hS.mem_nhds hs] with u hu
  rw [ite_eq_left hu]


open Classical in
lemma FamilyAt.common (h : FamilyAt R p t) :
    ∃ V ∈ 𝓝 t, ∀ S : Set T, IsOpen S → S ⊆ V →
      ∃ x : X.left (testAlg R S), ∀ s,
        X.left.map (evalTest s) x = (p (if s ∈ S then s else t)).val := by
  obtain ⟨A,x,v,h⟩ := h
  refine ⟨_, h, fun S ho hs => ?_⟩
  obtain ⟨b,hb⟩ := exists_test_lift (R := R) v t ho (fun s hu => (hs hu).2)
  refine ⟨X.left.map b x, fun s => ?_⟩
  rw [← Space.map_comp, hb]
  split
  · exact (hs ‹_›).1
  · exact (mem_of_mem_nhds h).1

lemma test_hom_ext (f g : A ⟶ testAlg R S) (h : ∀ s, f ≫ evalTest s = g ≫ evalTest s) :
    f = g := by
  ext a s
  exact congrArg (fun k : A ⟶ complexTest => k a) (h s)


lemma familyAt_prod {l : X ⟶ Y} {r : X ⟶ Z}
    (sq : IsPullback l.left r.left Y.hom Z.hom) :
    FamilyAt R p t ↔ FamilyAt R (map l ∘ p) t ∧ FamilyAt R (map r ∘ p) t := by
  refine ⟨fun h => ⟨h.map _, h.map _⟩, ?_⟩
  rintro ⟨hl,hr⟩
  obtain ⟨V,hv,hy⟩ := hl.common
  obtain ⟨W,hw,hz⟩ := hr.common
  obtain ⟨S,ss,ho,ht⟩ := mem_nhds_iff.mp (inter_mem hv hw)
  obtain ⟨y,hy⟩ := hy S ho (ss.trans Set.inter_subset_left)
  obtain ⟨z,hz⟩ := hz S ho (ss.trans Set.inter_subset_right)
  have e : Y.hom.app y = Z.hom.app z := by
    apply test_hom_ext
    intro s
    change (spec ℂ).map _ _ = (spec ℂ).map _ _
    rw [← Hom.naturality, ← Hom.naturality, hy, hz, over, over]
  obtain ⟨x,lx,rx⟩ := sq.exists_app y z e
  refine test_family (ho.mem_nhds ht) x (fun s hs => sq.app_ext ?_ ?_)
  · rw [Hom.naturality, lx, hy, ite_eq_left hs]
    rfl
  · rw [Hom.naturality, rx, hz, ite_eq_left hs]
    rfl


abbrev origin : PrimeSpectrum complexTest :=
  (⟨⊥, Ideal.isPrime_bot⟩ : PrimeSpectrum ℂ)

/-- Underlying Zariski point. -/
def pt (x : An X) : X.left.Pt := point x.val origin

lemma pt_map (f : X ⟶ Y) (x : An X) : (map f x).pt = ptMap f.left x.pt := rfl

lemma continuous_pt : Continuous (pt (X := X)) := by
  apply continuous_of_family
  rintro T _ p t ⟨A,x,v,h⟩
  rw [ContinuousAt, tendsto_nhds]
  intro S hs ht
  change point (p t).val origin ∈ S at ht
  rw [← (mem_of_mem_nhds h).1, point_map] at ht
  obtain ⟨a,ha,H⟩ := (pt_isOpen_iff_near _).mp hs x _ ht
  have c : ContinuousAt (fun s => (v s a : ℂ)) t := (mem_of_mem_nhds h).2 a
  change (v t a : ℂ) ≠ 0 at ha
  filter_upwards [h,c.eventually_ne ha] with s hs ne
  change point (p s).val origin ∈ S
  rw [← hs.1]
  exact H (v s) (isUnit_iff_ne_zero.mpr ne) origin


variable {f : X ⟶ Y}

lemma map_injective (hf : Mono f.left) : Function.Injective (map f) :=
  fun _ _ h => An.ext ((Space.mono_iff_injective _).mp hf _ (congrArg val h))

lemma FamilyAt.open_lift {q : T → An Y} (h : FamilyAt R q t) (hf : OpenImm f.left)
    (ht : (q t).pt ∈ Set.range (ptMap f.left)) :
    ∃ p, FamilyAt R p t ∧ (An.map f ∘ p) =ᶠ[𝓝 t] q := by
  classical
  obtain ⟨A,x,v,h⟩ := h
  rw [pt, ← (mem_of_mem_nhds h).1, point_map] at ht
  obtain ⟨a,ha,H⟩ := hf.near ht
  change (v t a : ℂ) ≠ 0 at ha
  have c := R.cont ((mem_of_mem_nhds h).2 a)
  obtain ⟨S,ss,ho,ht⟩ := mem_nhds_iff.mp (show _ ∈ 𝓝 t from h.and (c.eventually_ne ha))
  obtain ⟨b,hb⟩ := exists_test_lift (R := R) v t ho (fun s hs => (ss hs).1.2)
  have hu : IsUnit (b a) := by
    apply test_unit
    intro s
    change (b ≫ evalTest s) a ≠ 0
    rw [hb]
    split
    · exact (ss ‹_›).2
    · exact ha
  obtain ⟨z,hz⟩ := H b hu

  have e (s) : f.left.app (X.left.map (evalTest s) z)
      = (q (if s ∈ S then s else t)).val := by
    rw [Hom.naturality, hz, ← Space.map_comp, hb]
    split
    · exact (ss ‹_›).1.1
    · exact (ss ht).1.1
  let p (s) : An X := ⟨X.left.map (evalTest s) z,
    by rw [← Over.w f, comp_app, e, over]⟩
  refine ⟨p, test_family (ho.mem_nhds ht) z (fun _ _ => rfl), ?_⟩
  filter_upwards [ho.mem_nhds ht] with s hs
  exact An.ext ((e s).trans (by rw [ite_eq_left hs]))


lemma familyAt_open (hf : OpenImm f.left) :
    FamilyAt R (map f ∘ p) t ↔ FamilyAt R p t := by
  refine ⟨fun h => ?_, fun h => h.map f⟩
  obtain ⟨q,hq,e⟩ := h.open_lift hf ⟨(p t).pt, rfl⟩
  exact hq.congr (e.mono fun _ hs => map_injective hf.mono hs)

lemma range_map_open (hf : OpenImm f.left) :
    Set.range (map f) = pt ⁻¹' (Set.range (ptMap f.left)) := by
  ext y
  constructor
  · rintro ⟨x,rfl⟩
    exact ⟨x.pt,rfl⟩
  · intro h
    obtain ⟨p,_,e⟩ := (FamilyAt.const (topRegular ℂ) y 0).open_lift hf h
    exact ⟨p _, e.self_of_nhds⟩

lemma open_embedding (hf : OpenImm f.left) : IsOpenEmbedding (map f) := by
  refine .of_continuous_injective_isOpenMap (continuous _) (map_injective hf.mono) ?_
  intro S hs T _ q t hq ht
  obtain ⟨x,hx,he⟩ := ht
  obtain ⟨p,hp,e⟩ := hq.open_lift hf (by rw [← he]; exact ⟨x.pt,rfl⟩)
  have : p t ∈ S := (map_injective hf.mono ((mem_of_mem_nhds e).trans he.symm)).symm ▸ hx
  filter_upwards [e,hp.continuousAt.eventually (hs.mem_nhds this)] with s e h
  exact ⟨p s,h,e⟩


lemma exists_chart (h : IsScheme X.left) (x : An X) :
    ∃ (A : CommAlgCat.{0} ℤ) (u : Spec A ⟶ spec ℂ) (f : Over.mk u ⟶ X),
      OpenImm f.left ∧ x ∈ Set.range (map f) := by
  obtain ⟨c,hx⟩ := Chart.cover x.pt
  refine ⟨_,c.ι ≫ X.hom,Over.homMk c.ι rfl, c.openImm, ?_⟩
  rw [range_map_open c.openImm]
  rw [← c.range_ptMap] at hx
  exact hx

lemma familyAt_id (h : IsScheme X.left) (x : An X) :
    FamilyAt (topRegular _) id x := by
  obtain ⟨A,u,f,hf,⟨y,rfl⟩⟩ := exists_chart h x
  let : Nonempty (An (Over.mk u)) := ⟨y⟩
  obtain ⟨g,hg⟩ := (map_injective hf.mono).hasLeftInverse
  have near := (open_embedding hf).isOpen_range.mem_nhds (Set.mem_range_self y)
  have hp : FamilyAt (topRegular _) g (map f y) := by
    rw [familyAt_spec]
    filter_upwards [near]
    rintro _ ⟨z,rfl⟩ a
    change ContinuousAt _ _
    rw [← (open_embedding hf).continuousAt_iff, Function.comp_assoc, hg.id]
    exact (continuous_coord a).continuousAt
  apply (hp.map f).congr
  filter_upwards [near]
  rintro _ ⟨z,rfl⟩
  exact congrArg _ (hg z)


lemma familyAt_continuous (h : IsScheme X.left)
    (hp : ∀ᶠ s in 𝓝 t, ContinuousAt p s) :
    FamilyAt (topRegular _) p t :=
  (familyAt_id h (p t)).comp hp.self_of_nhds (hp.mono fun _ hs _ hf => ContinuousAt.comp hf hs)

/-- Analytification commutes with products of schemes (here given a cartesian diagram). -/
def prodHomeo (hx : IsScheme X.left) (hy : IsScheme Y.left) {l : Z ⟶ X} {r : Z ⟶ Y}
    (sq : IsPullback l.left r.left X.hom Y.hom) : An Z ≃ₜ An X × An Y where
  toEquiv := prodEquiv sq
  continuous_toFun := (continuous l).prodMk (continuous r)
  continuous_invFun := by
    apply continuous_iff_continuousAt.mpr
    intro t
    apply FamilyAt.continuousAt (R := topRegular _)
    rw [familyAt_prod sq]
    constructor
    · exact (familyAt_continuous hx (Eventually.of_forall fun _ => continuous_fst.continuousAt)
        (t := t)).congr (Eventually.of_forall fun z =>
          congrArg Prod.fst ((prodEquiv sq).apply_symm_apply z).symm)
    · exact (familyAt_continuous hy (Eventually.of_forall fun _ => continuous_snd.continuousAt)
        (t := t)).congr (Eventually.of_forall fun z =>
          congrArg Prod.snd ((prodEquiv sq).apply_symm_apply z).symm)

end OAI.AlgebraicGeometry.Langlands.Betti.An
