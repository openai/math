module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Scene.SceneOps

public section

/-!
# Closed embeddings of complex manifolds

The condition `E.ClosedCodim C i c` is the input to purity.
Here we give the elementary geometry of transverse squares
(with invariant codimension) and of transverse probe maps
(positive tests for orientation).
-/

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Scene

open Function Set Topology
open Module (finrank)

variable {X Y X' Y' Z : Type}
  [TopologicalSpace X] [TopologicalSpace Y]
  [TopologicalSpace X'] [TopologicalSpace Y'] [TopologicalSpace Z]

/-- A holomorphic closed embedding of constant codimension. -/
structure ClosedCodim (E : Scene Y) (C : Scene X) (i : Y → X) (c : ℕ) : Prop where
  closed : IsClosedEmbedding i
  hol : E.Hol C i
  injective_D (y : Y) : Injective (E.D C i y)
  dim (y : Y) : C.cdim (i y) = E.cdim y + c

namespace ClosedCodim

variable {C : Scene X} {E : Scene Y} {i : Y → X} {c : ℕ}
  {C' : Scene X'} {E' : Scene Y'} {i' : Y' → X'}

theorem continuous (h : E.ClosedCodim C i c) : Continuous i := h.hol.continuous

theorem real_dim (h : E.ClosedCodim C i c) (y : Y) :
    C.dim (i y) = E.dim y + 2*c := by
  rw [← two_cdim, ← two_cdim, h.dim, Nat.mul_add]

theorem codim (h : E.ClosedCodim C i c) (y : Y) :
    finrank ℝ (C.Tx (i y) ⧸ (E.D C i y).range) = 2*c := by
  have hfd := (E.D C i y).range.finrank_quotient_add_finrank
  rw [LinearMap.finrank_range_of_inj (h.injective_D y)] at hfd
  change _ + E.dim y = C.dim (i y) at hfd
  rw [h.real_dim] at hfd
  omega

/-- A transverse cartesian square. `h'.Square h f g` reads as

      Y' - i' → X'
      g ↓       ↓ f
      Y  - i  → X.

-/
structure Square (_h' : E'.ClosedCodim C' i' c) (_h : E.ClosedCodim C i c)
    (f : X' → X) (g : Y' → Y) : Prop where
  hol : C'.Hol C f
  hol' : E'.Hol E g
  comm (y : Y') : f (i' y) = i (g y)
  sub : f ⁻¹' range i ⊆ range i'
  transverse (y : Y') :
    (E.D C i (g y)).range ⊔ (C'.DTo C f (i' y) (i (g y))).range = ⊤

/-- A positive-transverse test slice at `y`. -/
structure Probe (_h : E.ClosedCodim C i c)
    (D : Scene Z) (q : Z → X) (z : Z) (y : Y) : Prop where
  hol : D.Hol C q
  comm : q z = i y
  sub : q ⁻¹' range i ⊆ {z}
  dim : D.cdim z = c
  transverse : (E.D C i y).range ⊔ (D.DTo C q z (i y)).range = ⊤

variable {h : E.ClosedCodim C i c} {h' : E'.ClosedCodim C' i' c}
  {f : X' → X} {g : Y' → Y} {D : Scene Z} {z : Z} {y : Y}

theorem Square.preimage_eq (s : h'.Square h f g) :
    f ⁻¹' range i = range i' :=
  le_antisymm s.sub (by rintro _ ⟨y,rfl⟩; exact ⟨_, (s.comm y).symm⟩)

theorem Probe.preimage_eq {q : Z → X} (t : h.Probe D q z y) :
    q ⁻¹' range i = {z} :=
  le_antisymm t.sub (singleton_subset_iff.mpr ⟨_, t.comm.symm⟩)

section Linear

variable {U V R : Type} [AddCommGroup U] [AddCommGroup V] [AddCommGroup R]
  [Module ℝ U] [Module ℝ V] [Module ℝ R]
  {a : U →ₗ[ℝ] V} {P : Submodule ℝ U} {Q : Submodule ℝ V}

private lemma surj_quot : Surjective (Q.mkQ ∘ₗ a) ↔ Q ⊔ a.range = ⊤ := by
  rw [← LinearMap.range_eq_top, LinearMap.range_comp, Submodule.map_mkQ_eq_top]

variable [FiniteDimensional ℝ U] [FiniteDimensional ℝ V]
  (ha : P ≤ Q.comap a) (hd : finrank ℝ (U ⧸ P) = finrank ℝ (V ⧸ Q))

include ha hd

private lemma sup_top_of_comap (hx : Q.comap a ≤ P) : Q ⊔ a.range = ⊤ := by
  have hm : Surjective (P.mapQ Q a ha) := by
    rw [← LinearMap.injective_iff_surjective_of_finrank_eq_finrank hd,
      ← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro u hu
    obtain ⟨u,rfl⟩ := P.mkQ_surjective u
    exact (Submodule.Quotient.mk_eq_zero P).mpr (hx
      ((Submodule.Quotient.mk_eq_zero (x := a u) Q).mp hu))
  exact surj_quot.mp (hm.comp P.mkQ_surjective)

private lemma traverse_iff (ht : Q ⊔ a.range = ⊤) (b : R →ₗ[ℝ] U) :
    Q ⊔ (a ∘ₗ b).range = ⊤ ↔ P ⊔ b.range = ⊤ := by
  have hm : Surjective (P.mapQ Q a ha) := by
    intro y
    obtain ⟨x,hx⟩ := surj_quot.mpr ht y
    exact ⟨P.mkQ x, hx⟩
  have hj := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hd).mpr hm
  rw [← surj_quot, ← surj_quot]
  refine ⟨fun e z => ?_, fun e => hm.comp e⟩
  obtain ⟨x,hx⟩ := e (P.mapQ Q a ha z)
  exact ⟨x, hj hx⟩

end Linear

private lemma D_le (h' : E'.ClosedCodim C' i' c) (h : E.ClosedCodim C i c)
    (hf : C'.Hol C f) (hg : E'.Hol E g)
    (he : ∀ y, f (i' y) = i (g y)) (y : Y') :
    (E'.D C' i' y).range ≤ (E.D C i (g y)).range.comap (C'.DTo C f (i' y) (i (g y))) := by
  have de := (h'.hol y).smooth.DTo_trans (hf _).smooth rfl (he y)
  rw [show (fun y => f (i' y)) = (fun y => i (g y)) from funext he,
    (hg y).smooth.DTo_trans (h.hol _).smooth rfl rfl] at de
  rintro _ ⟨v,rfl⟩
  exact ⟨E'.D E g y v, LinearMap.congr_fun de v⟩

/-- Transversality follows from cartesianness on tangents. -/
theorem square_of_cartesian (h' : E'.ClosedCodim C' i' c) (h : E.ClosedCodim C i c)
    (hf : C'.Hol C f) (hg : E'.Hol E g)
    (he : ∀ y, f (i' y) = i (g y)) (hs : f ⁻¹' range i ⊆ range i')
    (ht : ∀ y v u, C'.DTo C f (i' y) (i (g y)) v = E.D C i (g y) u →
      ∃ w, E'.D C' i' y w = v) :
    h'.Square h f g := by
  refine ⟨hf,hg,he,hs,fun y =>
    sup_top_of_comap (h'.D_le h hf hg he y) (by rw [h'.codim, h.codim]) ?_⟩
  rintro v ⟨u,hu⟩
  exact ht y v u hu.symm

private theorem range_top {x : X'} {u : X}
    (he : f x = u) (ht : Surjective (C'.D C f x)) :
    (C'.DTo C f x u).range = ⊤ := by
  subst u; exact LinearMap.range_eq_top.mpr ht

/-- In particular, enough to know f submersive. -/
theorem square_of_submersion (h' : E'.ClosedCodim C' i' c) (h : E.ClosedCodim C i c)
    (hf : C'.Hol C f) (hg : E'.Hol E g)
    (he : ∀ y, f (i' y) = i (g y)) (hs : f ⁻¹' range i ⊆ range i')
    (ht : ∀ y, Surjective (C'.D C f (i' y))) :
    h'.Square h f g :=
  ⟨hf,hg,he,hs, fun y => by rw [range_top (he y) (ht y), sup_top_eq]⟩

theorem Square.probe_iff (s : h'.Square h f g) {q : Z → X'} {y' : Y'}
    (tq : D.Hol C' q) (he : q z = i' y') :
    h.Probe D (fun z => f (q z)) z (g y') ↔ h'.Probe D q z y' := by
  have tr := traverse_iff (h'.D_le h s.hol s.hol' s.comm y')
    (by rw [h'.codim, h.codim]) (s.transverse y') (D.DTo C' q z (i' y'))
  rw [← (tq z).smooth.DTo_trans (s.hol _).smooth he (s.comm y')] at tr
  have pre : (fun z => f (q z)) ⁻¹' range i = q ⁻¹' range i' := by
    rw [← s.preimage_eq]; rfl
  exact ⟨fun t => ⟨tq, he, pre ▸ t.sub, t.dim, tr.mp t.transverse⟩,
    fun t => ⟨tq.trans s.hol, (congrArg f he).trans (s.comm y'), pre.symm ▸ t.sub,
      t.dim, tr.mpr t.transverse⟩⟩

/-- Probing the pullback probes the original embedding. -/
theorem Square.probe (s : h'.Square h f g) {q : Z → X'} {y' : Y'}
    (t : h'.Probe D q z y') :
    h.Probe D (fun z => f (q z)) z (g y') :=
  (s.probe_iff t.hol t.comm).mpr t

/-- Probes restrict to smaller neighborhoods. -/
theorem Probe.cut {q : Z → X} {U : TopologicalSpace.Opens Z} {u : U}
    (t : h.Probe D q u y) : h.Probe (D.cut U) (fun a => q a) u y where
  hol := (D.hol_cut U).trans t.hol
  comm := t.comm
  sub := fun a ha => Subtype.ext (show (a:Z) = u from @t.sub a ha)
  dim := t.dim
  transverse := by rw [cut_stage, Stage.DTo_fromCut]; exact t.transverse

/-! ## Examples -/

private theorem D_graph (hi : E.Hol C i) (y : Y) :
    E.D (C.prod E) (fun y => (i y,y)) y = (E.D C i y).prod LinearMap.id := by
  erw [(hi y).smooth.D_prodMk E.smoothAt_id, Stage.D_id]

protected theorem graph (hi : E.Hol C i) (hd : ∀ y, C.cdim (i y) = c) :
    E.ClosedCodim (C.prod E) (fun y => (i y,y)) c where
  hol := hi.prodMk E.hol_id
  closed := by
    have := (C.prod E).t2
    exact LeftInverse.isClosedEmbedding (fun _ => rfl) continuous_snd
      (hi.prodMk E.hol_id).continuous
  injective_D y := by
    rw [D_graph hi]
    exact fun v w he => congrArg Prod.snd he
  dim y := by rw [cdim_prod, hd, add_comm]

/-- The fiber at any y probes the graph. -/
theorem probe_graph (k : E.ClosedCodim (C.prod E) (fun y => (i y,y)) c) (y : Y) :
    k.Probe C (fun x => (x,y)) (i y) y where
  hol := C.hol_id.prodMk (C.hol_const E)
  comm := rfl
  sub := by
    rintro x ⟨w,hw⟩
    have hy : w = y := congrArg Prod.snd hw
    subst w
    exact show x = i y from (congrArg Prod.fst hw).symm
  dim := by
    have hd := k.dim y
    simp only [cdim_prod] at hd
    omega
  transverse := by
    erw [D_graph k.hol.fst, Stage.DTo_eq_D,
      C.smoothAt_id.D_prodMk (C.smoothAt_const E.toStage), Stage.D_id, Stage.D_const]
    refine top_unique ?_
    rintro ⟨v,w⟩ _
    exact Submodule.mem_sup.mpr ⟨_, ⟨w,rfl⟩, _, ⟨v - E.D C i y w,rfl⟩,
      Prod.ext (add_sub_cancel _ _) (add_zero _)⟩

/-- Criterion: composing a probe with a normal coordinate projection
gives a positive singleton probe. -/
theorem Probe.fst_bijective {x : X} {q : Z → X × Y}
    {k : E.ClosedCodim (C.prod E) (fun y => (x,y)) c}
    (t : k.Probe D q z y) : Bijective (D.D C (fun z => (q z).1) z) := by
  have tr := t.transverse
  have hcomm := t.comm
  have hz : x = (q z).1 := congrArg Prod.fst hcomm.symm
  have hr : y = (q z).2 := congrArg Prod.snd hcomm.symm
  subst x y
  have hd : C.cdim (q z).1 = c := by
    have ht := k.dim (q z).2
    simp only [cdim_prod] at ht
    omega
  have rk : D.dim z = C.dim (q z).1 := by
    rw [← two_cdim, ← two_cdim, t.dim, hd]
  suffices Surjective (D.D C (fun z => (q z).1) z) from
    ⟨(LinearMap.injective_iff_surjective_of_finrank_eq_finrank rk).mpr this, this⟩
  rw [D_graph (E.hol_const C), Stage.D_const] at tr
  erw [(t.hol z).smooth.D_trans (C.hol_fst E _).smooth, Stage.D_fst]
  intro v
  obtain ⟨_,⟨_,rfl⟩, _,⟨a,rfl⟩, he⟩ :=
    Submodule.mem_sup.mp (tr.ge (Submodule.mem_top (x := (v,0))))
  exact ⟨a, (zero_add _).symm.trans (congrArg Prod.fst he)⟩

theorem refl (C : Scene X) : C.ClosedCodim C (fun x => x) 0 where
  hol := C.hol_id
  closed := .id
  injective_D _ := by rw [Stage.D_id]; exact injective_id
  dim _ := rfl

section Point

variable [Subsingleton Y]

private theorem subsingleton_Tx (E : Scene Y) (y : Y) : Subsingleton (E.Tx y) := by
  have he : E.DTo E (fun _ => y) y y = LinearMap.id := by
    rw [show (fun _ => y) = (fun u => u) from funext fun _ => Subsingleton.elim _ _,
      Stage.DTo_eq_D, Stage.D_id]
  rw [Stage.DTo_const] at he
  exact ⟨fun v w => (LinearMap.congr_fun he.symm v).trans (LinearMap.congr_fun he w)⟩

private theorem point_cdim (E : Scene Y) (y : Y) : E.cdim y = 0 := by
  have := subsingleton_Tx E y
  rw [cdim, Stage.dim, Module.finrank_zero_of_subsingleton]

protected theorem point (E : Scene Y) (C : Scene X) (y : Y) (x : X) :
    E.ClosedCodim C (fun _ => x) (C.cdim x) where
  hol := E.hol_const C
  closed := by
    have := C.t2
    exact LeftInverse.isClosedEmbedding (f := fun _ => y) (fun _ => Subsingleton.elim _ _)
      continuous_const continuous_const
  injective_D u := by
    have := subsingleton_Tx E u
    exact injective_of_subsingleton _
  dim _ := by rw [point_cdim E, zero_add]

theorem probe_point (h : E.ClosedCodim C i c) (y : Y) :
    h.Probe C (fun x => x) (i y) y where
  hol := C.hol_id
  comm := rfl
  sub := by
    rintro _ ⟨w,rfl⟩
    exact show i w = i y from congrArg i (Subsingleton.elim _ _)
  dim := by rw [h.dim, point_cdim E, zero_add]
  transverse := by
    rw [Stage.DTo_eq_D, Stage.D_id, LinearMap.range_id, sup_top_eq]

end Point

end ClosedCodim
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Scene
