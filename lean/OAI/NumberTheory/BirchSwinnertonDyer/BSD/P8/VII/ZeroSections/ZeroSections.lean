module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Sch.CartierLine
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.SeeSaw

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.VII.ZeroSections

open CategoryTheory AlgebraicGeometry Filter
open scoped Topology
open BSD.Common Sch

set_option autoImplicit false

variable {K : Type} [Field K] {X : Sch K}
variable {S T : Type} [CommRing S] [CommRing T] {a : K →+* S} {b : K →+* T}

/-! A zero-section factory for closed conditions locally cut out by a
single nonzerodivisor (here: integral scheme, generically avoided,
principal stalk ideals). -/

section Condition
variable {P : X.PtPred} (h : ClosedCondition P)

/-- The ideal defining the condition at a point. -/
def ideal (x : X.pt a) : Ideal S :=
  (h x).choose

lemma test (x : X.pt a) (i : S →+* T) (e : i.comp a = b) :
    P (X.map i e x) ↔ ideal h x ≤ RingHom.ker i := by
  subst b; exact (h x).choose_spec i

lemma test_quot (x : X.pt a) (I : Ideal S) :
    P (X.map (Ideal.Quotient.mk I) rfl x) ↔ ideal h x ≤ I := by
  rw [test h, Ideal.mk_ker]

lemma ideal_map (x : X.pt a) (i : S →+* T) (e : i.comp a = b) :
    ideal h (X.map i e x) = (ideal h x).map i := by
  apply eq_of_forall_ge_iff
  intro I
  rw [← test_quot, X.map_map, test h, Ideal.map_le_iff_le_comap]
  change _ ≤ Ideal.comap i (RingHom.ker (Ideal.Quotient.mk I)) ↔ _
  rw [Ideal.mk_ker]

lemma ideal_ne_bot [AlgebraicGeometry.IsIntegral X.scheme.left]
    (hne : ¬ P X.eta) (p : X.scheme.left) :
    ideal h (X.localPt p) ≠ ⊥ := by
  intro he
  apply hne
  rw [← X.map_stalkFF p, Sch.mapPts, test h, he]
  exact bot_le

end Condition

lemma local_quot [IsLocalRing S] {I : Ideal S} (hI : I ≠ ⊤) :
    IsLocalRing (S ⧸ I) :=
  have := Ideal.Quotient.nontrivial_iff.mpr hI
  .of_surjective' (Ideal.Quotient.mk I) Ideal.Quotient.mk_surjective

/-- Reading section zero-tests as principal ideals, whenever a frame is available. -/
lemma frame_test {L : LineBundle X} (s : L.Section) {x : X.pt a} (e : (L.fiber x).Frame)
    (i : S →+* T) (w : i.comp a = b) :
    s.app (X.map i w x) = 0 ↔ Ideal.span {e.coord (s.app x)} ≤ RingHom.ker i := by
  rw [Ideal.span_singleton_le_iff_mem, RingHom.mem_ker,
    (L.map i w (x := x) rfl).coord, s.naturality, LinearEquiv.map_eq_zero_iff]

variable [AlgebraicGeometry.IsIntegral X.scheme.left] {p : X.scheme.left}

lemma div_at {L : LineBundle X} (s : L.Section) (d : L.RFrame) (hd : s.app X.eta = d.val)
    (e : (L.fiber (X.localPt p)).Frame) :
    ∃ f : X.ffˣ, X.stalkFF p (e.coord (s.app (X.localPt p))) = f.val ∧ L.div d p = eqn p f := by
  refine ⟨_, ?_, LineBundle.div_apply d e⟩
  rw [← LineBundle.rationalCoord_germFF, s.germFF_app, hd]
  rfl

lemma regular_div {d e : X.stalk p} {f g : X.ff}
    (hd : X.stalkFF p d = f) (he : X.stalkFF p e = g) (hne : f ≠ 0) :
    RegularFnAt (g / f) p ↔ e ∈ Ideal.span {d} := by
  rw [Ideal.mem_span_singleton']
  constructor
  · rintro ⟨a,h⟩
    exact ⟨a,X.stalkFF_injective p (by rw [map_mul, hd, he, h, div_mul_cancel₀ _ hne])⟩
  · rintro ⟨a,rfl⟩
    exact ⟨a,(eq_div_iff hne).mpr (by rw [← hd, ← map_mul, he])⟩

lemma eqn_le {d e : X.stalk p} {f g : X.ffˣ}
    (hd : X.stalkFF p d = f.val) (he : X.stalkFF p e = g.val) :
    eqn p f ≤ eqn p g ↔ Ideal.span {e} ≤ Ideal.span {d} := by
  rw [← sub_nonneg, ← eqn_div, eqn_nonneg, Units.val_div_eq_div_val,
    regular_div hd he f.ne_zero, Ideal.span_singleton_le_iff_mem]

lemma eqn_eq {d e : X.stalk p} {f g : X.ffˣ}
    (hd : X.stalkFF p d = f.val) (he : X.stalkFF p e = g.val) :
    eqn p f = eqn p g ↔ Ideal.span {d} = Ideal.span {e} := by
  rw [le_antisymm_iff, eqn_le hd he, eqn_le he hd, and_comm, ← le_antisymm_iff]

/-- Uniqueness of the line bundle class when local zero-tests agree and
the section is generically nonzero. -/
theorem cl_eq {L M : LineBundle X} (s : L.Section) (t : M.Section)
    (hne : s.app X.eta ≠ 0)
    (eq : ∀ {S : Type} [CommRing S] [IsLocalRing S] {a : K →+* S}
      (x : X.pt a), s.app x = 0 ↔ t.app x = 0) : L.cl = M.cl := by
  let e : L.RFrame := .ofNe _ hne
  let f : M.RFrame := .ofNe _ (mt (eq X.eta).mpr hne)
  suffices L.div e = M.div f by
    obtain ⟨i,-⟩ := LineBundle.exists_iso_of_div_eq this
    exact LineBundle.cl_eq.mpr ⟨i⟩
  ext q
  obtain ⟨d,hd,h⟩ := div_at s e rfl (p := q) Classical.ofNonempty
  obtain ⟨c,hc,k⟩ := div_at t f rfl (p := q) Classical.ofNonempty
  rw [h, k, eqn_eq hd hc]
  apply eq_of_forall_ge_iff
  intro I
  by_cases hi : I = ⊤
  · simp [hi]
  have := local_quot hi
  have a := eq (X.map (Ideal.Quotient.mk I) rfl (X.localPt q))
  rwa [frame_test _ Classical.ofNonempty, frame_test t Classical.ofNonempty, Ideal.mk_ker] at a

variable {P : X.PtPred} (h : ClosedCondition P) (hne : ¬ P X.eta)

/-- A function representing the local equation of the divisor. -/
def GeneratesAt (p : X.scheme.left) (f : X.ffˣ) : Prop :=
  ∃ d, X.stalkFF p d = f.val ∧ ideal h (X.localPt p) = Ideal.span {d}

lemma gen_clear (c : X.AffChart) (hp : p ∈ c.opens)
    (hpr : (ideal h (X.localPt p)).IsPrincipal) :
    ∃ a ∈ ideal h c.pt, ideal h (X.localPt p) = Ideal.span {c.germ hp a} := by
  let := (c.germ hp).toAlgebra
  have := c.stalk_isLocalization hp
  obtain ⟨d,e⟩ := hpr.principal
  have m : d ∈ (ideal h c.pt).map (algebraMap c.S (X.stalk p)) := by
    change _ ∈ (ideal h c.pt).map (c.germ hp)
    rw [← ideal_map h _ _ (c.germ_a hp), c.map_germ hp, e]
    exact Ideal.mem_span_singleton_self _
  obtain ⟨⟨a,b⟩,he⟩ := (IsLocalization.mem_map_algebraMap_iff
    (c.prime hp).asIdeal.primeCompl _).mp m
  refine ⟨a, a.property, ?_⟩
  rw [e]
  exact Ideal.span_singleton_eq_span_singleton.mpr ⟨(IsLocalization.map_units _ b).unit, he⟩

variable [LocallyOfFiniteType X.scheme.hom]
include hne

lemma gen_near (hpr : (ideal h (X.localPt p)).IsPrincipal) :
    ∃ f, ∀ᶠ q in 𝓝 p, GeneratesAt h q f := by
  obtain ⟨c,hc⟩ := X.exists_affChart_contains (X.localPt p)
  have hp := c.contains_localPt.mp hc
  have := c.nontrivial hp
  have : IsNoetherianRing c.S := by
    let := c.a.toAlgebra
    have : Algebra.FiniteType K c.S := c.finiteType
    exact Algebra.FiniteType.isNoetherianRing K _
  obtain ⟨a,ha,e⟩ := gen_clear h c hp hpr
  have z : c.toFF a ≠ 0 := by
    have : c.germ hp a ≠ 0 := fun he => ideal_ne_bot h hne p (by
      rw [e, he, Ideal.span_singleton_eq_bot])
    rw [← c.stalkFF_germ hp]
    exact (map_ne_zero_iff _ (X.stalkFF_injective p)).mpr this
  refine ⟨.mk0 _ z, ?_⟩
  obtain ⟨s,hs⟩ := (isNoetherianRing_iff_ideal_fg _).mp this (ideal h c.pt)
  have k (q : X.scheme.left) (hq : q ∈ c.opens) :
      ideal h (X.localPt q) = Ideal.span {c.germ hq a} ↔
      ∀ b ∈ (s : Set c.S), RegularFnAt (c.toFF b / c.toFF a) q := by
    rw [← c.map_germ hq, ideal_map,
      le_antisymm_iff, Ideal.span_singleton_le_iff_mem,
      and_iff_left (Ideal.mem_map_of_mem _ ha),
      ← hs, Ideal.map_le_iff_le_comap, Submodule.span_le]
    exact forall_congr' fun b => forall_congr' fun _ =>
      (regular_div (DFunLike.congr_fun (c.stalkFF_germ hq) a)
        (DFunLike.congr_fun (c.stalkFF_germ hq) b) z).symm
  have H := (eventually_all_finite s.finite_toSet).mpr (fun b hb =>
    (isOpen_regularFnAt _).eventually_mem ((k p hp).mp e b hb))
  filter_upwards [H, c.opens.isOpen.eventually_mem hp] with q Hq hq
  exact ⟨_, DFunLike.congr_fun (c.stalkFF_germ hq) a, (k q hq).mpr Hq⟩

/-- Realize a closed condition (on all local points) by a line bundle and
section when it has principal ideals at the stalks and avoids the generic
point. -/
theorem exists_line
    (hpr : ∀ q, (ideal h (X.localPt q)).IsPrincipal) :
    ∃ (L : LineBundle X) (s : L.Section),
      ∀ {S : Type} [CommRing S] [IsLocalRing S] {a : K →+* S}
        (x : X.pt a), s.app x = 0 ↔ P x := by
  choose f hf using fun q => gen_near h hne (hpr q)
  let D := Cartier.mk (fun q => eqn q (f q)) fun q => by
    refine ⟨f q, (hf q).mono ?_⟩
    rintro r ⟨a,ha,ea⟩
    obtain ⟨b,hb,eb⟩ := (hf r).self_of_nhds
    exact (eqn_eq ha hb).mpr (ea.symm.trans eb)
  have hD : 0 ≤ D := fun q => by
    obtain ⟨d,hd,-⟩ := (hf q).self_of_nhds
    exact eqn_nonneg.mpr ⟨d,hd⟩
  refine ⟨D.line, D.canonical hD, ?_⟩
  intro S _ _ a x
  obtain ⟨q,hq⟩ : ∃ q, X.support x = q := ⟨_,rfl⟩
  obtain ⟨i,w,ex,-⟩ := exists_map_localPt_of_eq hq
  obtain ⟨e⟩ : Nonempty (D.line.fiber (X.localPt q)).Frame := inferInstance
  obtain ⟨d,hd,m⟩ := (hf q).self_of_nhds
  obtain ⟨g,hg,eq⟩ := div_at _ _ (D.canonical_eta hD) e
  rw [D.div_ratFrame] at eq
  rw [← ex, frame_test _ e, test h, m, (eqn_eq hd hg).mp eq]

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.VII.ZeroSections
