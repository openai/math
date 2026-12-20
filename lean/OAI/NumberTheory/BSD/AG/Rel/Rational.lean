module
public import OAI.NumberTheory.BSD.AG.Rel.Detect
public import OAI.NumberTheory.BSD.AG.Space.Over
public import OAI.NumberTheory.BSD.AG.Space.Affine

/-!
# Rational samples

The set `rational K X` of K-rational points among all points.
Compatibility with the sample detection properties.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.AG

variable {X Y : Space}

variable {f : Hom X Y}

theorem DetectZero.cover_open {s : Set (Point X)}
    (h : ∀ p : Point X, ∃ U : Open X, p ∈ U ∧ DetectZero (U.incl.point ⁻¹' s)) :
    DetectZero s := by
  apply cover
  intro p
  obtain ⟨U,hp,hU⟩ := h p
  exact ⟨_, U.incl, by rw [U.range_incl]; exact hp, hU⟩

theorem DetectClosed.cover_open {s : Set (Point X)}
    (h : ∀ p : Point X, ∃ U : Open X, p ∈ U ∧ DetectClosed (U.incl.point ⁻¹' s)) :
    DetectClosed s := by
  apply cover
  intro p
  obtain ⟨U,hp,hU⟩ := h p
  exact ⟨_, U.incl, by rw [U.range_incl]; exact hp, hU⟩

theorem DetectZero.preimage {s : Set (Point Y)} (h : DetectZero s)
    (hf : f.IsOpenImmersion) : DetectZero (f.point ⁻¹' s) := by
  intro U hU g hg h0 p hp
  obtain ⟨g,rfl⟩ := hf.surjective_val g
  exact h _ (hf.isOpenMap U hU) g
    (by rintro _ ⟨q,hq,rfl⟩; exact hf.regAt_iff.mpr (hg q hq))
    (by rintro _ ⟨⟨q,hq,rfl⟩,e⟩; exact h0 q ⟨hq,e⟩) _ ⟨p,hp,rfl⟩

theorem DetectClosed.preimage {s : Set (Point Y)} (h : DetectClosed s)
    (hf : f.IsOpenImmersion) : DetectClosed (f.point ⁻¹' s) := by
  rintro U hU Z hZ ⟨p,hp,hp'⟩
  obtain ⟨W,hW,rfl⟩ := hf.isOpenEmbedding.isInducing.isClosed_iff.mp hZ
  obtain ⟨_,⟨⟨q,hq,rfl⟩,hq'⟩,e⟩ := h _ (hf.isOpenMap U hU) W hW
    ⟨f.point p,⟨p,hp,rfl⟩,hp'⟩
  exact ⟨q,⟨hq,hq'⟩,e⟩

theorem DetectZero.restrict {s : Set (Point X)} (h : DetectZero s) (U : Open X) :
    DetectZero (U.incl.point ⁻¹' s) :=
  h.preimage U.isOpenImmersion_incl

theorem DetectClosed.restrict {s : Set (Point X)} (h : DetectClosed s) (U : Open X) :
    DetectClosed (U.incl.point ⁻¹' s) :=
  h.preimage U.isOpenImmersion_incl

/-- Global functions are determined by evaluation on the samples. -/
theorem DetectZero.eq_zero {s : Set (Point X)} (h : DetectZero s) {a : O X}
    (h0 : ∀ p ∈ s, a.val p.x = 0) : a = 0 :=
  O.ext (Val.ext _ _ fun x =>
    h _ isOpen_univ a.val (fun p _ => a.reg.regAt p)
      (fun _ hp => h0 _ hp.2) ⟨_,x⟩ trivial)

/-- Converse for affine and field samples. -/
theorem DetectZero.affine [Affine X] {s : Set (Point X)}
    (hfield : ∀ p ∈ s, ∀ a : O X, a.val p.x ≠ 0 → IsUnit (a.val p.x))
    (hjoint : ∀ a : O X, (∀ p ∈ s, a.val p.x = 0) → a = 0) : DetectZero s := by
  obtain ⟨A,_,g,hg⟩ := Affine.witness (X := X)
  apply cover
  intro p
  refine ⟨_, g, hg.surjective_point p, spec ?_ ?_⟩
  · intro q hq a
    obtain ⟨b,hb⟩ := hg.bijective_reg.2 (Spec.scalar A a)
    change (Spec.scalar A a).val q.x ≠ 0 → IsUnit ((Spec.scalar A a).val q.x)
    rw [← hb]
    exact hfield (g.point q) hq b
  intro a h0
  obtain ⟨b,hb⟩ := hg.bijective_reg.2 (Spec.scalar A a)
  apply Spec.scalar_bijective.1
  rw [← hb,hjoint b,map_zero,map_zero]
  intro q hq
  obtain ⟨q,rfl⟩ := hg.surjective_point q
  change (g.reg b).val q.x = 0
  rw [hb]
  exact h0 q hq

/-- K-rational points, as a subset of all point tests. -/
def rational (K : Type) [Field K] (X : Space) [Over K X] : Set (Point X) :=
  {p | (base K X).point p = ⟨LR.of K, RingHom.id K⟩}

variable {K : Type} [Field K] [Over K X] [Over K Y]
local notation "𝕜" => LR.of K

@[simp] theorem mk_mem_rational {x : X 𝕜} :
    (⟨_,x⟩ : Point X) ∈ rational K X ↔ base K X x = RingHom.id K :=
  ⟨fun h => eq_of_heq (Point.mk.inj h).2, congrArg (Point.mk 𝕜)⟩

theorem mem_rational {p : Point X} :
    p ∈ rational K X ↔ ∃ x : X 𝕜, base K X x = RingHom.id K ∧ p = ⟨_,x⟩ := by
  constructor
  · cases p
    intro h
    obtain ⟨e,-⟩ := Point.mk.inj h
    cases e
    exact ⟨_,mk_mem_rational.mp h,rfl⟩
  · rintro ⟨x,h,rfl⟩; exact mk_mem_rational.mpr h

theorem Hom.IsOver.mem_rational (hf : f.IsOver K) {p : Point X} :
    f.point p ∈ rational K Y ↔ p ∈ rational K X := by
  change ((base K Y).comp f).point p = _ ↔ _
  rw [hf.comm]
  rfl

theorem Hom.IsOver.preimage_rational (hf : f.IsOver K) :
    f.point ⁻¹' rational K Y = rational K X :=
  Set.ext fun _ => hf.mem_rational

theorem DetectZero.of_rational [Affine X] {s : Set (Point X)} (hs : s ⊆ rational K X)
    (hjoint : ∀ a : O X, (∀ x : X 𝕜, ⟨_,x⟩ ∈ s → a.val x = 0) → a = 0) : DetectZero s := by
  apply affine _ (fun a h => hjoint a fun x hx => h ⟨_,x⟩ hx)
  intro p hp a
  obtain ⟨x,-,rfl⟩ := mem_rational.mp (hs hp)
  exact (isUnit_iff_ne_zero (a := (a.val x : K))).mpr

theorem DetectZero.spec_rational (K : Type) [Field K] :
    DetectZero (rational K (Spec K)) := by
  refine mono (spec_range (fun _ : Unit => RingHom.id K) (fun a h => h ())) ?_
  rintro _ ⟨_,rfl⟩; rfl

theorem DetectZero.of_terminal (hf : (base K X).IsIso) : DetectZero (rational K X) := by
  have e := Hom.isOver_base K X
  rw [← e.preimage_rational]
  exact (spec_rational K).preimage hf.isOpenImmersion

/-- Evaluation of regular functions as a K-algebra hom. -/
def O.rationalEval (x : X 𝕜) (hx : ⟨_,x⟩ ∈ rational K X) : O X →ₐ[K] K :=
  ⟨eval x, RingHom.ext_iff.mp (mk_mem_rational.mp hx)⟩

@[simp] theorem O.rationalEval_apply (x : X 𝕜) (hx) (a : O X) :
    O.rationalEval x hx a = a.val x := rfl

theorem Affine.exists_rationalEval [Affine X] (r : O X →ₐ[K] K) :
    ∃ (x : X 𝕜) (hx : ⟨_,x⟩ ∈ rational K X), O.rationalEval x hx = r := by
  obtain ⟨x,e⟩ := (point_bijective (R := 𝕜)).2 r.toRingHom
  change O.eval x = _ at e
  refine ⟨x, mk_mem_rational.mpr ?_, AlgHom.ext (RingHom.ext_iff.mp e)⟩
  apply RingHom.ext
  intro a
  exact (RingHom.ext_iff.mp e (algebraMap K _ a)).trans (r.commutes a)

end OAI.NumberTheory.BSD.AG
