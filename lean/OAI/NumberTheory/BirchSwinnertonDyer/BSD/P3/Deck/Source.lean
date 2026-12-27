module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Deck.Group

/-!
# Deck action on the comparison source

The cover cochains are equivariant under `K`; the remaining finite inertia
acts on the finite quotient of the ambient group by right translation,
giving us a trace-one cut already at the cochain level. For Frobenius
surjectivity we take an arithmetic input.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Deck
open _root_.CategoryTheory CategoryTheory
open BSD.Common

universe v u
variable {D G W : Type} [Group D] [TopologicalSpace D] [Group G] [TopologicalSpace G] [Group W]
variable {R : Type} [CommRing R]
variable (M : CRep R D)
variable (ι : D →ₜ* G) (deg : D →ₜ* Multiplicative ZHat)
variable (F : OpenNormalSubgroup G) (w : W →* D)

variable [IsTopologicalGroup D] [IsTopologicalGroup G]

lemma act_trivial (d) (hd : d ∈ K ι deg F) :
    act M ι deg F d = 𝟙 _ := by
  apply Nonneg.hom_ext (cover_neg M ι deg F)
  intro n
  ext f x
  rw [act_apply]
  have e : f.1 (fun j ↦ x j * ι d) = M.ρ d⁻¹ (f.1 x) := f.2 x ⟨d, hd⟩
  rw [e, ← Module.End.mul_apply, ← map_mul, mul_inv_cancel, map_one]
  rfl

/-- Invariance of constants whenever `d` acts trivially on `M`. -/
lemma act_const (hs : Splits M ι F) (d) (hd : ∀ m, M.ρ d m = m) :
    const M ι deg F hs ≫ (act M ι deg F d).f 0 = const M ι deg F hs := by
  ext m x
  exact hd m

section
variable {M ι deg F}
variable (n : ℕ)

abbrev translate (d : D) (f : (Cover M ι deg F).X n) :=
  (act M ι deg F d).f n f

lemma translate_inc (deg : D →ₜ* Multiplicative ZHat) (F : OpenNormalSubgroup G)
    (d) (z : (M.ambient ι).X n) :
    translate n d ((inc M ι deg F).f n z) = (inc M ι deg F).f n z := by
  ext x
  change M.ρ d (z.1 fun i ↦ x i * ι d) = z.1 x
  rw [z.2 x d, ← Module.End.mul_apply, ← map_mul, mul_inv_cancel, map_one]
  rfl

variable (f : (Cover M ι deg F).X n)

lemma translate_mul (d e : D) :
    translate n (d*e) f = translate n d (translate n e f) := by
  unfold translate; rw [map_mul]; rfl

lemma stabilizer_closed [T2Space M] :
    IsClosed {d : D | translate n d f = f} := by
  have e : {d : D | translate n d f = f} =
      ⋂ x, {d | M.ρ d (f.1 fun j ↦ x j * ι d) = f.1 x} := by
    ext d
    rw [_root_.Set.mem_ofPred_eq, Set.mem_iInter]
    constructor
    · intro h x
      exact congrArg (fun z : (Cover M ι deg F).X n ↦ z.1 x) h
    · intro h
      ext x
      exact h x
  rw [e]
  refine isClosed_iInter fun x ↦ isClosed_eq ?_ continuous_const
  refine M.cont.comp (continuous_id.prodMk ?_)
  refine f.1.continuous.comp ?_
  fun_prop

lemma descend [CompactSpace D] [T2Space M]
    (hi : ∀ d ∈ deg.ker, translate n d f = f)
    (φ : D) (hφ : deg φ = ZHat.gen) (hf : translate n φ f = f) :
    ∃ z, (inc M ι deg F).f n z = f := by
  have hp (k : ℕ) : translate n (φ^k) f = f := by
    induction k with
    | zero => unfold translate; rw [pow_zero, map_one]; rfl
    | succ k ih => rw [pow_succ, translate_mul, hf, ih]
  have all (d : D) : translate n d f = f := by
    have hx : deg d ∈ deg '' {e : D | translate n e f = f} :=
      ZHat.denseRange_pow_gen.induction_on (deg d)
        ((stabilizer_closed n f).isCompact.image deg.continuous).isClosed
        (fun k ↦ ⟨φ^k, hp k, by rw [map_pow, hφ]⟩)
    obtain ⟨e, he, h⟩ := hx
    have t := translate_mul n f (d * e⁻¹) e
    rw [inv_mul_cancel_right, show translate n e f = f from he] at t
    exact t.trans (hi _ (by change deg _ = 1; rw [map_mul, map_inv, h, mul_inv_cancel]))
  refine ⟨⟨f.1, ?_⟩, rfl⟩
  intro x d
  have e : M.ρ d (f.1 fun i ↦ x i * ι d) = f.1 x :=
    congrArg (fun z : (Cover M ι deg F).X n ↦ z.1 x) (all d)
  rw [← e, ← Module.End.mul_apply, ← map_mul, inv_mul_cancel, map_one]; rfl

end

omit [IsTopologicalGroup D] in
open scoped Classical in
lemma cut (n : ℕ) :
    ∃ t : (Cover M ι deg F).X n ⟶ (Cover M ι deg F).X n, ∀ f x,
      (t f).1 x = if Marked (J ι deg F) (quo F (x 0)) then f.1 x else 0 := by
  let mark := Marked (J ι deg F)
  let t (f : (Cover M ι deg F).X n) : (Cover M ι deg F).X n :=
    ⟨⟨fun x ↦ if mark (quo F (x 0)) then f.1 x else 0, by
      refine Continuous.if ?_ f.1.continuous continuous_const
      have h : IsClopen {x : Fin (n+1) → G | mark (quo F (x 0))} :=
        (isClopen_discrete {x | mark x}).preimage
          (QuotientGroup.continuous_mk.comp (continuous_apply 0))
      rw [h.frontier_eq]; simp⟩, by
      intro x d
      have h : quo F (ι d) = 1 := (π_one ..).mpr d.property.2
      change (if mark (quo F (x 0 * ι d)) then _ else _) = M.ρ (d : D)⁻¹ (if mark _ then _ else _)
      rw [map_mul, h, mul_one]
      split
      · exact f.2 x d
      · exact (map_zero _).symm⟩
  refine ⟨ModuleCat.ofHom ⟨⟨t, ?_⟩, ?_⟩, fun _ _ ↦ rfl⟩
  · intro f g; ext x
    change (if mark _ then _ else _) =
      (if mark _ then f.1 x else _) + (if mark _ then g.1 x else _)
    split
    · rfl
    · exact (add_zero _).symm
  · intro r f; ext x
    change (if mark _ then _ else _) = r • (if mark _ then f.1 x else _)
    split
    · rfl
    · exact (smul_zero _).symm

abbrev actW : W →* CategoryTheory.End (Cover M ι deg F) :=
  (act M ι deg F).comp w

lemma actW_trivial (x : W) (hx : w x ∈ K ι deg F) :
    actW M ι deg F w x = 𝟙 _ := act_trivial _ _ _ _ _ hx

namespace Choices
variable {ι deg F w} (c : Choices ι deg F w)

abbrev raw : Datum (J ι deg F) (Cover M ι deg F) (M.ambient ι) :=
  c.datum (actW M ι deg F w) (actW_trivial M ι deg F w) (inc ..)

lemma rawAct (n : ℕ) (j) (f : (Cover M ι deg F).X n) (x) :
    (((c.raw M).term n).ρ j f).1 x =
      M.ρ (w (c.rep j)) (f.1 fun i ↦ x i * ι (w (c.rep j))) := rfl

lemma trace [Fintype (J ι deg F)] (n : ℕ) :
    ∃ t, ((c.raw M).term n).IsCut t := by
  classical
  obtain ⟨t, ht⟩ := cut M ι deg F n
  let a := (c.raw M).term n
  have q (j : J ι deg F) : quo F (ι (w (c.rep j))) = j := c.image j
  refine ⟨t, ?_, ?_⟩
  · ext f x
    let ev : (Cover M ι deg F).X n →+ M := ⟨⟨fun g ↦ g.1 x, rfl⟩, fun _ _ ↦ rfl⟩
    change ev ((∑ j, a.ρ j⁻¹ ≫ t ≫ a.ρ j).hom f) = _
    rw [Datum.sum_apply, map_sum]
    apply sum_single (J ι deg F) (quo F (x 0))
    · intro j hj
      change (((c.raw M).term n).ρ j (t (a.ρ j⁻¹ f))).1 x = _
      rw [rawAct, ht, map_mul, q, _root_.ite_eq_left hj, ← rawAct]
      change (a.ρ j (a.ρ j⁻¹ f)).1 x = _
      rw [← ModuleCat.comp_apply, ← a.mul, mul_inv_cancel, a.one]
    · intro j hj
      change (((c.raw M).term n).ρ j (t (a.ρ j⁻¹ f))).1 x = _
      rw [rawAct, ht, map_mul, q, _root_.ite_eq_right hj, map_zero]
  · intro j hj
    ext f x
    change (t (((c.raw M).term n).ρ j (t f))).1 x = 0
    rw [ht]
    split
    · rename_i hx
      rw [rawAct, ht, map_mul, q, _root_.ite_eq_right (not_marked _ _ hx j hj), map_zero]
    · rfl

lemma fixed (n : ℕ) (f : (Cover M ι deg F).X n) :
    ((c.raw M).term n).Invariant f ↔ ∀ d ∈ deg.ker, translate n d f = f := by
  refine ⟨?_, fun h j ↦ h _ (c.inert j)⟩
  intro h d hd
  obtain ⟨x, rfl⟩ := c.fill d hd
  obtain ⟨j, hj⟩ := c.act_rep (actW M ι deg F w) (actW_trivial M ι deg F w) x hd
  change (actW M ι deg F w x).f n f = f
  rw [← hj]
  exact h j

variable [Fintype (J ι deg F)] [CompactSpace D] [T2Space M]
variable {laur : Prop}

lemma raw_good (good : SourceGood M ι deg laur) (hs : Splits M ι F) (i : ℤ) :
    ((c.raw M).term i).Good := by
  cases i with
  | negSucc _ => exact Datum.good_zero _ (Limits.isZero_zero _) (Limits.isZero_zero _)
  | ofNat n =>
    obtain ⟨t, ht⟩ := c.trace M n
    apply Datum.good_mod _ t ht
    · intro j
      ext z : 2; exact translate_inc n deg F (w (c.rep j)) z
    · ext z : 2; exact translate_inc n deg F (w c.φ) z
    · intro x y e
      ext z
      exact congrArg (fun f : (Cover M ι deg F).X n ↦ f.1 z) e
    · intro f hf
      obtain ⟨g, hg, e⟩ := good.frob F hs _ c.φdeg n f ((c.fixed M n _).mp hf)
      exact ⟨g, (c.fixed M n _).mpr hg, e⟩
    · exact fun f hf ↦ descend n f ((c.fixed M n _).mp hf) _ c.φdeg

open Limits
variable {C : Type u} [Category.{v} C] [Abelian C]
variable (Ftr : ModuleCat.{0} R ⥤ C) [Ftr.Additive]

abbrev source := (c.raw M).map (wire Ftr)

lemma source_good [PreservesFiniteLimits Ftr] [PreservesFiniteColimits Ftr]
    (good : SourceGood M ι deg laur) (hs : Splits M ι F) (i : ℤ) :
    ((c.source M Ftr).term i).Good :=
  (c.raw_good M good hs i).map Ftr

end Choices

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Deck
