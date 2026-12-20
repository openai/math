module

public import OAI.AlgebraicGeometry.FunctionFieldBSD.LaurentJets.Expansion
public import OAI.AlgebraicGeometry.FunctionFieldBSD.LaurentJets.MatchMark

/-!
# Expansions at marks

The expansion reflects order of vanishing, and its image contains
any finite part to arbitrary precision.
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.FunctionFieldBSD.Panel

open _root_.AlgebraicGeometry CategoryTheory OAI.NumberTheory.Transcendence Surf BFlag

variable {k : Type} [Field k] [IsAlgClosed k] {d : ℕ} (P : Panel k d) {n : ℕ}


open Scheme Jet

attribute [local instance] strictAlg

variable (hn : 0 < n)

lemma ptD_injective : Function.Injective (P.ptD hn) := fun _ _ e ↦
  P.pointD_injective hn (by rw [← P.ptD_center, ← P.ptD_center, e])

variable [ExpansionLaw]

lemma markMatch_expn (s : Mark d) (r : (P.D n).R0) (m) :
    P.MarkMatch s (P.ptD hn s) r (P.expn n r) m :=
  P.hasExpansion_iff_markMatch.mp (P.hasExpansion_expn r) ..

lemma vert_spot_expn_iff (s : Mark d) (r : (P.D n).R0) (m : ℕ) :
    (spot s (P.expn n r)).Vert m ↔
      (P.ptD hn s).r0 (P.axisR0 s.1 n) ^ m ∣ (P.ptD hn s).r0 r :=
  RectBases.vert_iff (P.strict_rectBases hn s) (P.markMatch_expn hn s r m)

lemma spot_expn_congr (s : Mark d) {r r'}
    (h : (P.ptD hn s).r0 r = (P.ptD hn s).r0 r') :
    spot s (P.expn n r) = spot s (P.expn n r') := by
  rw [← sub_eq_zero, ← map_sub, ← map_sub]
  apply eq_zero_of_vert
  intro m
  rw [P.vert_spot_expn_iff hn, map_sub, h, sub_self]
  exact dvd_zero _

lemma expn_congr {r r'} (h : ∀ s, (P.ptD hn s).r0 r = (P.ptD hn s).r0 r') :
    P.expn n r = P.expn n r' :=
  ext_spot fun s ↦ P.spot_expn_congr hn s (h s)

/-- Arbitrary finite prescription at one mark, represented by a strict germ. -/
lemma exists_lift_mark (s : Mark d) (m : ℕ) {z : Jet k Unit n} (hz : z.Vert 0) :
    let p := P.ptD hn s
    ∃ b : p.O, ∀ r, (spot s (P.expn n r) - z).Vert m ↔
      p.r0 (P.axisR0 s.1 n) ^ m ∣ p.r0 r - b := by
  intro p
  let X := p.r0 (P.xR0 n)
  let T := p.r0 (P.axisR0 s.1 n)
  have h : Matches X T m z (rectEval X T (rect m z)) := ⟨hz,by simp⟩
  exact ⟨_, fun r ↦ RectBases.vert_iff (P.strict_rectBases hn s)
    (Matches.sub (P.markMatch_expn hn s r m) h)⟩

omit [ExpansionLaw] in
lemma lift_pi {I J : Type*} {f : I → J} (hf : Function.Injective f)
    {A : J → Type*} [∀ j, Nonempty (A j)]
    (x : ∀ i, A (f i)) : ∃ y : ∀ j, A j, ∀ i, y (f i) = x i := by
  have hy (j) : ∃ y : A j, ∀ (i : I) (e : f i = j), y = e ▸ x i := by
    by_cases h : j ∈ Set.range f
    · obtain ⟨i,rfl⟩ := h
      exact ⟨x i,fun i' e ↦ by obtain rfl := hf e; rfl⟩
    · exact ⟨Classical.ofNonempty,fun i e ↦ (h ⟨i,e⟩).elim⟩
  choose y eq using hy
  exact ⟨y,fun i ↦ eq _ i rfl⟩

omit [ExpansionLaw] in
lemma patch_ptD (b : ∀ s, (P.ptD hn s).O) :
    ∃ r, ∀ s, (P.ptD hn s).r0 r = b s := by
  obtain ⟨y,hy⟩ := lift_pi (A := OverPoint.O) (P.ptD_injective hn) b
  exact ⟨.mk y, fun s ↦ by rw [r0_mk,hy]⟩

lemma approximate_expn (m : ℕ) {z : Jet k (Mark d) n} (hz : z.Vert 0) :
    ∃ r, (P.expn n r - z).Vert m := by
  rcases n.eq_zero_or_pos with rfl | hn
  · exact ⟨0, by rw [eq_of_zero_width (_ - z) 0]; exact Bound.zero⟩
  choose b hb using fun s ↦ P.exists_lift_mark hn s m (hz.spot s)
  obtain ⟨r,hr⟩ := P.patch_ptD hn b
  refine ⟨r,bound_iff_spot.mpr fun s ↦ ?_⟩
  rw [map_sub]
  exact (hb s r).mpr (by simp [hr])

omit [ExpansionLaw] in
lemma nonunit_ptD_axisR0 (s : Mark d) :
    ¬ IsUnit ((P.ptD hn s).r0 (P.axisR0 s.1 n)) := by
  rw [axisR0, eval_rawR0, isUnit_map_iff, ptD_center]
  exact P.nonunit_pointD hn s


omit [ExpansionLaw] in
lemma unit_ptD_axisR0 (s : Mark d) {b} (h : s.1 ≠ b) :
    IsUnit ((P.ptD hn s).r0 (P.axisR0 b n)) := by
  rw [ptD_axisR0_other P hn s b h]
  exact (IsLocalRing.isUnit_or_isUnit_one_sub_self _).resolve_left (P.nonunit_ptD_axisR0 hn s)

lemma unit_approx_one {r} (hr : (P.expn n r - 1).Vert 1) (s : Mark d) :
    IsUnit ((P.ptD hn s).r0 r) := by
  rw [← map_one (P.expn n), ← map_sub] at hr
  have := (P.vert_spot_expn_iff hn s _ 1).mp (hr.spot s)
  rw [map_sub, map_one, pow_one, dvd_sub_comm] at this
  refine (IsLocalRing.isUnit_or_isUnit_one_sub_self _).resolve_right fun h ↦
    P.nonunit_ptD_axisR0 hn s (isUnit_of_dvd_unit this h)


lemma unit_of_vert_inverse {r z} (hv : Vert 0 z)
    (h : z * P.expn n r = 1) (s : Mark d) : IsUnit ((P.ptD hn s).r0 r) := by
  obtain ⟨r',hr⟩ := P.approximate_expn 1 hv
  have v : (P.expn n (r' * r) - 1).Vert 1 := by
    rw [map_mul, ← h, ← sub_mul]
    exact hr.mul_right (P.vert_expn r)
  have := P.unit_approx_one hn v s
  rw [map_mul] at this
  exact isUnit_of_dvd_unit (dvd_mul_left ..) this

end OAI.AlgebraicGeometry.FunctionFieldBSD.Panel
