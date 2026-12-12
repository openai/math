module

public import OAI.AlgebraicGeometry.ZilberPink.Jacobi.Trace.Intersection
public import OAI.AlgebraicGeometry.ZilberPink.Jacobi.Trace.Criterion
public import Mathlib.GroupTheory.Finiteness
import OAI.AlgebraicGeometry.ZilberPink.Jacobi.Trace.Matrix

/-!
# Rigidity by a finite trace test

Recover a representation by transporting finitely many Hecke
elements with correct traces. This time over the field, not
infinitesimally. Again using the interpolation idea as in
`OAI.NumberTheory.Transcendence.trace_match_aut`.
-/

noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.Jacobi.Trace

open Filter _root_.Topology Matrix Set
open scoped Pointwise

variable {n H Γ P : Type*} [DecidableEq n] [Fintype n] [Group H] [Group Γ] [Group P]

/-- Correct traces on a finite test, each by an intertwined image. -/
@[expose] public def Test (r : H →* Matrix n n ℂ) (i : Γ →* H) (p : P →* Matrix n n ℂ)
    (E : Set H) (ρ : Γ →* P) : Prop :=
  ∀ e ∈ E, ∃ q, Inter i ρ e q ∧ trace (p q) = trace (r e)

variable (r : H →* Matrix n n ℂ) (i : Γ →* H) (p : P →* Matrix n n ℂ)

lemma reconstruct (inj : Function.Injective i) (ρ : Γ →* P) (full : Full ρ)
    (x : H) (A B : Set H) (xa : x ∈ A) (one : 1 ∈ B)
    (sa : Submodule.span ℂ (r '' A) = ⊤)
    (sb : Submodule.span ℂ (r '' B) = ⊤)
    (test : Test r i p (insert x⁻¹ (A * (B * B))) ρ) :
    ∃ α : Matrix n n ℂ ≃ₐ[ℂ] Matrix n n ℂ, ∀ h ∈ B, ∃ q, Inter i ρ h q ∧ α (r h) = p q := by
  obtain ⟨q,hq,-⟩ := test _ (mem_insert _ _)
  have sq : B ⊆ B * B := subset_mul_right B one
  have test' := fun h hh => test h (mem_insert_of_mem _ hh)
  have ea (h) (hh : h ∈ A) : ∃ s, Inter i ρ h s := by
    obtain ⟨s,hs,-⟩ := test' h (subset_mul_left A (sq one) hh)
    exact ⟨s,hs⟩
  have eb (h) (hh : h ∈ B * B) : ∃ s, Inter i ρ h s := by
    obtain ⟨s,hs,-⟩ := test' _ (mul_mem_mul xa hh)
    exact ⟨q*s, by simpa using Inter.mul inj hq hs⟩
  choose! a ha using ea
  choose! b hb using eb
  obtain ⟨f,hf⟩ := interp A (B*B) r (fun h => p (a h)) r (fun h => p (b h)) sa (by
    intro g hg h hh
    obtain ⟨s,hs,tr⟩ := test' _ (mul_mem_mul hg hh)
    obtain rfl := Inter.unique inj full hs (Inter.mul inj (ha _ hg) (hb _ hh))
    rwa [← map_mul, ← map_mul, eq_comm])
  have surj : Function.Surjective f := LinearMap.range_eq_top.mp <|
    top_unique (sb.ge.trans <| Submodule.span_le.mpr
      (image_subset_iff.mpr fun _ hh => ⟨_,hf _ (sq hh)⟩))
  let e := (LinearEquiv.ofBijective f ⟨LinearMap.injective_iff_surjective.mpr surj, surj⟩).symm
  have he h hh : e (r h) = p (b h) := e.eq_symm_apply.mp (hf h hh).symm
  refine ⟨.ofLinearEquiv e ?_ ?_, fun h hh => ⟨_,hb h (sq hh),he h (sq hh)⟩⟩
  · have b1 := Inter.unique inj full (hb 1 (sq one)) (Inter.one ..)
    simpa [b1] using he 1 (sq one)
  · intro y z
    have sp y : y ∈ Submodule.span ℂ (r '' B) := sb.ge trivial
    induction sp y, sp z using Submodule.span_induction₂ with
    | mem_mem y z hy hz =>
      obtain ⟨g,hg,rfl⟩ := hy
      obtain ⟨h,hh,rfl⟩ := hz
      have bb := Inter.unique inj full (hb _ (mul_mem_mul hg hh))
        (Inter.mul inj (hb _ (sq hg)) (hb _ (sq hh)))
      rw [← map_mul, he _ (mul_mem_mul hg hh), he _ (sq hg), he _ (sq hh), bb, map_mul]
    | zero_left => simp
    | zero_right => simp
    | add_left => rename_i h k; simp [add_mul, h, k]
    | add_right => rename_i h k; simp [mul_add, h, k]
    | smul_left => rename_i h; simp [h]
    | smul_right => rename_i h; simp [h]

lemma matches_gen (inj : Function.Injective i) (ρ : Γ →* P) (full : Full ρ)
    (α : Matrix n n ℂ ≃ₐ[ℂ] Matrix n n ℂ)
    (g : Γ) (S : Set H) (span : Submodule.span ℂ (r '' S) = ⊤)
    (match_at : ∀ h ∈ S, ∃ q, Inter i ρ h q ∧ α (r h) = p q)
    (match_conj : ∀ h ∈ S, ∃ q, Inter i ρ (i g * h * (i g)⁻¹) q ∧
      α (r (i g * h * (i g)⁻¹)) = p q)
    (normal : α (r (i g)) ∈ range p)
    (center : ∀ a, (∀ b, Commute (p a) (p b)) → a = 1) :
    α (r (i g)) = p (ρ g) := by
  obtain ⟨a,ea⟩ := normal
  have comm : (LinearMap.mulLeft ℂ (p ((ρ g)⁻¹ * a))).comp α.toLinearMap =
      (LinearMap.mulRight ℂ (p ((ρ g)⁻¹ * a))).comp α.toLinearMap := by
    refine LinearMap.ext_on span ?_
    rintro _ ⟨h,hh,rfl⟩
    change p ((ρ g)⁻¹ * a) * α (r h) = α (r h) * p ((ρ g)⁻¹ * a)
    obtain ⟨q,hq,eq⟩ := match_at _ hh
    obtain ⟨q',hq',eq'⟩ := match_conj _ hh
    have eq2 : ρ g * q = q' * ρ g := by
      apply Inter.unique inj full (Inter.mul inj (Inter.incl i ρ g) hq)
      simpa using Inter.mul inj hq' (Inter.incl i ρ g)
    have eq3 : p a * α (r h) = p q' * p a := by
      rw [ea, ← eq', ← map_mul, ← map_mul, ← map_mul, ← map_mul, inv_mul_cancel_right]
    rw [map_mul, mul_assoc, eq3, eq, ← map_mul, ← map_mul, ← map_mul, ← map_mul]
    congr 1
    rw [← mul_assoc, ← mul_assoc]
    congr 1
    rw [inv_mul_eq_iff_eq_mul, ← mul_assoc, eq2, mul_inv_cancel_right]
  have : (ρ g)⁻¹ * a = 1 := center _ fun b => by
    obtain ⟨x,hx⟩ := α.surjective (p b)
    rw [← hx]
    exact DFunLike.congr_fun comm x
  rw [← ea, inv_mul_eq_one.mp this]

/-- Given finite generation of Γ, choose a finite trace frame in
(by hypothesis) the elliptic locus U. Here H contains Γ via i, and
r is the reference representation of H, taking values in p(P).
We need: trivial center; every small neighborhood spans matrices;
preservation of p(P) can be tested on finitely many elements
arbitrarily near the identity.

The frame has the following rigidity: if a new representation ρ
of Γ has trivial centralizer in P (even after restriction to finite
index), and the frame elements transport as intertwiners into P
with correct traces, then ρ is obtained from r by a matrix algebra
automorphism preserving p(P).
-/
public theorem finite_frame [TopologicalSpace H] [IsTopologicalGroup H]
    (inj : Function.Injective i) (fg : Group.FG Γ) (mem : ∀ h, r h ∈ range p)
    (center : ∀ a, (∀ b, Commute (p a) (p b)) → a = 1)
    (span : ∀ h, ∀ A ∈ 𝓝 h, Submodule.span ℂ (r '' A) = ⊤)
    (detect : ∀ B ∈ 𝓝 (1 : H), ∃ S ⊆ B, S.Finite ∧
      ∀ α : Matrix n n ℂ ≃ₐ[ℂ] Matrix n n ℂ,
        (∀ h ∈ S, α (r h) ∈ range p) → MapsTo α (range p) (range p))
    (U : Set H) (x : H) (hx : U ∈ 𝓝 x) (hinv : x⁻¹ ∈ U) :
    ∃ E ⊆ U, E.Finite ∧
      ∀ ρ : Γ →* P, Full ρ → Test r i p E ρ →
        ∃ α : Matrix n n ℂ ≃ₐ[ℂ] Matrix n n ℂ, MapsTo α (range p) (range p) ∧
          ∀ g, α (r (i g)) = p (ρ g) := by
  have pick (h) (R : Set H) (nh : R ∈ 𝓝 h) :
      ∃ S ⊆ R, S.Finite ∧ h ∈ S ∧ Submodule.span ℂ (r '' S) = ⊤ := by
    obtain ⟨t,ht,et⟩ := (Submodule.fg_span_iff_fg_span_finset_subset _).mp
      ((span h R nh).symm ▸ Module.Finite.fg_top : (Submodule.span ℂ (r '' R)).FG)
    choose f hf ef using fun a : t => ht a.property
    refine ⟨insert h (range f), insert_subset (mem_of_mem_nhds nh)
      (range_subset_iff.mpr hf), (finite_range f).insert h, mem_insert _ _, ?_⟩
    rw [span h R nh] at et
    refine top_unique (et.le.trans <| Submodule.span_mono fun a ha =>
      ⟨_, mem_insert_of_mem _ (mem_range_self _), ef ⟨a,ha⟩⟩)
  -- Neighborhoods with all triple products staying in U.
  obtain ⟨V,hV,D,hD,mul⟩ := mem_nhds_prod_iff.mp <|
    (continuous_fst.mul continuous_snd).continuousAt (x := (x,1)) (U := U) (by simpa)
  obtain ⟨D₁,hD₁,D₂,hD₂,mul'⟩ := mem_nhds_prod_iff.mp <|
    (continuous_fst.mul continuous_snd).continuousAt (x := (1,1)) (U := D) (by simpa)
  let L := D₁ ∩ D₂
  have hL : L ∈ 𝓝 (1 : H) := inter_mem hD₁ hD₂
  obtain ⟨A,av,fa,xa,sa⟩ := pick x V hV
  obtain ⟨R,rl,fr,dr⟩ := detect L hL
  obtain ⟨T,gen,ft⟩ := Group.fg_iff.mp fg
  -- Also test conjugation by generators on a small spanning set.
  let conj (g : Γ) (h : H) := i g * h * (i g)⁻¹
  have nh : ∀ᶠ h in 𝓝 1, ∀ g ∈ T, conj g h ∈ L :=
    (eventually_all_finite ft).mpr fun g _ =>
      (show Continuous (conj g) by unfold conj; fun_prop).continuousAt
        (x := 1) (U := L) (by simpa [conj])
  obtain ⟨S,sl,fs,one,ss⟩ := pick 1 (L ∩ {h | ∀ g ∈ T, conj g h ∈ L}) (inter_mem hL nh)
  let B := S ∪ (R ∪ image2 conj T S)
  have fb : B.Finite := fs.union (fr.union (ft.image2 conj fs))
  have bl : B ⊆ L := by
    rintro _ (h|h|⟨g,hg,a,ha,rfl⟩)
    · exact (sl h).1
    · exact rl h
    · exact (sl ha).2 _ hg
  refine ⟨insert x⁻¹ (A * (B * B)), insert_subset hinv ?_,
    (fa.mul (fb.mul fb)).insert _, ?_⟩
  · rintro _ ⟨a,ha,_,⟨b,hb,c,hc,rfl⟩,rfl⟩
    exact mul (a := (a,b*c)) ⟨av ha, mul' (a := (b,c)) ⟨(bl hb).1, (bl hc).2⟩⟩
  intro ρ full test
  have sb : Submodule.span ℂ (r '' B) = ⊤ :=
    top_unique (ss.ge.trans (Submodule.span_mono (image_mono subset_union_left)))
  obtain ⟨α,hα⟩ := reconstruct r i p inj ρ full x A B xa (.inl one) sa sb test
  have normal := dr α (by
    intro h hh
    obtain ⟨q,-,e⟩ := hα h (.inr (.inl hh))
    exact ⟨q,e.symm⟩)
  have eq : α.toAlgHom.toMonoidHom.comp (r.comp i) = p.comp ρ :=
    MonoidHom.eq_of_eqOn_dense gen fun g hg =>
      matches_gen r i p inj ρ full α g S ss
        (fun _ hh => hα _ (.inl hh))
        (fun _ hh => hα _ (.inr (.inr (mem_image2_of_mem hg hh))))
        (normal (mem _)) center
  exact ⟨α,normal, DFunLike.congr_fun eq⟩

end OAI.AlgebraicGeometry.ZilberPink.Jacobi.Trace
