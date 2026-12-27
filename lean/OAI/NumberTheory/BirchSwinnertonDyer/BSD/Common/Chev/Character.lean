module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Chev.Invariant
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GS.DimensionKernel
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.RationalHom
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GS.StandardTori

/-!
# Character on a subgroup

Given the invariant place `q`, let H be a positive dimensional smooth
connected subgroup fixing the residue. We produce a rational character of H
by studying the valuation of orbits and their differences.

Refine q to p with constant residue. Since H fixes q's residue, p remains
invariant (with respect to H). For the valuation, this means that the H-action
preserves comparisons of values. Scalarity then implies it preserves values
on the nose: translate a pair to a generic pair. For nonzero f in the function
field, `res(σf/f)` is now a rational multiplicative character.

If all these are trivial, take an f that is moved. The generic value of
`σf-f` is maximal by the cocycle condition. Dividing by a difference d
of maximal value and taking residue gives a nontrivial rational additive
character.
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

set_option backward.isDefEq.respectTransparency false

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory AlgebraicGeometry Filter

namespace BSD.Common.Chev

variable {k : Type} [Field k] {G H : GS k}
  [AlgebraicGeometry.IsIntegral G.space.scheme.left]

/-- Rational multiplicative or additive character, nontrivial on points. -/
def HasChar (H : GS k) [AlgebraicGeometry.IsIntegral H.space.scheme.left] : Prop :=
  ∃ χ : H.pts k → k,
    (∃ r : F H, ∀ᶠ h in genG H, evG r h = χ h) ∧
    (((∀ h t, χ (h+t) = χ h * χ t) ∧ (∀ h, χ h ≠ 0) ∧ ∃ h, χ h ≠ 1) ∨
     ((∀ h t, χ (h+t) = χ h + χ t) ∧ ∃ h, χ h ≠ 0))

variable (i : H ⟶ G) (p : Pl k (F G) k)

def σ (h : H.pts k) := τ (i.onPts k h)

lemma σ_add (h t : H.pts k) (f) : σ i (h + t) f = σ i h (σ i t f) := by
  rw [σ,map_add,τ_add]
  rfl

lemma σ_zero (f) : σ i 0 f = f := by rw [σ,map_zero,τ_zero]

def Stable : Prop := ∀ h, ∀ {f r}, p.rel f r → p.rel (σ i h f) r

namespace Stable

variable {i p} (hs : Stable i p)
include hs

lemma mono (h : H.pts k) {f g} (e : p.v f ≤ p.v g) :
    p.v (σ i h f) ≤ p.v (σ i h g) := by
  obtain ⟨u,hu⟩ := (p.vr.valuation_le_iff _ _).mp e
  obtain ⟨_,hr⟩ := u.2
  exact (p.vr.valuation_le_iff _ _).mpr
    ⟨⟨_, _, hs h hr⟩, (map_mul (σ i h) _ _).symm.trans (congrArg (σ i h) hu)⟩

lemma eq (h : H.pts k) {f g} (e : p.v f = p.v g) :
    p.v (σ i h f) = p.v (σ i h g) :=
  le_antisymm (hs.mono h e.le) (hs.mono h e.ge)

end Stable

variable [AlgebraicGeometry.IsIntegral H.space.scheme.left] [IsAlgClosed k]
  [LocallyOfFiniteType H.space.scheme.hom]

lemma scalar_σ (f g d) :
    ∃ c, (∀ᶠ a in genG H, p.v ((σ i a f - g) / d) = c) ∧
      (c ≤ 1 → ∃ r, ∀ᶠ a in genG H, p.rel ((σ i a f - g) / d) (evG r a)) :=
  ((lead_τ p i f g).div (Lead.const d)).scalar

lemma generic_σ (f g) :
    ∃ c, ∀ᶠ a in genG H, p.v (σ i a f - g) = c := by
  obtain ⟨_,h,-⟩ := scalar_σ i p f g 1
  exact ⟨_,h.mono fun a e ↦ by rw [div_one] at e; exact e⟩

lemma rat_σ (f g d) (h : ∀ a, p.v ((σ i a f - g) / d) ≤ 1) :
    ∃ r, ∀ᶠ a in genG H, evG r a = p.res ((σ i a f - g) / d) := by
  obtain ⟨_,e,v⟩ := scalar_σ i p f g d
  obtain ⟨a,ha⟩ := e.exists
  obtain ⟨r,hr⟩ := v (ha ▸ h a)
  exact ⟨r,hr.mono fun _ hx ↦ (p.res_eq hx).symm⟩

namespace Stable

variable {i p} (hs : Stable i p)
include hs

lemma value (h : H.pts k) (f) : p.v (σ i h f) = p.v f := by
  obtain ⟨_,e⟩ := generic_σ i p f 0
  simp only [sub_zero] at e
  obtain ⟨a,ha,hb⟩ := (e.and ((tendsto_add h).eventually e)).exists
  have E := hs.eq (-a) (hb.trans ha.symm)
  rwa [← σ_add, ← σ_add, neg_add_cancel_left, neg_add_cancel, σ_zero] at E

lemma ratio (h : H.pts k) {f} (hf : f ≠ 0) :
    p.v (σ i h f / f) = 1 := by
  rw [map_div₀,hs.value,div_self (by simpa)]

lemma trivial (bad : ¬ HasChar H) (h : H.pts k) {f} (hf : f ≠ 0) :
    p.rel (σ i h f / f) 1 := by
  let χ := fun h ↦ p.res (σ i h f / f)
  have r (t) : p.rel (σ i t f / f) (χ t) := p.rel_res (hs.ratio t hf).le
  suffices χ h = 1 from this ▸ r h
  by_contra n
  refine bad ⟨χ,?_,.inl ⟨?_,fun t ↦ (p.unit (r t)).mp (hs.ratio t hf), h,n⟩⟩
  · simpa only [sub_zero] using rat_σ i p f 0 f (fun a ↦ by rw [sub_zero,hs.ratio a hf])
  · intro a b
    have e := p.mul (hs a (r b)) (r a)
    have n0 : σ i a f ≠ 0 := by simpa
    rw [map_div₀, div_mul_div_cancel₀ n0, ← σ_add, mul_comm (χ b)] at e
    exact p.unique (r _) e

lemma trivial_div (bad : ¬ HasChar H) (h : H.pts k) {f d c} (r : p.rel (f / d) c) :
    p.rel (σ i h f / d) c := by
  obtain rfl | n := eq_or_ne f 0
  · rwa [map_zero]
  have e := p.mul (hs.trivial bad h n) r
  rwa [div_mul_div_cancel₀ n, one_mul] at e

lemma max_defect (f) :
    ∃ h, ∀ t, p.v (σ i t f - f) ≤ p.v (σ i h f - f) := by
  obtain ⟨c,e⟩ := generic_σ i p f f
  obtain ⟨h,hh⟩ := e.exists
  refine ⟨h, fun t ↦ ?_⟩
  obtain ⟨a,ha,hb⟩ := (e.and ((tendsto_add t).eventually e)).exists
  rw [hh, ← hs.value a, map_sub, ← σ_add]
  have eq : σ i (a+t) f - σ i a f = (σ i (a+t) f - f) - (σ i a f - f) := by abel
  rw [eq]
  exact (p.v.map_sub _ _).trans (max_le hb.le ha.le)

lemma hasChar {t : H.pts k} {f} (moved : σ i t f ≠ f) : HasChar H := by
  by_contra bad
  obtain ⟨h,e⟩ := hs.max_defect f
  let d := σ i h f - f
  have pos : 0 < p.v d := by
    refine lt_of_lt_of_le (pos_iff_ne_zero.mpr ?_) (e t)
    simpa using sub_ne_zero.mpr moved
  have nd : d ≠ 0 := by simpa using pos.ne'
  let χ := fun a ↦ p.res ((σ i a f - f) / d)
  have bound (a) : p.v ((σ i a f - f) / d) ≤ 1 := by
    rw [map_div₀, div_le_one₀ pos]
    exact e a
  have r (a) : p.rel ((σ i a f - f) / d) (χ a) := p.rel_res (bound a)
  refine bad ⟨χ, rat_σ i p f f d bound, .inr ⟨?_, h, ?_⟩⟩
  · intro a b
    have H := p.add (r a) (hs.trivial_div bad a (r b))
    rw [map_sub, ← σ_add, ← add_div, show σ i a f - f + (σ i (a + b) f - σ i a f)
      = σ i (a + b) f - f by abel] at H
    exact p.unique (r _) H
  · have h' : p.rel (d / d) (χ h) := r h
    rw [div_self nd] at h'
    rw [p.unique h' p.one]
    exact one_ne_zero

end Stable

theorem char_of_fix (q : Pl k (F G) (F G)) (hq : Invariant q)
    (fix : ∀ h, Fixes q (i.onPts k h)) (nz : ∃ h, i.onPts k h ≠ 0) :
    HasChar H := by
  obtain ⟨h,n⟩ := nz
  obtain ⟨f,hf⟩ : ∃ f, σ i h f ≠ f := by
    by_contra! e
    exact n (τ_injective (AlgHom.ext fun f ↦ (e f).trans (τ_zero f).symm))
  have hs : Stable i (q.trans (Classical.ofNonempty : Pl k (F G) k)) := by
    rintro h f r ⟨c,a,b⟩
    refine ⟨_, hq (i.onPts k h) a, ?_⟩
    rwa [fix h c ⟨_,a⟩]
  exact hs.hasChar hf

omit [LocallyOfFiniteType H.space.scheme.hom] in
lemma HasChar.hom [H.IsSmooth] (h : HasChar H) :
    ∃ (T : GS k) (u : H ⟶ T), T.FiniteType ∧ IsAffine T.scheme.left ∧ u ≠ 0 := by
  obtain ⟨χ,⟨r,e⟩,hc⟩ := h
  obtain ⟨P,hP⟩ := exists_patch r
  obtain ⟨U,hU,h⟩ := gen_open (X := H.space) e
  let V := P.dom ⊓ U
  let g := Sch.OpenSub.inclusion (show V ≤ P.dom from inf_le_left) ≫ P.hom
  obtain ⟨f,hf⟩ := V.obj.exists_func (fun x ↦ g.app _ x) (fun _ _ _ ↦ g.naturality _ _ _)
  have e' (x : V.obj.pts k) : V.obj.eval x f = χ (V.ι.onPts k x) := by
    rw [hf]
    obtain ⟨hx,hx'⟩ := (Sch.OpenSub.contains_inf ..).mp x.2
    exact (ev_eq hP (P.atPt_at hx)).symm.trans (h _ hx')
  have := V.nonempty_of_eta ((Sch.OpenSub.contains_inf ..).mpr ⟨hP.mem,hU⟩)
  have aff (T : GS k) [t : T.Aff] : IsAffine T.scheme.left :=
    (Sch.aff_iff_model T.model).mp t
  rcases hc with ⟨m,n,a,ha⟩ | ⟨m,a,ha⟩
  · let χ' : H.pts k →+ Additive kˣ := .mk'
      (fun h ↦ .ofMul (Units.mk0 _ (n h)))
      (fun a b ↦ Additive.toMul.injective (Units.ext (m a b)))
    obtain ⟨u,hu⟩ := GS.exists_of_rational_Gm χ' V.ι f e'
    refine ⟨_,u,inferInstance,aff _,?_⟩
    rintro rfl
    have : χ' a = 0 := DFunLike.congr_fun hu.symm _
    exact ha (congrArg (fun x : Additive kˣ ↦ x.toMul.val) this)
  · let χ' := AddMonoidHom.mk' χ m
    obtain ⟨u,hu⟩ := GS.exists_of_rational_Ga χ' V.ι f e'
    refine ⟨_,u,inferInstance,aff _,?_⟩
    rintro rfl
    exact ha (DFunLike.congr_fun hu.symm _)

end BSD.Common.Chev
namespace BSD.Common.Chev

variable {k : Type} [Field k] [IsAlgClosed k] {G : GS k} [G.FiniteType]

lemma pos_iff (H : GS k) [H.FiniteType] : 0 < H.dim ↔ Infinite (H.pts k) := by
  rw [Nat.pos_iff_ne_zero, Ne, H.dim_zero_iff, H.finiteFree_iff_pt_finite (algebraMap k k)]
  exact not_finite_iff_infinite

omit [IsAlgClosed k] in
lemma ker_smaller [G.IsSmooth] [G.GeomConnected]
    {T : GS k} [T.FiniteType] (u : G ⟶ T) (hu : u ≠ 0) : (GS.ker u).dim < G.dim := by
  obtain ⟨A,q,j,h⟩ := GS.exists_image u
  have := h.finiteType
  have := h.geomConnected
  have := h.isSmooth
  rw [h.dim]
  by_contra! le
  have z := GS.finiteFree_iff_isZero.mp (A.dim_zero_iff.mp (by omega))
  exact hu (by rw [← h.fac,z.eq_of_src j 0,Limits.comp_zero])

def HasAffine (G : GS k) : Prop :=
  ∃ (H : GS k) (i : H ⟶ G), H.IsSmooth ∧ H.GeomConnected ∧ IsClosedImmersion i.scheme.left ∧
    0 < H.dim ∧ IsAffine H.scheme.left

lemma hasAffine_induct [AlgebraicGeometry.IsIntegral G.space.scheme.left]
    (q : Pl k (F G) (F G)) (hq : Invariant q) (n : ℕ)
    (A : GS k) (j : A ⟶ G) (closed : IsClosedImmersion j.scheme.left)
    (fix : ∀ a, Fixes q (j.onPts k a)) (pos : 0 < A.dim) (le : A.dim ≤ n) :
    HasAffine G := by
  induction n generalizing A with
  | zero => omega
  | succ n ih =>
    have := GS.FiniteType.of_closed j
    obtain ⟨H,c,hc⟩ := A.exists_reducedComponent
    have := hc.closed
    have := hc.finiteType
    have := hc.smooth
    have := hc.geomConnected
    rw [← hc.dim] at pos le
    let i := c ≫ j
    have ci : IsClosedImmersion i.scheme.left := by
      rw [GS.scheme_comp,Over.comp_left]; infer_instance
    have : AlgebraicGeometry.IsIntegral H.space.scheme.left := H.integral_of_smooth_conn
    have := (pos_iff H).mp pos
    obtain ⟨a,na⟩ := exists_ne (0 : H.pts k)
    have nz : i.onPts k a ≠ 0 := by
      have : Mono i := (GS.mono_scheme_iff i).mp inferInstance
      rw [← map_zero (i.onPts k)]
      exact ((GS.mono_iff_app i).mp this _).ne na
    have fix' : ∀ a, Fixes q (i.onPts k a) := fun a ↦ fix (c.onPts k a)
    obtain ⟨T,u,_,_,nu⟩ := (char_of_fix i q hq fix' ⟨_,nz⟩).hom
    have := GS.ker_ft u
    rcases lt_or_eq_of_le (Nat.zero_le (GS.ker u).dim) with lt|zero
    · refine ih _ (GS.kerι u ≫ i) ?_ (fun a ↦ fix' ((GS.kerι u).onPts k a)) lt ?_
      · have := T.separated_field
        have := GS.isClosedImmersion_kerι u
        rw [GS.scheme_comp,Over.comp_left]
        infer_instance
      · have := ker_smaller u nu
        omega
    · have := (GS.ker u).dim_zero_iff.mp zero.symm
      have := GS.finite_of_ker u (Sch.FiniteFree.isFinite _)
      exact ⟨H,i,hc.smooth,hc.geomConnected,ci,pos,isAffine_of_isAffineHom u.scheme.left⟩

theorem hasAffine [G.IsSmooth] [G.GeomConnected] (nonproper : ¬ IsProper G.scheme.hom) :
    HasAffine G := by
  have : AlgebraicGeometry.IsIntegral G.space.scheme.left := G.integral_of_smooth_conn
  obtain ⟨q,hq,miss⟩ := exists_invariant nonproper
  obtain ⟨H,i,-,ci,inf,fix⟩ := exists_stabilizer q hq miss
  have := GS.FiniteType.of_closed i
  exact hasAffine_induct q hq _ _ i ci fix ((pos_iff H).mpr inf) le_rfl

end BSD.Common.Chev

end OAI.NumberTheory.BirchSwinnertonDyer
