module

public import Mathlib.Algebra.MvPolynomial.Funext
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Bertini
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.LineBundle.Ample

/-!
# Some consequences of Bertini
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open BSD.Common AlgebraicGeometry CategoryTheory Limits

namespace BSD.Plate

variable {R S T U : Type} [CommRing R] [CommRing S] [CommRing T] [CommRing U]

open Sch
variable {I J : Type}
variable {k K : Type} [Field k] [Field K]

open Cut LineBundle Filter

def Cut.Iso.smul {X : Sch R} (c : Cut X) (a : Rˣ) :
    c.Iso ⟨_,(a : R) • c.s⟩ where
  e := {
    app := fun {_} _ {f} _ => LinearEquiv.smulOfUnit (Units.map f.toMonoidHom a)
    naturality := by
      intro S T _ _ f g x y i h e s
      exact (map_smulₛₗ (c.L.map i h e) (f (a : R)) s).trans
        (congrArg (· • c.L.map i h e s) (RingHom.congr_fun h _))
  }
  respects := rfl

namespace Bertini

variable {X : Sch k} {L : LineBundle X} [Smooth X.scheme.hom]


theorem cofinite_add [UniversallyClosed X.scheme.hom]
    {s : L.Section} (hs : (Cut.mk _ s).Regular) (t : L.Section) :
    ∀ᶠ a : k in cofinite, (Cut.mk _ (s + a • t)).Regular := by
  let r : k →+* Polynomial k := Polynomial.C
  have : Smooth (X.bc r).scheme.hom :=
    MorphismProperty.of_isPullback (X.isPullback_bc r) inferInstance
  have : UniversallyClosed (X.bc r).scheme.hom :=
    MorphismProperty.of_isPullback (X.isPullback_bc r) inferInstance
  let c : Cut (X.bc r) := ⟨_,s.bc r + (Polynomial.X : Polynomial k) • t.bc r⟩
  have test (a : k) :
      Cross (fun i => (c.single i).bc (Polynomial.evalRingHom a)) ↔
      (Cut.mk _ (s + a • t)).Regular := by
    let j := Polynomial.evalRingHom a
    change Cross (Cut.mk _ (s.bc (j.comp r) + (j Polynomial.X) • t.bc (j.comp r))).single ↔ _
    have hj : j.comp r = .id k := RingHom.ext fun _ => Polynomial.eval_C
    have hx : j Polynomial.X = a := Polynomial.eval_X
    rw [hj,hx,single_cross]
    rfl
  obtain ⟨p,hp,h⟩ := exists_basic c.single (Polynomial.evalRingHom 0)
    ((test 0).mpr (by simpa using hs))
  have : ∀ᶠ a in cofinite, ¬ p.IsRoot a := by
    rw [eventually_iff,mem_cofinite]
    simpa [_root_.Set.compl_ofPred] using (_root_.Polynomial.finite_setOfPred_isRoot (p := p) (by intro hz; simp [hz] at hp))

  exact this.mono (fun a ha => (test a).mp (h _ (isUnit_iff_ne_zero.mpr ha)))

theorem cofinite_sub [UniversallyClosed X.scheme.hom]
    {s : L.Section} (hs : (Cut.mk _ s).Regular) (t : L.Section) :
    ∀ᶠ a : k in cofinite, (Cut.mk _ (t - a • s)).Regular := by
  filter_upwards [inv_injective.tendsto_cofinite.eventually (cofinite_add hs (-t)),
    eventually_cofinite_ne (0:k)] with a ha hn
  rw [show t - a • s = (-a) • (s + a⁻¹ • -t) by
    rw [neg_smul,smul_add,smul_smul,mul_inv_cancel₀ hn,one_smul]; abel]
  exact ha.iso (Cut.Iso.smul _ (Units.mk0 _ (neg_ne_zero.mpr hn)))


variable [CharZero k]

lemma exists_eval {P : MvPolynomial J k} (h : P ≠ 0) : ∃ b, MvPolynomial.eval b P ≠ 0 := by
  have : Infinite k := Infinite.of_injective (Nat.cast : ℕ → k) Nat.cast_injective
  by_contra! hu
  exact h (MvPolynomial.funext (fun b => by rw [hu,map_zero]))

theorem simultaneous [QuasiCompact X.scheme.hom] [Finite J] {s : J → L.Section}
    (hs : Generated s) {c d : Cut X} (hc : c.Regular) (hd : d.Regular) :
    ∃ u ∈ Submodule.span k (Set.range s), (Cut.mk L u).Regular ∧
      Cross (join c.single (Cut.mk L u).single) ∧
      Cross (join d.single (Cut.mk L u).single) := by
  let := Fintype.ofFinite J
  obtain ⟨P,hP,h⟩ := linear (single_cross.mpr hc) hs
  obtain ⟨Q,hQ,g⟩ := linear (single_cross.mpr hd) hs
  obtain ⟨b,hb⟩ := exists_eval (mul_ne_zero hP hQ)
  rw [map_mul,mul_ne_zero_iff] at hb
  have hc := h b hb.1
  exact ⟨_,Submodule.sum_mem _ (fun j _ =>
    Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_range_self _))),
    single_cross.mp hc.right,hc,g b hb.2⟩


omit [Smooth X.scheme.hom] [CharZero k] in
lemma base_unique {s : J → L.Section} (hs : Separates s) (w : L.Section) (c : J → k)
    (a : k →+* S) (x y : X.pt a)
    (hx : ∀ j, (s j - c j • w).app x = 0) (hy : ∀ j, (s j - c j • w).app y = 0) : x = y := by
  have make (x : X.pt a) (h : ∀ j, (s j - c j • w).app x = 0) :
      ∃ u : L.Total a, u.point = x ∧ ∀ j, u.coord (s j) = a (c j) := by
    simp only [Section.sub_app,Section.smul_app,sub_eq_zero] at h
    have hw : LineMod.Generates (w.app x) := by
      intro z
      have hz : z ∈ Submodule.span S {w.app x} := by
        have hl : ⊤ ≤ Submodule.span S {w.app x} := by
          rw [← hs.generated x,Submodule.span_le]
          rintro _ ⟨j,rfl⟩
          exact Submodule.mem_span_singleton.mpr ⟨_,(h j).symm⟩
        exact hl trivial
      exact Submodule.mem_span_singleton.mp hz
    let e : (L.fiber x).Frame := ⟨_,hw⟩
    refine ⟨⟨x,e⟩,rfl,fun j => ?_⟩
    change e.coord ((s j).app x) = _
    rw [h,map_smul,show w.app x = e.val from rfl,e.coord_val,smul_eq_mul,mul_one]
  obtain ⟨u,rfl,hu⟩ := make x hx
  obtain ⟨v,rfl,hv⟩ := make y hy
  exact hs.point _ _ (fun j => by rw [hu,hv])


variable [QuasiCompact X.scheme.hom] [IsAlgClosed k]

theorem thin [Finite J] (s : J → L.Section)
    (thin : ∀ {S : Type} [CommRing S] (a : k →+* S) (x y : X.pt a),
      (∀ j, (s j).app x = 0) → (∀ j, (s j).app y = 0) → x = y)
    (pos : ∀ x : X.pt (.id k), 0 < Module.finrank k (X.Tangent x)) :
    ∃ t ∈ Submodule.span k (Set.range s), (Cut.mk L t).Regular := by
  let := Fintype.ofFinite J
  let V := Submodule.span k (Set.range s)
  have hV (j) : s j ∈ V := Submodule.subset_span (Set.mem_range_self _)
  by_contra! bad
  have aux (t : L.Section) (ht : t ∈ V) :
      ∃ P : MvPolynomial J k, P ≠ 0 ∧ ∀ b : J → k, MvPolynomial.eval b P ≠ 0 →
        ∃ x : X.pt (.id k), (∀ j, (s j).app x = 0) ∧
          ∀ v : X.Tangent x, (mix t s b).app v.val = 0 := by
    obtain ⟨P,hP,h⟩ := off_base (Cut.none X) t s
    refine ⟨P,hP,fun b hb => ?_⟩
    have hv : mix t s b ∈ V := by
      rw [mix_eq]
      exact V.add_mem ht (V.sum_mem (fun j _ => V.smul_mem _ (hV j)))
    let c : Cut X := ⟨_,mix t s b⟩
    have : ¬ ∀ x : X.pt (.id k), c.RegularAt x := fun hall =>
      bad _ hv (single_cross.mp (Cross.of_ac (fun x => (single_at _ _).mpr (hall x))))
    obtain ⟨x,hx⟩ := not_forall.mp this
    refine ⟨x, fun j => by_contra fun hj => hx ?_, ?_⟩
    · have h' : CrossAt (join (Cut.none X) c.single) x :=
        h (.id k) b hb x ((Cross.empty (Cut.none X)).atPt x) ⟨j,hj⟩
      exact (single_at _ _).mp h'.right
    · intro v
      by_contra e
      refine hx (fun z w => ?_)
      have hn : z.diff v ≠ 0 := mt (z.diff_zero v).mp e
      obtain ⟨a,ha⟩ := LineMod.Generates.iff_ne_zero.mpr hn w
      exact ⟨a • v,by rwa [map_smul]⟩
  obtain ⟨P,hP,h⟩ := aux 0 (V.zero_mem)
  obtain ⟨b,hb⟩ := exists_eval hP
  obtain ⟨x,hx,-⟩ := h b hb
  have zero (v : X.Tangent x) (j) : (s j).app v.val = 0 := by
    obtain ⟨Q,hQ,g⟩ := aux _ (hV j)
    obtain ⟨a,ha⟩ := exists_eval (mul_ne_zero hP hQ)
    rw [map_mul,mul_ne_zero_iff] at ha
    obtain ⟨y,hy,hy'⟩ := h a ha.1
    obtain ⟨z,hz,hz'⟩ := g a ha.2
    cases thin _ x y hx hy
    cases thin _ x z hx hz
    specialize hy' v
    specialize hz' v
    rw [mix_eq, zero_add] at hy'
    rwa [mix_eq, Section.add_app, hy', add_zero] at hz'
  have := Module.nontrivial_of_finrank_pos (pos x)
  obtain ⟨v,w,hvw⟩ := exists_pair_ne (X.Tangent x)
  exact hvw (Subtype.ext (thin _ _ _ (zero v) (zero w)))

theorem kernel [Finite J] {s : J → L.Section}
    (hs : Separates s) (pos : ∀ x : X.pt (.id k), 0 < Module.finrank k (X.Tangent x))
    (l : L.Section →ₗ[k] k) :
    ∃ t ∈ Submodule.span k (Set.range s), (Cut.mk L t).Regular ∧ l t = 0 := by
  let V := Submodule.span k (Set.range s)
  have hV (j) : s j ∈ V := Submodule.subset_span (Set.mem_range_self _)
  obtain ⟨w,hw,h⟩ : ∃ w ∈ V, ∀ j, l (s j - l (s j) • w) = 0 := by
    by_cases z : ∀ j, l (s j) = 0
    · exact ⟨_,V.zero_mem,by simp [z]⟩
    obtain ⟨j,hj⟩ := not_forall.mp z
    exact ⟨_,V.smul_mem (l (s j))⁻¹ (hV j),by simp [hj]⟩
  obtain ⟨t,ht,g⟩ := thin _ (base_unique hs w (fun j => l (s j))) pos
  refine ⟨t,?_,g,?_⟩
  · refine (Submodule.span_le (p := V)).mpr ?_ ht
    rintro _ ⟨j,rfl⟩; exact V.sub_mem (hV j) (V.smul_mem _ hw)
  · refine (Submodule.span_le (p := LinearMap.ker l)).mpr ?_ ht
    rintro _ ⟨j,rfl⟩; exact h j

end Bertini
end BSD.Plate

end OAI.NumberTheory.BirchSwinnertonDyer
