module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Loom.Sail
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Loom.Warps
public import Mathlib.AlgebraicGeometry.Morphisms.QuasiFinite

/-! The high-twist maneuver. -/

@[expose] public noncomputable section

set_option autoImplicit false

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory AlgebraicGeometry

namespace BSD.Common.Loom

open Ctx Filter

variable {k : Type} [Field k]

section Cuts
variable {X : Sch k} {C : Ctx X} {w z : C.Code}

lemma finite_in_affine [IsProper X.scheme.hom] (V : X.OpenSub) [V.obj.Aff]
    {Z : Set X.scheme.left} (h : IsClosed Z) (sub : Z ⊆ V.opens) : Z.Finite := by
  let M := Scheme.IdealSheafData.vanishingIdeal (X := X.scheme.left) ⟨Z,h⟩
  have e : Set.range M.subschemeι = Z := M.range_subschemeι
  let j := V.ι.scheme.left
  let f := IsOpenImmersion.lift j M.subschemeι (by unfold j; rw [e,V.range_ι]; exact sub)
  have : IsClosedImmersion (f ≫ j) := by rw [IsOpenImmersion.lift_fac]; infer_instance
  have : IsClosedImmersion f := .of_comp f j
  have := Sch.Aff.scheme V.obj
  have := isAffine_of_isAffineHom f
  let p := M.subschemeι ≫ X.scheme.hom
  have : IsFinite p := IsFinite.iff_isProper_and_isAffineHom.mpr ⟨by unfold p; infer_instance,
    by infer_instance⟩
  have all : (Set.univ : Set M.subscheme).Finite := p.finite_preimage Set.finite_univ
  rw [← e, ← Set.image_univ]
  exact all.image _

-- Adapted from `OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.LineBundle.eventually_perturb`, which excludes at most one integer scalar in characteristic zero.
lemma perturb (x y : C.Palette) (s : C.Sample) (h : s.probe x ≠ 0 ∨ s.probe y ≠ 0) :
    ∀ᶠ r : k in cofinite, s.probe (x + r • y) ≠ 0 := by
  have p (r : k) : s.probe (r • y) = s.ι r * s.probe y := read_smul ..
  simp only [map_add,p]
  by_cases e : s.probe y = 0
  · exact .of_forall fun r => by rw [e,mul_zero,add_zero]; exact h.resolve_right (not_not.mpr e)
  rw [eventually_cofinite]
  refine Set.Subsingleton.finite ?_
  simp only [ne_eq, not_not]
  intro r hr t ht
  exact s.ι.injective (mul_right_cancel₀ e (add_left_cancel (hr.trans ht.symm)))

variable [Infinite k]

lemma avoidSamples (h : Generated w) {Z : Set C.Sample} (hz : Z.Finite) :
    ∃ x, Tone w x ∧ ∀ s ∈ Z, s.probe x ≠ 0 := by
  induction Z,hz using Set.Finite.induction_on with
  | empty => exact ⟨0,.zero _,by simp⟩
  | @insert s Z _ hz ih =>
    obtain ⟨x,hx,nx⟩ := ih
    obtain ⟨y,hy,ny⟩ := h s
    have : ∀ᶠ r : k in cofinite, ∀ t ∈ insert s Z, t.probe (x + r • y) ≠ 0 :=
      (eventually_all_finite (hz.insert _)).mpr fun t m =>
        perturb x y t (m.elim (fun e => .inr (e.symm ▸ ny)) (fun z => .inl (nx _ z)))
    obtain ⟨_,ok⟩ := this.exists
    exact ⟨_,hx.add (hy.smul _),ok⟩

lemma clear (h : Generated w) {Z : Set X.scheme.left} (hz : Z.Finite) :
    ∃ x, Tone w x ∧ ∃ V : X.scheme.left.Opens, Z ⊆ V ∧
      ∀ s : C.Sample, s.spot ∈ V ↔ s.probe x ≠ 0 := by
  choose t ht using Sample.surjective C
  obtain ⟨x,hx,nx⟩ := avoidSamples h (hz.image t)
  obtain ⟨V,hV⟩ := hx.open
  exact ⟨x,hx,V,fun a ha => ht a ▸ (hV (t a)).mpr (nx _ ⟨_,ha,rfl⟩),hV⟩

lemma clean [IsProper X.scheme.hom] (G : Gate X) (hw : Generated w) (hz : Generated z) :
    ∃ x y, Tone w x ∧ Tone z y ∧ Cuts x y := by
  have sub : ((G.arm false).opens:Set X.scheme.left)ᶜ ⊆ (G.arm true).opens := by
    intro a na
    obtain ⟨K,_,f,p,rfl⟩ := Sch.exists_support_field a
    obtain ⟨i,hi⟩ := G.cover p
    rw [Sch.OpenSub.contains_local] at hi
    cases i
    · exact (na hi).elim
    · exact hi

  obtain ⟨x,hx,V,v,e⟩ := clear hw (finite_in_affine _ (G.arm false).opens.isOpen.isClosed_compl sub)
  have s : ((V : Set X.scheme.left)ᶜ).Finite :=
    finite_in_affine (G.arm false) V.isOpen.isClosed_compl
      (fun a na => by_contra fun h => na (v h))
  obtain ⟨y,hy,W,u,d⟩ := clear hz s
  refine ⟨x,y,hx,hy,fun t => ?_⟩
  rw [← e, ← d]
  exact or_iff_not_imp_left.mpr fun ht => u ht

end Cuts

namespace Strand

section
variable {A : Type*} [CommGroup A]

/-- Two twists. -/
def packet (w t : A) : Two A := (w*t, w⁻¹*t)

/-- Three twists. -/
def barrel (n : ℕ) (w t : A) : Three A :=
  (w*t^(n+1), w⁻¹*t^(n+1), t^2)

lemma barrel_eq (n : ℕ) (w t : A) :
    (barrel n w t).1 * (barrel n w t).2.1 = (barrel n w t).2.2 ^ (n+1) := by
  dsimp [barrel]
  rw [mul_mul_mul_comm,mul_inv_cancel, one_mul,pow_two,mul_pow]

lemma barrel_tri {B : Type*} [CommGroup B] {w : A} {z : B} {n : ℕ}
    (t : A) (f : A →* B) (h : z^(n+1) = f w) :
    tri f (barrel n w t) = claim n (packet z (f t)) := by
  simp only [barrel,tri,packet,claim,map_mul,map_inv,map_pow,mul_pow,inv_pow,h]
  rw [mul_mul_mul_comm z, mul_inv_cancel,one_mul,pow_two]

end

variable {n : ℕ}

section
variable [Infinite k] {X : Sch k} [IsProper X.scheme.hom] {C : Ctx X}
variable {G : Gate X} {sh : Shuttle G}

lemma snip_high (pos : n ≠ 0) (u : IsUnit (↑(n+1:ℕ):k))
    {h : C.Code} (L : Lamp sh h) (w : C.Code) :
    ∀ᶠ j : ℕ in atTop, Snip n (packet w (h^j)) G := by
  filter_upwards [L.generated w,L.generated w⁻¹,L.acyclic w,L.acyclic w⁻¹]
    with j gl gr al ar
  obtain ⟨x,y,hx,hy,c⟩ := clean G gl gr
  refine ⟨pos,u,⟨(x,y),⟨hx,hy⟩,c⟩,al,ar, fun s => ?_⟩
  obtain ⟨x,hx,nx⟩ := gl s
  obtain ⟨y,hy,ny⟩ := gr s
  exact ⟨_,(hx.pow _).mul (hy.pow _), by simp [nx,ny]⟩

end

variable {R : Type} [CommRing R] [IsNoetherianRing R]
variable [Algebra R k] [IsAlgClosed k]
variable {X : Sch R} [IsProper X.scheme.hom] {C : Ctx X}
variable {D : Ctx (X.bc (algebraMap R k))}

lemma spin (pos : n ≠ 0) (u : IsUnit (↑(n+1:ℕ):k))
    {G : Gate X} {sh : Shuttle G}
    {G' : Gate (X.bc (algebraMap R k))} {sh' : Shuttle G'}
    (i : D ⟶ C.bc (algebraMap R k))
    {h : C.Code} (L : Lamp sh h) (L' : Lamp sh' (sun i h))
    (w : C.Code) (z : D.Code) (e : z^(n+1) = sun i w) :
    ∃ t, Landed i n (packet z (sun i t)) (barrel n w t) := by
  have : IsProper (X.bc (algebraMap R k)).scheme.hom :=
    MorphismProperty.of_isPullback (P := @IsProper) (X.isPullback_bc _) inferInstance
  let ok (v : C.Code) := ∃ A, Roll i v A
  have avail (v : C.Code) (m : ℕ) (hm : 0 < m) :
      ∀ᶠ j : ℕ in atTop, ok (v*(h^j)^m) := by
    obtain ⟨b,hb⟩ := eventually_atTop.mp (L.transfer v k)
    filter_upwards [eventually_ge_atTop b] with j hj
    rw [← pow_mul]
    have := sh.finite (v*h^(j*m))
    have := sh'.finite (sun i (v*h^(j*m)))
    exact has_roll i (hb _ (hj.trans (Nat.le_mul_of_pos_right _ hm)))
  have often :
      ∀ᶠ j : ℕ in atTop, Landed i n (packet z (sun i (h^j))) (barrel n w (h^j)) := by
    filter_upwards [snip_high pos u L' z, avail w (n+1) (by omega),
      avail w⁻¹ (n+1) (by omega),avail 1 2 (by omega),avail 1 (2*(n+1)) (by omega)]
      with j sn ol or_ oc oe
    rw [← map_pow] at sn
    let t := h^j
    let V := barrel n w t
    rw [one_mul] at oc
    rw [one_mul,pow_mul] at oe
    obtain ⟨A,ha⟩ := ol
    obtain ⟨B,hb⟩ := or_
    obtain ⟨C,hc⟩ := oc
    obtain ⟨Q,hq⟩ := (show ok (V.1*V.2.1) from (barrel_eq n w t).symm ▸ oe)

    let U := packet z (sun i t)
    have := sh'.finite U.1
    have := sh'.finite U.2
    obtain ⟨F,m⟩ := has_basis U.1
    obtain ⟨H,r⟩ := has_basis U.2
    exact sail i (H := (F,H)) (P := (A,B,C)) sn (barrel_eq ..) (barrel_tri _ _ e)
      ⟨m,r⟩ ha hb hc hq
  obtain ⟨j,hj⟩ := often.exists
  exact ⟨_,hj⟩

end Strand

end BSD.Common.Loom

end OAI.NumberTheory.BirchSwinnertonDyer
