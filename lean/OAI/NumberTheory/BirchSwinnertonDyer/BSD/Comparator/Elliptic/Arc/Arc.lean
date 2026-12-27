module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.LieBaseImpl
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Sch.GeoCharts
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Comparator.Elliptic.Disk.DiskCurve
import Mathlib.RingTheory.Smooth.AdicCompletion

/-!
Smooth arc criterion: A pointed formal arc in a group scheme over a local ring
with primitive tangent is nonzero off the zero section; similarly its pairwise
sums and differences with higher-order arcs. Construction via adic completeness.
-/

public noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 25000

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Comparator.Elliptic

open BSD.Common PowerSeries CategoryTheory

namespace Arc
variable {R S : Type} [CommRing R] [CommRing S]

def jet : R⟦X⟧ →+* DualNumber R where
  toFun f := ⟨constantCoeff f, coeff 1 f⟩
  map_zero' := by ext <;> simp
  map_one' := by ext <;> simp
  map_add' f g := by ext <;> simp
  map_mul' f g := by ext <;> simp; rw [coeff_one_mul]; ring

lemma jet_fst (f : R⟦X⟧) : (jet f).fst = constantCoeff f := by rfl
lemma jet_snd (f : R⟦X⟧) : (jet f).snd = coeff 1 f := by rfl

lemma jet_C : jet.comp C = algebraMap R (DualNumber R) := by
  ext a <;> simp [jet_fst,jet_snd]

private lemma congr_coeff (f g : R⟦X⟧) (n : ℕ) :
    f ≡ g [SMOD RingHom.ker (jet (R:=R)) ^ n • (⊤ : Ideal R⟦X⟧)] ↔ ∀ i < 2*n, coeff i f = coeff i g := by
  have h : RingHom.ker (jet (R:=R)) = Ideal.span {(X : R⟦X⟧)^2} := by
    ext x
    rw [RingHom.mem_ker,Ideal.mem_span_singleton,X_pow_dvd_iff,
      TrivSqZeroExt.ext_iff,jet_fst,jet_snd]
    rw [Nat.forall_lt_succ_right, Nat.forall_lt_succ_right]
    simp
  rw [h,Ideal.span_singleton_pow,← pow_mul,SModEq.sub_mem,smul_eq_mul,Ideal.mul_top,
    Ideal.mem_span_singleton,X_pow_dvd_iff]
  simp [sub_eq_zero]

private lemma adic : IsAdicComplete (RingHom.ker (jet (R:=R))) R⟦X⟧ where
  haus' f hf := by
    ext n
    exact (congr_coeff ..).1 (hf (n+1)) n (by omega)
  prec' f hf := by
    refine ⟨mk (fun n => coeff n (f (n+1))), fun m => (congr_coeff ..).2 fun n h => ?_⟩
    rw [coeff_mk]
    rcases le_total m (n+1) with le|le
    · exact (congr_coeff ..).1 (hf le) n h
    · exact ((congr_coeff ..).1 (hf le) n (by omega)).symm

private lemma lift_jet {a : R →+* S} (ha : a.Smooth) {j : S →+* DualNumber R}
    (hj : j.comp a = algebraMap R _) :
    ∃ f : S →+* R⟦X⟧, f.comp a = C ∧ jet.comp f = j := by
  let := a.toAlgebra
  have : Algebra.Smooth R S := ha
  let q : R⟦X⟧ →ₐ[R] DualNumber R := { jet with commutes' := DFunLike.congr_fun jet_C }
  have : IsAdicComplete (RingHom.ker q) R⟦X⟧ := adic
  have hq : Function.Surjective q := by
    intro y
    refine ⟨C y.fst + C y.snd * X, ?_⟩
    change jet _ = y
    ext
    · rw [jet_fst]; simp
    · rw [jet_snd]; simp
  let e := Ideal.quotientKerAlgEquivOfSurjective hq
  let k : S →ₐ[R] DualNumber R := { j with commutes' := DFunLike.congr_fun hj }
  obtain ⟨f,hf⟩ := Algebra.FormallySmooth.exists_mkₐ_comp_eq_of_isAdicComplete
    (e.symm.toAlgHom.comp k)
  refine ⟨f.toRingHom,RingHom.ext (fun x => ?_),RingHom.ext (fun x => ?_)⟩
  · exact f.commutes x
  · have h := DFunLike.congr_fun hf x
    exact e.eq_symm_apply.mp h

variable {G : GS R}

@[expose] def Tangent (P : G.pt C) (v : G.Lie) : Prop :=
  G.map _ jet_C P = v.val

lemma exists_tangent [IsLocalRing R] [G.IsSmooth] (v : G.Lie) : ∃ P, Tangent P v := by
  obtain ⟨c,hc⟩ := G.space.exists_affChart_contains (0 : G.pt (.id R))
  have hc' : c.contains v.val := by
    rw [← G.lieTangent_val]
    exact c.contains_split hc _
  obtain ⟨j,hj,e⟩ := c.exists_lift hc'
  have hs : c.a.Smooth := c.smooth
  obtain ⟨f,hf,h⟩ := lift_jet hs hj
  refine ⟨G.map _ hf c.pt, ?_⟩
  unfold Tangent
  rw [G.map_map, ← e]
  exact G.map_apply_congr _ h

lemma Tangent.start {P : G.pt C} {v : G.Lie} (h : Tangent P v) :
    G.map constantCoeff (g := RingHom.id R) (by ext; simp) P = 0 := by
  rw [← v.reduce_eq_zero,← h,G.map_map]
  rfl

lemma Tangent.bc {P : G.pt C} {v : G.Lie} (h : Tangent P v) (i : R →+* S) :
    Tangent (G := G.bc i) (G.map (map i) (by ext; simp) P) (G.lieBaseChange i v) := by
  change G.map jet _ (G.map (map i) _ P) = G.map (DualNum.map i) (DualNum.map_comp_algebraMap i) v.val
  rw [← h,G.map_map,G.map_map]
  apply G.map_apply_congr
  exact RingHom.ext (fun f => by
    rw [RingHom.comp_apply,RingHom.comp_apply]
    ext <;> simp [jet_fst,jet_snd]
    rw [← coeff_zero_eq_constantCoeff, coeff_map, coeff_zero_eq_constantCoeff])

lemma Tangent.image {H : GS R} {P : G.pt C} {v : G.Lie} (h : Tangent P v) (u : G ⟶ H) :
    Tangent (u.app C P) (u.lie v) := by
  change H.map jet jet_C _ = u.app _ v.val
  rw [← h,u.naturality]

open IsLocalRing
section
variable [IsLocalRing R] {F : Type} [Field F]

private lemma detects (i : R⟦X⟧ →+* F) (hne : i X ≠ 0) {f g : R⟦X⟧}
    (h : constantCoeff f = constantCoeff g) (he : i f = i g) :
    DualNum.map (residue R) (jet f) = DualNum.map (residue R) (jet g) := by
  obtain ⟨z,hz⟩ := X_dvd_iff.mpr (show constantCoeff (f-g) = 0 by rw [map_sub,h,sub_self])
  have hz₀ : i z = 0 :=
    (mul_eq_zero.mp (by rw [← map_mul,← hz,map_sub,he,sub_self])).resolve_left hne
  have hz₁ : residue R (constantCoeff z) = 0 := (residue_eq_zero_iff _).mpr
    (fun hu => (isUnit_iff_constantCoeff.mpr hu |>.map i).ne_zero hz₀)
  rw [← sub_eq_zero,← map_sub,← map_sub,hz]
  ext
  · rw [DualNum.map_fst,jet_fst]; simp
  · rw [DualNum.map_snd,jet_snd]; simp [hz₁]

private lemma two {P Q : G.pt C} (i : R⟦X⟧ →+* F) (hne : i X ≠ 0)
    (hc : G.map constantCoeff (g:=.id R) (by ext; simp) P = G.map constantCoeff (g:=.id R) (by ext; simp) Q)
    (hi : G.map i rfl P = G.map i rfl Q)
    {f : R →+* DualNumber (ResidueField R)}
    (hf : ((DualNum.map (residue R)).comp jet).comp C = f) :
    G.map _ hf P = G.map _ hf Q := by
  obtain ⟨c,hP⟩ := G.space.exists_affChart_contains P
  have : IsLocalHom (constantCoeff : R⟦X⟧ →+* R) := ⟨fun _ => isUnit_iff_constantCoeff.mpr⟩
  have hQ : c.contains Q := by
    apply (c.contains_map_local_iff _ constantCoeff (g:=.id R) (by ext; simp)).mp
    change c.contains (G.map _ _ _)
    rw [← hc]
    exact c.contains_map hP _ _
  apply c.eq_of_coord_eq (c.contains_map hP _ hf) (c.contains_map hQ _ hf)
  intro s
  rw [c.coord_map hP,c.coord_map hQ]
  apply detects i hne
  · rw [← c.coord_map hP constantCoeff (g:=.id R) (by ext;simp),← c.coord_map hQ constantCoeff (g:=.id R) (by ext;simp)]
    exact congrArg _ hc
  · rw [← c.coord_map hP i rfl,← c.coord_map hQ i rfl]
    exact congrArg _ hi

lemma Tangent.ne_zero {P : G.pt C} {v : G.Lie} (h : Tangent P v)
    (hv : G.lieBaseChange (residue R) v ≠ 0)
    (i : R⟦X⟧ →+* F) (hne : i X ≠ 0) {g : R →+* F} (hi : i.comp C = g) :
    G.map i hi P ≠ 0 := by
  subst g
  intro e
  apply hv
  ext
  change G.map (DualNum.map (residue R)) (f := algebraMap R (DualNumber R))
    (g := (algebraMap (ResidueField R) _).comp (residue R)) (DualNum.map_comp_algebraMap _) v.val = 0
  rw [← h,G.map_map]
  refine Eq.trans ?_ (map_zero (G.map ((DualNum.map (residue R)).comp jet)
    (f := C) (g := (algebraMap (ResidueField R) _).comp (residue R))
    (ringHom_triangle jet_C (DualNum.map_comp_algebraMap _))))
  apply two i hne
  · rw [map_zero]
    exact h.start
  · rw [map_zero,e]
end

def sq : R⟦X⟧ →+* R⟦X⟧ := (expand 2 (by decide)).toRingHom

lemma sq_C : sq.comp C = (C : R →+* R⟦X⟧) :=
  RingHom.ext (expand 2 (by decide)).commutes

def shift (G : GS R) : G.pt C →+ G.pt C := G.map sq sq_C

lemma Tangent.shift {P : G.pt C} {v : G.Lie} (h : Tangent P v) :
    Tangent (shift G P) 0 := by
  have e : jet.comp sq = (algebraMap R (DualNumber R)).comp constantCoeff := by
    refine RingHom.ext fun f => ?_
    ext <;> simp [sq,jet_fst,jet_snd,coeff_expand]
  unfold Tangent Arc.shift
  rw [G.map_map]
  rw [GS.Lie.zero_val,← map_zero (G.map (algebraMap R (DualNumber R)) (f := .id R)
    (g := algebraMap R _) rfl),← h.start,G.map_map]
  exact G.map_apply_congr _ e

lemma Tangent.plus {P Q : G.pt C} {v : G.Lie} (h : Tangent P v) (hQ : Tangent Q 0) :
    Tangent (P+Q) v := by
  unfold Tangent
  rw [map_add,h,hQ,GS.Lie.zero_val,add_zero]

lemma Tangent.minus {P Q : G.pt C} {v : G.Lie} (h : Tangent P v) (hQ : Tangent Q 0) :
    Tangent (P-Q) v := by
  unfold Tangent
  rw [map_sub,h,hQ,GS.Lie.zero_val,sub_zero]

section
variable [IsLocalRing R] {F : Type} [Field F]

lemma Tangent.apart {P Q : G.pt C} {v : G.Lie} (h : Tangent P v) (hQ : Tangent Q 0)
    (hv : G.lieBaseChange (residue R) v ≠ 0)
    (i : R⟦X⟧ →+* F) (hne : i X ≠ 0) {g : R →+* F} (hi : i.comp C = g) :
    Disk.Apart (G.map i hi P) (G.map i hi Q) := by
  subst g
  rw [Disk.Apart,← map_add,← map_sub]
  exact ⟨(h.plus hQ).ne_zero hv i hne rfl,(h.minus hQ).ne_zero hv i hne rfl⟩

lemma Tangent.triple {P : G.pt C} {v : G.Lie} (h : Tangent P v)
    (hv : G.lieBaseChange (residue R) v ≠ 0)
    (i : R⟦X⟧ →+* F) (hne : i X ≠ 0) {g : R →+* F} (hi : i.comp C = g) :
    Disk.Triple (G.map i hi P) (G.map i hi (Arc.shift G P))
      (G.map i hi (Arc.shift G (Arc.shift G P))) := by
  refine ⟨h.apart h.shift hv i hne hi,h.apart h.shift.shift hv i hne hi,?_,?_⟩
  · change Disk.Apart (G.map i hi (G.map sq sq_C P)) (G.map i hi (G.map sq sq_C (Arc.shift G P)))
    rw [G.map_map,G.map_map]
    exact h.apart h.shift hv _ (by simp [sq,hne]) _
  · rw [← map_add]
    exact (h.plus h.shift).apart h.shift.shift hv i hne hi

end

open Disk

variable {p : ℕ} [Fact p.Prime]

lemma square : (D p).subtype.comp (const p) = (inj p).comp C :=
  RingHom.ext fun _ => by rw [RingHom.comp_apply, RingHom.comp_apply,inj_C]; exact val_const _

lemma σ_square : τ.comp (const p) = const p := RingHom.ext τ_const

variable {A B : GS (Padic p)}

@[expose] def turn : A.pt (const p) →+ A.pt (const p) := A.map τ σ_square

/-- Compatible arcs on the formal disk and on the bounded-Laurent punctured disk.
Evaluations of the latter and its shifts are in general position. -/
@[expose] def Wide (w : A.Lie) : Prop :=
  ∃ P : A.pt (const p), ∃ Q : A.pt C,
    Tangent Q w ∧ A.map (D p).subtype (f := const p) (g := (inj p).comp C) square P =
      A.map (inj p) (f := C) (g := (inj p).comp C) rfl Q ∧
    ∀ (F : Type) [Field F] (i : D p →+* F),
      let j := A.map i (f := const p) (g := i.comp (const p)) rfl
      j P ≠ 0 ∧ Triple (j P) (j (turn P)) (j (turn (turn P)))

lemma Wide.iso (e : A ≅ B) {w : A.Lie} (h : Wide w) : Wide (e.hom.lie w) := by
  obtain ⟨P,Q,t,c,j⟩ := h
  refine ⟨e.hom.app _ P,e.hom.app _ Q,t.image _,?_,fun F _ i => ?_⟩
  · rw [← e.hom.naturality,← e.hom.naturality,c]
  unfold turn
  simp only [← e.hom.naturality]
  exact ⟨(map_ne_zero_iff (GS.isoPt e _) (GS.isoPt e _).injective).mpr (j F i).1,
    (triple_equiv (GS.isoPt e _) ..).mpr (j F i).2⟩

variable {N : GS (PadicInt p)}
local notation "ι" => algebraMap ℤ_[p] ℚ_[p]

private lemma incl_triangle : (incl p).comp C = (const p).comp ι :=
  RingHom.ext incl_C

private def reach : N.pt C → (N.bc ι).pt (const p) :=
  N.map (incl p) (f := C) (g := (const p).comp ι) incl_triangle

lemma map_bc {V W : Type} [CommRing V] [CommRing W]
    (b : R →+* S) {f : S →+* V} {g : S →+* W} (i : V →+* W) (h : i.comp f = g)
    (P : (G.bc b).pt f) :
    (G.bc b).map i h P = G.map (g := g.comp b) i (by subst g; rfl) P := by rfl

private lemma turn_reach (P : N.pt C) :
    turn (reach P) = reach (shift N P) := by
  unfold turn reach shift
  rw [map_bc]
  rw [N.map_map,N.map_map]
  exact N.map_apply_congr _ (RingHom.ext τ_incl)

lemma wide [N.IsSmooth] (v : N.Lie) (hv : N.lieBaseChange (residue _) v ≠ 0) :
    Wide (N.lieBaseChange ι v) := by
  obtain ⟨P,h⟩ := exists_tangent v
  refine ⟨reach P,_,h.bc _,?_,fun F _ i => ?_⟩
  · unfold reach
    rw [map_bc,map_bc,N.map_map,N.map_map]
    exact N.map_apply_congr _ (RingHom.ext val_incl)
  · have ne : (i.comp (incl p)) X ≠ 0 := (unit_incl_X.map i).ne_zero
    rw [turn_reach,turn_reach]
    unfold reach
    simp only [map_bc,N.map_map]
    exact ⟨h.ne_zero hv _ ne _,h.triple hv _ ne _⟩

end Arc

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Comparator.Elliptic
