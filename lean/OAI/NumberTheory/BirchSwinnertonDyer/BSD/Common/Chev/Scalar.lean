module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Chev.Place
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Chev.Germ

/-!
# Value and residue at generic constants

Key elementary lemma in the proof of Chevalley (over algebraically closed k).
A regular function on some open in an integral variety base changed to L has the following
property for any k-place L ⇀ k. At generic constant points its values can be
written as a common factor (possibly zero) times units whose residues are given
by a nonzero rational function over k.

Here the open will always contain a point over the coefficient field.
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory AlgebraicGeometry Filter
open scoped TensorProduct

namespace BSD.Common.Chev

variable {k L : Type} [Field k] [Field L] [Algebra k L]
  {X : Sch k} [AlgebraicGeometry.IsIntegral X.scheme.left]

set_option backward.isDefEq.respectTransparency false

/-- Has rational leading coefficient. -/
def Lead (p : Pl k L k) (f : X.pts k → L) : Prop :=
  ∃ (m : L) (r : X.ff), ∀ᶠ x in gen X, ∃ a,
    f x = m * a ∧ p.rel a (ev r x) ∧ ev r x ≠ 0

namespace Lead

variable {p : Pl k L k} {f g : X.pts k → L}

lemma congr (h : Lead p f) (e : f =ᶠ[gen X] g) : Lead p g := by
  obtain ⟨m,r,h⟩ := h
  refine ⟨m,r,?_⟩
  filter_upwards [h,e] with x a b
  rw [← b]
  exact a

lemma const (m : L) : Lead p (fun _ : X.pts k ↦ m) := by
  refine ⟨m,1, Eventually.of_forall fun x ↦ ?_⟩
  rw [ev_one]
  exact ⟨_, (mul_one _).symm, p.one, one_ne_zero⟩

lemma div (hf : Lead p f) (hg : Lead p g) : Lead p (fun x ↦ f x / g x) := by
  obtain ⟨m,r,hf⟩ := hf
  obtain ⟨n,s,hg⟩ := hg
  refine ⟨m/n,r/s, ?_⟩
  filter_upwards [hf,hg,(tests _).div r s] with x a b e
  obtain ⟨a,e₁,h₁,n₁⟩ := a
  obtain ⟨b,e₂,h₂,n₂⟩ := b
  rw [e₁,e₂,e]
  exact ⟨a/b,mul_div_mul_comm ..,p.div h₁ h₂ n₂, div_ne_zero n₁ n₂⟩

lemma scalar (hf : Lead p f) : ∃ c, (∀ᶠ x in gen X, p.v (f x) = c) ∧
    (c ≤ 1 → ∃ r, ∀ᶠ x in gen X, p.rel (f x) (ev r x)) := by
  obtain ⟨m,r,h⟩ := hf
  refine ⟨p.v m, ?_, ?_⟩
  · filter_upwards [h]
    rintro x ⟨a,e,b,n⟩
    rw [e,map_mul,(p.unit b).mpr n,mul_one]
  · intro le
    obtain ⟨u,hu⟩ := p.le_iff.mp le
    refine ⟨algebraMap k _ u * r, ?_⟩
    filter_upwards [h,(tests _).mul (algebraMap k _ u) r]
    rintro x ⟨a,e,b,-⟩ E
    rw [e,E,ev_const]
    exact p.mul hu b

end Lead

variable (p : Pl k L k) {S : Type} [CommRing S] [Algebra k S]

/-- Base-change evaluation at an L-point. -/
def specEval (f : S →ₐ[k] L) : L ⊗[k] S →ₐ[L] L :=
  Algebra.TensorProduct.lift (.id ..) f (fun _ _ ↦ .all ..)

def constEval (f : S →ₐ[k] k) : L ⊗[k] S →ₐ[L] L :=
  specEval ((Algebra.ofId k L).comp f)

lemma tensor_leading {z : L ⊗[k] S} (hz : z ≠ 0) :
    ∃ m ≠ 0, ∃ s : S, s ≠ 0 ∧ ∀ f, p.rel (constEval f z / m) (f s) := by
  let B := Module.Free.chooseBasis k S
  let r := (B.baseChange L).repr z
  have e : ∑ i ∈ r.support, r i • B.baseChange L i = z := (B.baseChange L).linearCombination_repr z
  obtain ⟨i,hi,max⟩ := r.support.exists_max_image (fun j ↦ p.v (r j))
    (Finsupp.support_nonempty_iff.mpr (by simpa [r]))
  let m := r i
  have hm : m ≠ 0 := Finsupp.mem_support_iff.mp hi
  let d := fun j ↦ p.res (r j / m)
  have hd (j) (hj : j ∈ r.support) : p.rel (r j / m) (d j) := by
    apply p.rel_res
    have : 0 < p.v m := pos_iff_ne_zero.mpr (by simpa)
    rw [map_div₀,div_le_one₀ this]
    exact max j hj
  refine ⟨m,hm,∑ j ∈ r.support, d j • B j, ?_, ?_⟩
  · intro h
    have d0 := linearIndependent_iff'.mp B.linearIndependent _ d h i hi
    have h := hd i hi
    rw [div_self hm,d0] at h
    exact zero_ne_one (p.unique h p.one)
  · intro f
    nth_rw 1 [← e]
    rw [map_sum,map_sum,div_eq_mul_inv,Finset.sum_mul]
    apply p.sum
    intro j hj
    have h := p.mul (hd j hj) (p.const' (f (B j)))
    rw [map_smul,map_smul,smul_eq_mul,smul_eq_mul,mul_right_comm,_root_.Module.Basis.baseChange_apply]
    simpa [constEval,specEval,div_eq_mul_inv] using h

lemma lead_tensor (φ : X.pts k → (S →ₐ[k] k))
    (h : ∀ s : S, s ≠ 0 → ∃ f : X.ff, ∀ᶠ x in gen X, φ x s = ev f x ∧ φ x s ≠ 0)
    (z : L ⊗[k] S) :
    Lead p (fun x ↦ constEval (φ x) z) ∧
      (z ≠ 0 → ∀ᶠ x in gen X, constEval (φ x) z ≠ 0) := by
  obtain rfl | hz := eq_or_ne z 0
  · simpa using Lead.const (X := X) (p := p) 0
  obtain ⟨m,hm,s,hs,hr⟩ := tensor_leading p hz
  obtain ⟨f,hf⟩ := h s hs
  refine ⟨⟨m,f,?_⟩, fun _ ↦ ?_⟩
  · filter_upwards [hf] with x hx
    rw [← hx.1]
    exact ⟨_,(mul_div_cancel₀ _ hm).symm,hr _,hx.2⟩
  · filter_upwards [hf] with x hx
    exact (div_ne_zero_iff.mp (p.ne_zero (hr _) hx.2)).1

omit [AlgebraicGeometry.IsIntegral X.scheme.left] in
lemma Patch.local_frac (P : Patch X) (z : X.pts S) (φ : S →ₐ[k] k)
    (h : P.dom.contains (X.mapPts φ z)) :
    ∃ d ≠ 0, ∃ b c : S, ∀ ψ : S →ₐ[k] k,
      ψ d ≠ 0 → P.At (X.mapPts ψ z) (ψ b / ψ c) := by
  rw [P.dom.contains_iff, Sch.mapPts, Sch.probe_map] at h
  let q := spMap φ.toRingHom (IsLocalRing.closedPoint k)
  have hq : q ∈ (X.probe z) ⁻¹ᵁ P.dom.opens := h ⟨_,rfl⟩
  obtain ⟨_,⟨d,rfl⟩,hd,le⟩ := PrimeSpectrum.isTopologicalBasis_basic_opens.exists_subset_of_mem_open
    hq ((X.probe z) ⁻¹ᵁ P.dom.opens).isOpen
  change S at d
  have nd : d ≠ 0 := by
    rintro rfl
    exact hd q.asIdeal.zero_mem
  let T := Localization.Away d
  let i := IsScalarTower.toAlgHom k S T
  have hT : P.dom.contains (X.mapPts i z) := by
    rw [P.dom.contains_iff, Sch.mapPts, Sch.probe_map]
    rintro _ ⟨a,rfl⟩
    apply le (a := spMap i.toRingHom a)
    change algebraMap S T d ∉ a.asIdeal
    intro h
    exact a.isPrime.ne_top (a.asIdeal.eq_top_of_isUnit_mem h
      (IsLocalization.Away.algebraMap_isUnit d))
  obtain ⟨n,b,e⟩ := IsLocalization.Away.surj d (P.atPt _ hT)
  let c := d^n
  have eq : P.atPt _ hT * i c = i b := by rw [show c = d^n from rfl, map_pow]; exact e
  refine ⟨d,nd,b,c, fun ψ hψ ↦ ?_⟩
  have hu (u : Submonoid.powers d) : IsUnit (ψ u) := by
    obtain ⟨m,e⟩ := u.2
    rw [← e,map_pow]
    exact (isUnit_iff_ne_zero.mpr hψ).pow _
  let j : T →ₐ[k] k := IsLocalization.liftAlgHom hu
  have ji (s : S) : j (i s) = ψ s := IsLocalization.lift_eq hu s
  have hc : ψ c ≠ 0 := by dsimp only [c]; rw [map_pow]; exact pow_ne_zero _ hψ
  have ee : j (P.atPt _ hT) = ψ b / ψ c :=
    (eq_div_iff hc).mpr (by rw [← ji, ← map_mul, eq, ji])
  have H : P.At (X.mapPts j (X.mapPts i z)) (j (P.atPt _ hT)) :=
    (P.atPt_at hT).map _ j.comp_algebraMap
  rwa [X.mapPts_mapPts, show j.comp i = ψ from AlgHom.ext ji, ee] at H

abbrev bc (X : Sch k) (L : Type) [Field L] [Algebra k L] := X.bc (algebraMap k L)

omit [AlgebraicGeometry.IsIntegral X.scheme.left] in
lemma exists_tensor_pt (z : X.pts S) :
    ∃ t : (bc X L).pts (L ⊗[k] S),
      ∀ f : S →ₐ[k] L, (bc X L).mapPts (specEval f) t = X.mapPts f z := by
  let i : S →ₐ[k] L ⊗[k] S := Algebra.TensorProduct.includeRight
  have e := i.comp_algebraMap.trans (IsScalarTower.algebraMap_eq k L _)
  refine ⟨X.map _ e z, fun f ↦ ?_⟩
  let h := specEval f
  have eh : h.toRingHom.comp ((algebraMap L _).comp (algebraMap k L)) = algebraMap k L := by
    exact RingHom.ext fun c ↦ h.commutes (algebraMap k L c)
  change X.map _ eh (X.map _ e z) = _
  rw [X.map_map]
  exact X.map_congr (show h.toRingHom.comp i.toRingHom = f.toRingHom from RingHom.ext fun s ↦ by
    change h ((1 : L) ⊗ₜ s) = f s
    simp [h,specEval]) _

lemma exists_coeff [(gen X).NeBot] (y : X.pts L) :
    ∃ (S : Type) (_ : CommRing S) (_ : Algebra k S) (z : X.pts S)
      (f : S →ₐ[k] L) (φ : X.pts k → (S →ₐ[k] k)),
      X.mapPts f z = y ∧ (∀ᶠ x in gen X, X.mapPts (φ x) z = x) ∧
      (∀ s : S, s ≠ 0 → ∃ r : X.ff, ∀ᶠ x in gen X, φ x s = ev r x ∧ φ x s ≠ 0) := by
  classical
  obtain ⟨c,hc⟩ := X.exists_affChart_contains y
  let := c.a.toAlgebra
  let f : c.S →ₐ[k] L :=
    ⟨c.lift hc, DFunLike.congr_fun (c.lift_a hc)⟩
  have : Nontrivial c.S := f.toRingHom.domain_nontrivial
  let φ' (x : X.pts k) (hx : c.contains x) : c.S →ₐ[k] k :=
    ⟨c.lift hx, DFunLike.congr_fun (c.lift_a hx)⟩
  obtain ⟨a,ha⟩ := ((tests _).coord c).exists
  let φ (x : X.pts k) := if hx : c.contains x then φ' x hx else φ' a ha
  refine ⟨c.S, inferInstance, inferInstance, c.pt, f, φ, c.map_lift hc, ?_, ?_⟩
  · filter_upwards [(tests _).coord c] with x hx
    simp only [φ,_root_.dite_eq_left hx]
    exact c.map_lift hx
  · intro s hs
    refine ⟨c.toFF s, ?_⟩
    filter_upwards [(tests _).coord c, (tests _).nz (c.toFF_ne_zero hs)] with x hx h
    have : φ x s = ev (c.toFF s) x := by
      rw [ev_coord _ _ hx]
      simp only [φ,_root_.dite_eq_left hx,Sch.AffChart.coord]
      rfl
    exact ⟨this,this.symm ▸ h⟩

lemma Patch.exists_lead [(gen X).NeBot] (P : Patch (Chev.bc X L))
    {y : X.pts L} (hy : P.dom.contains (a := algebraMap L L) y) :
    ∃ g : X.pts k → L, Lead p g ∧
      ∀ᶠ x in gen X, P.At (a := algebraMap L L) (X.extend k L x) (g x) := by
  obtain ⟨S, _, _, z,f,φ,rfl,genφ,hφ⟩ := exists_coeff y
  obtain ⟨t,ht⟩ := exists_tensor_pt (L := L) z
  obtain ⟨d,hd,b,c,h⟩ := P.local_frac t (specEval f) (by rw [ht]; exact hy)
  have lead := lead_tensor p φ hφ
  refine ⟨_, (lead b).1.div (lead c).1, ?_⟩
  filter_upwards [genφ,(lead d).2 hd] with x hx nz
  have e := h (constEval (φ x)) nz
  unfold constEval at e
  rw [ht, ← X.mapPts_mapPts, hx] at e
  exact e

lemma density [IsAlgClosed k] [(gen X).NeBot] (U : (bc X L).OpenSub)
    {y : X.pts L} (hy : U.contains (a := algebraMap L L) y) :
    ∀ᶠ x in gen X, U.contains (a := algebraMap L L) (X.extend k L x) := by
  let P : Patch (bc X L) := {
    dom := U
    atPt _ _ := 0
    nat i _ _ _ := (map_zero i).symm }
  obtain ⟨_,_,h⟩ := P.exists_lead (Classical.ofNonempty : Pl k L k) hy
  exact h.mono fun _ hx ↦ hx.mem

variable {G H : GS k}

/-- Translation by a point over an extension field. -/
def shift (x : G.pts L) : bc G.space L ⟶ bc G.space L :=
  (G.bc _).translate x

lemma shift_app (x y : G.pts L) :
    (shift x).app (algebraMap L L) y = x + y :=
  (translate_app (G := G.bc (algebraMap k L)) x y).trans (add_comm (G := G.pts L) y x)

def Patch.move (P : Patch G.space) (x : G.pts L) : Patch (Chev.bc G.space L) :=
  (P.bc L).pull (shift x)

lemma Patch.move_at (P : Patch G.space) (x y : G.pts L) (s : L) :
    (P.move x).At (a := algebraMap L L) y s ↔ P.At (a := algebraMap k L) (x + y) s := by
  rw [move,pull_at,shift_app]
  rfl

variable [AlgebraicGeometry.IsIntegral G.space.scheme.left]

def translatePoints (x : G.pts L) (h : G.pts k) : G.pts L :=
  x + G.extend k L h

section
variable [IsAlgClosed k] [LocallyOfFiniteType G.space.scheme.hom]

lemma translatePoints_tests (x : G.pts L) :
    Tests (X := G.space) (a := algebraMap k L) (genG G) (translatePoints x) := by
  intro U hU
  obtain ⟨a,ha⟩ := (tests _ U hU).exists
  let V := (U.bc (algebraMap k L)).pull (shift x)
  have iff (y : G.pts L) : V.contains (a := algebraMap L L) y ↔
      U.contains (a := algebraMap k L) (x + y) := by
    change (U.bc (algebraMap k L)).contains ((shift x).app (algebraMap L L) y) ↔ _
    rw [shift_app]; rfl
  let y := -x + G.extend k L a
  have h : V.contains (a := algebraMap L L) y := by
    rw [iff, show x + y = G.extend k L a by simp [y]]
    exact U.contains_map ha _ _
  exact (density V h).mono fun _ ↦ (iff _).mp

lemma lead_translatePoints (x : G.pts L) (r : F G) :
    Lead p (X := G.space) (fun a ↦ evG r (translatePoints x a)) := by
  obtain ⟨P,h⟩ := exists_patch r
  obtain ⟨a,ha⟩ := ((translatePoints_tests x).atPatch h).exists
  obtain ⟨_,lead,e⟩ := (P.move x).exists_lead p
    (((P.move_at x (G.extend k L a) _).mpr ha).mem)
  exact lead.congr (e.mono fun _ hx ↦ (ev_eq h ((P.move_at _ _ _).mp hx)).symm)

end

variable [AlgebraicGeometry.IsIntegral H.space.scheme.left]

lemma lead_τ [(gen H.space).NeBot] (p : Pl k (F G) k)
    (i : H ⟶ G) (r d : F G) :
    Lead p (X := H.space) (fun h ↦ τ (i.onPts k h) r - d) := by
  obtain ⟨P,e⟩ := exists_patch r
  let Q := (P.move (eta G)).pull (i.space.bc (algebraMap k (F G)))
  let D := Q.sub (Patch.const _ d)
  have hD (h : H.pts k) :
      D.At (a := algebraMap (F G) (F G)) (H.extend k (F G) h) (τ (i.onPts k h) r - d) := by
    apply Patch.At.sub (P := Q)
    · unfold Q
      rw [Patch.pull_at]
      have hi : (i.space.bc (algebraMap k (F G))).app (algebraMap (F G) (F G)) (H.extend k _ h) =
          G.extend k _ (i.onPts k h) := i.naturality _ _ h
      rw [hi, Patch.move_at, ← eta_τ]
      exact e.eta_map (τ (i.onPts k h))
    · exact Patch.const_at _ _
  obtain ⟨_,lead,E⟩ := D.exists_lead p (hD 0).mem
  exact lead.congr (E.mono fun h e ↦ e.unique (hD h))

end BSD.Common.Chev

end OAI.NumberTheory.BirchSwinnertonDyer
