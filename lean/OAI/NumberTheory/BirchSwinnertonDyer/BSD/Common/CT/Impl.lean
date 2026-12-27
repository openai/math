module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.CT.Koszul
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.LineBundle.Section.ZeroLocus
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.LineBundle.Ample

/-!
# Choosing the decorations; assembly

Use projective coordinates sᵢ. Decoration: a matrix b of scalars,
trace 1, satisfying incidence equations. Locally some diagonal entry
is a unit; the corresponding column recovers the coordinates up to
unit, determining the point. Thus by properness we can express
existence of such a point as a closed condition in the affine space
of matrices; likewise for any nonempty tuple. This gives our noetherian affine
Čech nerve. For fullness (every test point admits a decoration),
build the matrix with partner sections.

`translate_impl`: combine Surface and Koszul.
-/

@[expose] public noncomputable section

set_option autoImplicit false

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.CT

open CategoryTheory

namespace Projection

open AlgebraicGeometry

variable {R S T : Type} [CommRing R] [CommRing S] [CommRing T] {X : Sch R}

theorem subterminal (X : Sch R) [IsProper X.scheme.hom]
    (h : ∀ {S : Type} [CommRing S] (f : R →+* S) (x y : X.pt f), x = y) :
    ∃ I : Ideal R, ∀ {S : Type} [CommRing S] (f : R →+* S),
      Nonempty (X.pt f) ↔ I ≤ RingHom.ker f := by
  let u := discard X
  have cl : IsClosedImmersion u.scheme.left := by
    rw [IsClosedImmersion.iff_isProper_and_mono, Sch.mono_scheme_iff, Sch.mono_iff_app]
    have : IsProper (u.scheme.left ≫ (Sch.trivial R).scheme.hom) := by
      rw [Over.w]; infer_instance
    have : IsIso (Sch.trivial R).scheme.hom := Sch.trivial_isIso
    exact ⟨IsProper.of_comp _ (Sch.trivial R).scheme.hom,fun f x y _ => h f x y⟩
  obtain ⟨I,a⟩ := u.exists_ideal (f := RingHom.id R) .unit
  refine ⟨I,fun f => ?_⟩
  rw [← a f f.comp_id]
  exact ⟨fun ⟨x⟩ => ⟨x,rfl⟩, fun ⟨x,_⟩ => ⟨x⟩⟩

abbrev Eqn (X : Sch R) := Σ L : LineBundle X, L.Section

/-- On a proper scheme, the existence of simultaneous solutions to
finitely many line equations, provided solutions are unique,
is a closed condition on the test ring. -/
theorem eliminate {I : Type} (p : Finset I) [IsProper X.scheme.hom]
    (s : I → Eqn X)
    (h : ∀ {S : Type} [CommRing S] (f : R →+* S) (x y : X.pt f),
      (∀ i ∈ p, (s i).2.app x = 0) → (∀ i ∈ p, (s i).2.app y = 0) → x = y) :
    ∃ J : Ideal R, ∀ {S : Type} [CommRing S] (f : R →+* S),
      (∃ x : X.pt f, ∀ i ∈ p, (s i).2.app x = 0) ↔ J ≤ RingHom.ker f := by
  classical
  induction p using Finset.induction_on generalizing X with
  | empty =>
    simp only [Finset.notMem_empty, IsEmpty.forall_iff, implies_true, forall_const] at *
    simpa using subterminal X h
  | @insert i p _ ih =>
    let Y := (s i).2.zeroLocus
    let u := (s i).2.zeroι
    let t : I → Eqn Y := fun j => ⟨_,(s j).2.pull u⟩
    have : IsProper Y.scheme.hom := by
      rw [← Over.w u.scheme]
      infer_instance
    simp only [Finset.forall_mem_insert] at *
    obtain ⟨J,a⟩ := ih t (fun f x y hx hy =>
      Subtype.ext (h f _ _ ⟨x.property,hx⟩ ⟨y.property,hy⟩))
    refine ⟨J,fun f => ?_⟩
    rw [← a f]
    exact ⟨fun ⟨x,e,hx⟩ => ⟨⟨x,e⟩,hx⟩,
      fun ⟨x,hx⟩ => ⟨_,x.property,hx⟩⟩

variable {I : Type} [Fintype I] {L : LineBundle X}
    (s : I → L.Section) {f : R →+* S} {g : R →+* T}

/-- Auxiliary matrices normalized to trace 1 and satisfying
the incidence equations. -/
def Fits (x : X.pt f) (b : I × I → S) : Prop :=
  (∑ j, b (j,j)) = 1 ∧
  ∀ i j, b (j,j) • (s i).app x = b (i,j) • (s j).app x

variable {s}

theorem Fits.map {x : X.pt f} {b} (hx : Fits s x b)
    (i : S →+* T) (w : i.comp f = g) {y : X.pt g} (e : X.map i w x = y) :
    Fits s y (i ∘ b) := by
  constructor
  · simpa using congrArg i hx.1
  · intro j k
    simpa [LineBundle.Section.naturality] using congrArg (L.map i w e) (hx.2 j k)

@[instance_reducible]
def badge (s : I → L.Section) : Decor X where
  obj x := {b // Fits s x b}
  map i w e b := ⟨_, b.property.map i w e⟩
  map_id _ _ := rfl
  map_map _ _ _ _ _ _ _ := rfl

theorem full (h : L.Generated s) : (badge s).Full := by
  intro S _ f x
  obtain ⟨d,t⟩ := Line.partner _ (h x)
  exact ⟨⟨fun ij => d ij.2 ((s ij.1).app x), t,
    fun i j => Line.switch _ _ _⟩⟩

/-- Locally a fitting matrix fixes a whole coordinate column. -/
theorem unique_local (h : L.Separates s) [IsLocalRing S]
    {x y : X.pt f} {b} (hx : Fits s x b) (hy : Fits s y b) : x = y := by
  have some : ∃ j, IsUnit (b (j,j)) := by
    by_contra! k
    have : 1 ∈ IsLocalRing.maximalIdeal S := by
      rw [← hx.1]; exact Ideal.sum_mem _ (fun j _ => k j)
    exact this isUnit_one
  obtain ⟨j,hj⟩ := some
  obtain ⟨r,hr⟩ := hj.exists_left_inv
  have coord (z : X.pt f) (hz : Fits s z b) :
      ∃ e : (L.fiber z).Frame, ∀ i, r * b (i,j) = e.coord ((s i).app z) := by
    have eq (i) : (r * b (i,j)) • (s j).app z = (s i).app z := by
      rw [mul_smul, ← hz.2 i j, ← mul_smul, hr, one_smul]
    have top : ⊤ ≤ Submodule.span S {(s j).app z} := by
      rw [← h.generated z, Submodule.span_le]
      rintro _ ⟨i,rfl⟩
      exact Submodule.mem_span_singleton.mpr ⟨_,eq i⟩
    let e : (L.fiber z).Frame :=
      ⟨_,fun _ => Submodule.mem_span_singleton.mp (top trivial)⟩
    exact ⟨e,fun i => (e.eq_coord_iff ..).mpr (eq i)⟩
  obtain ⟨u,hu⟩ := coord x hx
  obtain ⟨v,hv⟩ := coord y hy
  exact h.separate ⟨x,u⟩ ⟨y,v⟩ fun i => (hu i).symm.trans (hv i)

theorem unique (h : L.Separates s)
    {x y : X.pt f} {b} (hx : Fits s x b) (hy : Fits s y b) : x = y :=
  Sch.pt_ext_local fun i => unique_local h (hx.map i rfl rfl) (hy.map i rfl rfl)

variable (s)

def eqn (f : R →+* S) (b : I × I → S) : Option (I × I) → Eqn (X.bc f)
  | none => ⟨1, ((∑ i, b (i,i)) - 1) • LineBundle.Section.one⟩
  | some (i,j) => ⟨L.bc f, b (j,j) • (s i).bc f - b (i,j) • (s j).bc f⟩

theorem fits_iff (b : I × I → S) (u : S →+* T) (x : (X.bc f).pt u) :
    Fits s (f := u.comp f) x (u ∘ b) ↔ ∀ c, (eqn s f b c).2.app x = 0 := by
  have trace : (∑ j, u (b (j,j))) = 1 ↔ (eqn s f b none).2.app x = 0 := by
    change _ ↔ u ((∑ i, b (i,i)) - 1) * 1 = 0
    simp [sub_eq_zero]
  exact ⟨fun h => fun
    | none => trace.mp h.1
    | some (i,j) => sub_eq_zero.mpr (h.2 i j),
    fun h => ⟨trace.mpr (h _),fun i j => sub_eq_zero.mp (h (some (i,j)))⟩⟩

variable {s} [IsProper X.scheme.hom]

theorem closed (h : L.Separates s) (f : R →+* S)
    (n : ℕ) (b : Fin (n+1) → I × I → S) :
    ∃ J : Ideal S, ∀ {T : Type} [CommRing T] {g : R →+* T}
      (u : S →+* T) (_ : u.comp f = g),
      (∃ x : X.pt g, ∀ k, Fits s x (u ∘ b k)) ↔ J ≤ RingHom.ker u := by
  have : IsProper (X.bc f).scheme.hom := MorphismProperty.of_isPullback
    (X.isPullback_bc f) (by infer_instance)
  let p (c : Fin (n+1) × Option (I × I)) := eqn s f (b c.1) c.2
  obtain ⟨J,H⟩ := eliminate Finset.univ p (fun u x y hx hy =>
    unique h
      ((fits_iff s (b 0) u x).mpr (fun c => hx (0,c) (Finset.mem_univ _)))
      ((fits_iff s (b 0) u y).mpr (fun c => hy (0,c) (Finset.mem_univ _))))
  refine ⟨J,fun u e => ?_⟩
  cases e
  rw [← H u]
  refine exists_congr fun x => ?_
  simp_rw [fits_iff s]
  simp [p]

/-- Use the closed condition for the generic matrix tuple. -/
theorem noeth [IsNoetherianRing R] (h : L.Separates s) :
    (badge s).Noeth := by
  refine ⟨full h.generated,fun n => ?_⟩
  let A := MvPolynomial (Fin (n+1) × I × I) R
  let f : R →+* A := MvPolynomial.C
  let b k ij : A := MvPolynomial.X (k,ij)
  obtain ⟨J,H⟩ := closed h f n b
  let q := Ideal.Quotient.mk J
  obtain ⟨x,hx⟩ := (H q rfl).mpr (fun _ hx => Ideal.Quotient.eq_zero_iff_mem.mpr hx)
  let D := (badge s).tuple (n+1)
  let d : D.obj x := fun k => ⟨_,hx k⟩
  refine ⟨_,_,(q.comp f).toAlgebra,x,d,inferInstance,?_⟩
  change D.Universal x d
  intro T _ g y e
  let u := MvPolynomial.eval₂Hom g (fun i : Fin (n+1) × I × I => (e i.1).val i.2)
  have uf : u.comp f = g := RingHom.ext (MvPolynomial.eval₂Hom_C _ _)
  have ub (k) : u ∘ b k = (e k).val := funext fun _ => MvPolynomial.eval₂Hom_X' ..
  have hy k : Fits s y (u ∘ b k) := (ub k).symm ▸ (e k).property
  have ker := (H u uf).mp ⟨y,hy⟩
  let i := Ideal.Quotient.lift J u (fun _ hk => ker hk)
  have w : i.comp (q.comp f) = g := uf
  have pt : X.map i w x = y := unique h ((hx 0).map i w rfl) (hy 0)
  refine ⟨i,⟨w,pt,funext fun k => Subtype.ext (ub k)⟩,?_⟩
  intro j hj
  apply (RingHom.cancel_right (show Function.Surjective q from Ideal.Quotient.mk_surjective)).mp
  refine MvPolynomial.ringHom_ext (fun r => DFunLike.congr_fun (hj.base.trans w.symm) r) ?_
  rintro ⟨k,l⟩
  exact (congrArg (fun z : D.obj y => (z k).val l) hj.dec).trans (congrFun (ub k) l).symm

end Projection

open GS.Var

theorem translate_impl
    {K : Type} [Field K] (A : AV K) (M L : LineBundle A.space)
    (very : L.IsVeryAmpleClosed)
    (pos : ∃ N : ℕ, Nontrivial (M * L^N).Section)
    (absurdity : ∀ (n : ℕ), 0 < n → ∀ {F : Type} [Field F] (i : K →+* F),
      let G := A.toGS.bc i
      ∀ y : G.Var (Sch.trivial F),
        let π : G.space ⟶ Sch.trivial F := ⟨fun _ _ => .unit, fun _ _ _ => rfl⟩
        let N := (M * (L^n)⁻¹).bc i *
          ((L^n).bc i).pull (gen G - precomp π y).mor
        G.Primitive N.cl ∧ Subsingleton N.Section) :
    False := by
  obtain ⟨N,hn⟩ := pos
  obtain ⟨d,s,_,hs⟩ := id very
  let D := Projection.badge s
  have hp : D.Noeth := Projection.noeth hs.separates

  have ac (n : ℕ) (n0 : 0 < n) : Acyclic (M * (L^n)⁻¹) D := by
    obtain ⟨_,t,_,ht⟩ := very.pow n n0
    exact Surface.vanish _ (L^n) hp t ht.generated (fun i y => absurdity n n0 i y)

  let P := L^(N+1)
  let Q : ℕ → LineBundle A.space
    | 0 => M * L^N
    | j+1 => M * (L^(1 + j*(N+1)))⁻¹
  have eq (j) : (Q (j+1) * P).cl = (Q j).cl := by
    cases j with
    | zero => simp [Q,P,add_smul]; abel
    | succ j => simp [Q,P,add_mul, add_smul]; abel
  obtain ⟨_,u,_,hu⟩ := very.pow (N+1) (by omega)
  have z := koszul Q P u hu.generated (fun j => (LineBundle.cl_eq.mp (eq j)).some)
    D hp.probe (fun j => ac _ (by omega))
  exact (not_subsingleton (M * L^N).Section) z

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.CT
