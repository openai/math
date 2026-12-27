module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.Contact.Open
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.LineBundle.ZCocycle
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.RationalSection
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.CurveAPI

/-!
# The origin line on the smooth cubic and its frames

We encode `O([0])` by two frames: σ on the affine chart (the standard
section) and κ near zero, with σ = t κ. These data exist by gluing on
the two opens. To relate with polarizations we also recover the global
section (on integral total space); its zero locus is exactly zero, even
on nonreduced local probes. This quickly gives degree one in the elliptic
case via the arc definition of order.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.Contact

open BSD.Common Cubic CategoryTheory AlgebraicGeometry

variable {R S T K : Type} [CommRing R] [CommRing S] [CommRing T] [Field K]
variable {W : WeierstrassCurve R} {a : R →+* S} {b : R →+* T} {k : R →+* K}

/-- An equation cutting out the origin. It's convenient to test on local probes. -/
def OriginEq {G : GS R} {L : LineBundle G.space} (s : L.Section) : Prop :=
  ∀ {S : Type} [CommRing S] [IsLocalRing S] {a : R →+* S} (p : G.pt a), s.app p = 0 ↔ p = 0

structure OriginLine (W : WeierstrassCurve R) where
  L : LineBundle (sm W).space
  σ {S : Type} [CommRing S] {a : R →+* S} {p : (sm W).pt a} : Aff p → (L.fiber p).Frame
  κ {S : Type} [CommRing S] {a : R →+* S} {p : (sm W).pt a} : Near p → (L.fiber p).Frame
  map_σ {S T : Type} [CommRing S] [CommRing T] {a : R →+* S} {b : R →+* T}
    {p : (sm W).pt a} {q : (sm W).pt b} (i : S →+* T) (e : i.comp a = b)
    (h : (sm W).map i e p = q) (hp : Aff p) (hq : Aff q) :
    (L.map i e h).frame (σ hp) = σ hq
  map_κ {S T : Type} [CommRing S] [CommRing T] {a : R →+* S} {b : R →+* T}
    {p : (sm W).pt a} {q : (sm W).pt b} (i : S →+* T) (e : i.comp a = b)
    (h : (sm W).map i e p = q) (hp : Near p) (hq : Near q) :
    (L.map i e h).frame (κ hp) = κ hq
  ratio {S : Type} [CommRing S] {a : R →+* S} {p : (sm W).pt a} (hp : Aff p) (k : Near p) :
    (σ hp).ratio (κ k) = (k.unit hp).unit

namespace OriginLine

open LineBundle

def opens (W : WeierstrassCurve R) : Bool → (sm W).space.OpenSub
  | false => affOpen W
  | true => nearOpen W

def trans {p : (sm W).space.Arg} {u v} :
    Has (opens W) p u → Has (opens W) p v → pˣ :=
  match u, v with
  | false, false | true, true => fun _ _ => 1
  | false, true => fun a k => (Near.unit k a).unit
  | true, false => fun k a => (Near.unit k a).unit⁻¹

def cocycle (W : WeierstrassCurve R) : ZCocycle (opens W) where
  g := trans
  naturality := by
    intro p q h i j a k
    have aux (hp : Near (W := W) (a := p.S.ι) p.x) :
        h.φ (t (W := W) (a := p.S.ι) p.x) = t (W := W) (a := q.S.ι) q.x :=
      (hp.map_t _ h.base.w).trans (congrArg _ h.comm)
    cases i <;> cases j <;> simp [trans]
    · exact Units.ext (aux k).symm
    · exact Units.ext (aux a).symm
  cocycle := by
    intro p i j k a b c
    cases i <;> cases j <;> cases k <;> simp [trans]

lemma cover (x : (sm W).space.scheme.left) : ∃ i, x ∈ (opens W i).opens := by
  obtain ⟨K,_,k,p,rfl⟩ := Sch.exists_support_field x
  change (sm W).pt k at p
  by_cases hp : p = 0
  · subst p
    exact ⟨true, ((opens W true).contains_local _).mp near_zero⟩
  · exact ⟨false, ((opens W false).contains_local _).mp (aff_iff.mpr hp)⟩

lemma nonempty (W : WeierstrassCurve R) : Nonempty (OriginLine W) := by
  obtain ⟨L,⟨c⟩⟩ := (cocycle W).effective cover
  exact ⟨{
    L := L
    σ {_} _ {_ p} := c.frame (p := .of p) (i := false)
    κ {_} _ {_ p} := c.frame (p := .of p) (i := true)
    map_σ {_ _} _ _ {_ _ p q} i e h hp _ :=
      c.naturality (p := .of p) (q := .of q) ⟨⟨i,e⟩,h⟩ (i := false) hp
    map_κ {_ _} _ _ {_ _ p q} i e h hp _ :=
      c.naturality (p := .of p) (q := .of q) ⟨⟨i,e⟩,h⟩ (i := true) hp
    ratio {_} _ {_ p} := c.ratio (p := .of p) (i := false) (j := true)
  }⟩

variable (O : OriginLine W) {p : (sm W).pt a} {q : (sm W).pt b}

lemma overlap (h : Aff p) (k : Near p) :
    (O.σ h).val = t p • (O.κ k).val := by
  rw [← (O.σ h).ratio_smul (O.κ k), O.ratio]
  rfl

def Rel {p : (sm W).pt a} (x : O.L.fiber p) : Prop :=
  (∃ h : Aff p, x = (O.σ h).val) ∨ (∃ k : Near p, x = t p • (O.κ k).val)

lemma rel_local [IsLocalRing S] (p : (sm W).pt a) : ∃ x : O.L.fiber p, O.Rel x := by
  obtain ⟨i,h⟩ := cover ((sm W).space.support p)
  rw [← Sch.OpenSub.contains_local] at h
  cases i
  · exact ⟨_, .inl ⟨h,rfl⟩⟩
  · exact ⟨_, .inr ⟨h,rfl⟩⟩

variable {O} {x y : O.L.fiber p}

lemma Rel.unique (hx : O.Rel x) (hy : O.Rel y) : x = y := by
  rcases hx with ⟨h,rfl⟩ | ⟨h,rfl⟩ <;> rcases hy with ⟨k,rfl⟩ | ⟨k,rfl⟩
  · rfl
  · exact O.overlap ..
  · exact (O.overlap ..).symm
  · rfl

lemma Rel.map (hx : O.Rel x) (i : S →+* T) (e : i.comp a = b)
    (h : (sm W).map i e p = q) : O.Rel (O.L.map i e h x) := by
  subst q
  rcases hx with ⟨k,rfl⟩ | ⟨k,rfl⟩
  · refine .inl ⟨k.map i e,?_⟩
    rw [← O.map_σ i e rfl k]
    rfl
  · refine .inr ⟨k.map i e,?_⟩
    rw [LineMod.Trans.map_smul, k.map_t i e, ← O.map_κ i e rfl k]
    rfl

lemma Rel.zero_iff [Nontrivial S] (hx : O.Rel x) : x = 0 ↔ p = 0 := by
  rcases hx with ⟨k,rfl⟩ | ⟨k,rfl⟩
  · rw [← (O.σ k).coord.injective.eq_iff, (O.σ k).coord_val, map_zero]
    exact iff_of_false one_ne_zero k.ne
  · rw [← (O.κ k).coord.injective.eq_iff, map_smul, (O.κ k).coord_val, map_zero,
        smul_eq_mul, mul_one, k.t_zero_iff]

/-- The canonical global section, by regularity at each stalk. -/
theorem exists_section [IsDomain R] [IsNoetherianRing R] (O : OriginLine W) :
    ∃ s : O.L.Section, OriginEq s ∧
      ∀ {S} [CommRing S] [IsLocalRing S] {a : R →+* S} (p : (sm W).pt a), O.Rel (s.app p) := by
  let X := (sm W).space
  have : AlgebraicGeometry.IsIntegral (sm W).space.scheme.left :=
    inferInstanceAs (AlgebraicGeometry.IsIntegral (smSpace W).scheme.left)
  obtain ⟨v,h⟩ := O.rel_local X.eta
  have eq (z) (w : O.L.fiber (X.localPt z)) (k : O.Rel w) :
      O.L.germFF z w = v := Rel.unique (k.map _ _ (X.map_stalkFF z)) h
  obtain ⟨s,rfl⟩ := exists_section_iff.mpr fun z =>
    (O.rel_local (X.localPt z)).elim fun w k => ⟨w,eq z w k⟩
  have stalk (z) : O.Rel (s.app (X.localPt z)) := by
    obtain ⟨w,k⟩ := O.rel_local (X.localPt z)
    rwa [O.L.germFF_injective z ((s.germFF_app z).trans (eq z w k).symm)]
  have local' {S} [CommRing S] [IsLocalRing S] {a : R →+* S} (p : (sm W).pt a) :
      O.Rel (s.app p) := by
    obtain ⟨i,e,m,_⟩ := Sch.exists_map_localPt_of_eq (X := X) (x := p) rfl
    rw [← s.naturality i e m]
    exact (stalk _).map i e m
  exact ⟨s, fun p => (local' p).zero_iff, local'⟩

end OriginLine

namespace OriginEq

section

variable {G H : GS R} {L : LineBundle G.space} {s : L.Section}

lemma bc (h : OriginEq s) (i : R →+* S) :
    OriginEq (G := G.bc i) (s.bc i) :=
  fun p => h p

lemma pull (h : OriginEq s) (i : H ⟶ G) [IsIso i] :
    OriginEq (s.pull i.space) := by
  intro S _ _ a p
  refine (h (i.app _ p)).trans ?_
  rw [← map_zero (i.app a)]
  exact ((GS.isIso_iff_app i).mp inferInstance a).injective.eq_iff

end

open LineBundle
open scoped PowerSeries

variable {G : GS K} [G.space.IsCurve] {L : LineBundle G.space} {s : L.Section}

lemma order (h : OriginEq s) : s.order (0 : G.pts K) = 1 := by
  refine le_antisymm ?_ (Section.one_le_order_iff.mpr ((h _).mpr rfl))
  obtain ⟨p⟩ := Sch.param_nonempty (X := G.space) (0 : G.pts K)
  let f : (L.fiber p.arc).Frame := Classical.ofNonempty
  apply (s.order_le p.arc p.center f).trans
  by_contra! bad
  let I := Ideal.span {(PowerSeries.X : K⟦X⟧)^2}
  have nt : I ≠ ⊤ := by
    intro e
    simpa using (Ideal.span_singleton_eq_top.mp e).map PowerSeries.constantCoeff
  let i := Ideal.Quotient.mk I
  have : Nontrivial (K⟦X⟧ ⧸ I) := Ideal.Quotient.nontrivial_iff.mpr nt
  have := IsLocalRing.of_surjective' i Ideal.Quotient.mk_surjective
  have van : i (L.taylor p.arc f s) = 0 := by
    rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton, PowerSeries.X_pow_dvd_iff]
    intro m hm
    exact PowerSeries.coeff_of_lt_order m
      (lt_of_le_of_lt (by exact_mod_cast (show m ≤ 1 by omega)) bad)
  apply p.nondeg
  let a := i.comp (algebraMap K K⟦X⟧)
  change G.map (g := a) i rfl p.arc = G.map (g := a) i rfl (G.extend K _ 0)
  rw [map_zero, map_zero, ← h]
  let u := L.map (g := a) (x := p.arc) i rfl rfl
  apply (u.frame f).coord.injective
  rw [map_zero]
  erw [← s.naturality (x := p.arc) i rfl rfl]
  exact (u.coord f _).symm.trans van

lemma ne_zero (h : OriginEq s) : s ≠ 0 := by
  rintro rfl
  simpa using h.order

lemma degree_closed [IsAlgClosed K] (h : OriginEq s) : L.degree = 1 := by
  classical
  let z : G.space.pts K := (0 : G.pts K)
  have ez : s.zeros = Finsupp.single z 1 := by
    ext p
    rw [← Nat.cast_inj (R := ℕ∞), ← s.order_eq_zeros h.ne_zero]
    by_cases hp : p = z
    · rw [hp,Finsupp.single_eq_same,Nat.cast_one]; exact h.order
    · rw [Finsupp.single_eq_of_ne hp, Nat.cast_zero, Section.order_eq_zero]
      exact fun e => hp ((h _).mp e)
  simp [s.degree_eq_zeroCount h.ne_zero, Section.zeroCount, ez]

lemma degree (h : OriginEq s) : L.degree = 1 := by
  let i := algebraMap K (AlgebraicClosure K)
  have : (G.bc i).space.IsCurve := inferInstanceAs (G.space.bc i).IsCurve
  exact (L.degree_bc i).symm.trans (degree_closed (G := G.bc i) (h.bc i))

end OriginEq

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.Contact
