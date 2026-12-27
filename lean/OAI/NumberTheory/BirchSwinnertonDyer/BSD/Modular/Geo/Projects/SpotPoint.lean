module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Geo.Base
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Geo.Silent
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Geo.VertexLift.VertexLift

/-!
# Spot points
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Geo

open ProbeField

namespace Projects

variable {q : Nat.Primes} {L : Type} [CommRing L] [Algebra ℂ L]
  {s : L} {p : Projects s} {i j : Spot q}

/-- The rational structure map. -/
def base (p : Projects s) : RatFunc ℂ →ₐ[ℂ] L := p.2.choose

lemma base_X (p : Projects s) : p.base RatFunc.X = s := p.2.choose_spec.1

lemma base_finite (p : Projects s) : p.base.toRingHom.Finite := p.2.choose_spec.2

/-- Points over the boundary embedding of a spot. -/
structure Point (_p : Projects s) (i : Spot q) where
  hom : L →ₐ[ℂ] ProbeField q
  value : hom s = i.edgeBase

namespace Point

instance : FunLike (p.Point i) L (ProbeField q) where
  coe P := P.hom
  coe_injective := by
    rintro ⟨f,_⟩ ⟨g,_⟩ h
    obtain rfl : f = g := DFunLike.coe_injective h
    rfl

@[ext] lemma ext {P Q : p.Point i} (e : ∀ a, P a = Q a) : P = Q := DFunLike.ext _ _ e

instance : AlgHomClass (p.Point i) ℂ L (ProbeField q) where
  map_add P := map_add P.hom
  map_mul P := map_mul P.hom
  map_zero P := map_zero P.hom
  map_one P := map_one P.hom
  commutes P := P.hom.commutes

variable (P : p.Point i)

lemma at_s : P s = i.edgeBase := P.value

lemma arch (a : ℂ) : P (algebraMap _ _ a) = algebraMap _ _ a := P.hom.commutes a

lemma rat (r : RatFunc ℂ) : P (p.base r) = i.rational r :=
  RF.ext (P.hom.comp p.base).toRingHom i.rational.toRingHom
    (fun c => ((P.hom.comp p.base).commutes c).trans (i.rational.commutes c).symm)
    (by change P (p.base _) = i.rational _; rw [p.base_X,P.at_s,i.rational_X]) _

instance : Finite (p.Point i) := by
  let := p.base.toRingHom.toAlgebra
  have : Module.Finite (RatFunc ℂ) L := p.base_finite
  let := i.rational.toRingHom.toAlgebra
  let g (P : p.Point i) : L →ₐ[RatFunc ℂ] ProbeField q :=
    { P.hom.toRingHom with commutes' := P.rat }
  exact Finite.of_injective g fun _ _ e => ext (fun x => (DFunLike.congr_fun e x : (g _) x = (g _) x))

instance : Fintype (p.Point i) := Fintype.ofFinite _

end Point

section Separate

variable (p : Projects s) (i : Spot q)

lemma prime (J : Ideal L) [J.IsPrime] :
    ∃ P : p.Point i, ∀ a, P a = 0 ↔ a ∈ J := by
  let := p.base.toRingHom.toAlgebra
  have : Module.Finite (RatFunc ℂ) L := p.base_finite
  let := i.rational.toRingHom.toAlgebra
  let j : L ⧸ J →ₐ[RatFunc ℂ] ProbeField q := IsAlgClosed.lift
  have ji : Function.Injective j := by
    have := p.artin
    let := (IsArtinianRing.isField_of_isDomain (L ⧸ J)).toField
    exact j.injective
  let f := j.comp (Ideal.Quotient.mkₐ _ J)
  have : IsScalarTower ℂ (RatFunc ℂ) L := IsScalarTower.of_algebraMap_eq
    fun a => (p.base.commutes a).symm
  have : IsScalarTower ℂ (RatFunc ℂ) (ProbeField q) := IsScalarTower.of_algebraMap_eq
    fun a => (i.rational.commutes a).symm
  refine ⟨⟨f.restrictScalars ℂ,?_⟩,fun a =>
    (map_eq_zero_iff j ji).trans Ideal.Quotient.eq_zero_iff_mem⟩
  change f s = _
  calc
    f s = f (p.base RatFunc.X) := congrArg f p.base_X.symm
    _ = _ := (f.commutes RatFunc.X).trans i.rational_X

lemma separate {x y : L} (h : ∀ P : p.Point i, P x = P y) : x = y := by
  have := p.1
  rw [← sub_eq_zero]
  apply IsReduced.eq_zero
  change x - y ∈ nilradical L
  rw [nilradical_eq_sInf,Ideal.mem_sInf]
  intro J (hJ : J.IsPrime)
  obtain ⟨P,hP⟩ := p.prime i J
  rw [← hP,map_sub,h,sub_self]

lemma unit_of_points {x : L} (h : ∀ P : p.Point i, P x ≠ 0) : IsUnit x := by
  by_contra hx
  obtain ⟨J,hJ,le⟩ := Ideal.exists_le_maximal _ (mt Ideal.span_singleton_eq_top.mp hx)
  obtain ⟨P,hP⟩ := p.prime i J
  exact h P ((hP _).mpr (le (Ideal.subset_span rfl)))

end Separate

/-! ### Point transport -/

variable {K K' : Subfield (ProbeField q)} {h g : Move q} {P Q S : p.Point i}

def Carries (h : Move q) (P : p.Point i) (T : p.Point j) : Prop :=
  ∀ a, h (P a) = T a

namespace Carries

variable {T : p.Point j}

lemma one : Carries 1 P P := fun _ => rfl

lemma symm (c : Carries h P T) : Carries h.symm T P :=
  fun a => h.symm_apply_eq.mpr (c a).symm

lemma inv (c : Carries h P T) : Carries h⁻¹ T P := c.symm

lemma mul {k : Spot q} {U : p.Point k} (d : Carries g T U) (c : Carries h P T) :
    Carries (g*h) P U :=
  fun a => (congrArg g (c a)).trans (d a)

lemma unique {T' : p.Point j} (c : Carries h P T) (d : Carries h P T') : T = T' :=
  Point.ext fun a => (c a).symm.trans (d a)

lemma arch (c : Carries h P T) (a : ℂ) : h (algebraMap _ _ a) = algebraMap _ _ a := by
  rw [← P.arch,c,T.arch,P.arch]

lemma edge (c : Carries h P T) : h i.edgeBase = j.edgeBase := by
  rw [← P.at_s,c,T.at_s]

lemma fixes (c : Carries h P Q) : Fixes (F q) h :=
  i.edge_line ▸ line.fixes c.arch c.edge

end Carries

section Equiv

variable (p) (arch : ∀ a : ℂ, h (algebraMap _ _ a) = algebraMap _ _ a)
  (edge : h i.edgeBase = j.edgeBase)

private def go (arch : ∀ a : ℂ, h (algebraMap _ _ a) = algebraMap _ _ a)
    (edge : h i.edgeBase = j.edgeBase) (P : p.Point i) : p.Point j where
  hom := AlgHom.comp { h.toRingHom with commutes' := arch } P.hom
  value := (congrArg h P.value).trans edge

@[no_expose]
def transport (arch : ∀ a : ℂ, h (algebraMap _ _ a) = algebraMap _ _ a)
    (edge : h i.edgeBase = j.edgeBase) : p.Point i ≃ p.Point j where
  toFun := p.go arch edge
  invFun := p.go (h := h.symm) (fun a => h.symm_apply_eq.mpr (arch a).symm)
    (h.symm_apply_eq.mpr edge.symm)
  left_inv _ := Point.ext fun _ => h.symm_apply_apply _
  right_inv _ := Point.ext fun _ => h.apply_symm_apply _

lemma transport_car (P) : Carries h P (p.transport arch edge P) := fun _ => rfl

variable (i)

/-- Permutation by an automorphism over F. -/
def perm (hh : Fixes (F q) h) : Equiv.Perm (p.Point i) :=
  p.transport (fun a => hh _ (archF q a)) (hh _ i.edge_mem)

lemma perm_car (hh : Fixes (F q) h) (P) : Carries h P (p.perm i hh P) :=
  p.transport_car _ _ P

def shift : p.Point (Spot.origin q) ≃ p.Point i :=
  p.transport i.shift_arch i.shift_origin

lemma shift_car (P) : Carries i.shift P (p.shift i P) := p.transport_car _ _ P

end Equiv

/-- Orbit relation. -/
def Link (K : Subfield (ProbeField q)) (P Q : p.Point i) : Prop :=
  ∃ h, Fixes K h ∧ Carries h P Q

/-- Same cluster (orbit over E). -/
abbrev Cluster (P Q : p.Point i) := Link (E q) P Q

/-- Same branch (orbit over B). -/
abbrev Branch (P Q : p.Point i) := Link (B q) P Q

namespace Link

lemma refl : Link K P P := ⟨1,Fixes.one,Carries.one⟩

lemma symm (l : Link K P Q) : Link K Q P :=
  let ⟨_,h,c⟩ := l; ⟨_,h.inv,c.inv⟩

lemma trans (l : Link K P Q) (m : Link K Q S) : Link K P S :=
  let ⟨_,h,c⟩ := l
  let ⟨_,g,d⟩ := m
  ⟨_,g.mul h,d.mul c⟩

lemma mono (l : Link K P Q) (le : K' ≤ K) : Link K' P Q :=
  let ⟨_,h,c⟩ := l
  ⟨_,h.mono le,c⟩

lemma cluster (l : Branch P Q) : Cluster P Q := l.mono EB

end Link

/-- Fixed by the stabilizer. In place of the compositum field K(P). -/
def Captured (K : Subfield (ProbeField q)) (P : p.Point i) (x : ProbeField q) : Prop :=
  ∀ h, Fixes K h → Carries h P P → h x = x

namespace Captured

variable {x y : ProbeField q}

lemma mono (c : Captured K P x) (le : K ≤ K') : Captured K' P x :=
  fun _ h => c _ (h.mono le)

lemma const (hx : x ∈ K) : Captured K P x :=
  fun _ h _ => h _ hx

lemma arch (x : ℂ) : Captured K P (algebraMap _ _ x) :=
  fun _ _ c => c.arch x

lemma pt (a : L) : Captured K P (P a) := fun _ _ c => c a

lemma mul (c : Captured K P x) (d : Captured K P y) : Captured K P (x*y) :=
  fun _ h g => by rw [map_mul,c _ h g,d _ h g]
lemma div (c : Captured K P x) (d : Captured K P y) : Captured K P (x/y) :=
  fun _ h g => by rw [map_div₀,c _ h g,d _ h g]
lemma sub (c : Captured K P x) (d : Captured K P y) : Captured K P (x-y) :=
  fun _ h g => by rw [map_sub,c _ h g,d _ h g]

lemma unique (c : Captured K P x)
    (hh : Fixes K h) (ch : Carries h P Q)
    (hg : Fixes K g) (cg : Carries g P Q) : h x = g x :=
  g.symm_apply_eq.mp (c _ (hg.inv.mul hh) (cg.inv.mul ch))

lemma finite (c : Captured K P x) (le : F q ≤ K) : (conjugates K x).Finite := by
  let T (Q : p.Point i) := {y | ∃ h, Fixes K h ∧ Carries h P Q ∧ h x = y}
  have ht (Q) : (T Q).Subsingleton := by
    rintro _ ⟨_,hh,ch,rfl⟩ _ ⟨_,hg,cg,rfl⟩
    exact c.unique hh ch hg cg
  apply (Set.finite_iUnion fun Q => (ht Q).finite).subset
  rintro _ ⟨h,hh,rfl⟩
  exact Set.mem_iUnion.mpr ⟨_,h,hh,p.perm_car i (hh.mono le) _,rfl⟩

lemma normB (c : Captured (B q) P x) (hh : Steady (B q) h) : ‖h x‖ = ‖x‖ :=
  hh.finite (rigidB q) (c.finite FB)

lemma normG (c : Captured (G q) P x) (hh : Steady (G q) h) : ‖h x‖ = ‖x‖ :=
  hh.finite (rigidG q) (c.finite FG)

lemma integral (c : Captured K P x) (le : F q ≤ K) (m : Modest K) :
    IsIntegral K x :=
  Ambient.integral m (c.finite le)

lemma map {T : p.Point j} (c : Captured K P x)
    (hh : Set.MapsTo h (K : Set _) (K' : Set _))
    (ch : Carries h P T) : Captured K' T (h x) :=
  fun _ g d => h.symm_apply_eq.mp (c _ (g.conjugate hh) ((ch.inv.mul d).mul ch))

end Captured

/-! ### Vertices -/

namespace Point

variable (P : p.Point i)

def vert : Widget q L :=
  letI := p.artin; Widget.of q P.hom

lemma vert_apply (x : L) : P.vert x = ‖P x‖ := rfl

lemma gauss (x : L) : P.vert.Gauss x ↔ Fresh q (P x) :=
  letI := p.artin; Widget.gauss_of _

lemma gauss_s : P.vert.Gauss s := by rw [gauss,P.at_s]; exact i.fresh

lemma integral (x : L) : IsIntegral (F q) (P x) :=
  (Captured.pt x).integral le_rfl (modestF q)

end Point

lemma Carries.vert {T : p.Point j} (c : Carries h P T)
    (hh : Steady (G q) h) : P.vert = T.vert :=
  Widget.ext fun a =>
    ((Captured.pt a).normG hh).symm.trans (congrArg norm (c a))

lemma Link.vertG (l : Link (G q) P Q) : P.vert = Q.vert :=
  let ⟨_,h,c⟩ := l; c.vert h.steady

lemma Link.vert (l : Branch P Q) : P.vert = Q.vert := (l.mono GB).vertG

variable (p : Projects s) {v : Widget q L}

lemma at_vertex (i : Spot q) (hv : v.Gauss s) : ∃ P : p.Point i, P.vert = v := by
  obtain ⟨j,hj,e⟩ := VertexLift.anchor p hv _ i.fresh
  let P : p.Point i := ⟨(j.restrictScalars ℂ).comp v.pt,e⟩
  exact ⟨P,Widget.ext fun a => (hj _).trans (v.norm_pt a)⟩

variable (q)
include p

lemma finite_vertices : {v : Widget q L | v.Gauss s}.Finite :=
  (Set.finite_range Point.vert).subset fun _ hv => p.at_vertex (Spot.origin q) hv

lemma unit_vertices {x : L} (hx : ∀ v : Widget q L, v.Gauss s → 0 < v x) : IsUnit x :=
  p.unit_of_points (Spot.origin q) fun P =>
    norm_pos_iff.mp (hx P.vert P.gauss_s)

end Projects
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Geo
