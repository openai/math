module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Joint
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Sch.Immersion
public import Mathlib.RingTheory.PowerSeries.Inverse

/-!
# Coordinates at zero and quadratic relation
-/

@[expose] public noncomputable section

set_option autoImplicit false

namespace OAI.NumberTheory.BirchSwinnertonDyer

open AlgebraicGeometry CategoryTheory Filter BSD.Common

namespace BSD.P4.Slicing

open Sch

variable {R A B : Type} [CommRing R] [CommRing A] [CommRing B]
  {a : R →+* A} {b : R →+* B}

/-- Affine chart at zero with coordinates. -/
structure Patch (G : GS R) where
  c : G.space.AffChart
  zero : c.contains (0 : G.pt (.id R))
  d : ℕ
  gen : Fin d → c.S
  gens : Generates c.a gen

namespace Patch

variable {G : GS R} (P : Patch G)

abbrev obj := spec P.c.a
abbrev val (x : P.obj.pt a) : G.pt a := P.c.hom.app a x

lemma natural (i : A →+* B) (h : i.comp a = b) (x : P.obj.pt a) :
    P.val (P.obj.map i h x) = G.map i h (P.val x) :=
  P.c.hom.naturality i h x

lemma inj : Function.Injective (P.val (a := a)) := P.c.hom.app_injective_of_mono _

lemma contains_zero (a : R →+* A) : P.c.contains (0 : G.pt a) :=
  map_zero (G.map a (show a.comp (.id _) = a from rfl)) ▸ P.c.contains_map P.zero a rfl

def origin (a : R →+* A) := ((P.c.contains_iff_range _).mp (P.contains_zero a)).choose
lemma val_origin (a : R →+* A) : P.val (P.origin a) = 0 :=
  ((P.c.contains_iff_range _).mp (P.contains_zero a)).choose_spec


lemma origin_map (i : A →+* B) (h : i.comp a = b) :
    P.obj.map i h (P.origin a) = P.origin b :=
  P.inj (by rw [natural,val_origin,map_zero,val_origin])

/-- Coordinates with origin subtracted. -/
def q (x : P.obj.pt a) (j : Fin P.d) : A :=
  evalCoords P.gen x j - evalCoords P.gen (P.origin a) j

lemma q_map (i : A →+* B) (h : i.comp a = b) (x : P.obj.pt a) (j : Fin P.d) :
    P.q (P.obj.map i h x) j = i (P.q x j) := by
  rw [q,q,← P.origin_map i h,map_sub]
  rfl

lemma q_origin (a : R →+* A) (j) : P.q (P.origin a) j = 0 := sub_self _

lemma q_inj : Function.Injective (P.q (a := a)) :=
  fun _ _ e => P.gens.injective_evalCoords (funext fun j => sub_left_inj.mp (congrFun e j))

lemma lift (i : A →+* B) (h : i.comp a = b) (hi : Function.Injective i) (x : P.obj.pt b)
    (hx : ∀ j, P.q x j ∈ Set.range i) :
    x ∈ Set.range (P.obj.map i h) := by
  apply (P.gens.mem_range_map i h hi x).mpr
  intro j
  obtain ⟨z,hz⟩ := hx j
  refine ⟨z + evalCoords P.gen (P.origin a) j,?_⟩
  rw [map_add,hz,q,← P.origin_map i h]
  exact sub_add_cancel _ _

lemma exists_patch [IsLocalRing R] (G : GS R) [G.LocallyFiniteType] :
    Nonempty (Patch G) := by

  obtain ⟨c,hc⟩ := G.space.exists_affChart_contains (0 : G.pt (.id R))
  have : LocallyOfFiniteType G.space.scheme.hom :=
    inferInstanceAs (LocallyOfFiniteType G.scheme.hom)
  obtain ⟨d,g,hg⟩ := exists_generates c.finiteType
  exact ⟨c,hc,d,g,hg⟩

namespace Pair

variable (e : A →+* A)

def subring : Subring (A × A) where
  carrier := {z | e z.1 = e z.2}
  zero_mem' := rfl
  one_mem' := rfl
  add_mem' := by
    intro x y hx hy
    change e (x.1 + y.1) = e (x.2 + y.2)
    rw [map_add,map_add]; exact congrArg₂ _ hx hy
  mul_mem' := by
    intro x y hx hy
    change e (x.1 * y.1) = e (x.2 * y.2)
    rw [map_mul,map_mul]; exact congrArg₂ _ hx hy
  neg_mem' := by
    intro x hx
    change e (-x.1) = e (-x.2)
    rw [map_neg,map_neg]; exact congrArg _ hx

def fst := (RingHom.fst _ _).comp (subring e).subtype
def snd := (RingHom.snd _ _).comp (subring e).subtype

variable (he : ∀ x, e (e x) = e x)
def L := ((RingHom.id A).prod e).codRestrict (subring e) fun x => (he x).symm
def R' := (e.prod (RingHom.id A)).codRestrict (subring e) he

abbrev π := Ideal.Quotient.mk ((RingHom.ker e)^2)

include he in
lemma fold_mul (x y : A) :
    π e (x-e x) * π e (y-e y) = 0 := by
  rw [← map_mul]
  apply Ideal.Quotient.eq_zero_iff_mem.mpr
  rw [sq]
  exact Ideal.mul_mem_mul
    (RingHom.mem_ker.mpr (by rw [map_sub,he,sub_self]))
    (RingHom.mem_ker.mpr (by rw [map_sub,he,sub_self]))

def fold : subring e →+* A ⧸ ((RingHom.ker e)^2) where
  toFun z := π e (z.1.1 + z.1.2 - e z.1.1)
  map_one' := by simp
  map_zero' := by simp
  map_add' x y := by simp; ring
  map_mul' := by
    rintro ⟨⟨x,x'⟩,hx⟩ ⟨⟨y,y'⟩,hy⟩
    change π e (x*y + x'*y' - e (x*y)) =
      π e (x+x' - e x) * π e (y+y' - e y)
    have h := fold_mul e he x y'
    have k := fold_mul e he x' y
    change e x = e x' at hx
    change e y = e y' at hy
    simp only [map_sub,map_add,map_mul,←hx,←hy] at h k ⊢
    linear_combination -h - k

lemma fold_L : (fold e he).comp (L e he) = π e :=
  RingHom.ext fun x => by change π e (x+e x - e x) = _; rw [add_sub_cancel_right]

lemma fold_R : (fold e he).comp (R' e he) = π e :=
  RingHom.ext fun x => by change π e (e x+x - e (e x)) = _; rw [he,add_sub_cancel_left]



lemma ext [G.Separated] {s : R →+* subring e}
    (wf : (fst e).comp s = a) (ws : (snd e).comp s = a)
    {x y : G.pt s} (h : G.map _ wf x = G.map _ wf y)
    (k : G.map _ ws x = G.map _ ws y) : x = y :=
  G.maps_ext (b := fun _ : Bool => a)
    (fun i => if i then fst e else snd e)
    (by rintro (_ | _); exact ws; exact wf)
    (fun _ _ q => Subtype.ext (Prod.ext (q true) (q false)))
    (by rintro (_ | _); exact k; exact h)

end Pair

open Pair

lemma quadratic [G.Separated]
    (e : A →+* A) (he : ∀ x, e (e x) = e x) (w : e.comp a = a)
    (x y z : P.obj.pt a) (hz : P.val z = P.val x + P.val y)
    (hx : P.obj.map _ w x = P.origin a)
    (hy : P.obj.map _ w y = P.origin a)
    (j : Fin P.d) :
    P.q z j - (P.q x j + P.q y j) ∈ (RingHom.ker e)^2 := by
  let s := (a.prod a).codRestrict (subring e) fun _ => rfl
  have wf : (fst e).comp s = a := rfl
  have ws : (snd e).comp s = a := rfl
  have wl : (L e he).comp a = s :=
    RingHom.ext fun t => Subtype.ext (Prod.ext rfl (DFunLike.congr_fun w t))
  have wr : (R' e he).comp a = s :=
    RingHom.ext fun t => Subtype.ext (Prod.ext (DFunLike.congr_fun w t) rfl)

  let v : P.obj.pt s :=
    ⟨(x.1.prod y.1).codRestrict (subring e) (fun t =>
       congrArg (fun u : P.obj.pt a => u.1 t) (hx.trans hy.symm)),
     RingHom.ext fun t => Subtype.ext (Prod.ext
       (DFunLike.congr_fun x.2 t) (DFunLike.congr_fun y.2 t))⟩
  have vx : P.obj.map _ wf v = x := rfl
  have vy : P.obj.map _ ws v = y := rfl
  have hv : P.val v = G.map _ wl (P.val x) + G.map _ wr (P.val y) := by
    apply Pair.ext e wf ws
    · rw [map_add,G.map_map,G.map_map,← natural,vx]
      change P.val x = G.map (g := a) (.id A) rfl (P.val x) + G.map e w (P.val y)
      rw [G.map_id (P.val x), ← natural, hy, val_origin, add_zero]
    · rw [map_add,G.map_map,G.map_map,← natural,vy]
      change P.val y = G.map e w (P.val x) + G.map (g := a) (.id A) rfl (P.val y)
      rw [G.map_id (P.val y), ← natural, hx, val_origin, zero_add]
  have wu : (fold e he).comp s = (π e).comp a := by
    rw [← wl,← RingHom.comp_assoc, fold_L]
  have hvz : P.obj.map _ wu v = P.obj.map (π e) rfl z := by
    apply P.inj
    rw [natural,natural,hv,hz,map_add,map_add,G.map_map,G.map_map]
    exact congrArg₂ _ (G.space.map_congr (fold_L ..) _)
      (G.space.map_congr (fold_R ..) _)


  have hx' : (P.q v j).1.1 = P.q x j :=
    (P.q_map _ wf v j).symm
  have hy' : (P.q v j).1.2 = P.q y j :=
    (P.q_map _ ws v j).symm
  have h0 : e (P.q x j) = 0 := by rw [← P.q_map _ w,hx,q_origin]
  apply Ideal.Quotient.eq_zero_iff_mem.mp
  change π e _ = 0
  rw [map_sub,← P.q_map (π e) rfl z,← hvz,q_map]
  change π e ((P.q v j).1.1 + (P.q v j).1.2 - e (P.q v j).1.1) - _ = 0
  rw [hx',hy',h0,sub_zero,sub_self]


open PowerSeries

variable {K L : Type} [Field K] [Field L]

abbrev formal (σ : R →+* K) := C.comp σ

lemma constant_formal (σ : R →+* K) :
    constantCoeff.comp (formal σ) = σ :=
  RingHom.ext fun _ => constantCoeff_C _

/-- Group of arcs at zero. -/
abbrev Arcs (G : GS R) (σ : R →+* K) := (G.map _ (constant_formal σ)).ker

variable {σ : R →+* K} {τ : R →+* L}

lemma arcs_center (x : Arcs G σ) : G.map _ (constant_formal σ) x.val = 0 := x.property

lemma arcs_mem (x : Arcs G σ) : P.c.contains x.val := by
  have h := P.contains_zero σ
  rw [← arcs_center x] at h
  change P.c.contains (G.space.map _ _ x.val) at h
  have : IsLocalHom (constantCoeff (R := K)) := ⟨fun _ => isUnit_iff_constantCoeff.mpr⟩
  rwa [AffChart.contains_iff,support_map,← AffChart.contains_iff] at h

def toPatch (x : Arcs G σ) : P.obj.pt (formal σ) :=
  ((P.c.contains_iff_range _).mp (P.arcs_mem x)).choose

lemma val_toPatch (x : Arcs G σ) : P.val (P.toPatch x) = x.val :=
  ((P.c.contains_iff_range _).mp (P.arcs_mem x)).choose_spec

def t (x : Arcs G σ) : Fin P.d → K⟦X⟧ := P.q (P.toPatch x)

lemma t_const (x : Arcs G σ) (j) : (P.t x j).constantCoeff = 0 := by
  have h : P.obj.map _ (constant_formal σ) (P.toPatch x) = P.origin σ :=
    P.inj (by rw [natural,val_toPatch,val_origin,arcs_center])
  rw [t, ← P.q_map _ (constant_formal σ),h,q_origin]


lemma t_zero (j) : P.t (0 : Arcs G σ) j = 0 := by
  have h : P.toPatch (0 : Arcs G σ) = P.origin _ :=
    P.inj (by rw [val_toPatch,val_origin]; rfl)
  rw [t,h,q_origin]

lemma t_map (i : K →+* L) (x : Arcs G σ) (y : Arcs G τ)
    (w : (PowerSeries.map i).comp (formal σ) = formal τ)
    (e : G.map _ w x.val = y.val) (j) :
    PowerSeries.map i (P.t x j) = P.t y j := by
  have h : P.obj.map _ w (P.toPatch x) = P.toPatch y :=
    P.inj (by rw [natural,val_toPatch,val_toPatch,e])
  rw [t, t, ← P.q_map _ w,h]

end Patch
end BSD.P4.Slicing

end OAI.NumberTheory.BirchSwinnertonDyer
