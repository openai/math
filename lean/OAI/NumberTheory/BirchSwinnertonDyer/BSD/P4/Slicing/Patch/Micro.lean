module
public import Mathlib.Analysis.Normed.Unbundled.RingSeminorm
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Slicing.GaussKummer
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Slicing.Patch

/-!
# Ultrametric estimates for division on tiny disks
-/

@[expose] public noncomputable section

set_option autoImplicit false

namespace OAI.NumberTheory.BirchSwinnertonDyer

open AlgebraicGeometry CategoryTheory Filter BSD.Common

namespace BSD.P4.Slicing

namespace Patch

open PowerSeries

variable {R : Type} [CommRing R] {G : GS R} (P : Patch G)
variable {K : Type} [NontriviallyNormedField K] [IsUltrametricDist K]
variable {σ : R →+* K}

def probe (K : Type) [NontriviallyNormedField K] [IsUltrametricDist K] {r : ℝ}
    (hr : 0 < r) : Probe K where
  v := NormedField.toAbsoluteValue K
  nonarch := fun x y => IsUltrametricDist.norm_add_le_max x y
  r := r
  pos := hr

def Tiny {r : ℝ} (hr : 0 < r) (x : Arcs G σ) (m : ℕ) (a : ℝ) :=
  ∀ j, (probe K hr).Bound (P.t x j) m a

namespace Array

/-- Parameters for the array estimates. -/
structure Param where
  r : ℝ
  pos : 0 < r
  m : ℕ
  ε : ℝ
  nn : 0 ≤ ε
  le : ε ≤ 1

variable {I : Type} (p : I → Param)

structure Small (x : I → K⟦X⟧) : Prop where
  zero (i) : (x i).constantCoeff = 0
  bound : ∃ C : ℝ, 0 ≤ C ∧ ∀ i,
    (probe K (p i).pos).Bound (x i) (p i).m (C * (p i).ε)

def Quad (x : I → K⟦X⟧) :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ i,
    (probe K (p i).pos).Bound (x i) ((p i).m+1) (C * (p i).ε^2)


variable {p} {x y : I → K⟦X⟧}

lemma Quad.add (h : Quad p x) (k : Quad p y) : Quad p (x+y) := by
  obtain ⟨c,hc,h⟩ := h
  obtain ⟨d,hd,k⟩ := k
  exact ⟨max c d,hc.trans (le_max_left ..),fun i =>
    ((h i).mono (by gcongr; exact le_max_left ..)).add
      ((k i).mono (by gcongr; exact le_max_right ..))⟩

namespace Small

lemma mul_quad (h : Small p x) (k : Small p y) : Quad p (x*y) := by
  obtain ⟨c,hc,h'⟩ := h.bound
  obtain ⟨d,hd,k'⟩ := k.bound
  refine ⟨c*d, mul_nonneg hc hd, fun i => ?_⟩
  rw [sq,mul_mul_mul_comm]
  exact (h' i).mul_succ (k' i) (h.zero i) (k.zero i)

lemma mul (h : Small p x) (k : Small p y) : Small p (x*y) := by
  obtain ⟨c,hc,h'⟩ := h.mul_quad k
  refine ⟨fun i => by simp [h.zero], c,hc,fun i => ?_⟩
  have e : (p i).ε^2 ≤ (p i).ε := by rw [sq]; exact mul_le_of_le_one_left (p i).nn (p i).le
  have q := (h' i).mono (mul_le_mul_of_nonneg_left e hc)
  exact ⟨q.nonneg,fun j hj => q.coeff j (Nat.lt_succ_of_lt hj)⟩


lemma add (h : Small p x) (k : Small p y) : Small p (x+y) := by
  obtain ⟨c,hc,h'⟩ := h.bound
  obtain ⟨d,hd,k'⟩ := k.bound
  exact ⟨fun i => by simp [h.zero,k.zero],max c d,hc.trans (le_max_left ..),fun i =>
    ((h' i).mono (mul_le_mul_of_nonneg_right (le_max_left ..) (p i).nn)).add
      ((k' i).mono (mul_le_mul_of_nonneg_right (le_max_right ..) (p i).nn))⟩

lemma neg (h : Small p x) : Small p (-x) := by
  obtain ⟨c,hc,h'⟩ := h.bound
  exact ⟨fun i => by simp [h.zero],c,hc,fun i => (h' i).neg⟩

end Small

def diag : K →+* (I → K⟦X⟧) := RingHom.pi fun _ => C

lemma Small.diag_mul (h : Small p x) (a : K) : Small p (diag a * x) := by
  obtain ⟨c,hc,h'⟩ := h.bound
  refine ⟨fun i => by simp [h.zero], ‖a‖*c, by positivity, fun i => ?_⟩
  rw [mul_assoc]
  exact ((probe K (p i).pos).const a).mul (h' i)

variable (p)

lemma small_zero : Small p (0 : I → K⟦X⟧) :=
  ⟨fun _ => map_zero _,0,le_rfl,fun i => by rw [zero_mul]; exact Probe.zero _⟩


def ring (K : Type) [NontriviallyNormedField K] [IsUltrametricDist K] : Subring (I → K⟦X⟧) where
  carrier := {x | ∃ a : K, ∃ y, Small p y ∧ x = diag a + y}
  zero_mem' := ⟨0,0,small_zero p,by simp⟩
  one_mem' := ⟨1,0,small_zero p,by simp⟩
  add_mem' := by
    rintro _ _ ⟨a,x,h,rfl⟩ ⟨b,y,k,rfl⟩
    exact ⟨a+b,_,h.add k,by rw [map_add]; abel⟩
  mul_mem' := by
    rintro _ _ ⟨a,x,h,rfl⟩ ⟨b,y,k,rfl⟩
    exact ⟨a*b,_,((h.mul k).add (h.diag_mul b)).add (k.diag_mul a),by rw [map_mul]; ring⟩
  neg_mem' := by
    rintro _ ⟨a,x,h,rfl⟩
    exact ⟨-a,_,h.neg,by rw [map_neg]; abel⟩

def inc : K →+* ring p K :=
  diag.codRestrict _ fun a => ⟨a,0,small_zero _,(add_zero _).symm⟩

def ev (i : I) : ring p K →+* K⟦X⟧ :=
  (Pi.evalRingHom _ i).comp (ring p K).subtype

variable (u : I)

def e : ring p K →+* ring p K := (inc p).comp (constantCoeff.comp (ev p u))

lemma e_inc (a : K) : e p u (inc p a) = inc p a :=
  congrArg (inc p) (constantCoeff_C _)


lemma small_ker (z : ring p K) (hz : z ∈ RingHom.ker (e p u)) : Small p z.val := by
  obtain ⟨a,y,hy,eq⟩ := z.property
  have h : (z.val u).constantCoeff = 0 := by
    have t : constantCoeff (C ((z.val u).constantCoeff)) = 0 :=
      (congrArg (constantCoeff.comp (ev p u)) (RingHom.mem_ker.mp hz)).trans (map_zero _)
    rwa [constantCoeff_C] at t
  rw [eq] at *
  change (C a + y u).constantCoeff = 0 at h
  rw [map_add,hy.zero,constantCoeff_C,add_zero] at h
  simpa [h]

lemma quad_ker (z : ring p K) (hz : z ∈ (RingHom.ker (e p u))^2) : Quad p z.val := by
  rw [sq] at hz
  exact Submodule.mul_induction_on hz
    (fun x hx y hy => (small_ker p u x hx).mul_quad (small_ker p u y hy))
    (fun _ _ h k => Quad.add h k)

variable (σ)
def base := (inc p).comp σ

lemma e_base : (e p u).comp (base σ p) = base σ p :=
  RingHom.ext fun _ => e_inc p u _

lemma ev_base (i : I) : (ev p i).comp (base σ p) = formal σ := rfl


variable {σ}

def Tinies (x : I → Arcs G σ) :=
  ∀ i, P.Tiny (p i).pos (x i) (p i).m (p i).ε

lemma lift (x : I → Arcs G σ) (hx : Tinies P p x) :
    ∃ z : P.obj.pt (base σ p), P.obj.map _ (e_base σ p u) z = P.origin _ ∧
      ∀ i, P.obj.map _ (ev_base σ p i) z = P.toPatch (x i) := by
  let f := (ring p K).subtype
  let y : P.obj.pt (f.comp (base σ p)) :=
    ⟨RingHom.pi fun i => (P.toPatch (x i)).val, RingHom.ext fun a =>
      funext fun i => DFunLike.congr_fun (P.toPatch (x i)).2 a⟩
  have h (j) : P.q y j ∈ Set.range f := by
    let t := fun i => P.t (x i) j
    have ht : Small p t :=
      ⟨fun i => P.t_const _ _,1,zero_le_one,fun i => by rw [one_mul]; exact hx i j⟩
    refine ⟨⟨t,0,t,ht,by simp⟩,funext fun i => ?_⟩
    exact P.q_map (Pi.evalRingHom _ i) (b := formal σ) rfl y j
  obtain ⟨z,hz⟩ := P.lift f rfl Subtype.val_injective y h
  have hi (i) : P.obj.map _ (ev_base σ p i) z = P.toPatch (x i) :=
    congrArg (P.obj.map (Pi.evalRingHom _ i) (g := formal σ) rfl) hz
  refine ⟨z,P.q_inj (funext fun j => ?_),hi⟩

  rw [q_map,q_origin]
  change inc p (constantCoeff (ev p u (P.q z j))) = 0
  rw [← P.q_map _ (ev_base σ p u),hi,← t, t_const,map_zero]

include u in
lemma quad [G.Separated] (x y : I → Arcs G σ)
    (hx : Tinies P p x) (hy : Tinies P p y) (hz : Tinies P p (x+y)) (j : Fin P.d) :
    Quad p fun i => P.t (x i + y i) j - (P.t (x i) j + P.t (y i) j) := by
  obtain ⟨X,hX,a⟩ := lift P p u x hx
  obtain ⟨Y,hY,b⟩ := lift P p u y hy
  obtain ⟨Z,_,c⟩ := lift P p u (x+y) hz
  have hZ : P.val Z = P.val X + P.val Y := by
    apply G.maps_ext _ (ev_base σ p) (fun _ _ h => Subtype.ext (funext h))
    intro i
    rw [map_add, ← natural, ← natural, ← natural,c,a,b,val_toPatch,val_toPatch,val_toPatch]
    rfl
  have h := P.quadratic (e p u) (fun _ => e_inc ..) (e_base σ p u) X Y Z hZ hX hY j
  convert quad_ker p u _ h using 1
  funext i
  change _ = ev p i (P.q Z j - (P.q X j + P.q Y j))
  rw [map_sub,map_add]
  simp only [← P.q_map _ (ev_base σ p i),c,a,b]
  rfl

end Array


variable [G.Separated] (σ)

structure Trial where
  p : Array.Param
  x : Arcs G σ
  y : Arcs G σ
  hx : P.Tiny p.pos x p.m p.ε
  hy : P.Tiny p.pos y p.m p.ε
  hz : P.Tiny p.pos (x+y) p.m p.ε

open Topology

lemma tiny_quadratic :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ j, ∀ {r : ℝ} (hr : 0 < r) (m : ℕ)
      (x y : Arcs G σ), P.Tiny hr x m ε → P.Tiny hr y m ε → P.Tiny hr (x+y) m ε →
      (probe K hr).Bound (P.t (x+y) j - (P.t x j + P.t y j)) (m+1) ε := by
  apply eventually_all.mpr
  intro j
  have h : Array.Quad Trial.p (fun i : Trial P σ =>
      P.t (i.x + i.y) j - (P.t i.x j + P.t i.y j)) := by
    cases isEmpty_or_nonempty (Trial P σ) with
    | inl _ => exact ⟨0,le_rfl,fun i => isEmptyElim i⟩
    | inr h => exact Array.quad P Trial.p h.some Trial.x Trial.y Trial.hx Trial.hy Trial.hz j
  obtain ⟨c,_,hc⟩ := h
  have he : ∀ᶠ ε in 𝓝[>] (0 : ℝ), c * ε ≤ 1 :=
    ((tendsto_nhdsWithin_of_tendsto_nhds (tendsto_const_nhds.mul tendsto_id)).eventually
      (ge_mem_nhds (by simp : c * 0 < 1)))

  filter_upwards [he,Ioc_mem_nhdsGT zero_lt_one] with ε he he' r hr m x y hx hy hz
  exact (hc ⟨⟨r,hr,m,ε,he'.1.le,he'.2⟩,x,y,hx,hy,hz⟩).mono
    (show c * ε^2 ≤ ε by rw [sq,← mul_assoc]; exact mul_le_of_le_one_left he'.1.le he)

lemma tiny_division :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ {r : ℝ} (hr : 0 < r) (y : Arcs G σ)
      (n : ℕ), ‖(n : K)‖ = 1 → (∀ m, P.Tiny hr (n • y) m ε) →
      (∀ m, P.Tiny hr y m ε) := by
  filter_upwards [P.tiny_quadratic σ,self_mem_nhdsWithin] with ε h he r hr y n hn hny
  change 0 < ε at he
  suffices ∀ m (k : ℕ), P.Tiny hr (k • y) m ε from fun m => by simpa using this m 1
  intro m
  induction m with
  | zero => exact fun _ _ => ⟨he.le,fun _ i => by omega⟩
  | succ m ih =>
    intro k j
    let p := probe K hr
    have ihy : P.Tiny hr y m ε := by simpa using ih 1
    have q (l : ℕ) : p.Bound (P.t ((l+1) • y) j - (P.t (l • y) j + P.t y j)) (m+1) ε := by
      rw [succ_nsmul]
      exact h j _ _ _ _ (ih l) ihy (by rw [← succ_nsmul];exact ih _)

    have diff (l : ℕ) : p.Bound (P.t (l • y) j - l • P.t y j) (m+1) ε := by
      induction l with
      | zero =>
        simpa [t_zero] using (p.zero (n := m+1)).mono he.le
      | succ l il =>
        convert (q l).add il using 1
        rw [succ_nsmul (P.t y j)]
        abel
    have t : p.Bound (n • P.t y j) (m+1) ε := by
      simpa using (hny (m+1) j).sub (diff n)
    have v : p.Bound (P.t y j) (m+1) ε := by
      refine ⟨he.le,fun i hi => ?_⟩
      have h' := t.coeff i hi
      rwa [map_nsmul,nsmul_eq_mul,map_mul,show p.v (n : K) = 1 from hn,one_mul] at h'
    induction k with
    | zero =>
      simpa [t_zero] using (p.zero (n := m+1)).mono he.le
    | succ k ik => simpa using (q k).add (ik.add v)

end Patch
end BSD.P4.Slicing

end OAI.NumberTheory.BirchSwinnertonDyer
