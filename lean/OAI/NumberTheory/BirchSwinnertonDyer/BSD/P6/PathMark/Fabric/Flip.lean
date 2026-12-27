module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.PathMark.Fabric.Reaching
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.PathMark.Fabric.Fiber

/-!
# Flip and regularity
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open BSD.Plate BSD.Common BSD.Common.Sch CategoryTheory Filter Topology

namespace BSD.P6.PathMark.Fabric

variable {X Z : QP ℚ} {F G H : Fabric X}
  {q : X ⟶ Z} {ℓ : X ⟶ Plane} {j : X ⟶ X}
  {c : Z.space.AffChart} {x : X.space.All}

namespace View

variable {a : X.space.All → ℂ} {i k : Bool}
  (v : View q ℓ a c i) (w : View q ℓ a c k)

private theorem detect {A N : Type} [CommRing A] [AddCommGroup N] [Module A N]
    [Module.Projective A N] {x : N}
    (h : ∀ f : N →ₗ[A] A, f x = 0) : x = 0 := by
  obtain ⟨s,e⟩ := Module.Projective.out (R := A) (P := N)
  exact e.injective (by rw [map_zero]; exact Finsupp.ext fun i ↦ h (Finsupp.lapply i ∘ₗ s))

theorem regular_sect (p : F.Pack) {z : v.d.S} (h : ∀ b, z*b=0 → b=0)
    {s : F.Sect v.d} (e : z • s = 0) : s = 0 :=
  have := p.projective v.d
  detect fun f ↦ h _ (show z • f s = 0 from by rw [←map_smul,e,map_zero])

open Polynomial

private theorem shift (p r : Polynomial c.S) :
    v.t * pairing v.maps.map v.t v.e (p,r) =
      pairing v.maps.map v.t v.e (p*Polynomial.X,r*Polynomial.X) := by
  simp only [pairing,eval₂_mul_X]; ring

private theorem regular_t (b) (h : v.t*b = 0) : b = 0 := by
  obtain ⟨⟨p,r⟩,rfl⟩ := v.basis.2 b
  rw [v.shift] at h
  rw [show (0 : v.d.S) = pairing v.maps.map v.t v.e (0,0) from by simp [pairing]] at h ⊢
  have e := v.basis.1 h
  simp at e
  rw [e.1,e.2]

theorem t_zero (p : F.Pack) {s : F.Sect v.d} : v.t • s = 0 → s = 0 :=
  v.regular_sect p v.regular_t

private theorem constant_mod {a b : c.S} {z : v.d.S}
    (h : v.maps.map a + v.e * v.maps.map b = v.t*z) :
    a = 0 ∧ b = 0 := by
  obtain ⟨⟨p,r⟩,rfl⟩ := v.basis.2 z
  rw [v.shift] at h
  have e : (C a, C b) = (p*Polynomial.X,r*Polynomial.X) :=
    v.basis.1 (by simpa only [pairing,eval₂_C] using h)
  exact ⟨by simpa using congrArg (fun t ↦ t.1.coeff 0) e,
    by simpa using congrArg (fun t ↦ t.2.coeff 0) e⟩

/-- Independence of the two pull columns modulo t. -/
theorem pull_mod {E : Fabric Z} (h : E.Ribbon)
    {s r : E.Sect c} {y : (E.pull q).Sect v.d}
    (e : E.pullSect v.maps s + v.e • E.pullSect v.maps r = v.t • y) :
    s = 0 ∧ r = 0 := by
  have := h.pack.projective c
  suffices ∀ f : E.Sect c →ₗ[c.S] c.S, f s = 0 ∧ f r = 0 from
    ⟨detect (fun f ↦ (this f).1),detect (fun f ↦ (this f).2)⟩
  intro f
  have sp : y ∈ Submodule.span v.d.S (Set.range (E.pullSect v.maps)) :=
    (h.pack.co.pull_span v.maps).symm ▸ trivial
  obtain ⟨n,b,g,z⟩ := Submodule.mem_span_set'.mp sp
  choose m dm using fun i ↦ (g i).property
  apply v.constant_mod (z := ∑ i, b i * v.maps.map (f (m i)))
  refine v.d.eq_of_value ?_
  intro x hx
  simp only [v.d.value_eq hx,map_add,map_mul,map_sum]
  have k : q.hom.allApp x ∈ c.region := v.over hx
  obtain ⟨t,ht⟩ := h.lift k ((c.lift k).toSemilinearMap ∘ₛₗ f)
  let T : (E.pull q).Sect v.d →ₛₗ[v.d.lift hx] ℂ :=
    t ∘ₛₗ Sect.eval hx
  have val s : T (E.pullSect v.maps s) = v.d.lift hx (v.maps.map (f s)) := by
    change t ((E.pullSect v.maps s).val x) = _
    rw [val_pull _ _ hx,ht,←v.d.value_eq hx,←v.maps.value _ hx,c.value_eq k]
    rfl
  rw [←z] at e
  simpa only [←dm,map_add,map_smulₛₗ,map_sum,val,smul_eq_mul] using congrArg T e

end View

namespace DoublePatch

variable (d : DoublePatch q ℓ j) {i k : Bool} (v : View q ℓ d.eta c i)

include d in
theorem flip_app : Function.Involutive j.hom.allApp :=
  fun x ↦ congrArg (fun r ↦ r.hom.allApp x) d.flip

include d in
theorem q_app (x) : q.hom.allApp (j.hom.allApp x) = q.hom.allApp x :=
  congrArg (fun r ↦ r.hom.allApp x) d.flip_q

include d in
theorem u_app (i x) : u ℓ i (j.hom.allApp x) = u ℓ i x :=
  congrArg (psVal i) (congrArg (fun r ↦ r.hom.allApp x) d.flip_ℓ)

theorem region_app (x) : j.hom.allApp x ∈ v.d.region ↔ x ∈ v.d.region := by
  rw [v.region,v.region,d.q_app,d.u_app]

theorem map_flip : v.d.MapsTo j.hom v.d := by
  rw [v.d.mapsTo_iff]
  intro x hx
  obtain ⟨y,rfl⟩ := All.surjective_support x
  have k : j.hom.allApp y ∈ v.d.region :=
    (d.region_app v _).mpr ((v.d.contains_iff _).mpr hx)
  change j.hom.scheme.left (X.space.support y.pt) ∈ v.d.opens
  rw [←support_app]
  exact (v.d.contains_iff _).mp k

theorem flip_ring : Function.Involutive (d.map_flip v).map :=
  fun _ ↦ v.d.eq_of_value (fun x hx ↦ by
    rw [←(d.map_flip v).value _ hx,←(d.map_flip v).value _ ((d.region_app v x).mpr hx),
      d.flip_app x])

theorem fixed_t : (d.map_flip v).map v.t = v.t :=
  v.d.eq_of_value fun x hx ↦ by
    rw [←(d.map_flip v).value _ hx,v.value_t _ ((d.region_app v x).mpr hx),
      v.value_t x hx,d.u_app,d.u_app]

theorem neg_e : (d.map_flip v).map v.e = -v.e :=
  v.d.eq_of_value fun x hx ↦ by
    rw [←(d.map_flip v).value _ hx,v.value_e _ ((d.region_app v x).mpr hx),
      v.d.value_neg,Pi.neg_apply,v.value_e x hx,d.u_app,d.flip_eta,neg_div]

theorem flip_pull (h : F.Co) : Function.Bijective (F.pullSect (d.map_flip v)) := by
  constructor
  · exact fun _ _ e ↦ Sect.ext fun x hx ↦ by
      obtain ⟨y,rfl⟩ := d.flip_app.surjective x
      rw [←val_pull (d.map_flip v) _ ((d.region_app v y).mp hx),
        ←val_pull (d.map_flip v) _ ((d.region_app v y).mp hx),e]
  · have : RingHomSurjective (d.map_flip v).map := ⟨(d.flip_ring v).surjective⟩
    apply LinearMap.range_eq_top.mp
    apply top_unique
    rw [←h.pull_span (d.map_flip v),Submodule.span_le]
    exact fun _ h ↦ h

theorem two_unit : IsUnit (2 : v.d.S) :=
  have := v.d.goodBase
  have ⟨f⟩ := GoodBase.rat v.d.S
  by simpa only [map_ofNat] using (isUnit_iff_ne_zero.mpr (by norm_num : (2 : ℚ) ≠ 0)).map f

open Polynomial in
private theorem regular_e (b) (h : v.e*b=0) : b=0 := by
  let m := d.map_flip v
  have fixed : m.map.comp v.maps.map = v.maps.map := by
    refine RingHom.ext fun _ ↦ v.d.eq_of_value fun x hx ↦ ?_
    rw [RingHom.comp_apply,←m.value _ hx,←v.maps.value _ ((d.region_app v x).mpr hx),
      ←v.maps.value _ hx,d.q_app]
  obtain ⟨⟨p,r⟩,rfl⟩ := v.basis.2 b
  simp only [pairing] at h
  have k := congrArg m.map h
  rw [map_mul,map_add,map_mul,map_zero,hom_eval₂,hom_eval₂,fixed,d.fixed_t v,
    d.neg_e v] at k
  have z : v.e * eval₂ v.maps.map v.t p = 0 := by
    apply (d.two_unit v).mul_right_eq_zero.mp
    linear_combination h - k
  have e : ((0 : Polynomial c.S), p) = (0,0) := v.basis.1 (by simp [pairing,z])
  obtain rfl : p=0 := congrArg Prod.snd e
  simp only [pairing,eval₂_zero,zero_add] at h ⊢
  have := v.d.goodBase
  have := GoodBase.reduced v.d.S
  exact IsNilpotent.eq_zero ⟨2,by linear_combination (eval₂ v.maps.map v.t r) * h⟩

theorem e_zero (p : F.Pack) {s : F.Sect v.d} : v.e • s = 0 → s = 0 :=
  v.regular_sect p (d.regular_e v)

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.PathMark.Fabric.DoublePatch
