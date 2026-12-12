import OAI.CategoryTheory.BigradedDG.DirectSum

/-!
In a short exact sequence of graded complexes, acyclicity of two terms implies acyclicity of the
third. Applying this to mapping cones gives the corresponding criterion for quasi-isomorphisms.
-/

/-! The exact-triangle step in extending the disk coend from the representables to the complexes
they generate. Work directly on the same bigraded sewing chains used by the Hochschild bar. -/

namespace OAI.Algebra.Graded.ExactSequence

noncomputable section

set_option maxHeartbeats 700000
open Function BigradedComplex OAI.CategoryTheory.BigradedDG

variable {A B C : Cochain} {i : Hom A B} {p : Hom B C}

structure ShortExact (i : Hom A B) (p : Hom B C) : Prop where
  comp_eq_zero : ∀ x, p (i x) = 0
  injective : Injective i
  exact_at_middle : ∀ r x, x ∈ B.G r → p x = 0 → ∃ v ∈ A.G r, i v = x
  surjective_grade : ∀ r x, x ∈ C.G r → ∃ v ∈ B.G r, p v = x

theorem acyclic_middle (s : ShortExact i p) (left : A.cx.Acyclic) (right : C.cx.Acyclic) :
    B.cx.Acyclic := by
  intro r x hx
  obtain ⟨v, hv, dv⟩ := C.cx.mem_boundaries.mp (right r (p.maps_cycles hx))
  obtain ⟨y, hy, py⟩ := s.surjective_grade (r-step) v hv
  have dye : B.d y ∈ B.G r := B.cx.d_mem_component (by simp) hy
  have ker : p (x-B.d y)=0 := by rw [CochainMap.map_sub,p.commute_d,py,dv,sub_self]
  obtain ⟨a, ha, ia⟩ := s.exact_at_middle r _ ((B.G r).sub_mem hx.1 dye) ker
  have da : A.d a = 0 :=
    s.injective
      (by rw [i.commute_d, ia, map_sub, (B.cx.mem_cycles.mp hx).2, B.cx.d_sq, sub_zero, CochainMap.map_zero])
  obtain ⟨b, hb, db⟩ := A.cx.mem_boundaries.mp (left r ⟨ha, da⟩)
  refine ⟨i b+y, (B.G _).add_mem (i.preservesDegree hb) hy, ?_⟩
  rw [map_add, ←i.commute_d, db, ia, sub_add_cancel]

theorem acyclic_right (s : ShortExact i p) (left : A.cx.Acyclic) (center : B.cx.Acyclic) :
    C.cx.Acyclic := by
  intro r z hz
  obtain ⟨y, hy, py⟩ := s.surjective_grade r z hz.1
  have py' : p (B.d y) = 0 :=
    (p.commute_d y).trans ((congrArg C.d py).trans (C.cx.mem_cycles.mp hz).2)
  obtain ⟨x, hx, ix⟩ := s.exact_at_middle (r+step) (B.d y) (B.cx.d_mem hy) py'
  have dx : A.d x = 0 := s.injective (by rw [i.commute_d, ix, B.cx.d_sq, CochainMap.map_zero])
  obtain ⟨t, ht, dt⟩ := A.cx.mem_boundaries.mp (left (r+step) ⟨hx, dx⟩)
  rw [add_sub_cancel_right] at ht
  have dy' : B.d (y-i t)=0 := by rw [map_sub,←i.commute_d,dt,ix,sub_self]
  obtain ⟨u, hu, du⟩ :=
    B.cx.mem_boundaries.mp (center r ⟨(B.G r).sub_mem hy (i.preservesDegree ht), dy'⟩)
  change B.d u = y-i t at du
  refine ⟨p u, p.preservesDegree hu, ?_⟩
  rw [←p.commute_d, du, CochainMap.map_sub, s.comp_eq_zero, sub_zero, py]

theorem acyclic_left (s : ShortExact i p) (center : B.cx.Acyclic) (right : C.cx.Acyclic) :
    A.cx.Acyclic := by
  intro r x hx
  obtain ⟨y, hy, dy⟩ := B.cx.mem_boundaries.mp (center r (i.maps_cycles hx))
  have dp : C.d (p y)=0 := by rw [←p.commute_d,dy,s.comp_eq_zero]
  obtain ⟨v, hv, dv⟩ := C.cx.mem_boundaries.mp (right (r-step) ⟨p.preservesDegree hy, dp⟩)
  change C.d v = p y at dv
  obtain ⟨w, hw, pw⟩ := s.surjective_grade _ v hv
  have dw : B.d w ∈ B.G (r-step) := B.cx.d_mem_component (by simp) hw
  have py' : p (y-B.d w)=0 := by rw [CochainMap.map_sub,p.commute_d,pw,dv,sub_self]
  obtain ⟨a, ha, ia⟩ := s.exact_at_middle (r-step) _ ((B.G _).sub_mem hy dw) py'
  refine ⟨a, ha, s.injective ?_⟩
  rw [i.commute_d, ia, map_sub, B.cx.d_sq, sub_zero, dy]

end

end OAI.Algebra.Graded.ExactSequence

/-! A natural comparison between two degreewise short exact sequences of native sewing complexes
is a quasi-isomorphism on the third term whenever it is on the other two. This handles both
generation directions in the regular disk proof. -/

namespace OAI.Algebra.Graded.ExactComparison

noncomputable section

set_option maxHeartbeats 800000
open Function BigradedComplex OAI.CategoryTheory.BigradedDG ExactSequence

variable {A A' B B' C C' : Cochain}
variable {a : Hom A A'} {b : Hom B B'} {c : Hom C C'}
variable {i : Hom A B} {p : Hom B C} {j : Hom A' B'} {q : Hom B' C'}

private abbrev cone {X Y : Cochain} (f : Hom X Y) := Cochain.bundle f.cone

def coneMap (i : Hom A B) (j : Hom A' B') (comm : ∀ x, j (a x) = b (i x)) :
    Hom (cone a) (cone b) where
  map := (i.map.comp (LinearMap.fst ℂ A A')).prod (j.map.comp (LinearMap.snd ℂ A A'))
  preservesDegree := fun _ _ h => b.mem_cone_component.mpr ⟨i.preservesDegree (a.mem_cone_component.mp h).1, j.preservesDegree (a.mem_cone_component.mp h).2⟩
  comm := by
    intro x
    apply Prod.ext
    · change i (-A.d x.1) = -B.d (i x.1)
      rw [CochainMap.map_neg, i.commute_d]
    · change j (a x.1+A'.d x.2) = b (i x.1)+B'.d (j x.2)
      rw [CochainMap.map_add, comm, j.commute_d]

variable (s : ShortExact i p) (t : ShortExact j q) (left_square : ∀ x, j (a x) = b (i x))
    (right_square : ∀ x, q (b x) = c (p x))
include s t left_square right_square
theorem cone_shortExact : ShortExact (coneMap i j left_square) (coneMap p q right_square) where
  comp_eq_zero := fun x => Prod.ext (s.comp_eq_zero x.1) (t.comp_eq_zero x.2)
  injective := fun x y e => Prod.ext (s.injective (congrArg Prod.fst e)) (t.injective (congrArg Prod.snd e))
  exact_at_middle := by
    intro r x hx z
    have h := b.mem_cone_component.mp hx
    obtain ⟨u, hu, iu⟩ := s.exact_at_middle (r+step) x.1 h.1 (congrArg Prod.fst z)
    obtain ⟨v, hv, jv⟩ := t.exact_at_middle r x.2 h.2 (congrArg Prod.snd z)
    exact ⟨(u, v), a.mem_cone_component.mpr ⟨hu, hv⟩, Prod.ext iu jv⟩
  surjective_grade := by
    intro r x hx
    have h := c.mem_cone_component.mp hx
    obtain ⟨u, hu, pu⟩ := s.surjective_grade (r+step) x.1 h.1
    obtain ⟨v, hv, qv⟩ := t.surjective_grade r x.2 h.2
    exact ⟨(u, v), b.mem_cone_component.mpr ⟨hu, hv⟩, Prod.ext pu qv⟩

theorem quasiIso_middle (ha : a.QuasiIso) (hc : c.QuasiIso) : b.QuasiIso :=
  b.quasiIso_iff_acyclic_cone.mpr (acyclic_middle (cone_shortExact s t left_square right_square)
    (a.quasiIso_iff_acyclic_cone.mp ha) (c.quasiIso_iff_acyclic_cone.mp hc))

theorem quasiIso_right (ha : a.QuasiIso) (hb : b.QuasiIso) : c.QuasiIso :=
  c.quasiIso_iff_acyclic_cone.mpr (acyclic_right (cone_shortExact s t left_square right_square)
    (a.quasiIso_iff_acyclic_cone.mp ha) (b.quasiIso_iff_acyclic_cone.mp hb))

theorem quasiIso_left (hb : b.QuasiIso) (hc : c.QuasiIso) : a.QuasiIso :=
  a.quasiIso_iff_acyclic_cone.mpr (acyclic_left (cone_shortExact s t left_square right_square)
    (b.quasiIso_iff_acyclic_cone.mp hb) (c.quasiIso_iff_acyclic_cone.mp hc))

end

end OAI.Algebra.Graded.ExactComparison
