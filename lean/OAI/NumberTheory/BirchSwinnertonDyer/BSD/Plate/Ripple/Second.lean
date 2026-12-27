module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Ripple.Strait
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.TruncPath.Curve

/-! # The degree two bound and the singleton calculation -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Ripple

open Function Common TruncPath Cord
open scoped TensorProduct


open Adams Module
open scoped Common.Analytic

section
variable {V : Type} [AddCommGroup V] [Module ℚ V]

/-- Two-frame via coordinates. -/
structure Frame (V : Type) [AddCommGroup V] [Module ℚ V] where
  e : V ≃ₗ[ℚ] ℚ × ℚ

namespace Frame
variable (d : Frame V)

def x := d.e.symm (1,0)

def y := d.e.symm (0,1)

abbrev a := LinearMap.fst .. ∘ₗ d.e.toLinearMap

abbrev b := LinearMap.snd .. ∘ₗ d.e.toLinearMap

def det : V →ₗ[ℚ] V →ₗ[ℚ] ℚ :=
  d.a.smulRight d.b - d.b.smulRight d.a

lemma det_eq (u v) : d.det u v = d.a u * d.b v - d.a v * d.b u := by
  rw [mul_comm (d.a v)]; rfl

lemma det_xy : d.det d.x d.y = 1 := by simp [det_eq,x,y,a,b]

lemma expand (v) : d.a v • d.x + d.b v • d.y = v := by
  apply d.e.injective
  ext <;> simp [a,b,x,y]

include d in
lemma rank : finrank ℚ V = 2 := by
  rw [d.e.finrank_eq]
  simp

lemma alternating {U : Type} [AddCommGroup U] [Module ℚ U]
    (f : V →ₗ[ℚ] V →ₗ[ℚ] U) (h : ∀ v, f v v = 0) (u v) :
    f u v = d.det u v • f d.x d.y := by
  have k := h (d.x+d.y)
  rw [map_add f,LinearMap.add_apply,map_add,map_add,h,h,zero_add,add_zero,
    add_comm,add_eq_zero_iff_eq_neg] at k

  rw [det_eq,mul_comm (d.a v)]
  conv_lhs =>
    rw [← expand d u, ← expand d v,map_add f,map_smul f,map_smul f,
      LinearMap.add_apply,LinearMap.smul_apply,LinearMap.smul_apply]
  simp only [map_add,map_smul,h,k,smul_zero,zero_add,add_zero,smul_neg,
    ← mul_smul,add_smul,neg_smul,sub_eq_add_neg]

end Frame
end

namespace Strait
variable {h : ℕ} {Y : QP Qbar} (A B : Strait h Y)
variable {i j n : ℕ} {v : meshAlg.V}
variable (d : Frame (Y.rudder v))

def crest := A.omegaForm v d.x d.y

lemma form_eq (u w) :
    A.omegaForm v u w = d.det u w • A.crest d :=
  d.alternating _ (A.form_alt (v := v)) u w

lemma crest_kernel (x : A.F 2 v) (hx : A.head v x.val = 0) :
    A.symbol 2 v x ∈ ℚ ∙ A.crest d := by
  let s := (ℚ ∙ A.crest d).comap (A.symbol 2 v)
  have le : Submodule.map₂ br lie lie ≤ s.map (A.F 2 v).subtype := by
    refine Submodule.map₂_le.mpr (fun y hy z hz => ?_)
    have h : br y z ∈ A.F 2 v :=
      ((A.tint v).two.ge) <| (A.tint v).contains hy hz
    refine ⟨⟨_,h⟩, ?_,rfl⟩
    change A.symbol 2 v ⟨_,h⟩ ∈ ℚ ∙ A.crest d
    rw [← A.form_br hy hz, A.form_eq d]
    exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _)
  rw [← bracket_length_two] at le
  have l := (A.tint v).in_lie x.property
  obtain ⟨y,hy,e⟩ := le (show x.val ∈ lie ⊓ length 2 from
    ⟨l,(A.head_two _ l).mp hx⟩)
  obtain rfl : y=x := Subtype.ext e
  exact hy

include d in
lemma rank_second : finrank ℚ (A.Gr 2 v) + 1 ≤ finrank ℚ (A.X.rudder v) := by
  let s := ℚ ∙ A.crest d
  have line : finrank ℚ s ≤ 1 := by
    by_cases e : A.crest d = 0
    · rw [show s = ⊥ by simp [s,e]]
      simp
    · exact (finrank_span_singleton e).le
  let f := s.mkQ ∘ₗ A.symbol 2 v
  let g := A.head v ∘ₗ (A.F 2 v).subtype
  have next : LinearMap.ker g ≤ LinearMap.ker f :=
    fun x hx => (Submodule.Quotient.mk_eq_zero _).mpr (A.crest_kernel d x hx)
  have cap : LinearMap.range g ≤ LinearMap.ker (A.project v) := by
    rintro _ ⟨x,rfl⟩
    exact ((A.F_two v).le x.property).2
  have : Module.Finite ℚ (A.raw v) := A.raw.finite v
  have p := Submodule.finrank_mono next
  have q := Submodule.finrank_mono cap
  have u := f.finrank_range_add_finrank_ker
  have r : Surjective f := s.mkQ_surjective.comp (A.symbol_onto 2 v)
  rw [LinearMap.range_eq_top.mpr r,finrank_top] at u
  have z := g.finrank_range_add_finrank_ker
  have c := s.finrank_quotient_add_finrank
  have a := (A.project v).finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr (A.project_onto v),finrank_top,d.rank] at a
  omega

lemma bearing_zero (hi : 2 ≤ i) {x} (hx : x ∈ A.F i v) : A.bearing v x = 0 :=
  ((A.F_two v).le ((A.tint v).anti hi hx)).2

lemma bearing_long {x : A.raw v} (hx : x ∈ length 2) : A.bearing v x = 0 := by
  change A.project v (Sing.head _ _ x) = _
  rw [Sing.head_length _ _ _ hx,map_zero]

lemma crest_ne : A.crest d ≠ 0 := by
  obtain ⟨_,⟨e⟩⟩ := curve_exists_loop_iso A.X.space _ (A.pt v)
  obtain ⟨s,_,hs⟩ := extend_word e (n := 1) A.two
    (d.a ∘ₗ A.bearing v) (d.b ∘ₗ A.bearing v)
    (fun _ hx => by rw [LinearMap.comp_apply,A.bearing_long hx,map_zero])
    (fun _ hx => by rw [LinearMap.comp_apply,A.bearing_long hx,map_zero])
  have pair {x y} (hx : x ∈ lie) (hy : y ∈ lie) :
      s (br x y) = d.det (A.bearing v x) (A.bearing v y) := by
    rw [br_apply,map_sub,hs x (lie_one hx) y (lie_one hy),hs y (lie_one hy) x (lie_one hx),
      d.det_eq]
    rfl
  have vanish : A.F 3 v ≤ LinearMap.ker s := by
    apply ((A.tint v).split_le le_rfl _).mpr
    intro t x hx y hy
    rw [LinearMap.mem_ker,pair ((A.tint v).in_lie hx) ((A.tint v).in_lie hy)]
    have := t.total
    rcases (show 2 ≤ t.i ∨ 2 ≤ t.j by omega) with h|h
    · rw [A.bearing_zero h hx,map_zero,LinearMap.zero_apply]
    · rw [A.bearing_zero h hy,map_zero]

  have read u w (eq : A.omegaForm v u w = 0) : d.det u w = 0 := by
    obtain ⟨x,rfl⟩ := A.bearing_onto v u
    obtain ⟨y,rfl⟩ := A.bearing_onto v w
    have hx := euler_lie x
    have hy := euler_lie y
    rw [← A.bearing_euler x, ← A.bearing_euler y] at eq ⊢
    rw [A.form_br hx hy ((A.tint v).two.ge ((A.tint v).contains hx hy)),
      A.symbol_zero A.two] at eq
    rw [← pair hx hy]
    exact vanish eq
  intro h
  exact one_ne_zero (d.det_xy.symm.trans (read _ _ h))

end Strait

section Trace
open Sing
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] {x x' : X}

abbrev Hull (X : Type) [TopologicalSpace X] := Module.Dual ℚ ((Betti X ℚ).slice 1)

def traceOf (p : Arc x x) : Hull X where
  toFun y := evalLoop p y.val
  map_add' _ _ := map_add _ _ _
  map_smul' _ _ := map_rat_smul _ _ _

lemma trace_conj (p : Arc x' x) (q : Arc x x) :
    traceOf ((p.trans q).trans p.symm) = traceOf q :=
  LinearMap.ext fun _ => evalLoop_conjugate ..

lemma trace_cast (q : Arc x x) (e : x' = x) : traceOf (q.cast e e) = traceOf q :=
  LinearMap.ext fun _ => evalLoop_cast ..

lemma trace_map (f : C(X,Y)) (q : Arc x x) (u) :
    traceOf (q.map f) u = traceOf q (((bPull f.continuous ℚ).sliceQ 1) u) :=
  (evalLoop_bPull q f.continuous u.val).symm

/-- Depending on a test, a based loop is a commutator for the frame
(or just constant). -/
def Corner (d : Frame (Hull Y)) (f : C(X,Y)) (p : Arc x x) (test : Prop) : Prop :=
  (test → ∃ g k : Arc x x, traceOf (g.map f) = d.x ∧ traceOf (k.map f) = d.y ∧
    p.trans (k.trans g) = g.trans k) ∧ (¬test → p = .refl _)

end Trace


namespace Strait
variable {h : ℕ} {Y : QP Qbar} (A B : Strait h Y)
variable {i j n : ℕ} {v : meshAlg.V}
abbrev view (v) := (A.π.pt (pointOf v)).hom

abbrev Loops (v) := Arc (A.pt v) (A.pt v)

def sight (g : A.Loops v) : Y.rudder v := traceOf (g.map (A.view v))

lemma bearing_cls (g : A.Loops v) : A.bearing v (cls ℚ h g) = A.sight g :=
  LinearMap.ext fun u => (Sing.head_cls _ A.one g _).trans (trace_map _ g u).symm

def ray (g : A.Loops v) : A.raw v := Adams.ray g

lemma bearing_ray (g : A.Loops v) : A.bearing v (A.ray g) = A.sight g :=
  (A.bearing_euler _).trans (A.bearing_cls _)

lemma corner (d : Frame (Y.rudder v)) (p : A.Loops v) (test : Prop) [Decidable test]
    (c : Corner d (A.view v) p test) :
    ∃ hp, A.symbol 2 v ⟨A.ray p,hp⟩ = if test then A.crest d else 0 := by
  by_cases t : test
  · simp only [_root_.ite_eq_left t]
    obtain ⟨g,k,x,y,e⟩ := c.1 t
    let b := br (A.ray g) (A.ray k)
    have hb : b ∈ A.F 2 v :=
      (A.tint v).two.ge ((A.tint v).contains (ray_lie _) (ray_lie _))
    have m : A.ray p - b ∈ A.F 3 v := ray_comm (A.tint v) g k p e
    refine ⟨sub_add_cancel (A.ray p) b ▸ add_mem ((A.tint v).anti (by decide) m) hb,?_⟩
    have a : A.crest d = A.symbol 2 v ⟨b,hb⟩ := by
      rw [crest, ← (A.bearing_ray g).trans x, ← (A.bearing_ray k).trans y]
      exact A.form_br (ray_lie _) (ray_lie _) hb
    rwa [a,← sub_eq_zero,← map_sub,A.symbol_zero A.two]

  · have e : A.ray p = 0 := by rw [ray,c.2 t,Adams.ray,cls_refl,euler_one]
    rw [e,_root_.ite_eq_right t]
    exact ⟨zero_mem _, map_zero _⟩


lemma singleton (d : Frame (Y.rudder v)) (r : finrank ℚ (A.X.rudder v) ≤ 2) :
    finrank ℚ (A.Gr 2 v) = 1 ∧ ∀ x, ∃ c : ℚ, c • A.crest d = x := by
  have e := finrank_span_singleton (K := ℚ) (A.crest_ne d)
  have t := (ℚ ∙ A.crest d).finrank_le
  have u := A.rank_second d
  have m : finrank ℚ (A.Gr 2 v) = 1 := by omega
  refine ⟨m,fun x => Submodule.mem_span_singleton.mp ?_⟩
  rw [Submodule.eq_top_of_finrank_eq (e.trans m.symm)]
  trivial

end Strait
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Ripple
