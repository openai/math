module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Ripple.Second

/-! # Maps on based loops, descent and leading terms -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Ripple

open Function Common TruncPath Cord
open scoped TensorProduct


open Adams CategoryTheory Wake
open scoped Common.Analytic

namespace Strait
variable {h : ℕ} {Y : QP Qbar} (A B : Strait h Y)
variable {i j n : ℕ} {v : meshAlg.V}
variable {c : ℚ}

/-- Raw action from a geometric map or transport on loops. -/
structure Tow (v) (c : ℚ) where
  loop : A.Loops v → B.Loops v
  pull : A.raw v →ₗ[ℚ] B.raw v
  on_loop : ∀ g, pull (cls ℚ h g) = cls ℚ h (loop g)
  unit : pull 1 = 1
  mul : ∀ x y, pull (x*y) = pull x * pull y
  scale : ∀ g, B.sight (loop g) = c • A.sight g

namespace Tow
variable {A B} (t : A.Tow B v c)

lemma bearing (x) : B.bearing v (t.pull x) = c • A.bearing v x := by
  change P ℚ h (A.pt v) (A.pt v) at x
  induction x with
  | cls g => rw [t.on_loop,bearing_cls,bearing_cls,t.scale]
  | zero => rw [map_zero,map_zero,map_zero,smul_zero]
  | add _ _ i j => rw [map_add,map_add,map_add,i,j,smul_add]
  | smul d _ i => rw [map_smul,map_smul,map_smul,i,smul_comm d]

lemma map_euler (x) : t.pull (euler x) = euler (t.pull x) :=
  Adams.comm _ t.mul (fun g => ⟨_,(t.on_loop g).symm⟩) _

lemma map_ray (g) : t.pull (A.ray g) = B.ray (t.loop g) := by
  unfold Strait.ray Adams.ray
  rw [t.map_euler,t.on_loop]


lemma map_lie {x} (hx : x ∈ lie) : t.pull x ∈ lie := by
  rw [← euler_eq hx,t.map_euler]
  exact euler_lie _

lemma flows : (A.tint v).Flows (B.tint v) t.pull where
  unit := t.unit
  mul := t.mul
  first _ := t.map_lie
  second x hx := ⟨t.map_lie hx.1,show B.bearing v (t.pull x) = 0 from
    (t.bearing x).trans (by rw [show A.bearing v x = 0 from hx.2,smul_zero])⟩

lemma map_F {x} (hx : x ∈ A.F i v) : t.pull x ∈ B.F i v :=
  t.flows.map_W hx

def castOff : A.L v →ₗ[ℚ] B.L v :=
  dropThrough (A.onto v) (B.p v ∘ₗ t.pull)

lemma desc (x) : t.castOff (A.p v x) = B.p v (t.pull x) := by
  refine drop_apply (A.onto v) (B.p v ∘ₗ t.pull) ?_ _
  intro z
  rw [LinearMap.comp_apply,A.p_zero,B.p_zero, ← t.map_euler]
  exact fun hz => t.map_F hz

def move : A.wake.moves B.wake v :=
  ⟨t.castOff, by
    rintro i _ ⟨x,hx,rfl⟩
    exact ⟨t.pull x, t.map_F hx, (t.desc x).symm⟩⟩

lemma map_bracket (x y) :
    t.castOff (A.bracket v x y) = B.bracket v (t.castOff x) (t.castOff y) := by
  obtain ⟨x,rfl⟩ := A.onto v x
  obtain ⟨y,rfl⟩ := A.onto v y
  rw [A.bracket_p,t.desc,t.desc,t.desc,B.bracket_p,t.flows.map_br,t.map_euler,t.map_euler]

lemma brackets : OnBrackets t.move :=
  onBrackets_of_exact t.map_bracket

abbrev gr (i) : A.Gr i v →ₗ[ℚ] B.Gr i v :=
  grade i t.move

lemma gr_symbol (x : A.F i v) :
    t.gr i (A.symbol i v x) = B.symbol i v ⟨t.pull x.val,t.map_F x.property⟩ := by
  simp only [gr,symbol,LinearMap.comp_apply,grade_gr]
  exact congrArg _ (Subtype.ext (t.desc _))

lemma gr_handle (y) :
    t.gr 1 (A.handle v y) = c • B.handle v y := by
  obtain ⟨x,rfl⟩ := A.bearing_onto v y
  rw [← map_smul,← t.bearing,handle_stem,handle_stem]
  simp only [gr,stem,LinearMap.comp_apply,grade_gr]
  exact congrArg _ (Subtype.ext (t.desc _))


lemma gr_form (hc : c=1) (x y) :
    t.gr 2 (A.omegaForm v x y) = B.omegaForm v x y := by
  subst c
  have e := t.brackets (show 1+1=2 from rfl) (A.handle v x) (A.handle v y)
  rw [show grade 1 t.move = t.gr 1 from rfl,t.gr_handle,t.gr_handle,one_smul,one_smul] at e
  exact e

section Square
variable {A' B' : Strait h Y} {c' d d' : ℚ}
  (u : A.Tow A' v d) (w : B.Tow B' v d') (t' : A'.Tow B' v c')
  (sq : ∀ g, w.loop (t.loop g) = t'.loop (u.loop g))
include sq

lemma sq_pull (x) : w.pull (t.pull x) = t'.pull (u.pull x) := by
  change P ℚ h (A.pt v) (A.pt v) at x
  induction x with
  | cls g => rw [t.on_loop,w.on_loop,u.on_loop,t'.on_loop,sq]
  | zero => rw [map_zero,map_zero,map_zero,map_zero]
  | add _ _ i j => rw [map_add,map_add,map_add,map_add,i,j]
  | smul _ _ i => rw [map_smul,map_smul,map_smul,map_smul,i]

lemma sq_gr (x) : w.gr i (t.gr i x) = t'.gr i (u.gr i x) := by
  obtain ⟨z,rfl⟩ := A.symbol_onto _ _ x
  rw [gr_symbol,gr_symbol,gr_symbol,gr_symbol]
  exact congrArg _ (Subtype.ext (t.sq_pull u w t' sq _))

end Square

end Tow

/-! Nilpotence criterion for transport. -/

abbrev S (v) (i : ℕ) : Submodule ℚ (A.raw v) := (A.tint v).S i

lemma S_all : A.S v 0 = ⊤ :=
  top_unique (fun _ _ => (A.tint v).hue.length_shade 0 trivial)

lemma S_end {x} (hx : x ∈ A.S v (h+1)) : A.p v x = 0 :=
  (A.p_zero _).mpr ((A.tint v).hue.shade_euler hx)

lemma S_mul (g : A.Loops v) {x} (hx : x ∈ A.S v i) :
    x * cls ℚ h g - x ∈ A.S v (i+1) := by
  have e := (A.tint v).hue.shade_mul hx
    ((A.tint v).hue.length_shade 1 (cls_sub_one g))
  rwa [mul_sub,mul_one] at e

lemma Tow.raises {A : Strait h Y} (t : A.Tow A v 1)
    (same : ∀ z, t.gr 2 z = z) {x} (hx : x ∈ A.S v i) :
    t.pull x - x ∈ A.S v (i+1) := by
  refine t.flows.compare_S (A.tint v).id_flows ?_ ?_ hx
  · intro y hy
    refine ⟨sub_mem (t.map_lie hy) hy, ?_⟩
    change A.bearing v (t.pull y - y) = 0
    rw [map_sub,t.bearing,one_smul,sub_self]
  · intro y hy
    have k := same (A.symbol 2 v ⟨y,(A.tint v).two.ge hy⟩)
    rwa [gr_symbol,← sub_eq_zero,← map_sub,A.symbol_zero A.two] at k

structure Route (c : ℚ) where
  atV : ∀ v, A.Tow B v c
  hom : A.raw.Hom B.raw (fun v => (atV v).pull)

namespace Route
variable {A B} (t : A.Route B c)

lemma hom_move : A.L.Hom B.L (fun v => (t.atV v).move.val) :=
  A.hom.of_surjective A.onto
    ((B.hom.comp t.hom).congr_apply (fun v x => ((t.atV v).desc x).symm))

lemma hom_gr (i) : (A.Gr i).Hom (B.Gr i) (fun v => (t.atV v).gr i) :=
  Wake.hom_grade t.hom_move i

end Route

variable (f : A.X ⟶ B.X) (hf : A.x ≫ f = B.x)

abbrev sendLoop (hf : A.x ≫ f = B.x) (g : A.Loops v) : B.Loops v :=
  send (f.pt _).hom (f.tip_eq hf _) (f.tip_eq hf _) g

def route (scale : ∀ v (g : A.Loops v), B.sight (A.sendLoop B f hf g) = c • A.sight g) :
    A.Route B c where
  atV v := {
    loop := A.sendLoop B f hf
    pull := mapTo (f.pt _).hom (f.tip_eq hf _) (f.tip_eq hf _)
    on_loop _ := mapTo_cls ..
    unit := mapTo_one ..
    mul := mapTo_comp _ _ (f.tip_eq hf _) _
    scale := scale v
  }
  hom := f.path placeAlg h hf hf

end Strait

lemma trace_through
    {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
    {a : X} {b : Y} (f : C(X,Y)) (g : C(Y,Z)) (k : C(X,Z)) (hf : f a = b)
    (eq : ∀ x, g (f x) = k x) (p : Arc a a) :
    traceOf ((send f hf hf p).map g) = traceOf (p.map k) := by
  have e : k a = g b := by rw [← eq, hf]
  rw [← send_rfl, send_comp (ha'' := e) (hb'' := e) eq]
  exact trace_cast ..

lemma trace_square
    {X Y Z U : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z] [TopologicalSpace U]
    {a : X} {b : Y} (f : C(X,Y)) (g : C(Y,Z)) (i : C(X,U)) (j : C(U,Z)) (hf : f a = b)
    (eq : ∀ x, g (f x) = j (i x)) (p : Arc a a) :
    traceOf ((send f hf hf p).map g) = traceOf ((p.map i).map j) := by
  rw [trace_through f g (j.comp i) hf eq]
  exact congrArg _ Path.Homotopic.Quotient.map_comp

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Ripple
