module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Sing.Shape.Build.ChainLow
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Sing.Cube
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.DG.Hom
import Mathlib.Algebra.BigOperators.Fin

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Sing

/-!
# Singular cubical chains

`Ch X : DG`, degree **minus** cube dimension. Integral coefficients.
Generator `cube hc` for `hc : Continuous c`, `point x` for 0-cubes.
Group free on non-degenerate cubes; `ch_induction`. Functor `push`.

General version `S.ch`, `c.gen`, `Shape.chain_ind`, `Shape.mapCh`.

Differential via prism recursion; explicit face formula `Shape.Cube.d_gen`.
-/

open scoped unitInterval
namespace Shape

variable {X Y Z : Type} {n : ℕ}
variable {S : Shape X} {T : Shape Y} {U : Shape Z}
variable {f : X → Y} {g : Y → Z}

def ch (S : Shape X) : DG where
  carrier := Build.G S
  d := Build.d
  part := Build.part
  d_d := Build.d_d
  part_d := Build.part_d
  part_part := Build.part_part
  sum_part x := let ⟨s,h⟩ := Build.sum_part x; ⟨s, h s le_rfl⟩

/-- Generator. Zero for degenerate cubes. -/
def Cube.gen (c : S.Cube n) : S.ch := Build.cell c

theorem Cube.gen_zero (c : S.Cube n) (h : Degen c) : c.gen = 0 := Build.cell_zero h

theorem Cube.part_gen (c : S.Cube n) (i) :
    S.ch.part i c.gen = if i = -n then c.gen else 0 :=
  Build.part_cell i c

theorem Cube.deg_gen (c : S.Cube n) : S.ch.Deg (-n) c.gen := by simp [DG.Deg, c.part_gen]

@[simp] theorem Cube.odd_gen (c : S.Cube n) : S.ch.odd c.gen = tw n c.gen := by
  simpa using c.deg_gen.odd

@[simp] theorem Cube.d_gen_zero (c : S.Cube 0) : S.ch.d c.gen = 0 := Build.d_zero c

@[elab_as_elim]
theorem chain_ind {p : S.ch → Prop} (x : S.ch) (zero : p 0)
    (gen : ∀ n (c : S.Cube n), p c.gen)
    (neg : ∀ x, p x → p (-x))
    (add : ∀ x y, p x → p y → p (x+y)) : p x :=
  Build.ind x zero gen neg add

variable {M : Type} [AddCommGroup M]

/-- Define an additive map on chains by specifying on nondegenerate cubes. -/
def chainLift (u : ∀ n, S.Cube n → M) : S.ch →+ M :=
  (Build.pack S).lift u

theorem chainLift_gen (u : ∀ n, S.Cube n → M) (c : S.Cube n)
    (hu : Degen c → u n c = 0) :
    chainLift u c.gen = u n c :=
  (Build.pack S).lift_basic u c hu

@[elab_as_elim]
theorem chain_ind_deg {i} {p : ∀ x, S.ch.Deg i x → Prop} (x) (hx : S.ch.Deg i x)
    (zero : p 0 (S.ch.deg_zero _))
    (gen : ∀ n (c : S.Cube n) (e : -n = i), p c.gen (c.deg_gen.cast e))
    (neg : ∀ x hx, p x hx → p (-x) hx.neg)
    (add : ∀ x y hx hy, p x hx → p y hy → p (x+y) (hx.add hy)) :
    p x hx := by
  let q (x : S.ch) := ∀ hx, p x hx
  suffices h : ∀ x, q (S.ch.part i x) from (hx.eq ▸ h x : q x) hx
  intro y
  induction y using chain_ind with
  | zero => rw [map_zero]; exact fun _ => zero
  | gen n c =>
    rw [c.part_gen]
    split
    · exact fun _ => gen _ _ (by symm; assumption)
    · exact fun _ => zero
  | neg y ih =>
    rw [map_neg]
    exact fun _ => neg _ (S.ch.deg_part _ _) (ih _)
  | add y z iy iz =>
    rw [map_add]
    exact fun _ => add _ _ (S.ch.deg_part _ _) (S.ch.deg_part _ _) (iy _) (iz _)

theorem ch_LE (S : Shape X) : S.ch.LE 0 := by
  intro i hi x hx
  induction x, hx using chain_ind_deg with
  | gen => omega
  | _ => simp [*]

@[elab_as_elim]
theorem chain_ind_dim {p : ∀ x, S.ch.Deg (-n) x → Prop} (x) (hx : S.ch.Deg (-n) x)
    (zero : p 0 (S.ch.deg_zero _))
    (gen : ∀ c : S.Cube n, p c.gen c.deg_gen)
    (neg : ∀ x hx, p x hx → p (-x) hx.neg)
    (add : ∀ x y hx hy, p x hx → p y hy → p (x+y) (hx.add hy)) :
    p x hx :=
  chain_ind_deg x hx zero
    (fun m c e => by obtain rfl : m = n := (by omega); exact gen c)
    neg add

def mapCh (hf : S.Map T f) : S.ch.Hom T.ch :=
  .mkZero (Build.push hf)
    (.of_part fun i => Build.part_push i hf)
    (Build.d_push hf)

@[simp] theorem mapCh_gen (hf : S.Map T f) (c : S.Cube n) :
    mapCh hf c.gen = (c.map hf).gen :=
  Build.push_cell hf c

@[simp] theorem mapCh_id (S : Shape X) : mapCh .id = S.ch.id := by
  ext x
  induction x using chain_ind <;> simp [*]

theorem mapCh_comp (hg : T.Map U g) (hf : S.Map T f) :
    mapCh (hg.comp hf) = (mapCh hg).comp (mapCh hf) := by
  ext x
  rw [DG.Hom.comp_apply]
  induction x using chain_ind <;> simp [*, Cube.map_map]

theorem mapCh_mapCh (hg : T.Map U g) (hf : S.Map T f) (x) :
    mapCh hg (mapCh hf x) = mapCh (hg.comp hf) x := by
  rw [mapCh_comp hg hf, DG.Hom.comp_apply]

theorem mapCh_congr {f' : X → Y} (hf : S.Map T f) (hf' : S.Map T f')
    (e : ∀ x, f x = f' x) : mapCh hf = mapCh hf' := by
  obtain rfl := funext e; rfl

/-- Prism operator. -/
def P : S.path.ch →+ S.ch := Build.P

theorem P_gen (c : S.path.Cube n) : P c.gen = c.prism.gen := Build.P_cell c

theorem part_P (i) (x : S.path.ch) :
    S.ch.part i (P x) = P (S.path.ch.part (i+1) x) :=
  Build.part_P i x

theorem deg_P : DG.OfDeg S.path.ch S.ch (-1) P :=
  .of_part fun _ _ => by simp [part_P]

@[simp] theorem odd_P (x : S.path.ch) : S.ch.odd (P x) = -P (S.path.ch.odd x) := by
  simpa using deg_P.odd x

theorem d_P (x : S.path.ch) :
    S.ch.d (P x) = mapCh (.eval 1) x - mapCh (.eval 0) x - P (S.path.ch.d x) :=
  Build.d_P x

theorem mapCh_P (hf : S.Map T f) (x) :
    mapCh hf (P x) = P (mapCh hf.path x) :=
  Build.push_P hf x

@[simp] theorem P_constPath (x : S.ch) : P (mapCh .constPath x) = 0 :=
  Build.P_constPath x

/-- Cubical differential on generators. -/
theorem Cube.d_gen (c : S.Cube (n+1)) :
    S.ch.d c.gen = ∑ i : Fin (n+1), tw i.val ((c.face i 1).gen - (c.face i 0).gen) := by
  induction n generalizing X with
  | zero =>
    obtain ⟨c,rfl⟩ : ∃ b, b.prism = c := ⟨c.curry, by simp⟩
    rw [← P_gen, d_P]
    simp [face_zero_prism]
  | succ n ih =>
    obtain ⟨c,rfl⟩ : ∃ b, b.prism = c := ⟨c.curry, by simp⟩
    rw [← P_gen, d_P, ih c]
    conv_rhs => rw [Fin.sum_univ_succ]
    simp [face_zero_prism, face_succ_prism, P_gen]
    rw [Finset.sum_add_distrib, Finset.sum_neg_distrib]
    abel

@[elab_as_elim]
theorem prism_ind {p : ∀ (X : Type) (S : Shape X), S.ch → Prop}
    (X : Type) (S : Shape X) (x : S.ch)
    (zero : ∀ X S, p X S 0)
    (gen : ∀ X S (c : S.Cube 0), p X S c.gen)
    (prism : ∀ X S (z : S.path.ch), p _ _ z → p X S (P z))
    (neg : ∀ X S x, p X S x → p X S (-x))
    (add : ∀ X S x y, p X S x → p X S y → p X S (x+y)) :
    p X S x :=
  chain_ind x (zero _ _) (fun n c => by
    clear x
    induction n generalizing X with
    | zero => exact gen _ _ _
    | succ _ ih =>
      rw [← c.prism_curry, ← P_gen]
      exact prism _ _ _ (ih _ _ _)) (neg _ _) (add _ _)

end Shape

/-- Cubical singular chains (`ℤ`). -/
abbrev Ch (X : Type) [TopologicalSpace X] := (space X).ch

variable {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
variable {n : ℕ} {f : X → Y} {g : Y → Z}

def cube {c : Box n → X} (hc : Continuous c) : Ch X := Shape.Cube.gen ⟨c, hc⟩

theorem cube_congr {c b : Box n → X} (hc : Continuous c) (hb : Continuous b)
    (e : ∀ x, c x = b x) : cube hc = cube hb := by
  obtain rfl := funext e; rfl

theorem cube_zero {c : Box n → X} (hc : Continuous c) (h : Degen c) :
    cube hc = 0 := Shape.Cube.gen_zero _ h

theorem deg_cube {c : Box n → X} (hc : Continuous c) :
    (Ch X).Deg (-n) (cube hc) := Shape.Cube.deg_gen _

theorem d_cube {c : Box (n+1) → X} (hc : Continuous c) :
    (Ch X).d (cube hc) = ∑ i : Fin (n+1), tw i.val
      (cube (hc.comp (Blends.ins i 1).continuous) -
       cube (hc.comp (Blends.ins i 0).continuous)) :=
  Shape.Cube.d_gen ⟨c, hc⟩

def point (x : X) : Ch X := cube (c := fun _ : Box 0 => x) continuous_const

theorem deg_point (x : X) : (Ch X).Deg 0 (point x) := deg_cube (n := 0) _

@[simp] theorem d_point (x : X) : (Ch X).d (point x) = 0 := Shape.Cube.d_gen_zero _

theorem cube_eq_point {c : Box 0 → X} (hc : Continuous c) :
    cube hc = point (c 0) :=
  cube_congr _ _ fun _ => congrArg c (Subsingleton.elim ..)

def edge {γ : unitInterval → X} (h : Continuous γ) : Ch X :=
  cube (n := 1) (h.comp (continuous_apply 0))

theorem deg_edge {γ : unitInterval → X} (h : Continuous γ) :
    (Ch X).Deg (-1) (edge h) := deg_cube (n := 1) _

@[simp] theorem d_edge {γ : unitInterval → X} (h : Continuous γ) :
    (Ch X).d (edge h) = point (γ 1) - point (γ 0) := by
  rw [edge, d_cube]
  simp [cube_eq_point]

theorem edge_congr {γ δ : unitInterval → X} (h : Continuous γ) (k : Continuous δ)
    (e : ∀ t, γ t = δ t) : edge h = edge k := by
  obtain rfl := funext e; rfl

@[simp] theorem edge_const (x : X) : edge (γ := fun _ => x) continuous_const = 0 :=
  cube_zero _ (.const x)

@[elab_as_elim]
theorem ch_induction {p : Ch X → Prop} (x : Ch X)
    (zero : p 0)
    (cube : ∀ n (c : Box n → X) (hc : Continuous c), p (cube hc))
    (neg : ∀ x, p x → p (-x))
    (add : ∀ x y, p x → p y → p (x+y)) :
    p x :=
  Shape.chain_ind x zero (fun n c => cube n c c.good) neg add

@[elab_as_elim]
theorem ch_induction_dim {p : ∀ x, (Ch X).Deg (-n) x → Prop} (x) (hx : (Ch X).Deg (-n) x)
    (zero : p 0 ((Ch X).deg_zero _))
    (cube : ∀ (c : Box n → X) (hc : Continuous c), p (cube hc) (deg_cube hc))
    (neg : ∀ x hx, p x hx → p (-x) hx.neg)
    (add : ∀ x y hx hy, p x hx → p y hy → p (x+y) (hx.add hy)) :
    p x hx :=
  Shape.chain_ind_dim x hx zero (fun c => cube c c.good) neg add

def push (hf : Continuous f) : (Ch X).Hom (Ch Y) :=
  Shape.mapCh (space_map hf)

@[simp] theorem push_cube (hf : Continuous f) {c : Box n → X} (hc : Continuous c) :
    push hf (cube hc) = cube (hf.comp hc) :=
  Shape.mapCh_gen _ _

@[simp] theorem push_point (hf : Continuous f) (x) :
    push hf (point x) = point (f x) :=
  push_cube _ _

@[simp] theorem push_edge (hf : Continuous f) {γ : unitInterval → X} (h : Continuous γ) :
    push hf (edge h) = edge (hf.comp h) :=
  push_cube _ _

@[simp] theorem push_id : push continuous_id = (Ch X).id :=
  Shape.mapCh_id _

theorem push_comp (hg : Continuous g) (hf : Continuous f) :
    push (hg.comp hf) = (push hg).comp (push hf) :=
  Shape.mapCh_comp _ _

theorem push_push (hg : Continuous g) (hf : Continuous f) (x) :
    push hg (push hf x) = push (hg.comp hf) x :=
  Shape.mapCh_mapCh _ _ _

theorem push_congr {f' : X → Y} (hf : Continuous f) (hf' : Continuous f')
    (e : ∀ x, f x = f' x) : push hf = push hf' :=
  Shape.mapCh_congr _ _ e

theorem Ch_LE (X : Type) [TopologicalSpace X] : (Ch X).LE 0 :=
  Shape.ch_LE _

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Sing
