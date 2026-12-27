module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Raw.Sheet.Act
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Raw.Sheet.Seed
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.EW.Generators

/-!
# From wiring to scalar sections with label-dependent coefficients

A cochain representative (homogeneous tuple rule) with its dial
incorporated will give an arrow out of the wiring, labelled pointwise
at every input. Use finite coefficients one input at a time, then
the universal property of wiring on arbitrary abelian groups.
-/

public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Raw
open _root_.CategoryTheory CategoryTheory Limits

variable {C : P4.Context} {n n' : Node}

lemma Node.glob_empty_le (n : Node) : glob ∅ ≤ n := by
  cases n with
  | glob S => exact .enlarge (Finset.empty_subset _)
  | laur => exact .toLaur ..
  | disc => exact .toDisc (Finset.notMem_empty _)

namespace Sheet

section
variable (D : Sheet C) (a : Wheel C n)

/-- Wiring to scalar sections, for finite coefficients. -/
@[expose] def supply : FAb.incl ⋙ D.W ⟶ D.V a :=
  D.seed a.val ≫ D.jump a.val n.glob_empty_le

variable {D a} {E : Sheet C} {b : Wheel C n'}

@[reassoc] lemma supply_move
    (d : D ≤ E) (e : n ≤ n') (h : a.val ≤ b.val) :
    D.supply a ≫ move d e h =
    Functor.whiskerLeft _ (inc d) ≫ E.supply b := by
  unfold supply move
  dsimp only
  rw [Category.assoc, jump_jump_assoc, ← Pass.change_jump,
    seed_change_assoc]

end

open Preadditive
variable (D : Sheet C) (a : Wheel C n) {M N P : FAb}

@[expose] def tap (M : FAb) : D.W.obj M.obj ⟶ (D.V a).obj M :=
  (D.supply a).app M

@[reassoc] lemma map_tap (f : M ⟶ N) :
    D.W.map f.hom ≫ D.tap a N = D.tap a M ≫ (D.V a).map f :=
  (D.supply a).naturality _

@[reassoc] lemma tap_move {D E : Sheet C} {a : Wheel C n} {b : Wheel C n'}
    (d : D ≤ E) (e : n ≤ n') (h : a.val ≤ b.val) (M) :
    D.tap a M ≫ (move d e h).app M = (inc d).app M.obj ≫ E.tap b M :=
  NatTrans.congr_app (supply_move d e h) _

attribute [local instance 10] AddCommGroup.toIntModule

private abbrev Boxed (N : FAb) :=
  FAb.of (ModuleCat.of ℤ (N.obj → N.obj))

private def project (N : FAb) (u : N.obj) : Boxed N ⟶ N :=
  ⟨ModuleCat.ofHom (LinearMap.proj u)⟩

/-- Map corresponding to one vector label. -/
def pulse (N : FAb) (u : Paint → N.obj) :
    D.W.obj EW.Z ⟶ (D.V a).obj N :=
  EW.gen (M := (Boxed N).obj) D.W id ≫ D.tap a (Boxed N) ≫
    D.act a (fun x => project N (u x))

private def hit (m : M.obj) (f : Paint → (M ⟶ N)) :
    D.W.obj EW.Z ⟶ (D.V a).obj N :=
  EW.gen D.W m ≫ D.tap a M ≫ D.act a f

private lemma hit_pre {f : Paint → (M ⟶ N)}
    (hf : n.Label a.val.face f) (p : P.obj) (e : P ⟶ M) :
    D.hit a (e.hom p) f = D.hit a p (fun x => e ≫ f x) := by
  rw [hit,hit, ← act_act D a (Node.Label.const e) hf, act_const,
    ← EW.gen_map, Category.assoc, map_tap_assoc]

private lemma hit_eq {f : Paint → (M ⟶ N)} {g : Paint → (P ⟶ N)}
    (hf : n.Label a.val.face f) (hg : n.Label a.val.face g)
    (m : M.obj) (p : P.obj)
    (h : ∀ x, Good a.val x → (f x).hom m = (g x).hom p) :
    D.hit a m f = D.hit a p g := by
  let S := ℤ ∙ (m,p)
  let U := FAb.of (ModuleCat.of ℤ S)
  let e : U ⟶ M := ⟨ModuleCat.ofHom ((LinearMap.fst ..).comp S.subtype)⟩
  let k : U ⟶ P := ⟨ModuleCat.ofHom ((LinearMap.snd ..).comp S.subtype)⟩
  let u : U.obj := ⟨(m,p), Submodule.mem_span_singleton_self _⟩
  change D.hit a (e.hom u) f = D.hit a (k.hom u) g
  rw [hit_pre _ _ hf, hit_pre _ _ hg, hit, hit]
  rw [D.act_ext a (hf.map (e ≫ ·)) (hg.map (k ≫ ·))]
  intro x hx
  apply FAb.hom_ext
  rintro ⟨v,hv⟩
  let j := (f x).hom.hom.comp (LinearMap.fst ℤ _ P.obj)
  let l := (g x).hom.hom.comp (LinearMap.snd ℤ M.obj _)
  have hl : S ≤ LinearMap.eqLocus j l :=
    Submodule.span_le.mpr (Set.singleton_subset_iff.mpr (h x hx))
  exact hl hv

lemma pulse_ext {u v : Paint → N.obj}
    (hu : n.Label a.val.face u) (hv : n.Label a.val.face v)
    (h : ∀ x, Good a.val x → u x = v x) :
    D.pulse a N u = D.pulse a N v :=
  hit_eq D a (hu.map (project N)) (hv.map (project N))
    (M := Boxed N) (P := Boxed N) id id h

lemma pulse_of (m : M.obj) {f : Paint → (M ⟶ N)}
    (hf : n.Label a.val.face f) :
    D.pulse a N (fun x => (f x).hom m) =
    EW.gen D.W m ≫ D.tap a M ≫ D.act a f :=
  hit_eq D a (hf.map (fun t => project N (t.hom m))) hf id m (fun _ _ => rfl)

lemma pulse_add {u v : Paint → N.obj}
    (hu : n.Label a.val.face u) (hv : n.Label a.val.face v) :
    D.pulse a N (fun x => u x + v x) = D.pulse a N u + D.pulse a N v := by
  have hx := D.pulse_of a id (hu.zip hv (fun r s => project N r + project N s))
  change D.pulse a N (fun x => u x + v x) = _ at hx
  rw [hx, act_add D a (hu.map _) (hv.map _), comp_add, comp_add]
  rfl

@[reassoc] lemma pulse_act {u : Paint → M.obj} {g : Paint → (M ⟶ N)}
    (hu : n.Label a.val.face u) (hg : n.Label a.val.face g) :
    D.pulse a M u ≫ D.act a g = D.pulse a N (fun x => (g x).hom (u x)) := by
  rw [pulse, Category.assoc, Category.assoc, act_act D a (hu.map _) hg]
  exact (D.pulse_of a id (hu.zip hg (fun r f => project M r ≫ f))).symm

lemma pulse_const (x : N.obj) :
    D.pulse a N (fun _ => x) = EW.gen D.W x ≫ D.tap a N := by
  have h := D.pulse_of a x (Node.Label.const (𝟙 N))
  rw [act_const, CategoryTheory.Functor.map_id, Category.comp_id] at h
  exact h

@[reassoc] lemma gen_inc {D E : Sheet C} (d : D ≤ E) {X} (x : (X : ModuleCat.{0} ℤ)) :
    EW.gen D.W x ≫ (inc d).app X = (inc d).app EW.Z ≫ EW.gen E.W x :=
  (inc d).naturality (EW.elt x)

@[reassoc] lemma pulse_move {D E : Sheet C} {a : Wheel C n} {b : Wheel C n'}
    (d : D ≤ E) (e : n ≤ n') (h : a.val ≤ b.val)
    {u : Paint → N.obj} (hu : n.Label a.val.face u) :
    D.pulse a N u ≫ (move d e h).app N = (inc d).app EW.Z ≫ E.pulse b N u := by
  rw [pulse,pulse, Category.assoc, Category.assoc,
    act_move d e h (hu.map (project N)), tap_move_assoc, gen_inc_assoc]

variable {X Y : ModuleCat.{0} ℤ}

open Classical in
/-- Emit vector-labelled wiring maps. -/
def emit (N : FAb) (f : Paint → (X ⟶ N.obj)) :
    D.W.obj X ⟶ (D.V a).obj N :=
  if h : ∀ x, n.Label a.val.face (fun p => f p x) then
    EW.desc D.W (AddMonoidHom.mk' (fun x => D.pulse a N (fun p => f p x)) (by
      intro x y
      rw [← pulse_add _ _ (h x) (h y)]
      simp))
  else 0

variable {f g : Paint → (X ⟶ N.obj)}

@[reassoc] lemma gen_emit
    (hf : ∀ x, n.Label a.val.face (fun p => f p x)) (x : X) :
    EW.gen D.W x ≫ D.emit a N f = D.pulse a N (fun p => f p x) := by
  rw [emit,dite_eq_left hf,EW.gen_desc]
  rfl

lemma emit_ext
    (hf : ∀ x, n.Label a.val.face (fun p => f p x))
    (hg : ∀ x, n.Label a.val.face (fun p => g p x))
    (h : ∀ p, Good a.val p → f p = g p) :
    D.emit a N f = D.emit a N g := by
  apply EW.ext
  intro x
  rw [gen_emit _ _ hf, gen_emit _ _ hg]
  apply pulse_ext D a (hf x) (hg x)
  intro p hp
  rw [h p hp]

lemma emit_const (N : FAb) (f : X ⟶ N.obj) :
    D.emit a N (fun _ => f) = D.W.map f ≫ D.tap a N := by
  apply EW.ext
  intro x
  rw [gen_emit D a (f := fun _ => f) (fun _ => .const _), pulse_const, EW.gen_map_assoc]

lemma emit_add
    (hf : ∀ x, n.Label a.val.face (fun p => f p x))
    (hg : ∀ x, n.Label a.val.face (fun p => g p x)) :
    D.emit a N (fun p => f p + g p) = D.emit a N f + D.emit a N g := by
  apply EW.ext
  intro x
  rw [gen_emit D a (N := N) (f := fun p => f p + g p)
        (fun y => (hf y).zip (hg y) (· + ·)),
    comp_add, gen_emit D a hf, gen_emit D a hg]
  exact pulse_add D a (hf x) (hg x)

@[reassoc] lemma map_emit
    (e : Y ⟶ X) (hf : ∀ x, n.Label a.val.face (fun p => f p x)) :
    D.W.map e ≫ D.emit a N f = D.emit a N (fun p => e ≫ f p) := by
  apply EW.ext
  intro x
  rw [EW.gen_map_assoc, gen_emit D a hf, gen_emit D a (N := N) (f := fun p => e ≫ f p)
    (fun y => hf (e y))]
  rfl

@[reassoc] lemma emit_act {g : Paint → (N ⟶ M)}
    (hf : ∀ x, n.Label a.val.face (fun p => f p x))
    (hg : n.Label a.val.face g) :
    D.emit a N f ≫ D.act a g = D.emit a M (fun p => f p ≫ (g p).hom) := by
  apply EW.ext
  intro x
  rw [gen_emit_assoc D a hf, gen_emit D a (f := fun p => f p ≫ (g p).hom)
    (fun y => (hf y).zip hg (fun t u => u.hom t))]
  exact pulse_act D a (hf x) hg

@[reassoc] lemma emit_move {D E : Sheet C} {a : Wheel C n} {b : Wheel C n'}
    (d : D ≤ E) (e : n ≤ n') (h : a.val ≤ b.val)
    (hf : ∀ x, n.Label a.val.face (fun p => f p x)) :
    D.emit a N f ≫ (move d e h).app N = (inc d).app X ≫ E.emit b N f := by
  apply EW.ext
  intro x
  rw [gen_emit_assoc D a hf, gen_inc_assoc, gen_emit _ _ (fun x => (hf x).mono e h.1),
    pulse_move d e h (hf x)]

end Sheet
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Raw
