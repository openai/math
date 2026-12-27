module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Recipe
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.TorusDescent

/-! Descent via unit cocycles. For each affine test, we form the descended
line explicitly as the compatible families of coordinates, identifying it with
the fixed module of an ordinary faithfully-flat descent cocycle by restriction
to one ff cover. -/

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common

set_option autoImplicit false
open CategoryTheory

variable {R S : Type} [CommRing R] [CommRing S]

variable {X : Sch R}

lemma Sch.Arg.scalar_descent {p q : X.Arg} {i : p ⟶ q} (hi : i.FF) (x : q)
    (h : ∀ {r} (a b : q ⟶ r), i ≫ a = i ≫ b → a.φ x = b.φ x) :
    ∃ y, i.φ y = x := Sch.Arg.descend_ff (Y := (GS.Ga R).space) hi x h

namespace Ctx.Code

variable {C : Ctx X}

/-- A compatible family of coordinates at all local lifts. -/
structure Coords (c : C.Code) (p : X.Arg) where
  val {q : X.Arg} (i : p ⟶ q) (s : C q) : q
  compatible {q r : X.Arg} (i : p ⟶ q) (s : C q) (a : q ⟶ r) (t : C r) :
    a.φ (val i s) * (c.app (C.map a s) t : r) = val (i ≫ a) t

variable {c : C.Code} {p q r z w : X.Arg} {i : p ⟶ q}

@[ext] lemma Coords.ext {v u : Coords c p}
    (h : ∀ (q : X.Arg) (i : p ⟶ q) (s), v.val i s = u.val i s) : v = u := by
  cases v; cases u; congr; funext; apply h

lemma Coords.naturality (v : Coords c p) (i : p ⟶ q) (s : C q) (a : q ⟶ r) :
    a.φ (v.val i s) = v.val (i ≫ a) (C.map a s) := by
  rw [← v.compatible i s a, app_self]; simp

/-- Move a coordinate to another lift. -/
def move (c : C.Code) (s : C q) (x : q) (a : q ⟶ r) (t : C r) : r :=
  a.φ x * (c.app (C.map a s) t : r)

@[simp] lemma move_map (s : C q) (x : q) (a : q ⟶ r) :
    c.move s x a (C.map a s) = a.φ x := by simp [move]

lemma move_move (s : C q) (x : q) (a : q ⟶ r) (t : C r)
    (b : r ⟶ z) (u : C z) :
    c.move t (c.move s x a t) b u = c.move s x (a ≫ b) u := by
  unfold move
  have e := congrArg Units.val (c.naturality b (C.map a s) t)
  change _ = b.φ _ at e
  rw [map_mul,← e,mul_assoc,← Units.val_mul,cocycle,C.map_map]
  rfl

lemma move_naturality (s : C q) (x : q) (a : q ⟶ r) (t : C r)
    (b : r ⟶ z) :
    b.φ (c.move s x a t) = c.move s x (a ≫ b) (C.map b t) := by
  rw [← move_move (t := t),move_map]

def Fixed (c : C.Code) (i : p ⟶ q) (s : C q) (x : q) : Prop :=
  ∀ {r} (a b : q ⟶ r), i ≫ a = i ≫ b → c.move s x a (C.map b s) = b.φ x

def Sat (c : C.Code) (i : p ⟶ q) (s : C q) (x : q)
    (j : p ⟶ r) (t : C r) (y : r) : Prop :=
  ∀ {z} (a : q ⟶ z) (b : r ⟶ z), i ≫ a = j ≫ b → c.move s x a (C.map b t) = b.φ y

lemma Coords.sat (v : Coords c p) (i : p ⟶ q) (s : C q)
    (j : p ⟶ r) (t : C r) : c.Sat i s (v.val i s) j t (v.val j t) := by
  intro z a b e
  rw [move,v.compatible,e,v.naturality]

lemma Coords.fixed (v : Coords c p) (i : p ⟶ q) (s : C q) :
    c.Fixed i s (v.val i s) := v.sat i s i s

variable {s : C q} {x : q} {j : p ⟶ r} {t : C r} {y : r}

lemma Sat.iff_move :
    c.Sat i s x j t y ↔
    ∀ {z} (a : q ⟶ z) (b : r ⟶ z), i ≫ a = j ≫ b → ∀ u, c.move s x a u = c.move t y b u := by
  constructor
  · intro h z a b e u
    rw [← Category.comp_id a,← Category.comp_id b,← move_move (t := C.map b t),h a b e,
        ← move_move (a := b) (t := C.map b t),move_map]
  · intro h z a b e
    rw [h a b e,move_map]

lemma Fixed.move_eq (h : c.Fixed i s x)
    (a b : q ⟶ r) (e : i ≫ a = i ≫ b) (u) : c.move s x a u = c.move s x b u :=
  Sat.iff_move.mp h _ _ e _

lemma Sat.map (h : c.Sat i s x j t y) (a : r ⟶ z) (u : C z) :
    c.Sat i s x (j ≫ a) u (c.move t y a u) := by
  rw [iff_move]
  intro w b d e v
  rw [move_move]
  exact iff_move.mp h _ _ e _

lemma Sat.unique (hi : i.FF)
    (h : c.Sat i s x j t y) {y'} (h' : c.Sat i s x j t y') : y = y' := by
  obtain ⟨_,a,b,hb,e⟩ := Sch.Arg.ff_square hi j
  exact hb.injective ((h a b e).symm.trans (h' a b e))

lemma Coords.uniq (hi : i.FF) (s : C q) {v u : Coords c p}
    (h : v.val i s = u.val i s) : v = u :=
  ext fun _ j t => Sat.unique hi (v.sat i s j t) (by rw [h]; exact u.sat i s j t)

lemma Fixed.exists_sat (h : c.Fixed i s x) (hi : i.FF) (j : p ⟶ r) (t : C r) :
    ∃ y, c.Sat i s x j t y := by
  obtain ⟨z,a,b,hb,e⟩ := Sch.Arg.ff_square hi j
  obtain ⟨y,hy⟩ := Sch.Arg.scalar_descent hb (c.move s x a (C.map b t)) (by
    intro w k l g
    rw [move_naturality,move_naturality,C.map_map,C.map_map,g]
    apply h.move_eq
    rw [← Category.assoc,← Category.assoc,e,Category.assoc,g,Category.assoc])
  refine ⟨y,?_⟩
  intro w k l g
  obtain ⟨_,d,f,hf,df⟩ := Sch.Arg.ff_square hb l
  apply hf.injective
  rw [move_naturality,C.map_map]
  change _ = (l ≫ f).φ y
  rw [← df, Sch.Arg.comp_φ,RingHom.comp_apply,hy,move_naturality,C.map_map]
  apply h.move_eq
  rw [← Category.assoc,← Category.assoc,g,e,Category.assoc,Category.assoc,df]

lemma Fixed.lift (h : c.Fixed i s x) (hi : i.FF) :
    ∃ v : Coords c p, v.val i s = x := by
  choose y hy using fun {r : X.Arg} (j : p ⟶ r) t => h.exists_sat hi j t
  exact ⟨⟨y,fun _ _ _ _ => Sat.unique hi (Sat.map (hy _ _) _ _) (hy _ _)⟩,
    Sat.unique hi (hy _ _) h⟩

namespace Coc

variable {T U V : Type} [CommRing T] [CommRing U] [CommRing V]
  [Algebra p T] [Algebra p U] [Algebra p V]

abbrev pt (p : X.Arg) (T : Type) [CommRing T] [Algebra p T] : X.Arg :=
  p.under (.of (algebraMap p T))

abbrev arr (p : X.Arg) (T : Type) [CommRing T] [Algebra p T] : p ⟶ pt p T := p.to _

def hom (a : T →ₐ[p] U) : pt p T ⟶ pt p U :=
  Sch.Arg.factor (arr p T) (arr p U) a.toRingHom a.comp_algebraMap

lemma arr_hom (a : T →ₐ[p] U) : arr p T ≫ hom a = arr p U :=
  Sch.Arg.hom_ext a.comp_algebraMap

variable (c) (t : C (pt p T))

def cocycle : UnitCocycle p T where
  c a b := (c.app (C.map (hom a) t) (C.map (hom b) t)).val
  self _ := by rw [app_self]; rfl
  trans _ _ _ := congrArg Units.val (c.cocycle _ _ _)
  map a b d := by
    have e := c.naturality (hom d) (C.map (hom a) t) (C.map (hom b) t)
    rw [C.map_map,C.map_map] at e
    exact congrArg Units.val e.symm

open scoped TensorProduct
open Algebra.TensorProduct (includeLeft includeRight)

lemma fixed_eq {v : T} (h : v ∈ (cocycle c t).fixed)
    (j : p ⟶ q) (a b : pt p T ⟶ q) (ha : arr p T ≫ a = j) (hb : arr p T ≫ b = j) :
    c.move t v a (C.map b t) = b.φ v := by
  induction j using Sch.Arg.under_induction with
  | _ U =>
    let := U.ι.toAlgebra
    let α : T →ₐ[p] U := ⟨a.φ, DFunLike.congr_fun (congrArg Sch.Arg.Hom.φ ha)⟩
    let β : T →ₐ[p] U := ⟨b.φ, DFunLike.congr_fun (congrArg Sch.Arg.Hom.φ hb)⟩
    exact (cocycle c t).fixed_eq h α β

lemma fixed_iff (v : T) :
    v ∈ (cocycle c t).fixed ↔ c.Fixed (arr p T) t v := by
  refine ⟨fun h _ a b e => fixed_eq c t h _ a b e rfl, fun h => ?_⟩
  let a : T →ₐ[p] T ⊗[p] T := includeLeft
  let b : T →ₐ[p] T ⊗[p] T := includeRight
  change (cocycle c t).δ v = b v
  rw [UnitCocycle.δ_formula]
  exact h (hom a) (hom b) ((arr_hom a).trans (arr_hom b).symm)

end Coc

/-- Represent the module of coordinates via fixed points on one lift. -/
structure Germ (c : C.Code) (p : X.Arg) where
  Q : X.Arg
  k : p ⟶ Q
  ff : k.FF
  lift : C Q
  M : LineMod p
  eval : M →ₛₗ[k.φ] Q
  span : Ideal.span (Set.range eval) = ⊤
  range (v) : v ∈ Set.range eval ↔ c.Fixed k lift v

lemma exists_germ (c : C.Code) (p : X.Arg) : Nonempty (Germ c p) := by
  obtain ⟨T,h,⟨t⟩⟩ := C.cover_under p
  let := T.ι.toAlgebra
  have : Module.FaithfullyFlat p T := h
  change C (Coc.pt p T) at t
  let d := Coc.cocycle c t
  refine ⟨⟨_,Coc.arr p T,h,t,LineMod.of p d.fixedUnit,?_,?_,?_⟩⟩
  · exact {
      toFun := fun v => v.val
      map_add' := fun _ _ => rfl
      map_smul' := fun a v => Algebra.smul_def a v.val }
  · change Ideal.span (Set.range (d.fixed.subtype)) = ⊤
    let I := Ideal.span (Set.range d.fixed.subtype)
    have sub : ⊤ ≤ (I.restrictScalars p) := by
      rw [← d.top_mul,Submodule.mul_le]
      exact fun x _ y hy => I.mul_mem_left x (Ideal.subset_span ⟨⟨y,hy⟩,rfl⟩)
    exact top_unique fun _ _ => sub Submodule.mem_top
  · intro v
    rw [← Coc.fixed_iff c t]
    exact ⟨by rintro ⟨x,rfl⟩; exact x.prop,fun h => ⟨⟨_,h⟩,rfl⟩⟩

instance : Add (Coords c p) := ⟨fun u v => {
  val i s := u.val i s + v.val i s
  compatible _ _ _ _ := by rw [map_add,add_mul,u.compatible,v.compatible] }⟩

instance : SMul p (Coords c p) := ⟨fun a v => {
  val i s := i.φ a * v.val i s
  compatible _ _ _ _ := by rw [map_mul,mul_assoc,v.compatible]; rfl }⟩

def Coords.map (v : Coords c p) (i : p ⟶ q) : Coords c q where
  val j := v.val (i ≫ j)
  compatible j := v.compatible (i ≫ j)

namespace Germ

variable (g : Germ c p)

lemma injective : Function.Injective g.eval :=
  (LineMod.Trans.mk (N := 1) g.eval g.span).injective_of_injective g.ff.injective

lemma extends_coord (v : g.M) :
    ∃ u : Coords c p, u.val g.k g.lift = g.eval v :=
  Fixed.lift ((g.range _).mp ⟨v,rfl⟩) g.ff

def coord (v : g.M) : Coords c p := (g.extends_coord v).choose

lemma coord_k (v) : (g.coord v).val g.k g.lift = g.eval v :=
  (g.extends_coord v).choose_spec

lemma coord_eq (v) (u : Coords c p) :
    g.coord v = u ↔ g.eval v = u.val g.k g.lift := by
  rw [← g.coord_k]
  exact ⟨fun e => by rw [e], Coords.uniq g.ff g.lift⟩

lemma coord_surj (u) : ∃ v, g.coord v = u :=
  let ⟨v,h⟩ := (g.range _).mpr (Coords.fixed u g.k g.lift)
  ⟨v,(g.coord_eq _ _).mpr h⟩

lemma coord_add (v w) : g.coord (v+w) = g.coord v + g.coord w := by
  rw [coord_eq,map_add,← g.coord_k,← g.coord_k]; rfl

lemma coord_smul (a : p) (v) : g.coord (a • v) = a • g.coord v := by
  rw [coord_eq,g.eval.map_smulₛₗ,← g.coord_k]; rfl

def val (i : p ⟶ q) (s : C q) : g.M →ₛₗ[i.φ] q where
  toFun v := (g.coord v).val i s
  map_add' _ _ := by rw [coord_add]; rfl
  map_smul' _ _ := by rw [coord_smul]; rfl

lemma val_k (v) : g.val g.k g.lift v = g.eval v := g.coord_k v

lemma val_compat (i : p ⟶ q) (s : C q) (j : q ⟶ r) (t : C r) (v) :
    j.φ (g.val i s v) * (c.app (C.map j s) t : r) = g.val (i ≫ j) t v :=
  (g.coord v).compatible i s j t

lemma val_span (i : p ⟶ q) (s : C q) : Ideal.span (Set.range (g.val i s)) = ⊤ := by
  obtain ⟨z,a,b,hb,e⟩ := Sch.Arg.ff_square g.ff i
  rw [← LineMod.Trans.map_eq_top_ff hb]
  apply top_unique
  rw [← Ideal.map_top (f := a.φ), ← g.span, Ideal.map_le_iff_le_comap, Ideal.span_le]
  rintro _ ⟨v,rfl⟩
  rw [SetLike.mem_coe,Ideal.mem_comap,← g.val_k]
  have E := g.val_compat g.k g.lift a (C.map a g.lift) v
  rw [app_self,Units.val_one,mul_one,e] at E
  rw [E,← g.val_compat i s b]
  exact Ideal.mul_mem_right _ _ (Ideal.mem_map_of_mem _ (Ideal.subset_span ⟨v,rfl⟩))

variable (f : Germ c q)

def push (i : p ⟶ q) (v : g.M) : f.M :=
  (f.coord_surj ((g.coord v).map i)).choose

lemma val_push (i : p ⟶ q) (v) (j : q ⟶ r) (t : C r) :
    f.val j t (g.push f i v) = g.val (i ≫ j) t v :=
  congrArg (fun u => u.val j t) (f.coord_surj ((g.coord v).map i)).choose_spec

lemma ext {v w} (h : ∀ (q : X.Arg) (i : p ⟶ q) (s), g.val i s v = g.val i s w) : v = w :=
  g.injective (by rw [← val_k,← val_k]; apply h)

def transport (i : p ⟶ q) : LineMod.Trans i.φ g.M f.M where
  linear := {
    toFun := g.push f i
    map_add' _ _ := f.ext fun _ _ _ => by rw [map_add,val_push,val_push,val_push,map_add]
    map_smul' _ _ := f.ext fun _ _ _ => by rw [map_smulₛₗ,val_push,val_push,map_smulₛₗ]; rfl }
  spans := by
    let t := LineMod.Trans.mk (N := 1) f.eval f.span
    apply (t.span_ff f.ff (g.push f i)).mp
    have e : (fun v => f.eval (g.push f i v)) = (g.val (i ≫ f.k) f.lift : _ → _) :=
      funext fun _ => by rw [← f.val_k,val_push]
    change Ideal.span (Set.range (fun v => f.eval (g.push f i v))) = ⊤
    rw [e]
    exact g.val_span _ _

def ebasis (s : C p) : g.M ≃ₗ[p] p := by
  let l : g.M →ₗ[p] p := g.val (𝟙 _) s
  refine LinearEquiv.ofBijective l ⟨?_,?_⟩
  · exact (LineMod.Trans.mk (N := 1) _ (g.val_span (𝟙 _) s)).injective_of_injective
      Function.injective_id
  · apply LinearMap.range_eq_top.mp
    have h : Submodule.span p (l.range : Set p) = ⊤ := g.val_span (𝟙 _) s
    simpa using h

def frame (s : C p) : g.M.Frame := LineMod.Frame.ofEquiv (g.ebasis s).symm

lemma frame_one (s : C p) : g.val (𝟙 _) s (g.frame s).val = 1 :=
  (g.ebasis s).apply_symm_apply _

lemma frame_val (s : C p) (i : p ⟶ q) (t : C q) :
    g.val i t (g.frame s).val = (c.app (C.map i s) t : q) := by
  have h := g.val_compat (𝟙 _) s i t (g.frame s).val
  rwa [frame_one,map_one,one_mul,Category.id_comp,eq_comm] at h

lemma transport_id (v) : g.transport g (𝟙 _) v = v :=
  g.ext fun _ i s => (g.val_push _ _ v i s).trans (by rw [Category.id_comp])

lemma transport_transport (h : Germ c r) (i : p ⟶ q) (j : q ⟶ r) (v) :
    f.transport h j (g.transport f i v) = g.transport h (i ≫ j) v :=
  h.ext fun _ a t => by
    change h.val _ _ (f.push _ _ (g.push _ _ v)) = h.val _ _ (g.push _ _ v)
    rw [val_push,val_push,val_push,Category.assoc]

lemma transport_frame (i : p ⟶ q) (s : C p) :
    (g.transport f i).frame (g.frame s) = f.frame (C.map i s) :=
  LineMod.Frame.ext <| f.ext fun _ j t =>
    (g.val_push f i _ j t).trans (by rw [frame_val,frame_val,C.map_map])

lemma frame_change (s t : C p) : c.app s t • g.frame t = g.frame s := by
  refine LineMod.Frame.ext ((g.ebasis t).injective ?_)
  change g.val (𝟙 _) t ((c.app s t : p) • (g.frame t).val) = g.val (𝟙 _) t _
  rw [map_smulₛₗ,frame_one,smul_eq_mul,mul_one, frame_val,C.map_id]; rfl

end Germ

@[instance_reducible] def bundle (g : ∀ p, Germ c p) : LineBundle X where
  fiber x := (g (.of x)).M
  map i h e := Germ.transport _ _ (Sch.Arg.hom i h e)
  map_id _ := Germ.transport_id _
  map_map i h e j k d := Germ.transport_transport _ _ _ (Sch.Arg.hom i h e) (Sch.Arg.hom j k d)

/-- Effective descent for line bundles: given fpqc local transition
functions, there is a line bundle and a local frame recipe realizing them.
Any two realizations are uniquely isomorphic by `Recipe.exists_iso`. -/
public theorem effective (c : C.Code) :
    ∃ (L : LineBundle X) (u : C.Recipe L), u.weight = c := by
  let g := fun p => (c.exists_germ p).some
  let u : C.Recipe (bundle g) := {
    app := (g _).frame
    naturality i s := Germ.transport_frame (g _) (g _) i s }
  exact ⟨_,u,u.weight_eq c fun p => (g p).frame_change⟩

end Ctx.Code
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common
