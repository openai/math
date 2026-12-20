module
public import OAI.NumberTheory.BSD.Cat.Ultra.Localization
public import OAI.NumberTheory.BSD.Cat.Gen.BiDefs
public import OAI.NumberTheory.BSD.Cat.Ultra.Monoidal
public import OAI.NumberTheory.BSD.Cat.TensorBasic

/-!
# Biadditive functors through transports

A `BiSquare` is the analogue of `Square` for biadditive functors,
with the compatibility expressed via links. `BiFactors` is the
denominator inversion condition for descending a family of biadditive
functors along presenting transports. `BiFactors.desc` gives the
descended functor and `BiFactors.square` the square. See also
`BiSquare.rexact` and `BiVol.factors`.

The two arguments can have different transports (different scales,
index sets, etc.). Taking for one argument a trivial transport
on a singleton index set allows constant actions on ultraproducts.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.ShaFiniteness.Stage.Transport
open Obj

variable {ι : Type*} {ι' : Type*} {κ : Type*}
variable {C : ι → Stage} {D : ι' → Stage} {E : κ → Stage} {U V W : Stage}
variable (ρ : κ → ι) (σ : κ → ι')
variable (L : ∀ i, BiAddFun (C (ρ i)) (D (σ i)) (E i)) (G : BiAddFun U V W)
variable (P : Transport C U) (Q : Transport D V) (R : Transport E W)

structure BiSquare where
  link {X Y x y} (l : P.Link X x) (m : Q.Link Y y) :
    R.Link (fun i => (L i).obj (X (ρ i)) (Y (σ i))) (G.obj x y)
  relHom {X X' Y Y' x x' y y'} {l : P.Link X x} {l' : P.Link X' x'}
    {m : Q.Link Y y} {m' : Q.Link Y' y'} {f g a b} :
    l.relHom l' f a → m.relHom m' g b →
      (link l m).relHom (link l' m') (fun i => (L i).map (f (ρ i)) (g (σ i))) (G.map a b)

structure BiFactors : Prop where
  adm {X Y} : P.adm X → Q.adm Y → R.adm fun i => (L i).obj (X (ρ i)) (Y (σ i))
  inverts {X X' Y Y'} (h : P.adm X) (h' : P.adm X') (k : Q.adm Y) (k' : Q.adm Y')
    (f : ∀ i, X i ⟶ₒ X' i) (g : ∀ i, Y i ⟶ₒ Y' i) :
    Function.Bijective (P.map h h' f) → Function.Bijective (Q.map k k' g) →
      Function.Bijective
        (R.map (adm h k) (adm h' k') (fun i => (L i).map (f (ρ i)) (g (σ i))))

variable {ρ σ L G P Q R}

namespace BiSquare

variable (s : BiSquare ρ σ L G P Q R)

def flip : BiSquare σ ρ (fun i => (L i).flip) G.flip Q P R where
  link m l := s.link l m
  relHom hg hf := s.relHom hf hg

/-- Fix the first argument to recover an ordinary square. -/
def left {X x} (l : P.Link X x) :
    Square σ (fun i => (L i).left (X (ρ i))) (G.left x) Q R where
  adm k := (s.link l (Q.root k)).adm
  app k := (s.link l (Q.root k)).iso.symm
  naturality k k' g := (s.relHom l.rel_id (Q.root_rel_map k k' g)).comm_inv

def right {Y y} (m : Q.Link Y y) :
    Square ρ (fun i => (L i).right (Y (σ i))) (G.right y) P R :=
  s.flip.left m

theorem left_compat {X x Y y} (l : P.Link X x) (m : Q.Link Y y) :
    (s.left l).Compat (fun i => ((L i).left (X (ρ i))).root (Y (σ i))) ((G.left x).root y)
      m (s.link l m) := by
  constructor
  have h := s.relHom l.rel_id m.root_rel.hom
  exact (h.congr (f₁ := fun i => ((L i).obj (X (ρ i)) (Y (σ i))).id)
    (fun i => (L i).map_id _ _)).eq

theorem right_compat {X x Y y} (l : P.Link X x) (m : Q.Link Y y) :
    (s.right m).Compat (fun i => ((L i).right (Y (σ i))).root (X (ρ i))) ((G.right y).root x)
      l (s.link l m) :=
  s.flip.left_compat m l

variable [Q.Exact] [R.Exact]
include s

theorem left_rexact (k : Q.Presents) {X x} (l : P.Link X x)
    (he : ∀ i, ((L i).left (X (ρ i))).RExact) :
    (G.left x).RExact where
  map_rexact hs := by
    obtain ⟨_, _, _, _, _, _, hf, hg, hfg⟩ := k.lift_rexact (k.link _) hs
    exact (s.relHom l.rel_id hf).rexact (s.relHom l.rel_id hg)
      (fun i => ((L i).left (X (ρ i))).map_rexact (hfg (σ i)))

theorem left_lexact (k : Q.Presents) {X x} (l : P.Link X x)
    (he : ∀ i, ((L i).left (X (ρ i))).LExact) :
    (G.left x).LExact where
  map_lexact hs := by
    obtain ⟨_, _, _, _, _, _, hf, hg, hfg⟩ := k.lift_lexact (k.link _) hs
    exact (s.relHom l.rel_id hf).lexact (s.relHom l.rel_id hg)
      (fun i => ((L i).left (X (ρ i))).map_lexact (hfg (σ i)))

theorem left_exact (k : Q.Presents) {X x} (l : P.Link X x)
    (he : ∀ i, ((L i).left (X (ρ i))).Exact) :
    (G.left x).Exact where
  toLExact := s.left_lexact k l (fun i => (he i).toLExact)
  toRExact := s.left_rexact k l (fun i => (he i).toRExact)

variable [P.Exact]

theorem rexact (h : P.Presents) (k : Q.Presents) (he : ∀ i, (L i).RExact) : G.RExact where
  left x := s.left_rexact k (h.link x) (fun i => (he i).left _)
  right y := s.flip.left_rexact h (k.link y) (fun i => (he i).right _)

theorem exact (h : P.Presents) (k : Q.Presents) (he : ∀ i, (L i).Exact) : G.Exact where
  left x := s.left_exact k (h.link x) (fun i => (he i).left _)
  right y := s.flip.left_exact h (k.link y) (fun i => (he i).right _)

end BiSquare

namespace BiFactors

variable [P.Exact] [Q.Exact] (k : BiFactors ρ σ L P Q R) (h : P.Presents) (h' : Q.Presents)
variable {X X' : ∀ i, (C i).Obj} {Y Y' : ∀ i, (D i).Obj}
variable {x x' : U.Obj} {y y' : V.Obj}
variable {l : P.Link X x} {l' : P.Link X' x'} {m : Q.Link Y y} {m' : Q.Link Y' y'}
variable {f f' : ∀ i, X i ⟶ₒ X' i} {g g' : ∀ i, Y i ⟶ₒ Y' i}
variable {a : x ⟶ₒ x'} {b : y ⟶ₒ y'}

theorem eq (hf : l.relHom l' f a) (hg : m.relHom m' g b)
    (hf' : l.relHom l' f' a) (hg' : m.relHom m' g' b) :
    R.map (k.adm l.adm m.adm) (k.adm l'.adm m'.adm) (fun i => (L i).map (f (ρ i)) (g (σ i))) =
      R.map (k.adm l.adm m.adm) (k.adm l'.adm m'.adm) (fun i => (L i).map (f' (ρ i)) (g' (σ i))) := by
  obtain ⟨_, _, _, hp, ef⟩ := hf.equalize hf'
  obtain ⟨_, _, _, hq, eg⟩ := hg.equalize hg'
  have e := k.inverts _ _ _ _ _ _ (hp.map_bijective_iff.mpr Function.bijective_id)
    (hq.map_bijective_iff.mpr Function.bijective_id)
  apply (Hom.cancel_right e.2).mp
  rw [← R.map_comp, ← R.map_comp]
  simp only [← BiAddFun.map_comp, ef, eg]

@[implicit_reducible]
def ore : OreData (U.Obj × V.Obj) W where
  Arrow x y := (x.1 ⟶ₒ y.1) × (x.2 ⟶ₒ y.2)
  id x := (x.1.id, x.2.id)
  comp b a := (b.1 ∘ₒ a.1, b.2 ∘ₒ a.2)
  id_comp _ := rfl
  comp_id _ := rfl
  Lift x := P.Lift x.1 × Q.Lift x.2
  sectionLift x := (⟨_, h.link x.1⟩, ⟨_, h'.link x.2⟩)
  image l := R.obj (k.adm l.1.2.adm l.2.2.adm)
  Rel l m a p := ∃ f g, l.1.2.relHom m.1.2 f a.1 ∧ l.2.2.relHom m.2.2 g a.2 ∧
    R.map _ _ (fun i => (L i).map (f (ρ i)) (g (σ i))) = p
  unique := by
    rintro _ _ _ _ _ _ _ ⟨_, _, hf, hg, rfl⟩ ⟨_, _, hf', hg', rfl⟩
    exact k.eq hf hg hf' hg'
  rel_id l := by
    refine ⟨_, _, l.1.2.rel_id, l.2.2.rel_id, ?_⟩
    simp only [BiAddFun.map_id, R.map_id]
  rel_comp := by
    rintro _ _ _ _ _ _ _ _ _ _ ⟨_, _, hf', hg', rfl⟩ ⟨_, _, hf, hg, rfl⟩
    refine ⟨_, _, hf'.comp hf, hg'.comp hg, ?_⟩
    rw [← R.map_comp]
    simp only [BiAddFun.map_comp]
  bijective := by
    rintro _ _ _ _ ⟨_, _, hf, hg, rfl⟩
    exact k.inverts _ _ _ _ _ _ (hf.map_bijective_iff.mpr Function.bijective_id)
      (hg.map_bijective_iff.mpr Function.bijective_id)
  fraction l m a := by
    obtain ⟨_, n, _, _, hp, hf⟩ := h.fraction l.1.2 m.1.2 a.1
    obtain ⟨_, n', _, _, hq, hg⟩ := h'.fraction l.2.2 m.2.2 a.2
    exact ⟨(⟨_, n⟩, ⟨_, n'⟩), _, _, ⟨_, _, hp, hq, rfl⟩, ⟨_, _, hf, hg, rfl⟩⟩

def link (l : P.Link X x) (m : Q.Link Y y) :
    R.Link (fun i => (L i).obj (X (ρ i)) (Y (σ i))) ((k.ore h h').obj (x, y)) :=
  ⟨k.adm l.adm m.adm, (k.ore h h').iso (⟨_, l⟩, ⟨_, m⟩)⟩

theorem relHom (hf : l.relHom l' f a) (hg : m.relHom m' g b) :
    (k.link h h' l m).relHom (k.link h h' l' m') (fun i => (L i).map (f (ρ i)) (g (σ i)))
      ((k.ore h h').map (a, b)) :=
  (Link.relHom_iff ..).mpr ((k.ore h h').comm
    (x := (x, y)) (y := (x', y')) (a := (a, b))
    (l := (⟨_, l⟩, ⟨_, m⟩)) (m := (⟨_, l'⟩, ⟨_, m'⟩)) ⟨_, _, hf, hg, rfl⟩)

/-- Descend a family of biadditive functors. -/
def desc : BiAddFun U V W where
  obj x y := (k.ore h h').obj (x, y)
  map a b := (k.ore h h').map (a, b)
  map_id x y := (k.ore h h').map_id (x, y)
  map_comp {x x' x'' y y' y''} a' a b' b := (k.ore h h').map_comp
    (x := (x, y)) (y := (x', y')) (z := (x'', y'')) (a', b') (a, b)
  add_map a a' b := by
    obtain ⟨_, _, _, _, _, _, hf, hf'⟩ := h.lift_parallel a a'
    obtain ⟨_, _, _, _, _, hg⟩ := h'.lift_hom b
    exact (k.relHom h h' (hf.add hf') hg).congr_eq
      ((k.relHom h h' hf hg).add (k.relHom h h' hf' hg))
      (fun i => (L i).add_map ..)
  map_add a b b' := by
    obtain ⟨_, _, _, _, _, hf⟩ := h.lift_hom a
    obtain ⟨_, _, _, _, _, _, hg, hg'⟩ := h'.lift_parallel b b'
    exact (k.relHom h h' hf (hg.add hg')).congr_eq
      ((k.relHom h h' hf hg).add (k.relHom h h' hf hg'))
      (fun i => (L i).map_add ..)

def square : BiSquare ρ σ L (k.desc h h') P Q R where
  link := k.link h h'
  relHom := k.relHom h h'

end BiFactors

variable (ρ σ L P Q R)

/-- Multiplicative volume after transport. -/
structure BiVol : Prop where
  adm {X Y} : P.adm X → Q.adm Y → R.adm fun i => (L i).obj (X (ρ i)) (Y (σ i))
  vol {X Y} (h : P.adm X) (k : Q.adm Y) :
    (R.obj (adm h k)).vol = (P.obj h).vol * (Q.obj k).vol

variable {ρ σ L P Q R}

theorem BiVol.factors [P.Exact] [Q.Exact] [R.Exact] [W.Strict]
    (v : BiVol ρ σ L P Q R) (he : ∀ i, (L i).RExact) :
    BiFactors ρ σ L P Q R where
  adm := v.adm
  inverts {X X' Y Y'} h h' k k' f g hf hg := by
    simp only [← BiAddFun.left_comp_right]
    rw [R.map_comp _ (v.adm h' k)]
    have h₁ := inverts_of_vol (P := P) (R := R) ρ (fun i => (L i).right (Y (σ i)))
      (fun i => (he i).right _) (fun hx => v.adm hx k)
      (fun hx => (v.vol hx k).trans (mul_comm ..)) h h' f hf
    have h₂ := inverts_of_vol (P := Q) (R := R) σ (fun i => (L i).left (X' (ρ i)))
      (fun i => (he i).left _) (fun hy => v.adm h' hy)
      (fun hy => v.vol h' hy) k k' g hg
    exact h₂.comp h₁

theorem BiSquare.vol [P.Exact] [Q.Exact]
    (s : BiSquare ρ σ L G P Q R) (h : P.Presents) (k : Q.Presents)
    (v : BiVol ρ σ L P Q R) (x y) :
    (G.obj x y).vol = x.vol * y.vol := by
  let l := h.link x
  let m := k.link y
  rw [← (s.link l m).iso.vol_eq, v.vol l.adm m.adm, l.iso.vol_eq, m.iso.vol_eq]

variable (ρ σ L)
open Filter
open scoped Topology

/-- Multiplicativity for limits, with optional rescaling.
In particular works when the component functors give multiplicative
volume and `c i = a (ρ i) * b (σ i)`. -/
theorem Ultra.biVol [R.Exact]
    {u : Ultrafilter ι} {v : Ultrafilter ι'} {w : Ultrafilter κ}
    {a : ι → ℝ} {b : ι' → ℝ} {c : κ → ℝ}
    (h : P.Limit u a) (k : Q.Limit v b) (g : R.Ultra w c)
    (hρ : Tendsto ρ w u) (hσ : Tendsto σ w v)
    (hv : ∀ᶠ i in (w : Filter κ), ∀ x y, c i * ((L i).obj x y).vol =
      (a (ρ i) * x.vol) * (b (σ i) * y.vol)) :
    BiVol ρ σ L P Q R := by
  have t {X Y} (hx : P.adm X) (hy : Q.adm Y) :
      Tendsto (fun i => c i * ((L i).obj (X (ρ i)) (Y (σ i))).vol) w
        (𝓝 ((P.obj hx).vol * (Q.obj hy).vol)) :=
    (((h.tendsto_vol (P.root hx)).comp hρ).mul ((k.tendsto_vol (Q.root hy)).comp hσ)).congr'
      (hv.mono fun i hi => (hi (X (ρ i)) (Y (σ i))).symm)
  exact {
    adm := fun hx hy => g.adm ⟨_, (t hx hy).eventually (ge_mem_nhds (lt_add_one _))⟩
    vol := fun hx hy => tendsto_nhds_unique (g.tendsto_vol (R.root _)) (t hx hy)
  }

end OAI.NumberTheory.ShaFiniteness.Stage.Transport

/-!
# Tensor structure on a localized stage

If a presenting transport admits units and the tensor bifunctor
descends to its target, so does all the tensor structure. In
particular, an ultraproduct of tensor categories with multiplicative
volume inherits all the structure.
-/

namespace OAI.NumberTheory.ShaFiniteness.Stage.Transport
open Obj

theorem biTensor_rexact (C : Stage) [C.Tensor] : C.biTensor.RExact where
  left x := inferInstanceAs x.tensLeft.RExact
  right y := inferInstanceAs y.tensRight.RExact

variable {ι : Type*} {C : ι → Stage} {D : Stage}
variable (P : Transport C D) [∀ i, (C i).Tensor]

/-- Given the tensor bifunctor, this is all we need. -/
structure TensorData where
  G : BiAddFun D D D
  square : BiSquare (fun i => i) (fun i => i) (fun i => (C i).biTensor) G P P P
  unit : D.Obj
  unitLink : P.Link (fun i => (C i).unit) unit

/-- Condition to descend the bifunctor. -/
abbrev TensorFactors :=
  BiFactors (fun i => i) (fun i => i) (fun i => (C i).biTensor) P P P

abbrev TensorBiVol :=
  BiVol (fun i => i) (fun i => i) (fun i => (C i).biTensor) P P P

variable {P}

namespace TensorData

variable (d : P.TensorData)
variable {X X' Y Y' Z : ∀ i, (C i).Obj} {x x' y y' z : D.Obj}
section
variable (l : P.Link X x) (m : P.Link Y y) (n : P.Link Z z)

def T : P.Link (fun i => X i ⊗ₒ Y i) (d.G.obj x y) :=
  d.square.link l m

variable {l m n}

theorem rel {l' : P.Link X' x'} {m' : P.Link Y' y'} {f g a b}
    (hf : l.relHom l' f a) (hg : m.relHom m' g b) :
    (d.T l m).relHom (d.T l' m') (fun i => f i ⊗ₕ g i) (d.G.map a b) :=
  d.square.relHom hf hg

theorem refines {l' : P.Link X' x} {m' : P.Link Y' y} {f g}
    (hf : l.relHom l' f x.id) (hg : m.relHom m' g y.id) :
    (d.T l m).relHom (d.T l' m') (fun i => f i ⊗ₕ g i) (d.G.obj x y).id := by
  rw [← d.G.map_id]
  exact d.rel hf hg

variable (l m n)

def assocAt : d.G.obj (d.G.obj x y) z ≅ₒ d.G.obj x (d.G.obj y z) :=
  (d.T (d.T l m) n).mapIso (d.T l (d.T m n)) (fun i => (X i).assoc (Y i) (Z i))

def braidAt : d.G.obj x y ≅ₒ d.G.obj y x :=
  (d.T l m).mapIso (d.T m l) (fun i => (X i).braid (Y i))

def leftAt : d.G.obj d.unit x ≅ₒ x :=
  (d.T d.unitLink l).mapIso l (fun i => (X i).unitLeft)

def rightAt : d.G.obj x d.unit ≅ₒ x :=
  (d.T l d.unitLink).mapIso l (fun i => (X i).unitRight)

end

variable [P.Exact] (h : P.Presents)

def assoc (x y z) : d.G.obj (d.G.obj x y) z ≅ₒ d.G.obj x (d.G.obj y z) :=
  d.assocAt (h.link x) (h.link y) (h.link z)

def braid (x y) : d.G.obj x y ≅ₒ d.G.obj y x :=
  d.braidAt (h.link x) (h.link y)

def left (x) : d.G.obj d.unit x ≅ₒ x := d.leftAt (h.link x)
def right (x) : d.G.obj x d.unit ≅ₒ x := d.rightAt (h.link x)

variable (l : P.Link X x) (m : P.Link Y y) (n : P.Link Z z)

theorem rel_assoc :
    (d.T (d.T l m) n).relHom (d.T l (d.T m n))
      (fun i => ((X i).assoc (Y i) (Z i)).hom) (d.assoc h x y z).hom := by
  have e : d.assoc h x y z = d.assocAt l m n := h.constant₃ d.assocAt
    (fun hp hq hr => Link.mapIso_eq_of_refine
      (d.refines (d.refines hp hq) hr) (d.refines hp (d.refines hq hr)) (fun _ => assoc_nat ..))
    _ _ _ _ _ _
  rw [e]; rfl

theorem rel_braid :
    (d.T l m).relHom (d.T m l) (fun i => ((X i).braid (Y i)).hom) (d.braid h x y).hom := by
  have e : d.braid h x y = d.braidAt l m := h.constant₂ d.braidAt
    (fun hp hq => Link.mapIso_eq_of_refine
      (d.refines hp hq) (d.refines hq hp) (fun _ => braid_nat ..)) _ _ _ _
  rw [e]; rfl

theorem rel_left :
    (d.T d.unitLink l).relHom l (fun i => (X i).unitLeft.hom) (d.left h x).hom := by
  have e : d.left h x = d.leftAt l := h.constant d.leftAt
    (fun hp => Link.mapIso_eq_of_refine
      (d.refines d.unitLink.rel_id hp) hp (fun _ => unitLeft_nat _)) _ _
  rw [e]; rfl

theorem rel_right :
    (d.T l d.unitLink).relHom l (fun i => (X i).unitRight.hom) (d.right h x).hom := by
  have e : d.right h x = d.rightAt l := h.constant d.rightAt
    (fun hp => Link.mapIso_eq_of_refine
      (d.refines hp d.unitLink.rel_id) hp (fun _ => unitRight_nat _)) _ _
  rw [e]; rfl

/-- Tensor structure from the data. -/
@[implicit_reducible]
def tensor : D.Tensor where
  obj := d.G.obj
  unit := d.unit
  map := d.G.map
  assoc := d.assoc h
  braid := d.braid h
  unitLeft := d.left h
  unitRight := d.right h
  map_id := d.G.map_id
  map_comp := d.G.map_comp
  add_map := d.G.add_map
  map_add := d.G.map_add
  assoc_nat a b c := by
    obtain ⟨_, _, l, l', _, ha⟩ := h.lift_hom a
    obtain ⟨_, _, m, m', _, hb⟩ := h.lift_hom b
    obtain ⟨_, _, n, n', _, hc⟩ := h.lift_hom c
    exact ((d.rel_assoc h l' m' n').comp (d.rel (d.rel ha hb) hc)).congr_eq
      ((d.rel ha (d.rel hb hc)).comp (d.rel_assoc h l m n))
      (fun _ => assoc_nat ..)
  braid_nat a b := by
    obtain ⟨_, _, l, l', _, ha⟩ := h.lift_hom a
    obtain ⟨_, _, m, m', _, hb⟩ := h.lift_hom b
    exact ((d.rel_braid h l' m').comp (d.rel ha hb)).congr_eq
      ((d.rel hb ha).comp (d.rel_braid h l m)) (fun _ => braid_nat ..)
  unitLeft_nat a := by
    obtain ⟨_, _, l, l', _, ha⟩ := h.lift_hom a
    exact ((d.rel_left h l').comp (d.rel d.unitLink.rel_id ha)).congr_eq
      (ha.comp (d.rel_left h l)) (fun _ => unitLeft_nat _)
  unitRight_nat a := by
    obtain ⟨_, _, l, l', _, ha⟩ := h.lift_hom a
    exact ((d.rel_right h l').comp (d.rel ha d.unitLink.rel_id)).congr_eq
      (ha.comp (d.rel_right h l)) (fun _ => unitRight_nat _)
  pentagon w x y z := by
    let k := h.link w
    let l := h.link x
    let m := h.link y
    let n := h.link z
    exact ((d.rel k.rel_id (d.rel_assoc h l m n)).comp
      ((d.rel_assoc h k (d.T l m) n).comp (d.rel (d.rel_assoc h k l m) n.rel_id))).congr_eq
      ((d.rel_assoc h k l (d.T m n)).comp (d.rel_assoc h (d.T k l) m n))
      (fun _ => Tensor.pentagon ..)
  triangle x y := by
    let l := h.link x
    let m := h.link y
    exact ((d.rel l.rel_id (d.rel_left h m)).comp (d.rel_assoc h l d.unitLink m)).congr_eq
      (d.rel (d.rel_right h l) m.rel_id) (fun _ => Tensor.triangle ..)
  symmetry x y := by
    let l := h.link x
    let m := h.link y
    exact ((d.rel_braid h m l).comp (d.rel_braid h l m)).congr_eq
      (d.T l m).rel_id (fun _ => Tensor.symmetry ..)
  hexagon x y z := by
    let l := h.link x
    let m := h.link y
    let n := h.link z
    exact ((d.rel_assoc h m n l).comp
      ((d.rel_braid h l (d.T m n)).comp (d.rel_assoc h l m n))).congr_eq
      ((d.rel m.rel_id (d.rel_braid h l n)).comp
        ((d.rel_assoc h m l n).comp (d.rel (d.rel_braid h l m) n.rel_id)))
      (fun _ => Tensor.hexagon ..)
  rexact := by
    intro x _ _ _ _ _ hs
    let := d.square.rexact h h (fun i => biTensor_rexact (C i))
    exact (d.G.left x).map_rexact hs

/-- Compatibility of the induced tensor. -/
@[implicit_reducible]
def monoidal : letI := d.tensor h; P.Monoidal :=
  letI := d.tensor h
  { tens := d.T
    unit := d.unitLink
    rel_tens := d.rel
    rel_assoc := d.rel_assoc h
    rel_braid := d.rel_braid h
    rel_unitLeft := d.rel_left h
    rel_unitRight := d.rel_right h }

end TensorData

/-- The bisquare in a monoidal transport. -/
def tensorSquare (P : Transport C D) [D.Tensor] [P.Monoidal] :
    BiSquare (fun i => i) (fun i => i) (fun i => (C i).biTensor) D.biTensor P P P where
  link := Link.tens
  relHom := Link.relHom.tens

variable [P.Exact]

theorem Presents.flat [D.Tensor] [P.Monoidal] (h : P.Presents)
    {X x} (l : P.Link X x) (hf : ∀ i, (X i).Flat) : x.Flat :=
  P.tensorSquare.left_exact h l hf

theorem Presents.tensorFlat [D.Tensor] [P.Monoidal] [∀ i, (C i).TensorFlat] (h : P.Presents) :
    D.TensorFlat where
  flat x := h.flat (h.link x) (fun _ => Obj.flat _)

def Presents.tensorData (h : P.Presents) (k : P.TensorFactors)
    (hu : P.adm fun i => (C i).unit) : P.TensorData where
  G := k.desc h h
  square := k.square h h
  unit := P.obj hu
  unitLink := P.root hu

theorem Presents.exists_tensor (h : P.Presents) (k : P.TensorFactors)
    (hu : P.adm fun i => (C i).unit) :
    ∃ _ : D.Tensor, Nonempty P.Monoidal :=
  let d := h.tensorData k hu
  ⟨d.tensor h, ⟨d.monoidal h⟩⟩

theorem TensorBiVol.tensorVol [D.Tensor] [P.Monoidal] (v : P.TensorBiVol) (h : P.Presents)
    (hu : (P.obj P.adm_unit).vol = 1) : D.TensorVol where
  vol_unit := P.unitLink.iso.vol_eq.symm.trans hu
  vol_tens := P.tensorSquare.vol h h v

theorem TensorBiVol.exists_tensor [D.Strict] (v : P.TensorBiVol) (h : P.Presents)
    (ha : P.adm fun i => (C i).unit) (hu : (P.obj ha).vol = 1) :
    ∃ _ : D.Tensor, Nonempty P.Monoidal ∧ D.TensorVol := by
  obtain ⟨t, ⟨m⟩⟩ := h.exists_tensor (v.factors (fun _ => biTensor_rexact _)) ha
  exact ⟨t, ⟨m⟩, v.tensorVol h hu⟩

namespace Ultra

open Filter

variable [∀ i, (C i).TensorVol] {u : Ultrafilter ι} (h : P.Ultra u)
include h

theorem tensorBiVol : P.TensorBiVol := by
  apply Ultra.biVol (fun i => i) (fun i => i) (fun i => (C i).biTensor) h.toLimit h.toLimit h tendsto_id tendsto_id
  exact Eventually.of_forall fun i x y => by
    simp only [biTensor, TensorVol.vol_tens, Pi.one_apply, one_mul]

theorem unit_adm : P.adm fun i => (C i).unit :=
  h.adm ⟨1, Eventually.of_forall fun i => by simp⟩

theorem unit_vol : (P.obj h.unit_adm).vol = 1 := by
  have hv := h.tendsto_vol (P.root h.unit_adm)
  simp only [TensorVol.vol_unit, Pi.one_apply, one_mul] at hv
  exact tendsto_nhds_unique hv tendsto_const_nhds

theorem tensorVol [D.Tensor] [P.Monoidal] : D.TensorVol :=
  h.tensorBiVol.tensorVol h.presents h.unit_vol

/-- Unscaled rank ultraproducts of tensor categories with
multiplicative volume admit a compatible tensor structure. -/
theorem exists_tensor :
    ∃ _ : D.Tensor, Nonempty P.Monoidal ∧ D.TensorVol :=
  letI := h.strict
  h.tensorBiVol.exists_tensor h.presents h.unit_adm h.unit_vol

end Ultra

end OAI.NumberTheory.ShaFiniteness.Stage.Transport
