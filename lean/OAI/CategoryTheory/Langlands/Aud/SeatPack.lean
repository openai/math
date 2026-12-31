module

public import OAI.NumberTheory.Langlands.AFExact
public import OAI.NumberTheory.Langlands.FullSub.FullPre
public import OAI.CategoryTheory.Langlands.Seat

/-!
# Tensor functor assembled from partial family
-/

@[expose] public section

noncomputable section

namespace OAI.CategoryTheory.Langlands.Aud

open NumberTheory.Langlands

open scoped Ac
open Filter Seat

variable {I : Type} {L : Filter I}
  {C : I → Ac} {D : Ac} [∀ i, Tensor (C i)] [Tensor D]
  {B : Ac} [Tensor B] {p : I → Prop}

structure Pencil (m : Aud L C D) (f : ∀ i, p i → TFun B (C i)) where
  large : ∀ᶠ i in L, p i
  seat (X : B) : m.Seat
  calls X : (seat X).Calls p (fun i h => f i h X)

namespace Pencil

variable {m : Aud L C D} {f : ∀ i, p i → TFun B (C i)}
    (k : Pencil m f)

abbrev obj (X : B) : D := (k.seat X).out

theorem has_arrow {X Y : B} (a : Mor X Y) :
    ∃ g, (k.seat X).Holds (k.seat Y) p (fun i h => (f i h).map a) g :=
  (k.calls X).run (k.calls Y) _

theorem has_mul (X Y : B) :
    ∃ g : IsoA (k.obj X ⊗ₒ k.obj Y) (k.obj (X ⊗ₒ Y)),
      ((k.seat X).tensor (k.seat Y)).Holds (k.seat (X ⊗ₒ Y)) p
        (fun i h => ((f i h).mul X Y).hom) g.hom := by
  obtain ⟨g,h,_⟩ := ((k.calls X).tensor (k.calls Y)).iso (k.calls _) k.large
    (fun i h => (f i h).mul X Y)
  exact ⟨g,h⟩

theorem has_unit :
    ∃ g : IsoA (tUnit D) (k.obj (tUnit B)),
      m.unit.Holds (k.seat (tUnit B)) p (fun i h => (f i h).unit.hom) g.hom := by
  obtain ⟨g,h,_⟩ := (Seat.unit p m).iso (k.calls _) k.large (fun i h => (f i h).unit)
  exact ⟨g,h⟩

def arr {X Y : B} (a : Mor X Y) : Mor (k.obj X) (k.obj Y) :=
  (k.has_arrow a).choose

def mul (X Y : B) := (k.has_mul X Y).choose
def unit := k.has_unit.choose

theorem arrow {X Y : B} (a : Mor X Y) :
    (k.seat X).Holds (k.seat Y) p (fun i h => (f i h).map a) (k.arr a) :=
  (k.has_arrow a).choose_spec

theorem tensorator (X Y : B) :
    ((k.seat X).tensor (k.seat Y)).Holds (k.seat (X ⊗ₒ Y)) p
        (fun i h => ((f i h).mul X Y).hom) (k.mul X Y).hom :=
  (k.has_mul X Y).choose_spec

theorem unitor :
    m.unit.Holds (k.seat (tUnit B)) p (fun i h => (f i h).unit.hom) k.unit.hom :=
  k.has_unit.choose_spec

@[instance_reducible]
def pack : TFun B D where
  obj := k.obj
  map := k.arr
  mul := k.mul
  unit := k.unit
  map_aid X := (k.arrow _).uniq k.large (k.calls X).id (fun i h => (f i h).map_aid X)
  map_add a b := (k.arrow _).uniq k.large ((k.arrow a).add (k.arrow b))
    (fun i h => (f i h).map_add a b)
  map_seq a b := (k.arrow _).uniq k.large ((k.arrow a).seq (k.arrow b))
    (fun i h => (f i h).map_seq a b)
  mul_nat a b := (((k.arrow a).tensor (k.arrow b)).seq (k.tensorator _ _)).uniq k.large
    ((k.tensorator _ _).seq (k.arrow _)) (fun i h => (f i h).mul_nat a b)
  assoc X Y Z :=
    (((k.tensorator X Y).tensor (k.calls Z).id).seq
     ((k.tensorator _ _).seq (k.arrow (tAssoc X Y Z).hom))).uniq k.large
     (((k.calls X).assoc (k.calls Y) (k.calls Z)).seq
      (((k.calls X).id.tensor (k.tensorator Y Z)).seq (k.tensorator _ _)))
      (fun i h => (f i h).assoc X Y Z)
  braid X Y := ((k.tensorator X Y).seq (k.arrow _)).uniq k.large
    (((k.calls X).braid (k.calls Y)).seq (k.tensorator Y X))
    (fun i h => (f i h).braid X Y)
  lunit X := ((k.unitor.tensor (k.calls X).id).seq ((k.tensorator _ _).seq (k.arrow _))).uniq
    k.large (k.calls X).lunit (fun i h => (f i h).lunit X)
  runit X := (((k.calls X).id.tensor k.unitor).seq ((k.tensorator _ _).seq (k.arrow _))).uniq
    k.large (k.calls X).runit (fun i h => (f i h).runit X)

end Pencil

section
variable {m : Aud L C D} [∀ i, Abel (C i)] [Abel D] [Abel B]

private theorem like_short {E : Ac} [Abel E] {X Y Z X' Y' Z' : E}
    {a : Mor X Y} {a' : Mor X' Y'} {b : Mor Y Z} {b' : Mor Y' Z'} :
    Like a a' → Like b b' → ShortExactA a' b' → ShortExactA a b := by
  rintro ⟨rfl,rfl,h⟩ ⟨_,rfl,k⟩; cases h; cases k; exact id

theorem Pencil.exact {f : ∀ i, p i → TFun B (C i)} (k : Pencil m f)
    (e : ∀ i h, (f i h).toAF.Exact)
    (ses : ∀ {X Y Z : m.s.cat} {a : Mor X Y} {b : Mor Y Z},
      (∀ᶠ i in L, ShortExactA (playerCoord a i) (playerCoord b i)) →
        ShortExactA (m.t.map a) (m.t.map b)) : k.pack.toAF.Exact := by
  intro X Y Z a b h
  obtain ⟨t,ht,he⟩ := k.arrow a
  obtain ⟨u,hu,hf⟩ := k.arrow b
  have H : ShortExactA (m.t.map t) (m.t.map u) := by
    apply ses
    filter_upwards [ht,hu,k.large] with i hi hj l
    exact like_short (hi l) (hj l) (e i l h)
  exact H.of_iso _ _ _ ((m.t.atMor_eq_iff ..).mp he) ((m.t.atMor_eq_iff ..).mp hf)

end

variable {C' : I → Ac} [∀ i, Tensor (C' i)] {D' : Ac} [Tensor D']
  (m : Aud L C D) (n : Aud L C' D')
  (F : ∀ i, TFun (C i) (C' i)) (G : TFun D D')

def Restricts : Prop := ∀ X : m.s.cat, n.s.mem (fun i => F i (X.1 i))

@[instance_reducible]
def restrict (h : m.Restricts n F) : TFun m.s.cat n.s.cat :=
  n.s.liftT (m.s.preT (TFun.piMap F)) h

structure Square where
  closed : m.Restricts n F
  ti : TI ((m.restrict n F closed).seq n.t) (m.t.seq G)

namespace Square

variable {m n F G} (q : m.Square n F G)

abbrev f := m.restrict n F q.closed

@[instance_reducible]
def carry (x : m.Seat) : n.Seat where
  seq := q.f x.seq
  out := G x.out
  iso := (q.ti.app x.seq).trans (G.iso x.iso)

variable {x y : m.Seat} {X Y : ∀ i, p i → C i}

theorem calls (hx : x.Calls p X) :
    (q.carry x).Calls p (fun i h => F i (X i h)) :=
  hx.mono fun _ k h => congrArg _ (k h)

theorem arrow {a : ∀ i h, Mor (X i h) (Y i h)} {g} (h : x.Holds y p a g) :
    (q.carry x).Holds (q.carry y) p (fun i h => (F i).map (a i h)) (G.map g) := by
  obtain ⟨t,ht,rfl⟩ := h
  refine ⟨q.f.map t,ht.mono (fun _ k h => Like.map _ (k h)),?_⟩
  rw [AF.atMor_eq_iff]
  change n.t.map _ ≫ₐ (q.ti.app _).hom ≫ₐ G.map y.iso.hom =
    ((q.ti.app _).hom ≫ₐ G.map x.iso.hom) ≫ₐ G.map _
  erw [raₐ% q.ti.natural t]
  change (q.ti.app _).hom ≫ₐ G.map (m.t.map t) ≫ₐ _ = _
  simp only [AF.atMor, Mor.seq_assoc, ← G.map_seq, IsoA.hom_inv_seq]

private theorem likeMul (i : I) {a b a' b' : C i} : a = a' → b = b' →
    Like ((F i).mul a b).hom ((F i).mul a' b').hom := by
  rintro rfl rfl; exact .refl _

theorem tensor (hx : x.Calls p X) (hy : y.Calls p Y) :
    ((q.carry x).tensor (q.carry y)).Holds (q.carry (x.tensor y)) p
      (fun i h => ((F i).mul (X i h) (Y i h)).hom)
      (G.mul x.out y.out).hom := by
  refine ⟨(q.f.mul x.seq y.seq).hom, (hx.and hy).mono (fun i k h =>
    likeMul i (k.1 h) (k.2 h)),?_⟩
  rw [AF.atMor_eq_iff]
  apply (n.t.mul (q.f x.seq) (q.f y.seq)).hom_isIso.cancel_left.mp
  change _ ≫ₐ _ ≫ₐ (q.ti.app _).hom ≫ₐ G.map ((m.t.mul ..).inv ≫ₐ x.iso.hom ⊗ₐ y.iso.hom) =
    _ ≫ₐ ((n.t.mul ..).inv ≫ₐ ((q.ti.app _).hom ≫ₐ G.map x.iso.hom) ⊗ₐ
      ((q.ti.app _).hom ≫ₐ G.map y.iso.hom)) ≫ₐ _
  erw [← Mor.seq_assoc, raₐ% q.ti.mul x.seq y.seq]
  change _ ≫ₐ ((G.mul ..).hom ≫ₐ G.map (m.t.mul ..).hom) ≫ₐ _ = _
  erw [Mor.seq_assoc, ← AF.map_seq, IsoA.hom_inv_seq, ← G.mul_nat,
    Mor.seq_assoc (n.t.mul ..).inv, IsoA.hom_inv_seq, ← Mor.seq_assoc, tMap_seq_tMap]

theorem unit (p : I → Prop) :
    n.unit.Holds (q.carry m.unit) p (fun i _ => (F i).unit.hom) G.unit.hom := by
  refine ⟨q.f.unit.hom,.of_forall fun _ _ => .refl _,?_⟩
  change n.t.unit.hom ≫ₐ _ ≫ₐ (q.ti.app _).hom ≫ₐ G.map m.t.unit.inv = _
  erw [← Mor.seq_assoc,raₐ% q.ti.unit]
  change (G.unit.hom ≫ₐ G.map m.t.unit.hom) ≫ₐ _ = _
  erw [Mor.seq_assoc, ← G.map_seq, IsoA.hom_inv, G.map_aid, Mor.seq_aid]

end Square
end OAI.CategoryTheory.Langlands.Aud
