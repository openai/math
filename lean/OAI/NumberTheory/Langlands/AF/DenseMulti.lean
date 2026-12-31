module

public import OAI.NumberTheory.Langlands.AF.Lift
public import OAI.NumberTheory.Langlands.AF.SubquotDense.DensityAT
public import OAI.NumberTheory.Langlands.BiAF.BiExact
import OAI.NumberTheory.Langlands.BiATBasic
import OAI.NumberTheory.Langlands.ATBasic
import Mathlib.Tactic.Choose

/-!
# Multilinear dense extension

Between separately exact functors, given a natural isomorphism on wires,
if it respects subobjects in each variable, it extends.
-/

public section

namespace OAI.NumberTheory.Langlands.AF

open scoped Ac

variable {A B C X Y Z D : Ac} [Abel X] [Abel Y] [Abel Z] [Abel D]
    {i : AF A X} {j : AF B Y} {k : AF C Z}

namespace SubquotDense

/-- Naturality also extends from wires. -/
theorem slide (d : i.SubquotDense) {F F' G G' : AF X D} (ef : F.Exact) (eg : G'.Exact)
    (a : AI F G) (b : AI F' G') (s : AT F F') (t : AT G G')
    (h : ∀ x, s.app (i x) ≫ₐ (b.app (i x)).hom = (a.app (i x)).hom ≫ₐ t.app (i x))
    {x x'} (f : Mor x x') :
    (F.map f ≫ₐ s.app x') ≫ₐ (b.app x').hom =
      (a.app x).hom ≫ₐ G.map f ≫ₐ t.app x' := by
  have e := d.at_ext ef eg (a := s.seq b.hom) (b := a.hom.seq t) h
  have e' : s.app x' ≫ₐ (b.app x').hom = (a.app x').hom ≫ₐ t.app x' :=
    congrArg (fun p => AT.app p x') e
  rw [Mor.seq_assoc, e', a.natural_seq]

variable {F G : BiAF X Y D}

/-- Compatibility in one variable propagates along the other from generators.
Key input: rectangle identities for a biexact functor. -/
theorem propagate (d : i.SubquotDense) (ef : F.Exact) (eg : G.Exact) {y}
    (p : Sb y) (a : AI (F.right y) (G.right y))
    (h : ∀ x, (a.app (i x)).hom.push ((F.left (i x)).sub p) = (G.left (i x)).sub p) (x) :
    (a.app x).hom.push ((F.left x).sub p) = (G.left x).sub p := by
  obtain ⟨c, u, f, g, hf, hg⟩ := d x
  have e : (a.app u).hom.push ((F.left u).sub p) = (G.left u).sub p := by
    rw [← ef.pull_left_of_monic hf, (a.app u).push_eq_pull, ← Mor.seq_pull,
      ← a.inv_natural, Mor.seq_pull, ← (a.app _).push_eq_pull, h, eg.pull_left_of_monic hf]
  rw [← ef.push_left_of_epic hg, ← Mor.seq_push, a.natural, Mor.seq_push, e,
    eg.push_left_of_epic hg]

private theorem lift_bi_one (d : i.SubquotDense) (ef : F.Exact) (eg : G.Exact)
    (a : BiAI (F.pre i j) (G.pre i j))
    (h : ∀ x y (p : Sb (i x)), (a.app x y).hom.push ((F.right (j y)).sub p) =
      (G.right (j y)).sub p) :
    ∃ b : BiAI (F.pre (id X) j) (G.pre (id X) j), ∀ x y, b.app (i x) y = a.app x y := by
  have ex (y) : ∃ b : AI (F.right (j y)) (G.right (j y)), ∀ x, b.app (i x) = a.app x y :=
    d.exists_ai (ef.right _) (eg.right _)
      ⟨fun x => a.app x y, fun f => by simpa [BiAF.pre] using! a.natural f (aid y)⟩
      (fun p => h _ _ p)
  choose b hb using ex
  refine ⟨⟨fun x y => (b y).app x, ?_⟩, fun x y => hb y x⟩
  intro x x' y y' f g
  change F.map f (j.map g) ≫ₐ _ = _ ≫ₐ G.map f (j.map g)
  rw [← F.right_left_map, ← G.right_left_map]
  refine d.slide (ef.right _) (eg.right _) (b y) (b y')
    (F.rightAT (j.map g)) (G.rightAT (j.map g)) (fun z => ?_) f
  rw [hb, hb]
  simpa [BiAF.pre] using! a.natural (aid z) g

theorem lift_bi (d : i.SubquotDense) (d' : j.SubquotDense)
    (ef : F.Exact) (eg : G.Exact) (a : BiAI (F.pre i j) (G.pre i j))
    (hx : ∀ x y (p : Sb (i x)), (a.app x y).hom.push ((F.right (j y)).sub p) =
      (G.right (j y)).sub p)
    (hy : ∀ x y (p : Sb (j y)), (a.app x y).hom.push ((F.left (i x)).sub p) =
      (G.left (i x)).sub p) :
    ∃ b : BiAI F G, ∀ x y, b.app (i x) (j y) = a.app x y := by
  obtain ⟨b, hb⟩ := d.lift_bi_one ef eg a hx
  have hy' (y x) (p : Sb (j y)) : (b.app x y).hom.push ((F.left x).sub p) =
      (G.left x).sub p := by
    let e : AI (F.right (j y)) (G.right (j y)) :=
      ⟨fun x => b.app x y, fun f => by simpa [BiAF.pre] using! b.natural f (aid y)⟩
    exact d.propagate ef eg p e (by simpa [e, hb] using fun z => hy z y p) x
  obtain ⟨c, hc⟩ := d'.lift_bi_one (j := id X) ef.flip eg.flip b.flip hy'
  exact ⟨c.flip, fun x y => (hc y (i x)).trans (hb x y)⟩

end SubquotDense

namespace Triple

variable {S T : Triple X Y Z D}

/-- The compatibility condition in the first variable. -/
@[expose] def On.Respects (a : S.On T i j k) : Prop :=
  ∀ x y z (p : Sb (i x)),
    (a.app x y z).hom.push ((S.focus (j y) (k z)).sub p) =
      (T.focus (j y) (k z)).sub p

omit [Abel Y] [Abel Z] in
private theorem On.extend_first (a : S.On T i j k) (d : i.SubquotDense)
    (es : ∀ y z, (S.focus y z).Exact) (et : ∀ y z, (T.focus y z).Exact) (h : a.Respects) :
    ∃ b : S.On T (id X) j k, ∀ x y z, b.app (i x) y z = a.app x y z := by
  have ex (y z) : ∃ b : AI (S.focus (j y) (k z)) (T.focus (j y) (k z)),
      ∀ x, b.app (i x) = a.app x y z :=
    d.exists_ai (es ..) (et ..)
      ⟨fun x => a.app x y z, fun f => by simpa using! a.natural f (aid y) (aid z)⟩
      (fun p => h _ _ _ p)
  choose b hb using ex
  refine ⟨⟨fun x y z => (b y z).app x, ?_⟩, fun x y z => hb y z x⟩
  intro x x' y y' z z' f g k'
  rw [S.split, T.split]
  refine d.slide (es ..) (et ..) (b y z) (b y' z') _ _ (fun u => ?_) f
  rw [hb, hb]
  simpa using! a.natural (aid u) g k'

private def fixThird {X Y Z D : Ac} (S : Triple X Y Z D) (z : Z) : BiAF X Y D where
  obj x y := S.obj x y z
  map f g := S.map f g (aid z)
  map_aid _ _ := S.map_aid ..
  map_seq _ _ _ _ := by rw [← S.map_seq, Mor.aid_seq]
  add_map _ _ _ := S.add1 ..
  map_add _ _ _ := S.add2 ..

private abbrev Exact3 (S : Triple X Y Z D) : Prop := S.Sections Exact Exact Exact

private theorem fix_exact (e : Exact3 S) (z) : (fixThird S z).Exact :=
  ⟨fun _ => e.2.1 .., fun _ => e.1 ..⟩

private theorem rot_exact (e : Exact3 S) : Exact3 S.rotate :=
  ⟨e.2.1, e.2.2, e.1⟩

private theorem On.extend_core (a : S.On T i j k) (d : i.SubquotDense)
    (es : Exact3 S) (et : Exact3 T)
    (hx : a.Respects) (hy : a.rotate.Respects) (hz : a.rotate.rotate.Respects) :
    ∃ b : S.On T (id X) j k, (∀ x y z, b.app (i x) y z = a.app x y z) ∧
      b.Respects ∧ b.rotate.Respects ∧ b.rotate.rotate.Respects := by
  obtain ⟨b, hb⟩ := a.extend_first d es.1 et.1 hx
  let u (y z) : AI (S.focus (j y) (k z)) (T.focus (j y) (k z)) :=
    ⟨fun x => b.app x y z, fun f => by simpa using! b.natural f (aid y) (aid z)⟩
  refine ⟨b, hb, fun x y z p => (u y z).push_sub p, ?_, ?_⟩
  · intro y z x p
    refine d.propagate (fix_exact es (k z)) (fix_exact et _) p (u y z) (fun x' => ?_) x
    change (b.app _ y z).hom.push _ = _
    rw [hb]
    exact hy y z x' p
  · intro z x y p
    refine d.propagate (fix_exact (rot_exact (rot_exact es)) (j y)).flip
      (fix_exact (rot_exact (rot_exact et)) _).flip p (u y z) (fun x' => ?_) x
    change (b.app _ y z).hom.push _ = _
    rw [hb]
    exact hz z x' y p

theorem On.lift_dense (a : S.On T i j k)
    (di : i.SubquotDense) (dj : j.SubquotDense) (dk : k.SubquotDense)
    (es : S.Sections Exact Exact Exact) (et : T.Sections Exact Exact Exact)
    (hx : a.Respects) (hy : a.rotate.Respects) (hz : a.rotate.rotate.Respects) :
    ∃ b : S.On T (id X) (id Y) (id Z), ∀ x y z, b.app (i x) (j y) (k z) = a.app x y z := by
  obtain ⟨b, hb, bx, by', bz⟩ := a.extend_core di es et hx hy hz
  obtain ⟨c, hc, _, cz, _⟩ := b.rotate.extend_core dj (rot_exact es) (rot_exact et) by' bz bx
  obtain ⟨d, hd⟩ := c.rotate.extend_first dk es.2.2 et.2.2 cz
  exact ⟨d.rotate, fun x y z => (hd z _ _).trans ((hc y _ _).trans (hb x y z))⟩

end Triple
end OAI.NumberTheory.Langlands.AF
