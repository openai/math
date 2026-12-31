module

public import OAI.NumberTheory.Langlands.LatticeModifications.Cleaver.Obligation
import OAI.NumberTheory.Langlands.LatticeModifications.SceneWitness

/-! # Issuing bills on a column

Given a row on the high column:

* Its values on seeds are quiet, by the receipts evaluated on the gate
  (and validity for the aisle of that gate).
* Its target already extends. Lift the source by Morita on the complex
  envelope; thus get a bill.
* To compare the bill after post, use specified quietness downstream.
-/

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Beacon

open _root_.CategoryTheory DG LatticeModifications Rees Cache

variable {M : Type}

/-- Quiet full faithfulness lets us lift a square of isomorphisms. -/
theorem compare_rows {A P : Type} [SmallCategory A] [SmallCategory P]
    {D : DGCat.{0}} [Stable D]
    {j : A ⥤ P ⥤ D.Obj} (ff : QuietFF j)
    {r s : Row M A}
    (i : r.map j ≅ s.map j)
    (q : Quiet (j.obj r.src) (j.obj r.src))
    (m : Quiet (j.obj r.src) (j.obj r.tgt))
    (p : Quiet (j.obj r.tgt) (j.obj r.tgt)) :
    ∃ h : r ≅ s, Row.mapHom h.hom j = i.hom := by
  obtain ⟨e, he⟩ := ff.iso
    (q.of_iso (Iso.refl _) (Row.srcIso i)) (Row.srcIso i)
  obtain ⟨f, hf⟩ := ff.iso
    (p.of_iso (Iso.refl _) (Row.tgtIso i)) (Row.tgtIso i)
  have comm a : r.cash a ≫ f.hom = e.hom ≫ s.cash a := by
    apply (ff (m.of_iso (Iso.refl _) (Row.tgtIso i))).1
    rw [Functor.map_comp, Functor.map_comp, he, hf]
    exact i.hom.comm a
  exact ⟨Row.isoMk e f comm, Row.hom_ext _ _ he hf⟩

variable {S : Type} [SmallCategory S] [Preadditive S] [Linear ℚ S] {D : DGCat.{0}}

/-- Enhance a row keeping a given target. -/
theorem enhance_row [MoritaLaw] [Stable D] (r : Row M (S ⥤ D.Obj))
    (q : Quiet r.src r.src) (m : Quiet r.src r.tgt)
    (a : r.src.Additive)
    {g : Enh (cpx S) D} (t : (atGens D).obj g = r.tgt) :
    ∃ h : Nick M (cpx S) D, h.tgt = g ∧ h.map (atGens D) = r := by
  obtain ⟨f, hf⟩ := cpx.enhance r.src q
  change (atGens D).obj f = r.src at hf
  obtain ⟨x, y, c⟩ := r
  change _ = x at hf
  change _ = y at t
  subst x
  subst y
  choose b hb using fun k => (atGens_quietFF m).2 (c k)
  exact ⟨⟨f, g, b⟩, rfl, congrArg (Row.mk _ _) (funext hb)⟩

variable {X : DGCat.{0}}

theorem comp_ids {C : Type} [SmallCategory C] {x y : C} {f g : x ⟶ y} (h : f = g) :
    f ≫ 𝟙 _ = 𝟙 _ ≫ g := by simp [h]

def compareF (f : Enh (cpx S) D) (F : Enh D X) :
    (atGens X).obj (F.comp f) ≅ (atGens D).obj f ⋙ F.h :=
  NatIso.ofComponents (fun _ => Iso.refl _) (fun {_ _} u =>
    comp_ids (DGCat.Obj.comp_h_map F f ((cpx.ι S).map u)))

def atGensPost (r : Nick M (cpx S) D) (F : Enh D X) :
    (r.post F).map (atGens X) ≅ (r.map (atGens D)).map ((Functor.whiskeringRight ..).obj F.h) :=
  Row.isoMk (compareF r.src F) (compareF r.tgt F) (fun k => by
    ext s
    exact comp_ids (atV_postMap F (r.cash k) ((cpx.ι S).obj s)))

/-- Column through all seeds. -/
def column (a : Aisle S) (x : a.X) (p : ∀ s, a.d s x) : S ⥤ Pad a.d :=
  Pad.mkFunctor _ (𝟭 _) ((Functor.const _).obj x) p

lemma atGens_column (a : Aisle S) (g : a.Pack D)
    (x : a.X) (p : ∀ s, a.d s x) :
    (atGens D).obj ((vert D (a.curtain.vertex x)).enh.comp g) =
      column a x p ⋙ (a.glance D).obj g := by
  rw [atGens_post, Strict.enh_h]
  let i : S ⥤ FullDom (fun s => a.d s x) := {
    obj := fun s => ⟨s, p s⟩
    map := fun u => u
    map_id := fun _ => rfl
    map_comp := fun _ _ => rfl }
  exact congrArg (fun k => i ⋙ k)
    (a.curtain.survey_col a.d ((atGens _).obj g) x).symm

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Beacon


namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Beacon

open LatticeModifications Peak PIT Supply Lab Wall Rees

variable {r : Roster} {S : Shape r}
  {I : Type} {M : Machine I} {x y : Pod S M}

open _root_.CategoryTheory DG Cache Kiosk Cleaver

variable {H : Heart} {K : Type} {w : Kiosk M} {A : Mint H} {b : Bourse x y H K}
variable {X : DGCat.{0}} {px : Deck x} {py : Deck y} {c j : ℚ}

abbrev survey (w : Kiosk M) (A : Mint H) (x : Pod S M) (c : ℚ) :=
  x.test.curtain.survey (w.cx x c) A.metal.C

private lemma quiet {a : y.edict.Packet}
    {V W : Track (Lots (x := x) (y := y)) H.C}
    (v : x.test.curtain.Room (w.cx x c))
    {F G : w.Seed ⥤ (x.test.Rep A.metal.C).Obj}
    (h : Carbon A a V ((survey w A x c).obj F))
    (k : Carbon A a W ((survey w A x c).obj G)) : Quiet F G :=
  v.quiet (fun z t => (Metal.ok.noNeg (A.lift _).2 (A.lift _).2).of_iso
    (h.iso z).symm (k.iso t).symm)

theorem tGamma_of_carbon [MoritaLaw] (u : Twins w A b c j px py)
    (v : x.test.curtain.Room (w.cx x c))
    [Stable X] (gx : Enh (x.test.Rep A.metal.C) X)
    (a : py.Line) (g : Nick K (cpx w.Seed) X)
    (R : Row K (w.Seed ⥤ (x.test.Rep A.metal.C).Obj))
    (add : R.src.Additive)
    (t : (atGens _).obj (sectionAt (w := w) (x := x) (y := y)
      (i := .X) (c := c) (d := py) A.metal.C u.rox.pack a) = R.tgt)
    (l : Carbon A (py.f.obj a) b.base ((survey w A x c).obj R.src))
    (r : Carbon A (py.f.obj a) (b.delta j) ((survey w A x c).obj R.tgt))
    (comm : ∀ k z,
      ((survey w A x c).map (R.cash k)).app z ≫ (r.iso z).hom =
        (l.iso z).hom ≫ A.up.map (b.beta j k (tag (py.f.obj a) z)))
    (pays : ∀ {z z' : Gate w x c} (f : z ⟶ z') m, TapeFor (py.f.obj a) f m → b.pays _ _ m)
    (iso : (g.map (atGens X)) ≅ R.map ((Functor.whiskeringRight ..).obj gx.h))
    (q : Quiet ((atGens X).obj g.src) ((atGens X).obj g.src))
    (m : Quiet ((atGens X).obj g.src) ((atGens X).obj g.tgt))
    (p : Quiet ((atGens X).obj g.tgt) ((atGens X).obj g.tgt)) :
    u.TGamma gx a g := by
  obtain ⟨h, e, lift⟩ := enhance_row R (quiet v l l) (quiet v l r) add t
  subst R
  obtain ⟨i, _⟩ := compare_rows atGens_quietFF (iso ≪≫ (atGensPost h gx).symm) q m p
  exact ⟨h, ⟨eqToIso e⟩, ⟨⟨l, r, comm, pays⟩⟩, ⟨i⟩⟩

set_option backward.isDefEq.lazyProjDelta false in
lemma sign [MoritaLaw]
    (u : Twins w A b c j px py) (a : py.Line) (e : Twins.High w py c a)
    [Stable X] (gx : Enh (x.test.Rep A.metal.C) X) (g : Nick K (cpx w.Seed) X)
    (v : (w.rack x y c .X py).Valid) (_ : A.Good 1)
    (h : u.Open a e)
    (q : (u.peek a e gx).Across Quiet (u.peek a e gx))
    (i : Nonempty (g.map (atGens _) ≅ u.peek a e gx)) :
    u.TGamma gx a g := by
  obtain ⟨i⟩ := i
  let f := Twins.slice x a e
  refine tGamma_of_carbon u v.2.2 gx a g (u.atColumn a e) h.add
    (atGens_column (D := x.test.Rep A.metal.C) (w.rack x y c .X py).x u.rox.pack a e)
    ⟨fun z => u.right.receipt.iso (f.obj z), fun g m t =>
      u.right.receipt.square _ _ (f.map g) m (h.admits g m t)⟩
    ⟨fun z => u.rox.receipt.iso (f.obj z), fun g m t =>
      u.rox.receipt.square _ _ (f.map g) m (h.admits g m t)⟩
    (fun k z => u.rox.agrees k (f.obj z))
    (fun g m t => u.rpays _ _ (f.map g) m (h.admits g m t)) i
    (q.1.1.of_iso (Row.srcIso i.symm) (Row.srcIso i.symm))
    (q.1.2.of_iso (Row.srcIso i.symm) (Row.tgtIso i.symm))
    (q.2.2.of_iso (Row.tgtIso i.symm) (Row.tgtIso i.symm))

public theorem bondLaw [MoritaLaw] : BondLaw where
  sign u a e _ _ gx g := sign u a e gx g

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Beacon
