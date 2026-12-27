module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Shine
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Dawn.Salon

/-!
# Slot degree one at the negative corner

In a stellar roster, the square with high overrides gives an identification
with coefficient prefixes. This identification does not depend on the
override stage.

At depth at least `X.head`, `X.pearl` identifies first Čech cohomology
with the observation object of the coefficient prefix. As depth
decreases, the induced map corresponds to projection to the shorter
prefix (`Bevel.pearl_flow`).
-/

@[expose] public section
noncomputable section

set_option maxHeartbeats 30000

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD

open _root_.CategoryTheory CategoryTheory Limits SharedCat P2 P4 Dawn P6 BSD.Bound Log

namespace P4.Dawn

variable {I : Type*} [Finite I] [LinearOrder I]
  {T : Type*} [Preorder T]
  {P : Type*} [Category.{0} P] [Preadditive P]
  {X Y : Sh I T (Obj P)} {t u : T} {x y : P}

/-- Degree-one Čech cohomology, as Abelian objects. -/
abbrev firstH : (Chart I ⥤ Obj P) ⥤ Obj P :=
  (cech I).cochainFunctor ⋙ HomologicalComplex.homologyFunctor _ _ 1

abbrev emptySalon (P : Type*) [Category.{0} P] [Preadditive P] : Salon.{0,0} P :=
  ⟨Empty, Empty.elim⟩

namespace Glint.Lit
variable {g : Glint X t x} {k : Glint Y u y}

def pearl (h : g.Lit) : RepBy (firstH.obj (X.obj t)) x :=
  ⟨(h.stamp (emptySalon P)).iso.symm⟩

lemma pearl_rel (h : g.Lit) (h' : k.Lit)
    {f : X.obj t ⟶ Y.obj u} {a : x ⟶ y}
    (m : g.Map k f a) :
    h.pearl.Rel h'.pearl (firstH.map f) a := by
  have sq : (reps P).map a ≫ h'.pearl.iso.inv = h.pearl.iso.inv ≫ firstH.map f :=
    (h.aligned_stamp (emptySalon P)).comm (h'.aligned_stamp _) m
  rw [RepBy.Rel, ← cancel_mono h'.pearl.iso.inv,
    Category.assoc, Iso.hom_inv_id, Category.comp_id, Category.assoc, sq, Iso.hom_inv_id_assoc]

end Glint.Lit
end P4.Dawn

namespace P6.Epoch.Roster
variable {e : Epoch} {s : Finset ℝ} {hs : e.Zone s}
  {I : Type} {b : Bgt I} {k : I → Docking}
  {X Y Z : e.Roster hs b k}
  {d t d' t' d'' : Rise b.u}

/-- Negative corner (independent of override stage). -/
abbrev basin (X : e.Roster hs b k) (d : Rise b.u) := X.hat d d ∅

lemma basin_anti (X : e.Roster hs b k) (hd : d' ≤ d) : X.basin d ≤ X.basin d' := by
  rw [basin,basin,X.hat_empty d d d']
  exact X.hat_mono hd le_rfl le_rfl

variable {P : Type*} [Category.{0} P] [Preadditive P]
  {L : (hs.wx b.u).Paint P} {F : e.exactCat s b.u ⥤ P}

abbrev pool (X : e.Roster hs b k) (L : (hs.wx b.u).Paint P) (d : Rise b.u) :=
  (X.sheet L).obj (X.basin d)

abbrev flow (X : e.Roster hs b k) (L : (hs.wx b.u).Paint P) (hd : d' ≤ d) :
    X.pool L d ⟶ X.pool L d' :=
  (X.sheet L).map (homOfLE (X.basin_anti hd))

namespace Bevel
variable [F.Additive] (B : Bevel hs b k L F)

def pearlAt (g : X.Gate d t) :
    RepBy (firstH.obj (X.pool L d)) (F.obj (X.y.cut d)) :=
  (B.lit g rfl rfl).pearl

lemma pearlAt_rel (g : X.Gate d t) (g' : Y.Gate d' t')
    {f : X.pool L d ⟶ Y.pool L d'} {a}
    (h : (B.shine g rfl rfl).Map (B.shine g' rfl rfl) f a) :
    (B.pearlAt g).Rel (B.pearlAt g') (firstH.map f) a :=
  (B.lit g rfl rfl).pearl_rel (B.lit g' rfl rfl) h

lemma pearlAt_flow (g : X.Gate d t) (g' : X.Gate d' t')
    (hd : d' ≤ d) (ht : t ≤ t') :
    (B.pearlAt g).Rel (B.pearlAt g') (firstH.map (X.flow L hd)) (F.map (X.y.cutπ d d')) := by
  apply B.pearlAt_rel g g'
  let jump m : X.wash L d t m ⟶ X.wash L d' t' m :=
    (X.sheet L).map (homOfLE (X.hat_mono hd ht le_rfl))
  refine B.compare g g' jump ?_ ?_
  · intro m m' l
    dsimp only [jump, brush,wash]
    rw [← Functor.map_comp,← Functor.map_comp]
    rfl
  · erw [B.inc g g' _ _ (X.hat_mono hd ht le_rfl), ← F.map_comp, ← F.map_comp]
    exact congrArg _ (X.ready.pin_shift g g' hd ht)

/-- Prefix identification at the low negative corner. -/
def pearl (X : e.Roster hs b k) (hd : X.head ≤ d) :
    RepBy (firstH.obj (X.pool L d)) (F.obj (X.y.cut d)) :=
  B.pearlAt (X.gate hd le_rfl)

include B in
lemma thin (X : e.Roster hs b k) (hd : X.head ≤ d) :
    ThinH ((cech _).cochain (X.pool L d)) 1 :=
  ((B.lit (X.gate hd le_rfl) rfl rfl).stamp (emptySalon P)).thin

lemma pearlAt_mono (g : X.Gate d t) (g' : X.Gate d t') (ht : t ≤ t') :
    B.pearlAt g = B.pearlAt g' := by
  have h := B.pearlAt_flow g g' le_rfl ht
  have eq : X.flow L (le_refl d) = 𝟙 _ := (X.sheet L).map_id _
  rw [eq, PCat.cutπ_self, F.map_id, firstH.map_id] at h
  exact (RepBy.eq_iff ..).mpr h

lemma pearlAt_eq (g : X.Gate d t) : B.pearlAt g = B.pearl X g.deep :=
  (B.pearlAt_mono g (g.rise le_sup_left) le_sup_left).trans
    (B.pearlAt_mono (X.gate g.deep le_rfl) _ le_sup_right).symm

lemma pearl_rel (g : X.Gate d t) (g' : Y.Gate d' t')
    {f : X.pool L d ⟶ Y.pool L d'} {a}
    (h : (B.shine g rfl rfl).Map (B.shine g' rfl rfl) f a) :
    (B.pearl X g.deep).Rel (B.pearl Y g'.deep) (firstH.map f) a := by
  have k := B.pearlAt_rel g g' h
  rwa [pearlAt_eq, pearlAt_eq] at k

lemma pearl_flow (X : e.Roster hs b k) (hx : X.head ≤ d') (hd : d' ≤ d) :
    (B.pearl X (hx.trans hd)).Rel (B.pearl X hx)
      (firstH.map (X.flow L hd)) (F.map (X.y.cutπ d d')) := by
  have k := B.pearlAt_flow (X.gate (hx.trans hd) le_rfl) (X.gate hx le_sup_left) hd le_sup_right
  rwa [pearlAt_eq, pearlAt_eq] at k

end Bevel

abbrev exactPool (X : e.Roster hs b k) (d : Rise b.u) := X.pool (hs.ink b.u) d
abbrev softPool (X : e.Roster hs b k) (p : Spend b) (d : Rise b.u) := X.pool (p.rail.paint hs) d

abbrev pearl (X : e.Roster hs b k) (hd : X.head ≤ d) :
    RepBy (firstH.obj (X.exactPool d)) (X.y.cut d) :=
  (exactBevel hs b k).pearl X hd

abbrev softPearl (X : e.Roster hs b k) (p : Spend b) (hd : X.head ≤ d) :
    RepBy (firstH.obj (X.softPool p d)) (X.hem p d) :=
  (softBevel hs k p).pearl X hd

abbrev softFlow (X : e.Roster hs b k) (p : Spend b) (hd : d' ≤ d) :
    X.softPool p d ⟶ X.softPool p d' :=
  X.flow (p.rail.paint hs) hd

/-- The soft slot map induces on degree one the indicated prefix cut;
the cut is stable (determines all cuts to this target depth, by
projection/inclusion from arbitrary source depth). -/
structure Carries (p : Spend b) (hd : X.head ≤ d) (hd' : Y.head ≤ d')
    (f : X.softPool p d ⟶ Y.softPool p d') (a : X.y ⟶ Y.y) : Prop where
  stable : (p.atZone e s).Stable d d' a
  rel : (X.softPearl p hd).Rel (Y.softPearl p hd')
    (firstH.map f) ((p.atZone e s).cut d d' a stable.ok)

lemma carries_flow (X : e.Roster hs b k) (p : Spend b)
    (hd : X.head ≤ d') (l : d' ≤ d) :
    Carries p (hd.trans l) hd (X.softFlow p l) (𝟙 X.y) :=
  ⟨Precision.stable_id _ l, (softBevel hs k p).pearl_flow X hd l⟩

variable {p : Spend b} {hd : X.head ≤ d} {hd' : Y.head ≤ d'} {hd'' : Z.head ≤ d''}
  {f : X.softPool p d ⟶ Y.softPool p d'} {a : X.y ⟶ Y.y}

lemma Carries.comp {g : Y.softPool p d' ⟶ Z.softPool p d''} {c}
    (h : Carries p hd hd' f a) (h' : Carries p hd' hd'' g c) :
    Carries p hd hd'' (f ≫ g) (a ≫ c) := by
  refine ⟨h.stable.comp h'.stable,?_⟩
  rw [Functor.map_comp, h'.stable.cut_comp h.stable.ok]
  exact h.rel.comp h'.rel

variable {g : X.Gate d t} {g' : Y.Gate d' t'} {z} {o : X.Op Y p z}

lemma Stencil.carries_of_map (h : Stencil p g g' o a)
    (m : (X.shine p g rfl rfl).Map (Y.shine p g' rfl rfl)
      f ((p.atZone e s).cut d d' a h.stable.ok)) :
    Carries p g.deep g'.deep f a :=
  ⟨h.stable, (softBevel hs k p).pearl_rel g g' m⟩

lemma Stencil.carries (h : Stencil p g g' o a)
    (pay : ∀ m, X.hat d t m + z ≤ Y.hat d' t' m) :
    Carries p g.deep g'.deep (o.app (X.basin d) (Y.basin d') (pay ∅)) a := by
  apply h.carries_of_map
  refine shine_map (fun m => o.app _ _ (pay m)) ?_ h.spell rfl
  intros
  exact (o.pre ..).trans (o.post ..).symm

/-- If the global map has an inverse, a partial left-inverse on the slots
reads the corresponding cut of the inverse. More precisely we only need
a right-inverse to the global map. -/
lemma Carries.reverse (h : Carries p hd hd' f a)
    (c : Y.y ⟶ X.y) (ok : (p.atZone e s).Ok c) (right : c ≫ a = 𝟙 _)
    {hx : X.head ≤ d''} (l : d'' ≤ d)
    {j : Y.softPool p d' ⟶ X.softPool p d''}
    (left : f ≫ j = X.softFlow p l) :
    Carries p hd' hx j c := by
  let q := p.atZone e s
  let u := (Y.softPearl p hd').send (X.softPearl p hx) (firstH.map j)
  have hu : (Y.softPearl p hd').Rel (X.softPearl p hx) (firstH.map j) u := RepBy.rel_send ..
  have left' : q.cut d d' a h.stable.ok ≫ u = q.π X.y d d'' := by
    apply (h.rel.comp hu).unique
    rw [← firstH.map_comp, left]
    exact (X.carries_flow p hx l).rel
  have e' (k) : q.cut k d'' c ok = q.π Y.y k d' ≫ u := by
    rw [← q.cut_π ok (show d''.level ≤ d.level from l), ← left', ← Category.assoc,
      ← h.stable.cut_comp ok]
    exact (Precision.cut_congr (hg := q.ok_id) right) =≫ _
  have z : q.cut d' d'' c ok = u := by rw [e', Precision.π_self, Category.id_comp]
  exact ⟨⟨ok, fun k => by rw [z, e']⟩, z.symm ▸ hu⟩

end P6.Epoch.Roster
end OAI.NumberTheory.BirchSwinnertonDyer.BSD
