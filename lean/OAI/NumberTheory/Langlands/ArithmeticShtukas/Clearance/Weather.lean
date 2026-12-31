module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Clearance.Shelf
public import OAI.NumberTheory.Langlands.LatticeModifications.Moray.Clear
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Filigree.Seller

/-!
# Joint opals

Buy once across all donor-appointments compatible with a tint.
-/

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Clearance

open LatticeModifications Moray Filigree LatticeModifications.Filigree Supply KH Orchard Filter

variable {F : Type} [Field F] [NumberField F]
  {g : Config F} {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Evaluators K]
  [GenericKit.{0}] [VelocityKit.{0}]
  {B : Backdrop} {W : WireSys B.N}
  (t : Tree g K B W) (D : Daylight g.setup) (r : Wall.Reservoir)

@[expose] public section

/-- At this index the opals pay for any unary appointment
compatible with the tint. -/
def Mild (i : Index g K) (s : Shelf g (t.scope i))
    (m : g.setup.FanMap) (X : Col → g.clock.Color) (v : B.Opals g.setup W) : Prop :=
  ∀ {y C} {u : Terrain (t.scope i) y} {f j}, Tint rfl X f u →
    s.pantry.Gate r C u f j →
      s.pantry.Clear D r C u f j m (v.visit (t.turn i))

def Weather : Prop :=
  ∀ (A : Set (Index g K)), A.Finite → Set.InjOn (fun i : Index g K => i.1.p) A →
  ∀ (s : ∀ i : A, Shelf g (t.scope i)), (∀ i, (s i).Prepared r) →
    ∀ m X, ∃ v : B.Opals g.setup W, (∀ w, v 0 w = ⊥) ∧ ∀ i : A, Mild t D r i (s i) m X v

variable {t D r} {i j : Index g K} {s : Shelf g (t.scope i)} {s' : Shelf g (t.scope j)}

lemma Weather.single (h : Weather t D r) (p : s.Prepared r) (m X) :
    ∃ v, Mild t D r i s m X v := by
  let A := ({i} : Set (Index g K))
  let u : ∀ k : A, Shelf g (t.scope k) :=
    fun k => (k.property : k.val = i).symm ▸ s
  let a : A := ⟨i, rfl⟩
  have ready (k) : (u k).Prepared r := by
    have : k = a := Subtype.ext k.property
    rw [this]
    exact p
  obtain ⟨v, _, ok⟩ := h A (Set.finite_singleton _) (Set.injOn_singleton _ _) u ready m X
  exact ⟨v, ok a⟩

lemma Weather.pair (h : Weather t D r) (ne : i.1.p ≠ j.1.p)
    (p : s.Prepared r) (q : s'.Prepared r) (m X) :
    ∃ v : B.Opals g.setup W, (∀ w, v 0 w = ⊥) ∧
      Mild t D r i s m X v ∧ Mild t D r j s' m X v := by
  classical
  let A := ({i,j} : Set (Index g K))
  have apart : Set.InjOn (fun i : Index g K => i.1.p) A :=
    Set.injOn_pair.mpr (fun e => (ne e).elim)
  have sep : j ≠ i := fun e => ne (by rw [e])
  have forms (k : A) (no : (k : Index g K) ≠ i) : (k : Index g K) = j :=
    Or.resolve_left k.property no
  let u (k : A) : Shelf g (t.scope k) :=
    if e : (k : Index g K) = i then e.symm ▸ s else (forms k e).symm ▸ s'
  let a : A := ⟨i, Or.inl rfl⟩
  let b : A := ⟨j, Or.inr rfl⟩
  have ea : u a = s := by simp [u, a]
  have eb : u b = s' := by simp [u, b, sep]
  have ready (k) : (u k).Prepared r := by
    rcases k.property with e|e
    · have : k = a := Subtype.ext e
      rw [this, ea]
      exact p
    · have : k = b := Subtype.ext e
      rw [this, eb]
      exact q
  obtain ⟨v, zero, mild⟩ := h A ((Set.finite_singleton _).insert _) apart u ready m X
  refine ⟨v, zero, ?_, ?_⟩
  · rw [← ea]
    exact mild a
  · rw [← eb]
    exact mild b

end

/-! Each shelf can be installed on the corresponding floor of a common
showroom. The radial condition has been chosen precisely so these
requests are compatible. -/

variable {t D r} {c : Census} [Serre.Available.{0}]

/-- Admission to a mixed showroom. -/
private structure Admitted (i : Index g K) (s : Shelf g (t.scope i))
    (D : Daylight g.setup) (r : Wall.Reservoir) (c : Census)
    (m : g.setup.FanMap) {a : g.setup.QuakeShape} (e : a = g.slot (t.scope i))
    (z : Inlay a) (R : Radii z)
    (d : Filigree.District (pier (t.scope i) e)) : Prop where
  sound : d.Sound D (c.emblem (t.scope i))
  radial (h) :
    ∃ x : Gem (pier (t.scope i) e) (Draw m z),
      x.Cut d.toll d.Y ∧ (∀ b, x.foot b = m.foot (t.scope i) b.1) ∧
      ∀ b, x.pose b = beamPose R (t.scope i) (t := m) h b
  mild (X : Col → g.clock.Color) (v : B.Opals g.setup W) :
    (∀ {I : Type} {U : UFrame I} {y} {k : Deck U}
      {u : Terrain (t.scope i) y} {F' f j C},
      Tint e X f u →
      Campaign d D (c.emblem (t.scope i)) k (fun _ => u) F' f j C →
      d.Paid k (fun _ => u) f j C (fun _ => v.visit (t.turn i))) →
    Mild t D r i s m X v

private theorem admitted (i : Index g K) {s : Shelf g (t.scope i)}
    (p : s.Prepared r) (w : Fuel D r c (t.o i) (t.scope i)) (m : g.setup.FanMap)
    {a} (e : a = g.slot (t.scope i))
    {z : Inlay a} (z_eq : HEq z (g.sashMosaic (t.scope i)))
    (h : Nonempty (Radii z)) :
    ∃ d, Admitted i s D r c m e z (Classical.choice h) d := by
  subst a
  have : z = g.sashMosaic (t.scope i) := eq_of_heq z_eq
  subst z
  refine ⟨s.pantry.district D m, w.sound p.stock.valid m, p.radial h m, ?_⟩
  intro X v pay _ _ _ _ _ tint gate
  exact ⟨gate, fun age => pay tint (gate.campaign w age m)⟩

public theorem indoor [HaveRadial]
    (fuel : ∀ i, Fuel D r c (t.o i) (t.scope i))
    (sell : Seller t D (fun i => c.emblem (t.scope i))) :
    Weather t D r := by
  intro A fa inj s prep m X
  rcases A.eq_empty_or_nonempty with rfl | ⟨i, _⟩
  · exact ⟨⊥, fun _ => rfl, fun i => (Set.notMem_empty _ i.property).elim⟩
  let a := g.slot (t.scope i)
  let z : Inlay a := g.sashMosaic (t.scope i)
  have h : Nonempty (Radii z) := HaveRadial.radii ..
  have fit (j : A) : a = g.slot (t.scope j) := slot_eq (t.scope i) (t.scope j)
  have mosaic (j : A) : HEq z (g.sashMosaic (t.scope j)) :=
    HEq.trans (g.sashMosaic_eq (t.scope i)) (g.sashMosaic_eq (t.scope j)).symm
  choose d adm using fun j : A =>
    admitted (t := t) (z := z) j (prep j) (fuel j) m (fit j) (mosaic j) h
  let showplace : Showroom t :=
    ⟨A, m, a, z, Classical.choice h, fit, d⟩
  obtain ⟨v, sale⟩ := sell showplace
    ⟨fa, inj, fun j => (adm j).sound, fun j => (adm j).radial⟩ X
  refine ⟨v, sale.zero, fun j => (adm j).mild X v ?_⟩
  intro I U y d u _ _ _ _ tint cam
  exact sale.paid j (T := fun _ => u) (Eventually.of_forall fun _ => tint) cam

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Clearance
