module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.PathMark.Thom.Geometry

/-!
# Two-step projective towers

Elementary classifier bookkeeping for `P(1^s ⊕ L)` over `P(E)`, with L
the tautological quotient. This tower resolves the projection from `P(1^s ⊕ E)`
to `P(E)`, which is undefined on `P(1^s)`. It allows integration along
the fibers in the [desuspension](API.lean).
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.PathMark.Thom.Hang

open CategoryTheory Plate Common

abbrev trivialRank (X : QP ℚ) (s : ℕ) := VB.free X (Fin s)
abbrev bank (s : ℕ) {X : QP ℚ} (L : VB X) := (trivialRank X s).prod L

variable {X B : QP ℚ} {s t : ℕ} {D E : VB B} {L L' K K' : VB X}

abbrev layer (s : ℕ) (e : L ⟶ L') : bank s L ⟶ bank s L' :=
  VB.Hom.prod (𝟙 _) e

lemma surj_prod {e : L ⟶ L'} {f : K ⟶ K'} (he : VB.Surj e) (hf : VB.Surj f) :
    VB.Surj (e.prod f) := by
  rintro x ⟨v,w⟩
  obtain ⟨i,rfl⟩ := he x v
  obtain ⟨j,rfl⟩ := hf x w
  exact ⟨(i,j), rfl⟩

lemma layerIso (s : ℕ) (e : L ≅ L') : IsIso (layer s e.hom) := by
  refine ⟨layer s e.inv, ?_, ?_⟩
  · exact congrArg (layer s) e.hom_inv_id
  · exact congrArg (layer s) e.inv_hom_id

/-- Over B: P(E), then P(1^s ⊕ L). -/
structure Tower (E : VB B) (s : ℕ) where
  P : E.Proj
  G : (bank s P.hyper).Proj

namespace Tower

variable (T : Tower E s)

abbrev roof := T.G.space
abbrev π := T.G.π ≫ T.P.π
abbrev tail := T.P.quotient.pull T.G.π

/-- The map v displays the given two-stage quotient. -/
def Flags (u : X ⟶ B) (q : E.pull u ⟶ L) (r : bank s L ⟶ K) (v : X ⟶ T.roof) : Prop :=
  ∃ (m : X ⟶ T.P.space) (w : u = m ≫ T.P.π) (e : L ≅ T.P.hyper.pull m),
    q ≫ e.hom = E.move w ≫ T.P.quotient.pull m ∧
    VB.Via _ _ T.G.quotient r m (layer s e.hom) v

lemma id : T.Flags T.π T.tail T.G.quotient (𝟙 _) :=
  ⟨T.G.π,rfl,.refl _,rfl,rfl,.refl _,rfl⟩

lemma lift (u : X ⟶ B) (q : E.pull u ⟶ L) (r : bank s L ⟶ K)
    (l : L.Rank 1) (p : VB.Surj q) (k : K.Rank 1) (d : VB.Surj r) :
    ∃ v, T.Flags u q r v := by
  obtain ⟨m,w,e,h⟩ := T.P.universal.lift u q l p
  have := layerIso s e
  obtain ⟨v,a⟩ := T.G.universal.via k d m (layer s e.hom)
  exact ⟨v,m,w,e,h,a⟩

variable {T} {u : X ⟶ B} {q : E.pull u ⟶ L} {r : bank s L ⟶ K}
  {v : X ⟶ T.roof}

namespace Flags

lemma first (h : T.Flags u q r v) : T.P.Displays u q (v ≫ T.G.π) := by
  obtain ⟨_,w,e,b,rfl,_⟩ := h
  exact ⟨w,e,b⟩

lemma base (h : T.Flags u q r v) : v ≫ T.π = u := h.first.base

/-- Often destruct this to reduce to universal quotients up to two isos. -/
lemma pair (h : T.Flags u q r v) :
    ∃ (w : u = v ≫ T.π)
      (e : L ≅ T.P.hyper.pull (v ≫ T.G.π))
      (f : K ≅ T.G.hyper.pull v),
      q ≫ e.hom = E.move w ≫ T.tail.pull v ∧
      r ≫ f.hom = layer s e.hom ≫ T.G.quotient.pull v := by
  obtain ⟨_,w,e,b,rfl,f,g⟩ := h
  exact ⟨w,e,f,b,g⟩

lemma unique (h : T.Flags u q r v) {v'} (h' : T.Flags u q r v') : v = v' := by
  obtain ⟨m,rfl,e,b,d⟩ := h
  obtain ⟨m',w,e',b',d'⟩ := h'
  have a : T.P.Displays (m ≫ T.P.π) q m := ⟨rfl,e,b⟩
  obtain rfl := a.unique T.P.universal (v' := m') ⟨w,e',b'⟩
  have : Epi q := by
    have z := T.P.surj.pull m
    change q ≫ _ = T.P.quotient.pull m at b
    rw [e.eq_comp_inv.mpr b]
    exact (z.comp (VB.surj _)).epi
  obtain rfl : e = e' := Iso.ext ((cancel_epi q).mp (b.trans b'.symm))
  have := layerIso s e
  exact d.unique T.G.universal d'

lemma pull (h : T.Flags u q r v) {Y : QP ℚ} (f : Y ⟶ X) :
    T.Flags (f ≫ u) (q.pull f) (r.pull f) (f ≫ v) := by
  obtain ⟨m,rfl,e,b,d⟩ := h
  exact ⟨f ≫ m,rfl,VB.pullIso e f,congrArg (VB.Hom.pull · f) b,d.pull f⟩

lemma ofIso (h : T.Flags u q r v) {q' : E.pull u ⟶ L'} {r' : bank s L' ⟶ K'}
    (e : L' ≅ L) (f : K' ≅ K) (a : q' ≫ e.hom = q)
    (c : r' ≫ f.hom = layer s e.hom ≫ r) :
    T.Flags u q' r' v := by
  obtain ⟨m,w,e',b,j,d⟩ := h
  refine ⟨m,w,e ≪≫ e',by rw [Iso.trans_hom, ← Category.assoc, a, b], j, ?_⟩
  exact VB.Carries.trans (a := layer s e.hom) ⟨f,c⟩ d

end Flags

variable (T) (U : Tower D t)

/-- Act contravariantly on both bundles: the one on B and the added trivial one. -/
def Raises (p : D ⟶ E) (d : trivialRank B t ⟶ trivialRank B s) (g : T.roof ⟶ U.roof) :
    Prop :=
  ∀ ⦃Y : QP ℚ⦄ ⦃L K : VB Y⦄ ⦃u : Y ⟶ B⦄ ⦃q : E.pull u ⟶ L⦄ ⦃r : bank s L ⟶ K⦄
    ⦃v : Y ⟶ T.roof⦄,
    T.Flags u q r v →
    U.Flags u (p.pull u ≫ q) ((d.pull u).prod (𝟙 _) ≫ r) (v ≫ g)

lemma raises {p : D ⟶ E} {d : trivialRank B t ⟶ trivialRank B s}
    (hp : VB.Surj p) (hd : VB.Surj d) :
    ∃ g, T.Raises U p d g := by
  obtain ⟨g,h⟩ := U.lift T.π (p.pull _ ≫ T.tail) ((d.pull T.π).prod (𝟙 _) ≫ T.G.quotient)
    (T.P.line.pull _) ((hp.pull _).comp (T.P.surj.pull _))
    T.G.line ((surj_prod (hd.pull _) (VB.surj _)).comp T.G.surj)
  refine ⟨g, fun Y L K u q r v a => ?_⟩
  obtain ⟨rfl,e,f,i,j⟩ := a.pair
  apply (h.pull v).ofIso e f
  · rw [Category.assoc,i]; rfl
  · rw [Category.assoc,j]; rfl

variable (P : D.Proj)

/-- From a tower to the single bundle on the sum (think blow-down). -/
def Drops (p : D ⟶ bank s E) (g : T.roof ⟶ P.space) : Prop :=
  ∀ ⦃Y : QP ℚ⦄ ⦃L K : VB Y⦄ ⦃u : Y ⟶ B⦄ ⦃q : E.pull u ⟶ L⦄ ⦃r : bank s L ⟶ K⦄
    ⦃v : Y ⟶ T.roof⦄,
    T.Flags u q r v →
    P.Displays u (p.pull u ≫ layer s q ≫ r) (v ≫ g)

lemma drops {p : D ⟶ bank s E} (hp : VB.Surj p) : ∃ g, T.Drops P p g := by
  obtain ⟨g,h⟩ := P.universal.lift T.π (p.pull _ ≫ layer s T.tail ≫ T.G.quotient) T.G.line
    ((hp.pull _).comp ((surj_prod (VB.surj _) (T.P.surj.pull _)).comp T.G.surj))
  refine ⟨g, fun Y L K u q r v a => ?_⟩
  obtain ⟨rfl,e,f,i,j⟩ := a.pair
  apply (h.pull v).ofIso f
  rw [Category.assoc,Category.assoc,j]
  exact congrArg (fun x => p.pull (v ≫ T.π) ≫ layer s x ≫ T.G.quotient.pull v) i

end Tower
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.PathMark.Thom.Hang
