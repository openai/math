module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Mountain.Powered
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Mountain.Terms
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Detect.Signal.Bulk
import OAI.NumberTheory.Langlands.DG.Whisk
import OAI.NumberTheory.Langlands.Price.RCost

/-!
# Cargo travelling by Returns

Data needed in rows and upstairs, and movement through an ordinary step.
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Mountain.Cargo

open DG CategoryTheory LatticeModifications Cache Sweep Detect.Signal Filter Topology

variable {C D : DGCat.{0}}

/-- Invariant charge over the homotopy category. -/
def IsoFunds (f : C.Obj → ℝ) : Prop :=
  ∀ ⦃a b⦄, (a ≅ b) → f a = f b

/-- Invariant even with respect to isomorphisms in a displaying
enlargement (e.g. if charge extends there). -/
def GrowFunds (f : C.Obj → ℝ) (e : C ⟶ D) : Prop :=
  ∀ ⦃a b⦄, (e.obj a ≅ e.obj b) → f a = f b

variable {I : Type} {U : UFrame I} {A : I → DGCat.{0}} [∀ i, Stable (A i)]

/-- Reading on bulk agrees with ultralimit for any representative. -/
structure ReadFunds (K : BUP U A) (f : K.cat.Obj → ℝ)
    (p : ∀ i, (A i).Obj → ℝ) : Prop where
  rows : ∀ᶠ i in U.f, IsoFunds (p i)
  wage (v : K.pre.Obj) : Tendsto (fun i => p i (v.val i))
    U.f (𝓝 (f (K.ob v)))

variable {M V : Type} {xs ys : I → Dial}

/-- Row conditions for cargo travel through returns.
Each row has cargo (task-dependent eventual coverage); in addition
necessary powers and charge bounds to calibrate to **uniform**
visibility before travel. -/
structure Stocked (U : UFrame I)
    (u : ∀ i, Parcel M (xs i) (ys i)) (t : Terms M V)
    (d : I → Set (Task M)) (x : ∀ i, V → (xs i).C.Obj → ℝ)
    (y : ∀ i, V → (ys i).C.Obj → ℝ) : Prop where
  rows : ∀ᶠ i in U.f, Cargo (u i) {t with domain := d i} (x i) (y i)
  covers {τ} : τ ∈ t.domain → ∀ᶠ i in U.f, τ ∈ d i
  power {τ} : τ ∈ t.domain →
    ∃ R, ∀ᶠ i in U.f, ∃ m : Meter, m.g ≤ t.grid.g ∧ m.R ≤ R ∧ (u i).Powered τ m
  ready : ∀ᶠ i in U.f, t.grid.ready (heights (xs i))
  bounded {w} : w ∈ t.ok → w ∈ t.light →
    ∃ k > 0, ∀ᶠ i in U.f, IsCharge (C := (xs i).C.triCat) (x i w) ∧
      ∀ v, |x i w v| ≤ k * ((xs i).price UpperHalfPlane.I).mass v

/-- Bulk wages with travel data. -/
structure Stipple {C : DGCat.{0}}
    (K : BUP U (fun i => (xs i).C)) (L : BUP U (fun i => (ys i).C))
    (e : K.cat ⟶ C)
    (u : ∀ i, Parcel M (xs i) (ys i)) (t : Terms M V)
    (x : V → K.cat.Obj → ℝ) (y : V → L.cat.Obj → ℝ) : Prop where
  grows {w} : w ∈ t.ok → GrowFunds (x w) e
  invariant {w} : w ∈ t.ok → IsoFunds (y w)
  recognized : ∃ d p q, Stocked U u t d p q ∧
    ∀ w ∈ t.ok, ReadFunds K (x w) (fun i => p i w) ∧
      ReadFunds L (y w) (fun i => q i w)

lemma GrowFunds.invariant {f : C.Obj → ℝ} {e : C ⟶ D} (h : GrowFunds f e) :
    IsoFunds f :=
  fun _ _ i => h (e.h.mapIso i)

lemma IsoFunds.pre {f : D.Obj → ℝ} (h : IsoFunds f) (e : C ⟶ D) :
    IsoFunds (f ∘ e.obj) :=
  fun _ _ i => h (e.h.mapIso i)

lemma GrowFunds.pre {C' D' : DGCat.{0}} {f : C'.Obj → ℝ}
    {e : C ⟶ D} {g : C ⟶ C'} {e' : C' ⟶ D'} {g' : D ⟶ D'}
    (h : GrowFunds f e') (sq : g ≫ e' = e ≫ g') :
    GrowFunds (f ∘ g.obj) e := by
  intro a b i
  apply h
  refine (DMap.objComp _ _ _).symm ≪≫ ?_ ≪≫ DMap.objComp g e' b
  rw [sq]
  exact DMap.objComp _ _ _ ≪≫ g'.h.mapIso i ≪≫ (DMap.objComp _ _ _).symm

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Mountain.Cargo

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Mountain

namespace BareBeacon

open CategoryTheory Detect.Signal

variable {C D : TriCat.{0}}

/-- An iso-commutation between two bows. -/
def Tracks (F : C ⥤ D) (a : Bow C) (b : Bow D) : Prop :=
  ∀ ⦃X Y⦄ (f : X ⟶ Y), EqArrow (F.map (a.act f)) (b.act (F.map f))

variable {F : C ⥤ D} {a : Bow C} {b : Bow D}

private lemma mate_iso {H : C ⥤ D} (e : F ≅ H) {X Y} (f : X ⟶ Y) :
    EqArrow (F.map f) (H.map f) :=
  ⟨e.app X, e.app Y, e.hom.naturality f⟩

lemma Tracks.iso {H : C ⥤ D} (w : Tracks F a b) (e : F ≅ H) :
    Tracks H a b :=
  fun _ _ f => (mate_iso e.symm _).trans ((w f).trans ((mate_iso e f).act b))

lemma Tracks.mk
    (s : ∀ X, F.obj (a.A.obj X) ≅ b.A.obj (F.obj X))
    (t : ∀ X, F.obj (a.T.obj X) ≅ b.T.obj (F.obj X))
    (n : ∀ {X Y} (f : X ⟶ Y),
      F.map (a.A.map f) ≫ (s Y).hom = (s X).hom ≫ b.A.map (F.map f))
    (c : ∀ X, F.map (a.β.app X) ≫ (t X).hom =
      (s X).hom ≫ b.β.app (F.obj X)) :
    Tracks F a b := by
  intro X Y f
  refine ⟨s X, t Y, ?_⟩
  rw [Bow.act, Bow.act, F.map_comp, Category.assoc, c, ← Category.assoc, n, Category.assoc]

lemma Tracks.pow (w : Tracks F a b) (n : ℕ) :
    Tracks F (a^n) (b^n) := by
  induction n with
  | zero =>
    intro X Y f
    rw [pow_zero, pow_zero, act_one, act_one]
    exact .refl _
  | succ n ih =>
    intro X Y f
    rw [pow_succ a, pow_succ b, act_mul, act_mul]
    exact (w _).trans ((ih f).act _)

lemma Tracks.path (w : Tracks F a b) {X : C} {Y : D} (i : F.obj X ≅ Y) (n : ℕ) :
    EqArrow (F.map ((a^n).β.app X)) ((b^n).β.app Y) := by
  have u : EqArrow (F.map (𝟙 X)) (𝟙 Y) := ⟨i, i, by simp⟩
  rw [← act_id, ← act_id]
  exact (w.pow n _).trans (u.act _)

lemma Tracks.display {P : Price C} {Q : Price D} (w : Tracks F a b)
    (d : P.Display Q F) (X : C) (n : ℕ) (p : ℝ) :
    ρ Q b n p (F.obj X) = ρ P a n p X :=
  ((w.path (Iso.refl _) n).rk Q p).symm.trans (d.rk ..)

lemma pull
    {P : ℝ → Price C} {Q : ℝ → Price D}
    {G : Grid} {g : D → ℝ} {r : ℝ}
    (h : BareBeacon Q G b g r)
    (d : ∀ u, 1 ≤ u → (P u).Display (Q u) F)
    (path : ∀ u, 1 ≤ u → ∀ n p X, ρ (Q u) b n p (F.obj X) = ρ (P u) a n p X) :
    BareBeacon P G a (g ∘ F.obj) r := by
  obtain ⟨R, c, h⟩ := h
  refine ⟨R, c, ?_⟩
  intro i j hj big p X narrow
  have hu : 1 ≤ G.b ^ i := one_le_pow₀ G.base.le
  rw [←path _ hu]
  exact h i j hj big ⟨(d _ hu).ge_iff.mpr narrow.1, (d _ hu).low narrow.2⟩

/-- It suffices to compare both operations to a common extension. -/
lemma apex
    {E : TriCat.{0}} {a' : Bow E}
    {P : ℝ → Price C} {Q : ℝ → Price D} {R : ℝ → Price E}
    {G : Grid} {g : D → ℝ} {r : ℝ}
    (h : BareBeacon Q G b g r)
    (d : ∀ u, 1 ≤ u → (P u).Display (Q u) F)
    {H : D ⥤ E}
    (e : ∀ u, 1 ≤ u → (Q u).Display (R u) H)
    (w : Tracks (F ⋙ H) a a') (z : Tracks H b a') :
    BareBeacon P G a (g ∘ F.obj) r :=
  h.pull d fun u hu n p X =>
    (z.display (e u hu) _ _ _).symm.trans
      (w.display ((d u hu).trans (e u hu)) X n p)

end BareBeacon

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Mountain

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Mountain.Cargo

section

open CategoryTheory DG LatticeModifications Cache BareBeacon

variable {M : Type}

def tgtIso {C D C' D' : DGCat.{0}} {a : Nick M C D} {b : Nick M C' D'}
    {f : C ⟶ C'} {g : D ⟶ D'} (h : a.Square b f g) (X : C.Obj) :
    g.obj (a.tgt.ob X) ≅ b.tgt.ob (f.obj X) :=
  (isoH (Row.tgtIso (Classical.choice h))).app X

def tgtIsoMod {C D C' D' : DGCat.{0}} {a : Nick M C D} {b : Nick M C' D'}
    {f : C ⟶ C'} {g : D ⟶ D'} (h : a.Square b f g)
    {F : C.Obj ⥤ C'.Obj} {G : D.Obj ⥤ D'.Obj}
    (x : f.h ≅ F) (y : g.h ≅ G) (X : C.Obj) :
    G.obj (a.tgt.ob X) ≅ b.tgt.ob (F.obj X) :=
  y.symm.app _ ≪≫ tgtIso h X ≪≫ b.tgt.h.mapIso (x.app X)

variable {C D : DGCat.{0}} [Stable C] [Stable D]

lemma displays {P : Price C.triCat} {Q : Price D.triCat} {f : C ⟶ D}
    (h : f.Shows P Q 1) : P.Display Q f.h :=
  ⟨f.rep.exact, by simpa using h.charge, h.high, h.low⟩

lemma tracks {a : Nick M C C} {b : Nick M D D} {f : C ⟶ D}
    (h : a.Square b f f) (w : M) :
    Tracks f.h (cashBow w a) (cashBow w b) := by
  obtain ⟨e⟩ := h
  let s : f.rep.comp a.src ≅ b.src.comp f.rep := Row.srcIso e
  let t : f.rep.comp a.tgt ≅ b.tgt.comp f.rep := Row.tgtIso e
  have c : postMap f.rep (a.cash w) ≫ t.hom = s.hom ≫ preMap f.rep (b.cash w) :=
    e.hom.comm w
  refine Tracks.mk (isoH s).app (isoH t).app ?_ ?_
  · intro X Y g
    have n := (isoH s).hom.naturality g
    rw [DGCat.Obj.comp_h_map, DGCat.Obj.comp_h_map] at n
    exact n
  · intro X
    have m := congrArg (fun a => atV a X) c
    rw [atV_comp, atV_postMap, atV_comp, atV_preMap] at m
    exact m

end

open DG CategoryTheory LatticeModifications Cache Sweep Detect.Signal

variable {M V : Type} {X X' Y Y' Z : Dial}
  {u : Parcel M X Y} {v : Parcel M X' Y'} {t : Terms M V}
  {fx : X.C ⟶ X'.C} {fy : Y.C ⟶ Y'.C} {e : X'.C ⟶ Z.C}
  {x : V → X'.C.Obj → ℝ} {y : V → Y'.C.Obj → ℝ}

lemma step
    (c : Cargo v t x y)
    (hx : ∀ w ∈ t.ok, GrowFunds (x w) e)
    (hy : ∀ w ∈ t.ok, IsoFunds (y w))
    (leg : ∀ τ ∈ t.domain, (u τ).Step (v τ) fx fy e) :
    Cargo u t (fun w => x w ∘ fx.obj) (fun w => y w ∘ fy.obj) where
  xSpire Ω l s w hw z := by
    refine (c.xSpire Ω l s hw (fx.obj z)).restrict ?_
    rintro a val ⟨τ, mem, rfl, b, hb, rfl⟩
    have d := leg τ mem.1
    obtain ⟨b', hb', top, btop, b'top⟩ := d.T hb
    have eq : x w (fx.obj (b.tgt.ob z)) = x w (b'.tgt.ob (fx.obj z)) := by
      apply hx _ hw
      exact tgtIsoMod btop (DMap.hComp ..) (DMap.hComp ..) z ≪≫ (tgtIso b'top _).symm
    refine ⟨τ, mem, rfl, b', hb', ?_⟩
    exact congrArg₂ (· * ·) d.rate eq
  ySpire Ω l s w w' hw hw' avg z := by
    refine (c.ySpire Ω l s hw hw' avg (fx.obj z)).restrict ?_
    rintro a val ⟨τ, mem, rfl, b, hb, rfl⟩
    have d := leg τ mem.1
    obtain ⟨b', hb', sq⟩ := d.S hb
    refine ⟨τ, mem, rfl, b', hb', ?_⟩
    exact congrArg₂ (· * ·) d.rate (hy _ hw (tgtIso sq z))
  flare {τ} ht w hw hl label b hb := by
    have d := leg τ ht
    obtain ⟨b', hb', top, btop, b'top⟩ := d.T hb
    rw [d.rate]
    exact (c.flare ht hw hl label b' hb').apex
      (fun u _ => displays (d.showX (imag u)))
      (fun u _ => displays (d.showZ (imag u)))
      ((tracks btop τ.mask).iso (DMap.hComp ..))
      (tracks b'top τ.mask)

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Mountain.Cargo
