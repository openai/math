module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Rect.Passive

/-!
# Involutivity in a rectangular window

Comparing with a given extension (on the other side) amounts to
lifting a comparison arrow through both arc systems. On boxes of
nonnegative widths the matching calibrations let us compute the
comparison directly. Otherwise everything is zero.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits

namespace BSD.P2.Rect

open Log Arc
attribute [local instance 2000] Preorder.smallCategory

open Stage
variable {A R : Type*} [Ring R] {r : Pole} {L : Plot R} {M : Support A R}
variable {I : Type} [Finite I]

def Daylight (x : I → Pole) : Prop := ∀ i, 0 ≤ mass (x i)

variable {x : I → Pole}

def starBox (r : Pole) (x : I → Pole) : I → Pole :=
  fun i => obsRep 0 (center r - x i)

theorem Daylight.low {I : Type} [Finite I] {x : I → Pole}
    (hr : 0 ≤ mass r) (h : Daylight x) (i) :
    mass (center r - x i) + 0 ≤ 0 := by
  rw [add_zero,map_sub,mass_center hr]
  exact sub_nonpos.mpr (h i)

theorem Daylight.starBox_starBox (hr : 0 ≤ mass r) (h : Daylight x) :
    starBox r (starBox r x) = x := by
  funext i
  have t := obsRep_double (mass_center hr) (h.low hr i)
  rw [neg_zero, sub_sub_cancel] at t
  exact t

theorem BoxLaw.not_high {I : Type} [Finite I] {x : I → Pole}
    {C : Type*} [Category* C] [Preadditive C]
    {V : Net (I → Pole) C} (b : BoxLaw 0 V) (h : ¬ Daylight x) : IsZero (V.obj x) := by
  obtain ⟨i,t⟩ := not_forall.mp h
  exact b.zero x i (by simpa using (not_le.mp t).le)

section
variable {C D : Type*} [Category* C] [Preadditive C] [Category* D] [Preadditive D]
  {F G : Net (I → Arc Pole) C}

structure Dawn (F : Net (I → Arc Pole) C) : Prop where
  arc : ArcLaw 0 F
  linked {a b c d : Pole} (l : Lens 0 a b c d) (i s) : Linked l.tile (line F i s)

theorem dawn {I : Type} [Finite I] {C : Type*} [Category* C] [Preadditive C]
    {F : Net (I → Arc Pole) C}
    (h : ArcLaw 0 F) (g : CalLaw (OB (0 : I → ℝ)) F) : Dawn F where
  arc := h
  linked l i s := l.linked (g i s)

theorem Dawn.post {I : Type} [Finite I] {C D : Type*} [Category* C] [Preadditive C]
    [Category* D] [Preadditive D]
    {F : Net (I → Arc Pole) C}
    (h : Dawn F) (T : C ⥤ D) [T.Additive] : Dawn (F ⋙ T) where
  arc := h.arc.post T
  linked l i s := (h.linked l i s).post T

theorem Dawn.dual {I : Type} [Finite I] {C : Type*} [Category* C] [Preadditive C]
    {F : Net (I → Arc Pole) C}
    (h : Dawn F) {k : Pole} (hk : mass k = 0) : Dawn (dualNet k F) where
  arc := by simpa only [neg_zero] using h.arc.dual hk
  linked l i s := by
    have t := l.reflect hk
    rw [neg_zero] at t
    rw [dual_line]
    exact Linked.dual_of_reflect (h.linked t _ _)

theorem Dawn.high (hr : 0 ≤ mass r) (h : Dawn F) (g : Dawn G) (a : F ⟶ G) (u : Daylight x) :
    Same (a.app (back (center r) x)) (a.app (sections (starBox r x))) := by
  apply replace_all (fun s => Same (a.app (back (center r) x)) (a.app s)) Same.refl
  intro i s v
  obtain ⟨_,_,l⟩ := lens_exists (u.low hr i)
  exact v.trans ((h.linked l i s).natural (g.linked l i s) (h.arc i s) (g.arc i s)
    l.z₁ l.z₂ (lineNat a i s))

end

def NaturalIso {A C : Type*} [Preorder A] [Category* C]
    (V W : Net A C) (f : ∀ x, V.obj x ⟶ W.obj x) : Prop :=
  (∀ {x y} (h : x ≤ y), V.go h ≫ f y = f x ≫ W.go h) ∧ (∀ x, IsIso (f x))

local notation "tr" => LogPair.op L M

theorem Dawn.returnIso
    {F : Net (I → Arc Pole) (Raw R)} {G : Net (I → Arc Pole) (Raw Rᵐᵒᵖ)}
    {X U : Net (I → Pole) (Raw R)} {Z Y : Net (I → Pole) (Raw Rᵐᵒᵖ)}
    (hr : 0 ≤ mass r) (f : Dawn F) (g : Dawn G) (xf : X = secsNet F) (zg : Z = secsNet G)
    (yf : Y = secsNet (dualNet (center r) F ⋙ (tr).raw))
    (ug : U = secsNet (dualNet (center r) G ⋙ (tr).symm.raw))
    (b : Z ≅ Y) (a : ∀ x, X.obj x ⟶ U.obj x)
    (ha : ∀ x, Daylight x → Same (a x) ((tr).symm.raw.map (b.hom.app (starBox r x)).op)) :
    NaturalIso X U a := by
  subst X Z Y U
  let k := center r
  have t := (f.dual (mass_center hr)).post (tr).raw
  let c := g.arc.liftIso t.arc b
  have e (x) : Same (a x) ((tr).symm.raw.map (c.hom.app (back k x)).op) := by
    by_cases h : Daylight x
    · apply (ha x h).trans
      apply Same.map; apply Same.op
      exact ((g.high hr t c.hom h).trans (.of_eq (g.arc.liftNat_app t.arc _ _))).symm
    · exact .of_isZero (congrArg F.obj (revAll_rev k (sections x)).symm) rfl
        (f.arc.secs.not_high h) ..
  constructor
  · intro x y h
    have hc := congrArg (fun f => (tr).symm.raw.map (Quiver.Hom.op f))
      (c.hom.go_naturality (back_anti k h))
    simp only [op_comp,Functor.map_comp] at hc
    have l : Same ((secsNet F).go h) ((tr).symm.raw.map
        ((dualNet k F ⋙ (tr).raw).go (back_anti k h)).op) :=
      Same.go F (revAll_rev k _).symm (revAll_rev k _).symm _ (revAll_anti k (back_anti k h))
    exact ((l.comp (e y)).trans ((Same.of_eq hc.symm).trans
      ((e x).symm.comp Same.refl))).eq
  · intro x
    exact (e x).symm.iso inferInstance

variable {d e : Stage}

/-- Empty seam row in any stage. -/
abbrev baseRow (d : Stage) (I : Type) : d.Row I := ⟨0,d.ok_zero⟩

abbrev baseNet (d : Stage) (W : ScalarCore (d.page A r) L M) (k : I ↪ A) :=
  (rawWin d W k).obj (baseRow d I)

abbrev baseGood (d : Stage) (r : Pole) (k : I ↪ A) :=
  d.keyGood r k (baseRow d I)

abbrev baseKey (r : Pole) (k : I ↪ A) :=
  winKey r k (0 : SeamTuple I Seam)

theorem τ_baseKey (hr : 0 ≤ mass r) (k : I ↪ A) (x) :
    τ r (baseKey r k x) = baseKey r k (starBox r x) := by
  rw [baseKey,τ_key hr,neg_zero]
  unfold peer
  rw [SeamTuple.offset_zero]; rfl

theorem Daylight.double (hr : 0 ≤ mass r) (k : I ↪ A) (h : Daylight x) :
    τ r (τ r (baseKey r k x)) = baseKey r k x := by
  rw [τ_baseKey hr, τ_baseKey hr,h.starBox_starBox hr]

def baseEqv (d : Stage) {W V : ScalarCore (d.page A r) L M}
    (b : W.Eqv V) (k : I ↪ A) : baseNet d W k ≅ baseNet d V k :=
  NatIso.ofComponents (fun x => let z := asIso (b.rawApp (baseGood d r k x)); z)
    (fun _ => b.naturality ..)

namespace WindowLaw
variable {W : ScalarCore (d.page A r) L M}
variable (H : WindowLaw d W)

abbrev baseArc (k : I ↪ A) := (H.arc k).obj (baseRow d I)

theorem baseSecs (k : I ↪ A) : baseNet d W k = secsNet (H.baseArc k) :=
  (H.bay k (le_refl (baseRow ..))).secs.src.symm

theorem baseDawn (k : I ↪ A) : Dawn (H.baseArc k) := by
  have t := H.bay k (le_refl (baseRow d I))
  have z : (baseRow d I).val.offset = 0 := SeamTuple.offset_zero
  rw [z] at t
  exact dawn t.left t.calL

end WindowLaw

theorem Mirror.baseNet_dual {W : Scalar (d.page A r) L M}
    {S : Type*} [Ring S] {K : Plot S} {N : Support A S}
    (m : Mirror d e W K N) (k : I ↪ A) :
    baseNet e m.core k = secsNet (dualNet (center r) (m.H.baseArc k) ⋙ m.pair.raw) := by
  rw [baseNet,m.core_win]
  exact congrArg (fun s => secsNet (dualNet (center r) ((m.H.arc k).obj s) ⋙ m.pair.raw))
    (show m.p.reflect (baseRow ..) = baseRow d I from Subtype.ext (neg_zero))

theorem vp_iso {ι : Type} {b : Budget ι} {S : ι → Subring R}
    {X Y : VP L b S} {f : X ⟶ Y} (h : IsSplitMono f) (e : ∀ i, IsIso (f.raw i)) :
    IsIso f := by
  obtain ⟨⟨g,k⟩⟩ := h.exists_splitMono
  refine ⟨⟨g,k,?_⟩⟩
  apply VP.Hom.ext; intro i
  have t := congrArg (fun x => x.raw i) k
  rw [VP.Hom.raw_comp, VP.Hom.raw_id] at t ⊢
  have := e i
  rw [← cancel_epi (f.raw i), ← Category.assoc, t]
  simp

@[instance_reducible]
def windowEqv {X U : ScalarCore (rect.page A r) L M}
    (a : ∀ {D} (i : (rect.page A r).Good D), X.raw i ⟶ U.raw i)
    (w : ∀ {I : Type} [Finite I] (k : I ↪ A),
      NaturalIso (baseNet .rect X k) (baseNet .rect U k) (fun x => a (baseGood .rect r k x)))
    (l : ∀ {ι : Type} {b : Budget ι} {Ω D} (i : (rect.page A r).Fits b Ω D),
      VP.LiftWith (X.obj i) (U.obj i) (fun j => a (i.good j)) IsSplitMono) :
    X.Eqv U where
  rawApp := a
  naturality i j h := by
    obtain ⟨_,k,s,t,x,y,rfl,rfl,_⟩ := present_two i j
    obtain rfl : s = baseRow .. := Subtype.ext s.property
    obtain rfl : t = baseRow .. := Subtype.ext t.property
    exact (w k).1 (winKey_le h).2
  lift_app i := by
    have e {D} (g : (rect.page A r).Good D) : IsIso (a g) := by
      obtain ⟨_,k,s,x,rfl,_⟩ := present_one g
      obtain rfl : s = baseRow .. := Subtype.ext s.property
      exact (w k).2 x
    exact VP.Hom.liftWith (l i).hom (vp_iso (l i).prop (fun j => e (i.good j)))

end BSD.P2.Rect

end OAI.NumberTheory.BirchSwinnertonDyer
