module

public import OAI.NumberTheory.BSD.C05.Grid.Calls.Append
public import OAI.NumberTheory.BSD.C05.Grid.Raise.OldPad
public import OAI.NumberTheory.BSD.C05.Grid.Raise.Cols
import OAI.NumberTheory.BSD.C05.Grid.Pad.Join
import OAI.NumberTheory.BSD.Cat.TensorBasic
import OAI.NumberTheory.BSD.Cat.Mat.Biproduct
import OAI.NumberTheory.BSD.Cat.Exact

/-!
# Padding appended diagrams with the join calculus

Fix a lot and padding on the old axes plus the tier axes together
(`OldPads`). Fix probe columns on the primary axes and pad with zeros.
Evaluating terms then gives families of diagrams, with coherent padding,
and family cuts. This is the family extension of `Calls.Append`:
`s.padFamily Z p hx`, `s.padCut Z p hu`.

Proof: each padding edge together with a single vertex on the layer
gives an admissible join on the diagrams, compatible in the sense
of `Term.Join.Compatible` for general split labels on all vertices,
and composable in the sense of `Term.Join.Composes` (introduced here,
and shown to pass to bundles just as compatibility does). These
joins apply at our appended worlds (we verify face and width equations);
their instances in a good bundle precisely give the required coherent
padding maps, and by transport of PP cuts give the family cuts.
No spread of the scope, no need for chosen joins across scopes.

## Padding in the join direction

The equations for coherent padding in terms of joins. Cf. the slightly more
general `TensorWall.invertSquare`, `TensorWall.invertAssoc` for the inversion
calculation (we don't depend on TensorWall here).
-/

@[expose] public noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.BSD.C05

open ShaFiniteness Stage Obj

variable {Λ : PadShape} {C : Stage} [C.Tensor]

def Padding.join (Y : Padding Λ C) {x y z} (s : Λ.VSplit x y z) :
    ((Y.layer .single).obj x ⊗ₒ (Y.layer .single).obj y) ≅ₒ (Y.layer .double).obj z :=
  (Y.split s).symm

namespace Pads

omit [C.Tensor] in
private lemma nat_inv {A B A' B' : C.Obj} {p : A ≅ₒ B} {q : A' ≅ₒ B'}
    {f : A ⟶ₒ A'} {g : B ⟶ₒ B'}
    (h : q.hom ∘ₒ f = g ∘ₒ p.hom) : q.symm.hom ∘ₒ g = f ∘ₒ p.symm.hom :=
  (Sq.vinv ⟨h⟩).w

omit [C.Tensor] in
private lemma slide {A B D : C.Obj} (l : A ≅ₒ B) (r : A ≅ₒ D) (f : B ⟶ₒ D) :
    f ∘ₒ l.hom = r.hom ↔ l.symm.hom = r.symm.hom ∘ₒ f := by
  constructor
  · intro h
    exact (nat_inv (f := A.id) h.symm).symm
  · intro h
    have g := (nat_inv (p := l.symm) (q := r.symm) (f := f) (g := A.id) h.symm).symm
    rw [Iso.symm_symm, Iso.symm_symm] at g
    exact g

private lemma assoc_iff {X Y Z XY YZ XYZ : C.Obj}
    (s₁ : XY ≅ₒ (X ⊗ₒ Y)) (s₂ : XYZ ≅ₒ (XY ⊗ₒ Z))
    (s₃ : XYZ ≅ₒ (X ⊗ₒ YZ)) (s₄ : YZ ≅ₒ (Y ⊗ₒ Z)) :
    (X.assoc Y Z).hom ∘ₒ s₁.hom ⊗ₕ Z.id ∘ₒ s₂.hom =
      X.id ⊗ₕ s₄.hom ∘ₒ s₃.hom ↔
    s₂.symm.hom ∘ₒ s₁.symm.hom ⊗ₕ Z.id =
      s₃.symm.hom ∘ₒ X.id ⊗ₕ s₄.symm.hom ∘ₒ (X.assoc Y Z).hom := by
  have h := slide (s₂.trans (s₁.tens (.refl _))) (s₃.trans ((Iso.refl _).tens s₄))
    (X.assoc Y Z).hom
  simp only [Iso.symm_trans, Iso.tens_symm, Iso.symm_refl] at h
  exact h

variable {F : FamShape Λ} {Y : Padding Λ C} {D : ∀ t, Rep (F.shape t) C}
variable (p : Pads F Y D)

def join (e : Edge) {x y z} (s : F.VSplit e x y z) :
    ((D e.src).obj x ⊗ₒ (Y.layer e.layer).obj y) ≅ₒ (D e.dst).obj z :=
  (p.split e s).symm

lemma join_nat (e : Edge) {x y z x' y' z' a b c}
    (s : F.VSplit e x y z) (s' : F.VSplit e x' y' z') (h : F.LSplit e a b c)
    (ha : (F.shape e.src).Has x a x') (hb : (Λ.shape e.layer).Has y b y')
    (hc : (F.shape e.dst).Has z c z') :
    (p.join e s').hom ∘ₒ (D e.src).map a ha ⊗ₕ (Y.layer e.layer).map b hb =
      (D e.dst).map c hc ∘ₒ (p.join e s).hom :=
  nat_inv (p.naturality e s s' h ha hb hc)

lemma join_assoc {x y z xy yz xyz}
    (s₁ : F.VSplit .loMid x y xy) (s₂ : F.VSplit .midHi xy z xyz)
    (s₃ : F.VSplit .loHi x yz xyz) (s₄ : Λ.VSplit y z yz) :
    (p.join .midHi s₂).hom ∘ₒ (p.join .loMid s₁).hom ⊗ₕ ((Y.layer .single).obj z).id =
      (p.join .loHi s₃).hom ∘ₒ ((D .lo).obj x).id ⊗ₕ (Y.join s₄).hom ∘ₒ
      (((D .lo).obj x).assoc ((Y.layer .single).obj y) ((Y.layer .single).obj z)).hom :=
  (assoc_iff ..).mp (p.assoc s₁ s₂ s₃ s₄)

variable
  (j : ∀ (e : Edge) {x y z}, F.VSplit e x y z →
    (((D e.src).obj x ⊗ₒ (Y.layer e.layer).obj y) ≅ₒ (D e.dst).obj z))
  (jn : ∀ (e : Edge) {x y z x' y' z' a b c}
      (s : F.VSplit e x y z) (s' : F.VSplit e x' y' z') (_h : F.LSplit e a b c)
      (ha : (F.shape e.src).Has x a x') (hb : (Λ.shape e.layer).Has y b y')
      (hc : (F.shape e.dst).Has z c z'),
      (j e s').hom ∘ₒ (D e.src).map a ha ⊗ₕ (Y.layer e.layer).map b hb =
        (D e.dst).map c hc ∘ₒ (j e s).hom)
  (ja : ∀ {x y z xy yz xyz}
      (s₁ : F.VSplit .loMid x y xy) (s₂ : F.VSplit .midHi xy z xyz)
      (s₃ : F.VSplit .loHi x yz xyz) (s₄ : Λ.VSplit y z yz),
      (j .midHi s₂).hom ∘ₒ (j .loMid s₁).hom ⊗ₕ ((Y.layer .single).obj z).id =
        (j .loHi s₃).hom ∘ₒ ((D .lo).obj x).id ⊗ₕ (Y.join s₄).hom ∘ₒ
        (((D .lo).obj x).assoc ((Y.layer .single).obj y) ((Y.layer .single).obj z)).hom)

include j jn ja in
@[no_expose] def ofJoin : Pads F Y D where
  split e {_ _ _} s := (j e s).symm
  naturality e {_ _ _ _ _ _ _ _ _} s s' h ha hb hc :=
    nat_inv (jn e s s' h ha hb hc)
  assoc s₁ s₂ s₃ s₄ := (assoc_iff ..).mpr (by
    rw [Iso.symm_symm, Iso.symm_symm, Iso.symm_symm]
    exact ja s₁ s₂ s₃ s₄)

lemma ofJoin_join (e : Edge) {x y z} (s : F.VSplit e x y z) :
    (ofJoin j jn ja).join e s = j e s :=
  (j e s).symm_symm

end Pads
end OAI.NumberTheory.BSD.C05

/-! ## Composition of joins -/

namespace OAI.NumberTheory.BSD.C05.Term.Join

open ShaFiniteness Stage Obj

variable {C : Stage} [C.Tensor]

section

variable {X Y Z XY YZ XYZ : C.Obj}
  {f : X ⊗ₒ Y ⟶ₒ XY} {g : XY ⊗ₒ Z ⟶ₒ XYZ}
  {h : X ⊗ₒ YZ ⟶ₒ XYZ} {k : Y ⊗ₒ Z ⟶ₒ YZ}

variable (f g h k) in
/-- The two successive joins agree. -/
abbrev Assoc : Prop :=
  g ∘ₒ f ⊗ₕ Z.id = h ∘ₒ X.id ⊗ₕ k ∘ₒ (X.assoc Y Z).hom

/-- Compatibility of successive joins, after projecting by a map
preserving joins. -/
private lemma Assoc.project {W WY WYZ : C.Obj}
    {f' : W ⊗ₒ Y ⟶ₒ WY} {g' : WY ⊗ₒ Z ⟶ₒ WYZ}
    {h' : W ⊗ₒ YZ ⟶ₒ WYZ}
    (e : Assoc f' g' h' k)
    {a : X ⟶ₒ W} {b : XY ⟶ₒ WY} {c : XYZ ⟶ₒ WYZ}
    (h₁ : b ∘ₒ f = f' ∘ₒ a ⊗ₕ Y.id)
    (h₂ : c ∘ₒ g = g' ∘ₒ b ⊗ₕ Z.id)
    (h₃ : c ∘ₒ h = h' ∘ₒ a ⊗ₕ YZ.id) :
    c ∘ₒ g ∘ₒ f ⊗ₕ Z.id = c ∘ₒ h ∘ₒ X.id ⊗ₕ k ∘ₒ (X.assoc Y Z).hom := by
  have s₁ : Sq f f' (a ⊗ₕ Y.id) b := ⟨h₁.symm⟩
  have s₂ : Sq g g' (b ⊗ₕ Z.id) c := ⟨h₂.symm⟩
  have s₃ : Sq h h' (a ⊗ₕ YZ.id) c := ⟨h₃.symm⟩
  have L := (s₁.tens (Sq.vid Z.id)).vert s₂
  have s := assoc_sq a Y.id Z.id
  rw [id_tens_id] at s
  have R := s.vert (((Sq.vid a).tens (Sq.hid k)).vert s₃)
  exact L.w.symm.trans ((congrArg (· ∘ₒ _) e).trans R.w)

/-- Compatibility after prefixing coefficients. -/
private lemma Assoc.coeff (e : Assoc f g h k) (A : C.Obj) :
    Assoc
      (A.id ⊗ₕ f ∘ₒ (A.assoc X Y).hom)
      (A.id ⊗ₕ g ∘ₒ (A.assoc XY Z).hom)
      (A.id ⊗ₕ h ∘ₒ (A.assoc X YZ).hom) k := by
  unfold Assoc at *
  calc
    _ = A.id ⊗ₕ g ∘ₒ (A.assoc XY Z).hom ∘ₒ (A.id ⊗ₕ f) ⊗ₕ Z.id ∘ₒ
        (A.assoc X Y).hom ⊗ₕ Z.id := by
      rw [Hom.tens_comp_tens]; rfl
    _ = A.id ⊗ₕ h ∘ₒ A.id ⊗ₕ X.id ⊗ₕ k ∘ₒ A.id ⊗ₕ (X.assoc Y Z).hom ∘ₒ
        (A.assoc (X ⊗ₒ Y) Z).hom ∘ₒ (A.assoc X Y).hom ⊗ₕ Z.id := by
      rw [(assoc_sq A.id f Z.id).w_assoc]
      simp only [Hom.tens_comp_tens_assoc, Hom.id_comp, e]
    _ = _ := by
      rw [pentagon, ← (assoc_sq A.id X.id k).w_assoc, id_tens_id, ← Hom.assoc]

end

variable {M : MarkAlg} {W : Ground M C}

/-- Condition that three join maps are compatible with composition at
every triple of matching vertices. -/
def Composes {ι κ ν : Bool → Type} [∀ b, Finite (ι b)] [∀ b, Finite (κ b)] [∀ b, Finite (ν b)]
    (j₁ : Join W ι κ) (j₂ : Join W κ ν) (j₃ : Join W ι ν)
    (k : j₁.right ⊗ₒ j₂.right ⟶ₒ j₃.right) : Prop :=
  ∀ {x y z}, j₁.vtx x = y → j₂.vtx y = z → j₃.vtx x = z →
    Assoc (j₁.push x y) (j₂.push y z) (j₃.push x z) k

/-- Compatibility passes to joins on term bundles. -/
lemma Composes.bundle {σ τ υ : Site} {j₁ : Join W σ.ax τ.ax} {j₂ : Join W τ.ax υ.ax}
    {j₃ : Join W σ.ax υ.ax} {k : j₁.right ⊗ₒ j₂.right ⟶ₒ j₃.right}
    (h : j₁.Composes j₂ j₃ k)
    {s : Scope} {x y z} (r₁ : Runs s σ τ j₁ x y) (r₂ : Runs s τ υ j₂ y z)
    (r₃ : Runs s σ υ j₃ x z)
    {X : Bundle W} (hX : X.Good s) :
    Assoc (X.join σ τ j₁ x y) (X.join τ υ j₂ y z) (X.join σ υ j₃ x z) k := by
  induction hX with
  | atom K hr =>
    exact (h (hr.eqn r₁) (hr.eqn r₂) (hr.eqn r₃)).coeff K
  | prod u v h k =>
    have p := Arrow.fst u v
    have q := Arrow.snd u v
    exact Hom.prod_ext
      (h.project (p.join r₁) (p.join r₂) (p.join r₃))
      (k.project (q.join r₁) (q.join r₂) (q.join r₃))
  | pi u h =>
    have p := Arrow.eval u
    exact Hom.pi_ext fun i =>
      (h i).project ((p i).join r₁) ((p i).join r₂) ((p i).join r₃)

end OAI.NumberTheory.BSD.C05.Term.Join

/-! ## Families from terms -/

namespace OAI.NumberTheory.BSD.C05

open ShaFiniteness Stage Term

variable {M : MarkAlg}

namespace PadEdge

variable {ι κ : Bool → Type} {b : Type} [∀ c, Finite (ι c)] [∀ c, Finite (κ c)] [Finite b]
  (p : PadEdge ι b κ)

/-- Extension corresponding to padding. -/
def extension (y : PVtx b) : Extension ι κ :=
  .split p.equiv.toInc (vx (asFace y.face) (asWidth y.width))

lemma extension_inc (y : PVtx b) : (p.extension y).inc = p.left := rfl

lemma extension_vtx_eq {y : PVtx b} {x : Vtx ι} {z : Vtx κ} :
    (p.extension y).vtx x = z ↔ p.VSplit x y z := by
  rw [extension, Extension.split_vtx]
  exact eq_comm.trans ⟨fun h => by rw [h]; exact ⟨rfl,rfl⟩,
    fun h => FVtx.ext (Subtype.ext h.1) h.2⟩

lemma joinFace_merge (f : DFace ι) (g : Face b ℝ) :
    p.joinFace f g = (f.carry p.left).merge ((asFace g).carry p.right) :=
  p.equiv.joinFace_eq_carry f (asFace g)

private lemma joinLbl_mul_pad (a : FLbl M ι) (d : PLbl b) :
    p.joinLbl a d = a.pad p.left * (asLbl d).pad p.right := by
  apply FLbl.ext
  · rw [FLbl.walls_mul, FLbl.walls_pad, FLbl.walls_pad]
    rfl
  · rw [FLbl.mark_mul, p.mark_joinLbl, FLbl.mark_pad, asLbl, FLbl.pad_ofWalls,
      FLbl.mark_ofWalls, mul_one]

lemma lSplit_ofWalls (y : PVtx b) (q : DWallPos ι) :
    p.LSplit (M := M) (.ofWalls q) 1 (.ofWalls (q.carry (p.extension y).inc)) := by
  rw [LSplit, p.joinLbl_mul_pad, asLbl_one, FLbl.pad_one, mul_one, FLbl.pad_ofWalls,
    extension_inc, DWallPos.carry_eq_pad]

end PadEdge

variable {old : Bool → Type} [∀ c, Finite (old c)]
  {b α β : Type} [Finite b] [Finite α] [Finite β]

namespace Edge

variable (old) (e : Edge)

lemma lSplit_oldPad {a : FLbl M (e.src.axes b α β)} {d c}
    (h : (e.pad b α β).LSplit a d c) :
    (e.oldPad b old α β).LSplit (a.pad .inr) d (c.pad .inr) := by
  rw [PadEdge.LSplit, h, PadEdge.joinLbl_mul_pad, PadEdge.joinLbl_mul_pad, FLbl.pad_mul,
    FLbl.pad_pad, FLbl.pad_pad, FLbl.pad_pad, inr_trans_oldPad_left, oldPad_right]

lemma joinFace_oldPad (f : DFace (e.src.axes b α β)) (g : Face (e.layer.axes b) ℝ) :
    (e.oldPad b old α β).joinFace (f.carry .inr) g =
      ((e.pad b α β).joinFace f g).carry .inr := by
  rw [PadEdge.joinFace_merge, PadEdge.joinFace_merge]
  have h : (f.carry (e.pad b α β).left).Apart ((PadEdge.asFace g).carry (e.pad b α β).right) :=
    ((DFace.away_right (e.pad b α β).equiv.toInc (PadEdge.asFace g)).apart f).symm
  rw [h.carry_merge, DFace.carry_carry, DFace.carry_carry, DFace.carry_carry,
    inr_trans_oldPad_left, oldPad_right]

end Edge

variable {κ : Bool → Type} [∀ c, Fintype (κ c)] (Z : DCols κ (DPair α β))

lemma Border.append_joinWidth (B : Border old κ) (e : Edge)
    (W : DWidth (e.src.axes b α β)) (V : Herm (e.layer.axes b) ℝ) :
    B.append (Z.pad (e.dst.left b α β)) ((e.pad b α β).joinWidth W V) =
      (e.oldPad b old α β).joinWidth (B.append (Z.pad (e.src.left b α β)) W) V := by
  rw [PadEdge.joinWidth_pad, PadEdge.joinWidth_pad, Border.append_add, ← e.trans_left,
    ← DCols.pad_pad, Border.append_pad, DWidth.pad_pad, e.oldPad_left, e.oldPad_right]

lemma Plot.Lot.vSplit_ap {P : Plot κ} (s : P.Lot) (e : Edge)
    {x : Vtx (e.src.axes b α β)} {y} {z : Vtx (e.dst.axes b α β)}
    (h : (e.pad b α β).VSplit x y z) :
    (e.oldPad b s.ax α β).VSplit (s.apV (Z.pad (e.src.left b α β)) x) y
      (s.apV (Z.pad (e.dst.left b α β)) z) := by
  constructor
  · rw [face_apV, face_apV]
    simp only [h.1]
    exact (Edge.joinFace_oldPad ..).symm
  · rw [width_apV, width_apV, h.2, Border.append_joinWidth]

variable {C : Stage} [C.Tensor] {W : Ground M C} {Y : Pad b C}

namespace OldPads

variable (p : OldPads W Y old α β)

open Classical in
def push (e : Edge) (y : PVtx (e.layer.axes b))
    (x : Vtx (DSum old (e.src.axes b α β))) (z : Vtx (DSum old (e.dst.axes b α β))) :
    (W _).obj x ⊗ₒ (Y.layer e.layer).obj y ⟶ₒ (W _).obj z :=
  if h : (e.oldPad b old α β).VSplit x y z then (p.join e h).hom else 0

lemma push_eq (e : Edge) {x : Vtx (DSum old (e.src.axes b α β))} {y}
    {z : Vtx (DSum old (e.dst.axes b α β))}
    (h : ((e.oldPad b old α β).extension y).vtx x = z) :
    p.push e y x z = (p.join e ((e.oldPad b old α β).extension_vtx_eq.mp h)).hom :=
  dite_eq_left _

/-- Padding with fixed right vertex gives an admissible join. -/
@[implicit_reducible] def asJoin (e : Edge) (y : PVtx (e.layer.axes b)) :
    Join W (DSum old (e.src.axes b α β)) (DSum old (e.dst.axes b α β)) where
  toExtension := (e.oldPad b old α β).extension y
  right := (Y.layer e.layer).obj y
  push := p.push e y
  bij h := by rw [p.push_eq e h]; exact (p.join _ _).bijective
  nat h h' q h₁ h₂ := by
    rw [p.push_eq e h, p.push_eq e h', ← Rep.map_one]
    exact p.join_nat e _ _ ((e.oldPad b old α β).lSplit_ofWalls y q) h₁ _ h₂

lemma asJoin_push (e : Edge) {x y z} (h : (p.asJoin e y).vtx x = z) :
    (p.asJoin e y).push x z =
      (p.join e ((e.oldPad b old α β).extension_vtx_eq.mp h)).hom :=
  p.push_eq e h

lemma compatible (e : Edge)
    {a : FLbl M (DSum old (e.src.axes b α β))} {d c}
    (h : (e.oldPad b old α β).LSplit a d c)
    {y y'} (hd : (pShape _).Has y d y') :
    (p.asJoin e y).Compatible (p.asJoin e y')
      ((Y.layer e.layer).map d hd) a c := by
  intro x x' z z' h₁ h₂ ha hc
  rw [groundAct_of_edge W ha, groundAct_of_edge W hc, p.asJoin_push e h₁, p.asJoin_push e h₂]
  exact p.join_nat e _ _ h ha hd hc

lemma composes {x y z} (s : (padShape b).VSplit x y z) :
    (p.asJoin .loMid x).Composes (p.asJoin .midHi y) (p.asJoin .loHi z) (Y.join s).hom := by
  intro _ _ _ h₁ h₂ h₃
  rw [p.asJoin_push _ h₁, p.asJoin_push _ h₂, p.asJoin_push _ h₃]
  exact p.join_assoc _ _ _ s

end OldPads

namespace Plot.Lot

variable {P : Plot κ} (s : P.Lot) (p : OldPads W Y s.ax α β)

lemma padRuns (e : Edge)
    {x : Vtx (e.src.axes b α β)} {y} {z : Vtx (e.dst.axes b α β)}
    (h : (e.pad b α β).VSplit x y z) :
    Runs s.scope (s.site _) (s.site _) (p.asJoin e y)
      (s.apV (Z.pad (e.src.left b α β)) x)
      (s.apV (Z.pad (e.dst.left b α β)) z) where
  ok := s.ap_valid _ _
  align := Align.mk_via (s.site_via _) (by
    change (s.site _).Via _ (DInc.inl.trans (e.oldPad b s.ax α β).left)
    rw [e.inl_trans_oldPad_left]
    exact s.site_via _)
  eqn := (e.oldPad b s.ax α β).extension_vtx_eq.mpr (s.vSplit_ap Z e h)

lemma apV_edge {ι : Bool → Type} [∀ c, Finite (ι c)] (Z : DCols κ ι)
    {x : Vtx ι} {a : FLbl M ι} {x'} (h : Term.Edge x a x') :
    Term.Edge (s.apV Z x) (a.pad .inr) (s.apV Z x') :=
  ((s.apFrame Z).shape M).has h

variable {X : Bundle W}

@[no_expose] def diagPads (hx : X.Good s.scope) :
    Pads (famShape M b α β (fun _ _ => True)) Y
      (fun t => s.diag (Z.pad (t.left b α β)) hx) :=
  .ofJoin (fun e {_ _ _} h => hx.joinIso (s.padRuns Z p e h))
    (fun e {_ _ _ _ _ _ _ _ _} h h' l ha hd hc =>
      have t := hx.compat (σ := s.site (e.src.axes b α β)) (τ := s.site (e.dst.axes b α β))
        (p.compatible e (e.lSplit_oldPad s.ax l) hd)
        (s.padRuns Z p e h) (s.padRuns Z p e h')
        (s.apV_edge _ ha) (s.apV_edge _ hc)
      t)
    (fun h₁ h₂ h₃ h₄ =>
      have t := Join.Composes.bundle (p.composes h₄)
        (σ := s.site (Tier.lo.axes b α β)) (τ := s.site (Tier.mid.axes b α β))
        (υ := s.site (Tier.hi.axes b α β))
        (s.padRuns Z p .loMid h₁) (s.padRuns Z p .midHi h₂) (s.padRuns Z p .loHi h₃) hx
      t)

/-- Family of appended diagrams. -/
@[implicit_reducible] def padFamily (hx : X.Good s.scope) : FFam M α β Y where
  tier t := s.diag (Z.pad (t.left b α β)) hx
  pads := s.diagPads Z p hx

lemma padFamily_join (hx : X.Good s.scope) (e : Edge)
    {x : Vtx (e.src.axes b α β)} {y} {z : Vtx (e.dst.axes b α β)}
    (h : (e.pad b α β).VSplit x y z) :
    (s.padFamily Z p hx).pads.join e h = hx.joinIso (s.padRuns Z p e h) := by
  exact (hx.joinIso (s.padRuns Z p e h)).symm_symm

variable [C.TensorFlat] {U : X.Cut}

omit [C.Tensor] [C.TensorFlat] in
private lemma backwards {A B : C.Obj} (i : A ≅ₒ B) {U V} (h : i.hom.map U = V) :
    i.symm.hom.map V = U := h ▸ i.symm_hom_map U

lemma padCut_map (hu : PP s.scope U) (e : Edge)
    {x : Vtx (e.src.axes b α β)} {y} {z : Vtx (e.dst.axes b α β)}
    (h : (e.pad b α β).VSplit x y z) :
    ((s.padFamily Z p hu.good).pads.split e h).hom.map
      ((s.cut (Z.pad (e.dst.left b α β)) hu).app z) =
    ((Y.layer e.layer).obj y).tensRight.cut
      ((s.cut (Z.pad (e.src.left b α β)) hu).app x) := by
  have test := s.padRuns Z p e h
  have hi := backwards (hu.good.joinIso test) (hu.join test)
  exact hi

/-- Each PP cut is a family cut. -/
@[implicit_reducible] def padCut (hu : PP s.scope U) : (s.padFamily Z p hu.good).Cut where
  tier t := s.cut (Z.pad (t.left b α β)) hu
  map_split e {_ _ _} h := s.padCut_map Z p hu e h

end Plot.Lot
end OAI.NumberTheory.BSD.C05
