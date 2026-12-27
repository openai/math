module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Short.Splice
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Short.Across

/-!
# Ironing fabrics

Change fabrics by a coordinate reweaving of the words and
their dry presentations.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

namespace BSD.P4.Short.Net
open _root_.CategoryTheory CategoryTheory P2 Log SharedCat
variable {α I : Type} {b : Budget α} {N : Net b}

structure Iron (x y : N.Fabric I) where
  keys : x.keys ⊆ y.keys
  raw (i) : WW.Weave (x.word i) (y.word i)
  dry (i) : WW.Weave (x.dry i) (y.dry i)
  wash (i ℓ g a b) : (y.wash i).hom.op.mat ℓ g ((dry i).e a) ((raw i).e b) =
    (x.wash i).hom.op.mat ℓ g a b
  actor (e : N.Link) (i ℓ g a b) :
    (y.actor e i).op.mat ℓ g ((raw _).e a) ((raw _).e b) =
      (x.actor e i).op.mat ℓ g a b

namespace Iron


lemma reorder {R : Type} [Ring R] {x y v w : Wrd I}
    (f : WW.Weave x y) (g : WW.Weave v w)
    (P : Matrix v.ι x.ι R) (Q : Matrix w.ι y.ι R)
    (h : ∀ a b, Q (g.e a) (f.e b) = P a b) :
    Q * f.mat.castInt R = g.mat.castInt R * P := by
  rw [Matrix.castInt,Matrix.castInt, f.map_mat,g.map_mat, MIso.val_perm_mul,
    ← MIso.symm_perm, MIso.val_symm,MIso.mul_inv_perm]
  ext i j
  simpa using h (g.e.symm i) j

variable {x y : N.Fabric I} (h : Iron x y)

abbrev go (V : Set I) : WashAll V x.word y.word :=
  fun i => Wash.weave V (h.raw i)

lemma matrix (V : Set I) (i ℓ g) :
    (h.go V i).hom.op.mat ℓ g = (h.raw i).mat.castInt _ := by
  simp [go]

lemma comm (e : N.Link) (i ℓ g) :
    (y.actor e i).op.mat ℓ g * (h.go ∅ (e.tgt.rr i)).hom.op.mat ℓ g =
      (h.go ∅ (e.tgt.rr i)).hom.op.mat ℓ g * (x.actor e i).op.mat ℓ g := by
  rw [matrix]
  exact reorder _ _ _ _ (h.actor _ _ _ _)


variable [Finite I] [LinearOrder I]
    (R : Realization) [R.World] (B : Walls α I)

abbrev goHere (i : N.Pt) :
    WashAll ∅ (x.pattern.atPt i) (y.pattern.atPt i) :=
  fun j => h.go ∅ (i.rr j)

abbrev compare (i : N.Pt) (P : Panel i.full I) :=
  (openOn_empty R (i.pre B) P).iso (h.goHere i)

lemma square (e : N.Link) (t : N.Weft I) (ps : N.Ps I) :
    (h.compare R B _ _ _).hom ≫ (y.pattern.vote R B t ps e).arrow =
      (x.pattern.vote R B t ps e).arrow ≫ (h.compare R B _ _ _).hom := by
  have action (v : N.Fabric I) := (v.pattern.vote R B t ps e).evidence (K:=ArchKeys ∅)
    (fun _ => (v.actor e _).keys)
  have g := openOn_empty R (e.tgt.pre B) (e.tgt.see ps)
  exact ((g.evidence_hom (h.goHere e.tgt) _).comp (action y)).eq
    ((action x).comp (g.evidence_hom (h.goHere e.tgt) _)) g.accurate
    (fun _ _ _ => h.comm e _ _ _)

def iso (t : N.Weft I) (ps : N.Ps I) :
    x.cell R B t ps ≅ y.cell R B t ps :=
  wrapIso (fun i => h.compare R B i _ _) fun e => h.square R B e t ps

variable {R B} {ps qs : N.Ps I}

lemma across {t u} (r : Ride R B t ps u qs) :
    Across (h.iso R B t ps) (h.iso R B u qs) (x.ride r) (y.ride r) :=
  ⟨Graph.Rep.hom_ext fun i =>
    ((openOn_empty _ _ _).step_hom (openOn_empty _ _ _) (h.goHere i) (r.atPt i)).symm⟩

omit [Finite I] [LinearOrder I] in
lemma washes (i ℓ g) :
    (y.wash i).hom.op.mat ℓ g * (h.go y.keys i).hom.op.mat ℓ g =
      (h.dry i).mat.castInt _ * (x.wash i).hom.op.mat ℓ g := by
  rw [matrix]
  exact reorder _ _ _ _ (h.wash _ _ _)

variable {M : ModelPlan} {n : ℕ∞} {C : Catalog R M n}
    (hx : Ready C B x) (hy : Ready C B y)

lemma lift (i : N.Pt) {P : Panel i.full I} (c : Chamber y.keys P) (d) :
    ((hx.here i).rig (c.mono h.keys) d).LIso
      ((hy.here i).rig c d) (h.compare R B i P d) :=
  C.wash_weave (c.armed.openOn R (i.pre B)) ((hx.here i).slot (c.mono h.keys))
    ((hy.here i).slot c) (fun j => (x.wash (i.rr j)).mono h.keys)
    (fun j => y.wash (i.rr j)) (fun j => h.dry (i.rr j))
    (fun j => h.go y.keys (i.rr j)) d fun _ => h.washes _

lemma bright {s : Audience N} (r : Reading s y.keys ps) (t) :
    (hx.mural (r.mono h.keys) t).Bright (hy.mural r t) (h.iso R B t ps) :=
  fun i a => ⟨_, h.lift hx hy i (r.atPt i a).chamber _,
    (openOn_empty _ _ _).step_hom (openOn_empty _ _ _)
      (h.goHere i) (.sub (r.atPt i a).sub)⟩

end Iron

variable [Fintype I] [LinearOrder I]
    {R : Realization} [R.World] {M : ModelPlan} {n : ℕ∞} {C : Catalog R M n}

def Splice.change {Y : Walls α Unit} {A : Walls α I} {D : Walls α (Plus I)}
    {v : N.Fabric Unit} {w : N.Fabric I} {x y : N.Fabric (Plus I)}
    {d : Foyer Y A D} {hv : Ready C Y v} {hw : Ready C A w}
    {hx : Ready C D x} (k : Splice d hv hw hx)
    (h : Iron x y) (hy : Ready C D y) : Splice d hv hw hy where
  iso f := k.iso f ≪≫ h.iso R D _ _
  square f f' l r j :=
    (Across.trans ⟨k.square f f' l r j⟩ (h.across j)).hom
  bright f p q r g :=
    (k.bright f (p:=p) (q:=q) (r:=r.mono h.keys) g).trans (h.bright hx hy _ _)



def Widen.change {A B : Walls α I} {w x : N.Fabric I}
    {d : Retreat A B} {hw : Ready C A w} {hx : Ready C B x}
    (h : Iron x w) (k : Widen d hw hx h.keys)
    (hb : Ready C B w) : Widen d hw hb Set.Subset.rfl where
  iso t _ f := k.iso t f ≪≫ h.iso R B _ _
  square f g l r :=
    (Across.trans ⟨k.square f g l r⟩ (h.across r)).hom
  bright t _ f p := (k.bright t f p).trans (h.bright hx hb p _)

end BSD.P4.Short.Net


namespace BSD.P4.Short.Net
open P2 Plus Log

variable {α I J : Type} {b : Budget α} {N : Net b}

open scoped Kronecker

namespace Fabric

abbrev color (x : N.Fabric I) (i ℓ g) :=
  (x.wash i).hom.op.mat ℓ g



abbrev paint (x : N.Fabric I) (e i ℓ g) :=
  (x.actor e i).op.mat ℓ g

variable (x y : N.Fabric I) (f : I ↪ J)

lemma color_times (i ℓ g) :
    (x.times y).color i ℓ g = x.color i ℓ g ⊗ₖ y.color i ℓ g :=
  WOp.mat_tensor (x.wash i).hom.op ℓ g (y.wash i).hom.op

lemma color_reaxis (i ℓ g) :
    (x.reaxis f).color i ℓ g = x.color i ℓ (g ∘ f) :=
  WOp.mat_reaxis (x.wash i).hom.op ℓ f g

lemma paint_times (e i ℓ g) :
    (x.times y).paint e i ℓ g = x.paint e i ℓ g ⊗ₖ y.paint e i ℓ g :=
  WOp.mat_tensor (x.actor e i).op ℓ g (y.actor e i).op

lemma paint_reaxis (e i ℓ g) :
    (x.reaxis f).paint e i ℓ g = x.paint e i ℓ (g ∘ f) :=
  WOp.mat_reaxis (x.actor e i).op ℓ f g

def resp {v w : Wrd I} (e : v = w) (f : v.ι ≃ w.ι)
    (eq : (WW.Weave.ofEq e).e = f) :
    WW.Weave v w where
  e := f
  perm := (WW.Weave.ofEq e).perm
  act := fun _ _ _ => by rw [← eq]; exact (WW.Weave.ofEq e).act ..

def ironRefl : Iron (x.reaxis (.refl I)) x where
  keys := x.old_keys
  raw i := resp (WW.reaxis_id (x.word i)) (.refl _) rfl
  dry i := resp (WW.reaxis_id (x.dry i)) (.refl _) rfl
  wash i ℓ g a c :=
    congrArg (fun M => M a c) (x.color_reaxis (.refl I) i ℓ g).symm
  actor e i ℓ g a c :=
    congrArg (fun M => M a c) (x.paint_reaxis (.refl I) e i ℓ g).symm

end Fabric
end BSD.P4.Short.Net

end OAI.NumberTheory.BirchSwinnertonDyer
