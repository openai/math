module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bridge.CutOps
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Diagonal.DiagonalGeneric
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.WireSys
public import OAI.NumberTheory.Langlands.WireSys.Emb.Emb

/-!
Functor sending sequences to bundle limits along a given tensor functor.
-/

@[expose] public section

noncomputable section
open scoped OAI.NumberTheory.Langlands.Ac
open Filter Topology
namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Port

variable {I : Type} {U : UFrame I} {R S : Arith}
variable {C : Ac.{0}} [Tensor C]


/-- Data to take limits of bundles across sequences in P. -/
structure Sender (p : Passage U (fun _ => R) S)
    (P : FullSub (Ac.pi fun _ : I => C)) where
  via : TFun C R.B
  ui (A : P.cat) : UI U (R := fun _ => R) (fun i => via (A.1 i))

variable (P : FullSub (Ac.pi fun _ : I => C))

def HasDiag : Prop := ∀ X : C, P.mem (fun _ => X)

variable {P} [P.MulClosed] [P.UnitClosed]

@[instance_reducible]
def HasDiag.F (h : HasDiag P) : TFun C P.cat :=
  P.liftT (.pi fun _ => .id C) h

namespace Sender
variable {p : Passage U (fun _ => R) S} (s : Sender p P)

@[instance_reducible]
def dispatch : TFun P.cat (UISeq p.closed) :=
  p.closed.sub.liftT (P.preT (.piMap fun _ => s.via)) s.ui

@[instance_reducible]
def ship : TFun P.cat S.B :=
  s.dispatch.seq p.bundleT

def bridge (A : P.cat) : Bridge p (fun i => s.via (A.1 i)) (s.ship A) :=
  p.bridge (s.ui A)

abbrev src := R.wireOver s.via
abbrev dst := S.wireOver s.ship

def commute (h : HasDiag P) {m : Map R S} (d : Diagonal p m) :
    TI (h.F.seq s.dispatch) (s.via.seq d.seqBund) where
  app _ := .refl _
  natural {X Y} f := by
    change _ ≫ₐ aid _ = aid _ ≫ₐ _
    erw [Mor.seq_aid, Mor.aid_seq]
    rfl
  mul X Y := by
    change _ ≫ₐ aid _ = aid _ ⊗ₐ aid _ ≫ₐ _
    erw [Mor.seq_aid, tMap_aid, Mor.aid_seq]
    change (s.dispatch.mul (h.F X) (h.F Y)).hom ≫ₐ s.dispatch.map (aid _) =
      aid _ ≫ₐ d.seqBund.map (s.via.mul X Y).hom
    rw [AF.map_aid, Mor.seq_aid, Mor.aid_seq]
    rfl
  unit := by
    change _ ≫ₐ aid _ = _
    rw [Mor.seq_aid]
    change s.dispatch.unit.hom ≫ₐ s.dispatch.map (aid _) =
      aid _ ≫ₐ d.seqBund.map s.via.unit.hom
    rw [AF.map_aid, Mor.seq_aid, Mor.aid_seq]
    rfl

def diagonal (h : HasDiag P) {m : Map R S} (d : Diagonal p m) :
    TI (h.F.seq s.ship) (s.via.seq m.bundleT) := by
  unfold ship
  rw [← TFun.seq_assoc]
  refine ((s.commute h d).post _).trans ?_
  rw [TFun.seq_assoc]
  exact d.seqBundTI.pre s.via

variable {A B : P.cat}

/-- Component of a morphism of sequences. -/
abbrev part (f : Mor A B) (i : I) : Mor (A.1 i) (B.1 i) := f.1 i

theorem mor_map (f : Mor A B) :
    (s.bridge A).mor (s.bridge B) (fun i => s.via.map (part f i)) = s.ship.map f := by
  change aid _ ≫ₐ _ ≫ₐ aid _ = _
  erw [Mor.seq_aid, Mor.aid_seq]
  rfl

theorem gen_map (f : Mor A B) :
    (s.bridge A).GenMor (s.bridge B) (fun i => R.gen.map (s.via.map (part f i)))
      (S.gen.map (s.ship.map f)) := by
  rw [← s.mor_map]
  exact (s.bridge A).GenMor_mor _ _

theorem mor_mul (A B : P.cat) :
    ((s.bridge A).tensor (s.bridge B)).mor (s.bridge (A ⊗ₒ B))
      (fun i => (s.via.mul (A.1 i) (B.1 i)).hom) = (s.ship.mul A B).hom := by
  change ((aid _ ⊗ₐ aid _) ≫ₐ S.obj.map (p.bundleT.mul (s.dispatch A) (s.dispatch B)).hom) ≫ₐ
    _ ≫ₐ aid _ = _
  erw [Mor.seq_aid, tMap_aid, Mor.aid_seq]
  rfl

theorem gen_mul (A B : P.cat) :
    ((s.bridge A).tensor (s.bridge B)).GenMor (s.bridge (A ⊗ₒ B))
      (fun i => R.gen.map (s.via.mul (A.1 i) (B.1 i)).hom)
      (S.gen.map (s.ship.mul A B).hom) := by
  rw [← s.mor_mul]
  exact Bridge.GenMor_mor _ _ _

/-- Passing wires across the sender. -/
abbrev Sends (X : ∀ i, s.src.pred (A.1 i)) (Y : s.dst.pred A) :=
  (s.bridge A).Cut X Y

variable {s} {X : ∀ i, s.src.pred (A.1 i)} {Y : s.dst.pred A}

theorem Sends.map (h : s.Sends X Y) (f : Mor A B) :
    s.Sends (fun i => s.src.map (part f i) (X i)) (s.dst.map f Y) :=
  (s.gen_map f).push h

theorem Sends.pre (h : s.Sends X Y) (f : Mor B A) :
    s.Sends (fun i => s.src.pre (part f i) (X i)) (s.dst.pre f Y) :=
  (s.gen_map f).pull h

private theorem cyl_eq (F : TFun C R.B) {A : C} (x : (R.wireOver F).pred A) (B : C) :
    (R.wireOver F).ten.cyl B x = (R.gen.map (F.mul A B).hom).push (Sb.tensor x ⊤) := by
  change (aid _ ≫ₐ R.gen.map (F.mul A B).hom).push _ = _
  rw [Mor.aid_seq, Sb.tensor_top]
  rfl

theorem Sends.cyl (h : s.Sends X Y) (B : P.cat) :
    s.Sends (fun i => s.src.ten.cyl (B.1 i) (X i)) (s.dst.ten.cyl B Y) := by
  simp only [dst, src, cyl_eq]
  exact (s.gen_mul A B).push (h.tensor (s.bridge B).Cut_top)

end Sender

variable {R' S' : Arith} {p : Passage U (fun _ => R) S}
  {q : Passage U (fun _ => R') S'} {s : Sender p P} {t : Sender q P}

def Passes (e : s.src.Emb t.src) (w : s.dst.Emb t.dst) : Prop :=
  ∀ ⦃A : P.cat⦄ ⦃X⦄ ⦃Y : s.dst.pred A⦄, s.Sends X Y → t.Sends (fun i => e (X i)) (w Y)

theorem passes_of_surj (s : Sender p P) (t : Sender q P) (e : s.src.Emb t.src)
    (h : ∀ (A : P.cat) (Y : s.dst.pred A),
      ∃ X Y', s.Sends X Y ∧ t.Sends (A := A) (fun i => e (X i)) Y') :
    ∃ w : s.dst.Emb t.dst, Passes (s := s) (t := t) e w := by
  choose x f hx hf using @h
  have passes {A : P.cat} {X} {Y : s.dst.pred A} (hY : s.Sends X Y) :
      t.Sends (fun i => e (X i)) (f A Y) := by
    refine ((hf A Y).dist_iff _).mpr ?_
    exact (((hx A Y).dist_iff _).mp hY).congr (fun _ => (e.dist_app ..).symm)
  have ident {A : P.cat} {X} {Y : s.dst.pred A} {X' Y'}
      (hY : s.Sends X Y) (hY' : t.Sends (A := A) X' Y') (eq : ∀ i, e (X i) = X' i) :
      f A Y = Y' := by
    refine (passes hY).unique ?_
    rw [funext eq]
    exact hY'
  let w : s.dst.Emb t.dst :=
    { app := fun {A} => f A
      app_top {A} := ident (s.bridge A).Cut_top (t.bridge A).Cut_top (fun _ => e.app_top)
      app_bot {A} := ident (s.bridge A).Cut_bot (t.bridge A).Cut_bot (fun _ => e.app_bot)
      app_sup {A} x y :=
        ident ((hx A x).sup (hx A y)) ((hf A x).sup (hf A y)) (fun _ => e.app_sup ..)
      app_inf {A} x y :=
        ident ((hx A x).inf (hx A y)) ((hf A x).inf (hf A y)) (fun _ => e.app_inf ..)
      app_map g z := ident ((hx _ z).map g) ((hf _ z).map g) (fun _ => e.app_map ..)
      app_pre g z := ident ((hx _ z).pre g) ((hf _ z).pre g) (fun _ => e.app_pre ..)
      app_cyl B {_} z := ident ((hx _ z).cyl B) ((hf _ z).cyl B) (fun _ => e.app_cyl ..)
      rk_app z := tendsto_nhds_unique (hf _ z).tendsto_rk
        ((hx _ z).tendsto_rk.congr (fun _ => (e.rk_app _).symm)) }
  exact ⟨w, fun _ _ _ => passes⟩
