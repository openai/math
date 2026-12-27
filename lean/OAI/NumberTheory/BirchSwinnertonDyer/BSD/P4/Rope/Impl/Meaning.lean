module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Rope.Alignment
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Rope.Impl.Track

/-! # Semantics of following the center -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Rope.Impl


open CategoryTheory SharedCat
open Relay hiding Step

variable {P : Config} {C : Type*} [Category* C] [Preadditive C]
variable {X : Sys P C} {l : X.Laws}
variable (F : Expansion l)
variable {I J : Face} {j r : ℕ} {a b : Test P}
variable {m c d : Room}

@[reassoc]
lemma anchor_rem (e : Adds j I J) (hr : r ∈ I) (sub : I ⊆ a.face)
    (center : a.center = r) (h : a.Rem b j) :
    F.anchor e hr ≫ F.eval a sub =
      F.eval b (Test.Graft_sub h.toGraft e sub) ≫ X.rm h := by
  rw [F.anchor_eval e hr _ center h.direct, Sys.rm, F.eval_arr_assoc]

@[reassoc]
lemma anchor_branch {k : ℕ} (e : Adds j I J) (hr : r ∈ I) (sub : I ⊆ a.face)
    (h : a.Branch b j r k) :
    F.anchor e hr ≫ F.eval a sub =
      F.eval b (Test.Graft_sub h.toGraft e sub) ≫ X.branch h := by
  obtain ⟨u,v,f,g,t,face,center,hw⟩ := branch_square h
  have sb := sub.trans face.ge
  rw [← F.eval_arr sb f, anchor_rem_assoc F e hr _ center t,
      ← F.eval_arr (Test.Graft_sub t.toGraft e sb) g, Category.assoc,
      l.arr_branch h f g t.toGraft face center t.direct t.shrink hw]
  simp only [Sys.rm, Category.assoc]


lemma clipped_unit (I : Face) :
    F.clipped.unit I = (F.sector I).cut (spanCut I P.T) :=
  F.packet.clip_unit ..


lemma clipped_cut (I : Face) (s : Set Times) :
    F.clipped.cut I s = (F.sector I).cut s ≫ F.clipped.unit I := by
  rw [clipped_unit]; rfl

lemma clipped_ins (e : Adds j I J) :
    F.clipped.ins e = F.diagram.map e.hom ≫ F.clipped.unit J := by
  rw [clipped_unit]; rfl

lemma clipped_rm (e : Adds j I J) :
    F.clipped.rm e = F.packet.rm e ≫ F.clipped.unit I := by
  rw [clipped_unit]; rfl

lemma clipped_root (I : Face) (r : ℕ) :
    F.clipped.root I r = (F.sector I).cut (P.zone I r) :=
  ((F.sector I).inter (sector_chamber ..) (sector_spanCut ..)).symm

@[reassoc] lemma clipped_root_eval (I : Face) (r : ℕ) (a : Test P) (sub : I ⊆ a.face) :
    F.clipped.root I r ≫ F.eval a sub =
      F.eval a sub ≫ X.cut a (P.zone I r) := by
  rw [clipped_root,F.sector_eval (P.sector_zone ..)]

lemma clipped_zone (c : Room) :
    F.clipped.cut c.I (zone P c) = F.clipped.root c.I c.r := by
  rw [clipped_cut,clipped_unit,clipped_root]
  exact (F.sector _).comp_of_subset (rect_zone P c).isSector
    (sector_spanCut ..) Set.inter_subset_right

@[reassoc] lemma clipped_anchor (e : Adds j I J) (hr : r ∈ I) :
    F.clipped.rm e ≫ F.clipped.root I r =
      F.anchor e hr ≫ F.clipped.root I r := by
  rw [clipped_rm,Category.assoc,Ops.unit_root]
  exact F.attach.rm_root_assoc e hr ((F.sector I).cut (spanCut I P.T))


private lemma instr_insert (e : Adds j I J) (r : ℕ)
    (sa : I ⊆ a.face) (sb : J ⊆ b.face) (f : a ≤ b) :
    F.eval a sa ≫ X.arr f ≫ X.cut b (P.zone J r) =
      F.clipped.ins e ≫ F.clipped.root J r ≫ F.eval b sb := by
  rw [clipped_ins,Category.assoc,Ops.unit_root_assoc,clipped_root_eval,
      F.map_eval_assoc,F.eval_arr_assoc]


lemma Instr.echo {e : Relay.Step c d} {z : Step P a b} (h : Instr e z)
    (sa : c.I ⊆ a.face) (sb : d.I ⊆ b.face) :
    F.eval a sa ≫ X.step z ≫ X.cut b (P.zone d.I d.r) =
      F.clipped.atom e ≫ F.clipped.root d.I d.r ≫ F.eval b sb := by
  cases h with
  | @leaf _ ad _ f _ | @switch ad f _ =>
      exact instr_insert F ad _ sa sb f
  | @direct _ ad _ h hc =>
      rw [Ops.atom,clipped_anchor_assoc F ad d.mem,clipped_root_eval,
          F.anchor_eval_assoc ad _ _ hc h]
      rfl
  | @branch _ ad _ _ h =>
      rw [Ops.atom,clipped_anchor_assoc F ad d.mem,clipped_root_eval,
          anchor_branch_assoc F ad _ _ h]
      rfl


@[reassoc] lemma eval_snoc (p : Path m c) (e : Relay.Step c d) :
    (p.snoc e).eval F.clipped.val =
      p.eval F.clipped.val ≫ F.clipped.atom e ≫ F.clipped.root d.I d.r := by
  rw [Word.eval,Ops.step_eq]
  exact p.eval_unit_assoc _ _

@[reassoc] lemma eval_cut (p : Path m c) {s} (hs : IsSector c.I s) :
    (p.snoc (.cut _ hs)).eval F.clipped.val =
      p.eval F.clipped.val ≫ (F.sector c.I).cut s := by
  rw [eval_snoc, Ops.atom, clipped_cut, Category.assoc, Ops.unit_root]
  have comm : (F.sector c.I).cut s ≫ F.clipped.root c.I c.r =
        F.clipped.root c.I c.r ≫ (F.sector c.I).cut s := by
    rw [clipped_root]; exact (F.sector c.I).commute hs (P.sector_zone ..)
  rw [comm]
  exact p.eval_unit_assoc _ _

lemma eval_snoc_inv (p : Path m c) {s} (hs : IsSector c.I s)
    (sa : c.I ⊆ a.face) (sb : c.I ⊆ b.face) (h : b.Clip a s) :
    (p.snoc (.cut _ hs)).eval F.clipped.val ≫ F.eval a sa ≫ X.inv h =
      (p.snoc (.cut _ hs)).eval F.clipped.val ≫ F.eval b sb := by
  rw [← F.eval_arr sb h.le, Category.assoc, l.arr_inv, ← F.sector_eval hs,
      eval_cut, Category.assoc, (F.sector _).idem_assoc hs, Category.assoc]


@[reassoc] lemma Sim.echo {i : ℕ} {p : Path m c} {sa : c.I ⊆ a.face} {w : Cmd i m a}
    (h : Sim i p sa w) :
    F.eval (I := m.I) (port P i m) Finset.Subset.rfl ≫ w.eval X.val =
      p.eval F.clipped.val ≫ F.eval a sa := by
  induction h with
  | nil =>
    rw [Word.eval_single]
    exact (clipped_root_eval F m.I m.r (port P _ m) _).symm
  | cut _ hs ih =>
    rw [Word.eval, ← Category.assoc, ih, Category.assoc, eval_cut_assoc,
        F.sector_eval hs]
    rfl
  | @arr _ _ _ _ sb _ _ f ih =>
    rw [Word.eval, ← Category.assoc, ih, Category.assoc, ← F.eval_arr sb f]
    rfl
  | inv _ h ih =>
    rw [Word.eval, ← Category.assoc, ih, Category.assoc]
    exact eval_snoc_inv F _ _ _ _ h
  | @step _ _ _ _ _ _ sb _ _ _ hz sb' ih =>
    rw [Word.eval, Word.eval, Category.assoc, ← Category.assoc, ih,
        Category.assoc, eval_snoc, Category.assoc, Category.assoc]
    exact congrArg (_ ≫ ·) (hz.echo F sb sb')

/-- Feasibility property of the clipped packet, factored out here
to separate the proof of the general path support theorem. -/
def Possible : Prop :=
  ∀ {m c : Room} (p : Path m c), p.eval F.clipped.val ≠ 0 →
    ∃ t u, Fits (lim P) p t u

namespace Spec

variable (h : Possible F) (s : Spec P) (hs : s.Fast)
include h hs

@[reassoc]
lemma run_echo {p : Path m c} (g : s.Input p) (τ : Tape P p) :
    F.eval (I := m.I) (port P s.i m) Finset.Subset.rfl ≫ (s.run p τ).eval X.val =
      (refinePath P p τ).path.eval F.clipped.val ≫
        F.eval (I := c.I) (port P s.o c) Finset.Subset.rfl := by
  rw [run]
  split
  · next yes =>
      rw [Expr.eval_one]
      exact yes.choose_spec.1.echo F
  · next no =>
      have e : (refinePath P p τ).path.eval F.clipped.val = 0 := by
        by_contra ne
        obtain ⟨_,_,fit⟩ := h _ ne
        exact no (s.exists_cert g hs τ fit)
      rw [e, Limits.zero_comp, Expr.eval_zero, Limits.comp_zero]


@[reassoc]
lemma path_echo {p : Path m c} (g : s.Input p) :
    F.eval (I := m.I) (port P s.i m) Finset.Subset.rfl ≫ (s.path p).eval X.val =
      p.eval F.clipped.val ≫ F.eval (I := c.I) (port P s.o c) Finset.Subset.rfl := by
  rw [path, Expr.eval_sum, Preadditive.comp_sum,
      ← refine_eval F.clipped.toOps (clipped_zone F) p, Preadditive.sum_comp]
  exact Finset.sum_congr rfl (fun _ _ => run_echo F h s hs g _)


@[reassoc]
lemma code_echo {q : Expr Relay.Step m c} (g : q.All s.Input) :
    F.eval (I := m.I) (port P s.i m) Finset.Subset.rfl ≫ (s.code q).eval X.val =
      q.eval F.clipped.val ≫ F.eval (I := c.I) (port P s.o c) Finset.Subset.rfl := by
  erw [code, Expr.eval_subWords, Expr.collect_pre q, Expr.eval,
      Expr.collect_post q]
  exact Expr.collect_congr _ _ _ (g.imp (fun _ gp => path_echo F h s hs gp))

end Spec
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Rope.Impl
