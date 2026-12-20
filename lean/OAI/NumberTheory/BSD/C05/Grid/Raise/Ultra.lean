module

public import OAI.NumberTheory.BSD.C05.Grid.Raise.PTest
public import OAI.NumberTheory.BSD.C05.Grid.Ultra.Diag
public import OAI.NumberTheory.BSD.C05.Grid.Raise.LexVal
import OAI.NumberTheory.BSD.Cat.Ultra.Limit
import OAI.NumberTheory.BSD.Cat.Exact

/-!
# Limits of exactness axioms

Regularity passes to exact transports of diagrams. In fact for a length
limit (with strict target length), we need not start with actual left
exactness: it suffices that the test defects tend to zero.

We also show left exact filtrations pass to exact transports when the whole
and the steps are transported. This doesn't require an ultrafilter: a prefix
embeds into the whole, so is in the admitted domain too.
-/

@[expose] public section
noncomputable section

open OAI.NumberTheory.ShaFiniteness Stage Filter Topology

variable {I : Type*} {C : I → Stage} {D : Stage} {P : Transport C D}
variable {u : Ultrafilter I}

namespace OAI.NumberTheory.ShaFiniteness.Stage.TestRow

structure Link (P : Transport C D) (R : ∀ i, TestRow (C i)) (r : TestRow D) where
  x : P.Link (fun i => (R i).X) r.X
  y : P.Link (fun i => (R i).Y) r.Y
  z : P.Link (fun i => (R i).Z) r.Z
  rel_f : x.relHom y (fun i => (R i).f) r.f
  rel_g : y.relHom z (fun i => (R i).g) r.g

namespace Link
variable {R : ∀ i, TestRow (C i)} {r : TestRow D}
variable (l : Link P R r)
include l

variable [P.Exact]

theorem lex (h : ∀ i, (R i).Lex) : r.Lex :=
  ⟨l.rel_f.injective fun i => (h i).1,
    l.rel_f.exact l.rel_g fun i => (h i).2⟩

theorem ldefect (hu : P.Limit u) :
    Tendsto (fun i => (R i).ldefect) u (𝓝 r.ldefect) := by
  have hx := hu.tendsto_vol l.x
  have hy := hu.tendsto_vol l.y
  have hf := hu.tendsto_len l.rel_f.range
  have hg := hu.tendsto_len l.rel_g.range
  simp only [Pi.one_apply, one_mul] at hx hy hf hg
  exact (hx.sub hf).add ((hy.sub hg).sub hf)

end Link
end OAI.NumberTheory.ShaFiniteness.Stage.TestRow

namespace OAI.NumberTheory.BSD.C05.Rep.Link

section Diagram

variable {M : MarkAlg} {ι : Bool → Type} [∀ b, Finite (ι b)] {ok : DFace ι → Prop}
  {X : ∀ i, Diagram M ι ok (C i)} {x : Diagram M ι ok D}
variable (l : Link P X x)

theorem rel_atMap (f) (a : FLbl M ι) {U V} (h : U + a.deg = V) :
    (l.cell f U).relHom (l.cell f V)
      (fun i => (X i).atMap f a h)
      (x.atMap f a h) :=
  l.rel_map _ _

def testRow (τ : PTest M ι ok) :
    TestRow.Link P (fun i => τ.row (X i)) (τ.row x) :=
  match τ with
  | .pencil f a b _ U V W R hUV hUW hVR hWR => {
      x := l.cell f U
      y := (l.cell f V).prod (l.cell f W)
      z := l.cell f R
      rel_f := (l.rel_atMap f a hUV).prod (l.rel_atMap f b hUW)
      rel_g :=
        ((l.rel_atMap f b hVR).comp ((l.cell f V).rel_fst (l.cell f W))).sub
        ((l.rel_atMap f a hWR).comp ((l.cell f V).rel_snd (l.cell f W))) }
  | .cut f g w t h U V hUV => {
      x := l.cell f U
      y := l.cell f V
      z := l.cell g V
      rel_f := l.rel_atMap f (.wall w t) (show U + _ = V by rw [FLbl.deg_wall _ h.pos.le, hUV])
      rel_g := l.rel_res (f := f) (g := g) h.le V }

variable [P.Exact]
include l

theorem pencils (h : ∀ i, (X i).Pencils) : x.Pencils := by
  rw [pencils_iff_lex]
  exact fun τ p => (l.testRow τ).lex (fun i => pencils_iff_lex.mp (h i) τ p)

theorem cutting (h : ∀ i, (X i).Cutting) : x.Cutting := by
  rw [cutting_iff_lex]
  exact fun τ p => (l.testRow τ).lex (fun i => cutting_iff_lex.mp (h i) τ p)

variable {K : ∀ i, (C i).Scalars Kalg} {k : D.Scalars Kalg}
  (hs : ∀ {A a} (r : P.Link A a) (c : Kalg),
    r.relHom r (fun i => (K i).map (A i) c) (k.map a c))
include hs

theorem reg (h : ∀ i, (X i).Reg (K i)) : x.Reg k :=
  ⟨l.rels hs (fun i => (h i).rels), l.pencils (fun i => (h i).pencil),
    l.cutting (fun i => (h i).cut)⟩

theorem reg_of_ldefect [D.Strict] (hu : P.Limit u)
    (h : ∀ i, (X i).Rels (K i))
    (hd : ∀ τ : PTest M ι ok,
      Tendsto (fun i => (τ.row (X i)).ldefect) u (𝓝 0)) :
    x.Reg k := by
  have h' := l.rels hs h
  refine reg_iff_lex.mpr ⟨h', fun τ => (τ.valid h').ldefect_eq_zero.mp ?_⟩
  exact tendsto_nhds_unique ((l.testRow τ).ldefect hu) (hd τ)

end Diagram

variable {Q : Shape} [P.Exact]

private theorem adm_of_injective {X Y : ∀ i, (C i).Obj}
    (f : ∀ i, X i ⟶ₒ Y i) (hf : ∀ i, Function.Injective (f i))
    (h : P.adm Y) :
    P.adm X := by
  refine P.adm_iso (P.adm_sub h (fun i => (f i).range)) (fun i => ?_)
  refine Obj.Iso.symm ⟨(f i).toRange, ?_, (f i).toRange_surjective⟩
  exact fun _ _ e => hf i (congrArg Subtype.val e)

variable {n : ℕ}
    {X : ∀ i, Rep Q (C i)} {x : Rep Q D}
    {Y : Fin n → ∀ i, Rep Q (C i)} {y : Fin n → Rep Q D}

theorem lexFiltered (l : Link P X x) (m : ∀ t, Link P (Y t) (y t))
    (h : ∀ i, (X i).LexFiltered (fun t => Y t i)) :
    x.LexFiltered y := by
  choose Z h0 e hs using h
  choose f g hfg using hs
  have adm (t : Fin (n+1)) (j : Q.Vtx) :
      P.adm (fun i => (Z i t).obj j) := by
    induction t using Fin.reverseInduction with
    | last => exact P.adm_iso (l.app j).adm (fun i => (e i).some.symm.app j)
    | cast t ih => exact adm_of_injective (fun i => (f i t).app j)
                      (fun i => (hfg i t j).1) ih
  choose z k using fun t => exists_link P (X := fun i => Z i t) (adm t)
  let K t := (k t).some
  refine ⟨z, fun j => ((K 0).app j).subsingleton (fun i => h0 i j),
    ⟨(K _).mapIso l (fun i => (e i).some)⟩, fun t => ?_⟩
  exact ⟨(K t.castSucc).mapHom (K _) (fun i => f i t),
    (K t.succ).mapHom (m t) (fun i => g i t),
    mapHom_lexact _ _ _ (fun i => hfg i t)⟩

end OAI.NumberTheory.BSD.C05.Rep.Link
