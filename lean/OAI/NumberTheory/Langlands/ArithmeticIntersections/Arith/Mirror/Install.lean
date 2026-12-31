module

public import OAI.NumberTheory.Langlands.WireSys.OfCategoryComplete
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.WireLiftAPI
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Elim.WrapAPI
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.FormDegree
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.BundleMap
import OAI.NumberTheory.Langlands.TransformationBasic
import OAI.NumberTheory.Langlands.AFBasic
import OAI.NumberTheory.Langlands.AcBasic

/-!
# Installing-priced extension

For Paper 2 O7 lattice descent. Given a full pricing on an
arithmetic's bundle wires, exact on base symbols, the wrapper
gives a new arithmetic; the unchanged base pricing embeds
the old arithmetic strongly. We track the resulting new
forms on each bundle wire; sums and tensors are compared in
the *same* generic frame via this embedding.

Use the identity graph as a simple test that an installed symbol
agrees with an old form. Applied to a product symbol this can
witness descent through a spectator.
-/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Mirror
open Elim
open scoped Ac

variable {R T : Arith}

abbrev old (R : Arith) := R.wireOver (TFun.id R.B)

variable {S : Symbols R.B}

def Standard (P : Pricing S (old R)) : Prop :=
  ∀ (A : R.Bundle) (p : A.Cut), P.degree (S.base A) p = A.d p

/-- Form-valued model on a strong extension. -/
structure Install (P : Pricing S (old R)) (m : Map R T) where
  strong : m.Strong
  form {A : R.Bundle} : S.sym A → Form (m.g A.gen)
  base (A) : form (S.base A) = (m.bundle A).form
  d {A} (x : S.sym A) (p : (R.asBundle A).Cut) :
    (form x).d (m.g.sub p) = P.degree x p
  sum {A B : R.Bundle} (x : S.sym A) (y : S.sym B) :
    form (S.sum x y) =
      ((form x).bip (form y)).reframe (m.g.bipIso A.gen B.gen).symm
  tensor {A B : R.Bundle} (x : S.sym A) (y : S.sym B) :
    form (S.tensor x y) =
      ((form x).tensor (form y)).reframe (m.tg.mul A.gen B.gen)

variable {P : Pricing S (old R)}

section

variable (x : Realization P T) (s : WireLift x.e)

/-- Change frame from realization to the map on base wires. -/
private def rev (A : R.Bundle) : IsoA (T.gen (x.F A)) (s.m.g A.gen) :=
  (T.gen.iso (s.cmp.app A)).symm

private theorem base (A : R.Bundle) :
    (x.form (S.base A)).reframe (rev x s A) = (s.m.bundle A).form := by
  erw [x.form_base]
  exact T.reframe_gen_iso (s.cmp.app A).symm

private theorem d (A : R.Bundle) (a : S.sym A) (p : A.Cut) :
    ((x.form a).reframe (rev x s A)).d (s.m.g.sub p) = P.degree a p := by
  erw [Form.d_reframe, (rev ..).pull_eq_push, ← x.d_form, s.app_eq]
  rfl

private theorem nat {A B : R.B} (f : Mor A B) :
    (x.F.seq T.genT).map f ≫ₐ (rev x s B).hom =
      (rev x s A).hom ≫ₐ s.m.g.map (R.gen.map f) := by
  have h := s.cmp.toAI.symm.natural f
  let g := ((TFun.id R.B).seq s.m.bundleT).map f
  have e : T.gen.map g = s.m.g.map (R.gen.map f) := s.m.bundle_map _ _ f
  rw [← e]
  change T.gen.map _ ≫ₐ T.gen.map _ = T.gen.map _ ≫ₐ _
  rw [← T.gen.map_seq, ← T.gen.map_seq]
  exact congrArg T.gen.map h

private theorem sum {A B : R.Bundle} (a : S.sym A) (b : S.sym B) :
    (x.form (S.sum a b)).reframe (rev x s (A.bip B)) =
      (((x.form a).reframe (rev x s A)).bip
         ((x.form b).reframe (rev x s B))).reframe (s.m.g.bipIso _ _).symm := by
  erw [x.form_sum, Form.bip_reframe, ← Form.reframe_trans, ← Form.reframe_trans]
  congr 1
  apply IsoA.ext
  simp only [IsoA.trans_hom, IsoA.symm_hom, bip.iso]
  apply bip.ext_out
  · erw [AF.bipIso_inl_inv_seq (x.F.seq T.genT).toAF A B, bip.inl_map_seq, AF.bipIso_inl_inv, nat,
      R.gen_map_inl]
  · erw [AF.bipIso_inr_inv_seq (x.F.seq T.genT).toAF A B, bip.inr_map_seq, AF.bipIso_inr_inv, nat,
      R.gen_map_inr]

private theorem mul_hom (A B : R.Bundle) :
    ((x.F.seq T.genT).mul A B).hom ≫ₐ (rev x s (A.tensor B)).hom =
    (rev x s A).hom ⊗ₐ (rev x s B).hom ≫ₐ (s.m.tg.mul A.gen B.gen).hom := by
  have h := congrArg T.gen.map (s.cmp.symm.mul A B)
  change T.gen.map ((x.F.mul A B).hom ≫ₐ _) = T.gen.map
    (_ ⊗ₐ _ ≫ₐ (s.m.bundleT.mul A B).hom ≫ₐ s.m.bundleT.map (aid _)) at h
  erw [AF.map_aid, Mor.seq_aid, AF.map_seq, AF.map_seq, Arith.gen_map_tMap] at h
  change (aid _ ≫ₐ T.gen.map (x.F.mul A B).hom) ≫ₐ _ = _
  erw [Mor.aid_seq, ← s.m.mul_hom]
  exact h

private theorem tensor {A B : R.Bundle} (a : S.sym A) (b : S.sym B) :
    (x.form (S.tensor a b)).reframe (rev x s (A.tensor B)) =
      (((x.form a).reframe (rev x s A)).tensor
         ((x.form b).reframe (rev x s B))).reframe (s.m.tg.mul _ _) := by
  erw [x.form_tensor, Form.tensor_reframe, ← Form.reframe_trans, ← Form.reframe_trans]
  congr 1
  exact IsoA.ext (mul_hom x s A B)

private theorem tilts (h : Standard P) (A : R.Bundle) (J : CutTilt A.Cut) (t : ℝ) :
    (T.asBundle (x.F A)).tiltSup (J.map (fun p => (p.1, x.e (X:=A) p.2))) t = A.tiltSup J t := by
  let f : A.Cut → (T.asBundle (x.F A)).Cut := x.e.app (X:=A)
  have s : Function.Surjective f := fun p => x.surj (X:=A) p
  have fd (p) : (T.asBundle (x.F A)).d (f p) = A.d p := (x.d_base _ _).trans (h A p)
  have fi (p q) : f (p ⊓ q) = f p ⊓ f q := x.e.app_inf (X:=A) p q
  have fr (p) : T.rank (f p).obj = R.rank p.obj := x.e.rk_app (X:=A) p
  change (T.asBundle (x.F A)).tiltSup (J.map (fun p => (p.1, f p.2))) t = _
  unfold Bundle.tiltSup
  rw [← s.iSup_comp]
  simp only [fd, List.map_map, Function.comp_def, ← fi, fr]
end

section
variable [Coherent R] [Trimmed R] [WrapAPI] [WireLiftAPI]

theorem install (h : Standard P) (hp : P.Full) :
    ∃ (T : Arith) (_ : Full T) (_ : Trimmed T) (m : Map R T),
      Nonempty (Install P m) := by
  obtain ⟨T,fullT,trimT,⟨x⟩⟩ := WrapAPI.realize P hp
  have es : (TFun.id R.B).EssSurj := fun A => ⟨A,⟨.refl _⟩⟩
  obtain ⟨s⟩ := WireLiftAPI.lift (TFun.id R.B) _ x.e es
    (fun {A} p _ => (x.d_base _ _).trans (h A p))
  exact ⟨T,fullT,trimT,s.m,⟨{
    strong := (WireLiftAPI.strong_iff s es).mpr (tilts x h)
    form := fun {A} a => (x.form a).reframe (rev x s A)
    base := base x s
    d := fun {A} => d x s A
    sum := sum x s
    tensor := tensor x s
  }⟩⟩

end

/-- Price data showing that tensoring a symbol by H produces L,
using the identity graph. -/
def Wins (P : Pricing S (old R)) (A H : R.Bundle) (L : Form (A.gen ⊗ₒ H.gen)) : Prop :=
  ∃ a : S.sym A,
    P.degree (S.tensor a (S.base H)) ⊤ = L.deg ∧
    P.degree (S.sum (S.tensor a (S.base H)) (S.base L.rep)) (aid _).graph = L.deg

variable {m : Map R T}

theorem Install.deg (x : Install P m) {A} (a : S.sym A) :
    ((x.form a).deg : EReal) = P.degree a ⊤ := by
  rw [← x.d, AF.sub_top, Form.d_top]

theorem Install.graph (x : Install P m)
    {A B : R.Bundle} (a : S.sym A) (b : S.sym B) (f : Mor A.gen B.gen) :
    ((x.form a).bip (x.form b)).d (m.g.map f).graph = P.degree (S.sum a b) f.graph := by
  rw [← x.d, x.sum, Form.d_reframe]
  let e := m.g.bipIso A.gen B.gen
  congr 1
  exact ((e.symm.pull_eq_push _).trans (AF.sub_graph m.g f)).symm

/-- Equality criterion via identity graph (taken as input here). -/
def DiagCriterion (R : Arith) : Prop :=
  ∀ {X : R.G} (L M : Form X), L.deg = M.deg →
    (L.bip M).d (aid X).graph = L.deg → L = M

theorem Install.solution (diag : DiagCriterion T) (h : Standard P) (x : Install P m)
    {A H : R.Bundle} {L : Form (A.gen ⊗ₒ H.gen)} (hw : Wins P A H L) :
    ∃ M : Form (m.g A.gen),
      (M.tensor (m.bundle H).form).reframe (m.tg.mul _ _) = (m.bundle L.rep).form := by
  obtain ⟨a,ha,hg⟩ := hw
  refine ⟨x.form a, ?_⟩
  erw [← x.base, ← x.tensor, ← x.base]
  apply diag
  · apply EReal.coe_eq_coe_iff.mp
    erw [x.deg, ha, x.deg, h _ _, ← Bundle.d_form, Form.form_rep, Form.d_top]
  · have eq := x.graph (A:=A.tensor H) (S.tensor a (S.base H)) (S.base L.rep) (aid _)
    rw [AF.map_aid] at eq
    rw [x.deg, ha]
    exact eq.trans hg

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Mirror
