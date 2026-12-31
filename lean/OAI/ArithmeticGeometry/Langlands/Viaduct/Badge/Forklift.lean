module

public import OAI.ArithmeticGeometry.Langlands.Viaduct.Badge.Pallet
public import OAI.NumberTheory.Langlands.WireModel
public import OAI.NumberTheory.Langlands.StableWire
import OAI.NumberTheory.Langlands.OfCategoryIndependent
import OAI.NumberTheory.Langlands.OfCategoryBasic
import OAI.NumberTheory.Langlands.Length.LengthBasic

/-!
# Palettes from model realization
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.ArithmeticGeometry.Langlands.Viaduct.Badge

open NumberTheory.Langlands

open scoped Ac
open Filter

variable {W : Ac.{0}} [Tensor W]

open WireSys

variable {D E : Ac.{0}}
  [Tensor D] [Abel D] [Measured D] [TensorMeasured D]
  [Tensor E] [Abel E] [Measured E] [TensorMeasured E]

/-- As in `OAI.NumberTheory.Langlands.ArithmeticIntersections.Split.Assembly`. -/
def widen (F : TFun D E) (s : F.Scales 1) : (ofCategory D).Emb F.wireSys where
  toHom := s.exact.hom
  rk_app {X} p :=
    ((len E).rk_monic (s.exact.map_monic (Sb.incl_monic (X := X) p))).trans (s.len_eq _)
  app_cyl Y {X} p := by
    have ht := F.sub_tensor s.exact.rightExact p (⊤ : Sb Y)
    rwa [Sb.tensor_top, F.sub_top, Sb.tensor_top] at ht

def nested (F : TFun W D) (G : TFun D E) :
    (F.seq G).wireSys.Emb (G.wireSys.pull F) where
  toHom := (.id _)
  app_cyl _ _ _ := Mor.seq_push _ _ _
  rk_app _ := rfl

variable {B L : WireSys W} (m : B.Model) (n : L.Model) (s : WireSquare m.wire n.wire)

def above := widen s.emb s.scales

def shelf : L.Emb (s.emb.wireSys.pull m.wire) :=
  (nested m.wire s.emb).comp ((WireSquare.byIso s.iso.symm).cut.comp n.cut)

lemma shelf_eq {X} (p : L.pred X) :
    shelf m n s p = (s.iso.app X).inv.push (n.cut p) :=
  (WireSquare.byIso_cut_apply s.iso.symm _)

def forklift (tr : UniversalTransverse B.mass) {j : B.Emb L}
    (h : s.cut.comp m.cut = n.cut.comp j) : Pallet m.wire j (above m n s) where
  src := m.cut.asOver
  dst := (shelf m n s).asOver
  src_on _ p := m.surjective p
  dst_on X p := by
    obtain ⟨q, a⟩ := n.surjective ((s.iso.app X).hom.push p)
    refine ⟨q, (shelf_eq m n s q).trans ?_⟩
    rw [a, ← Mor.seq_push, IsoA.hom_inv, Mor.aid_push]
  meet {X} x := by
    have c : (s.iso.app X).hom.push (s.emb.sub (m.cut x)) = n.cut (j x) :=
      congrArg (fun i => i x) h
    refine (shelf_eq m n s _).trans ?_
    rw [← c, ← Mor.seq_push, IsoA.hom_inv, Mor.aid_push]
    rfl
  cofinal Z := by
    have shrink := tr.compresses m.len_eq
    have := shrink.neBot
    obtain ⟨X, a, Y, e⟩ := ((batteryFilter.mass B.mass).and (shrink.iso_some (m.dense Z))).exists
    refine ⟨m.wire X, Y, ?_, e⟩
    rw [mass_ofCategory, m.len_eq, a]

end OAI.ArithmeticGeometry.Langlands.Viaduct.Badge
