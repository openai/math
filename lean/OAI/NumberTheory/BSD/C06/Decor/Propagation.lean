module

import OAI.NumberTheory.BSD.AG.VB.Pi
public import OAI.NumberTheory.BSD.C06.Lex.Sec
import OAI.NumberTheory.BSD.C06.Lex.Basic

@[expose] public section

open OAI.NumberTheory.ShaFiniteness Stage

namespace OAI.NumberTheory.BSD.LexMod

open AG

variable {S : LexChart} {C : Stage}

variable (F G : LexMod S C) (P : ∀ U V, (F.obj U ⟶ₒ G.obj V) → Prop)

/-- Arrow property suitable for propagation to subbundles. -/
structure CogenLaw : Prop where
  zero (U V : S.Obj) : P U V 0
  add {U V : S.Obj} {a b} : P U V a → P U V b → P U V (a + b)
  pre (U V W : S.Obj) (f : U.vb ⟶ᵥ V.vb) {a} :
    P V W a → P U W (a.comp (F.map U V f))
  post (U V W : S.Obj) (f : V.vb ⟶ᵥ W.vb) {a} :
    P U V a → P U W ((G.map V W f).comp a)
  cancel_post (U V W : S.Obj) {f : V.vb ⟶ᵥ W.vb} {a} :
    f.Inj → P U W ((G.map V W f).comp a) → P U V a

/-- Arrow property suitable for propagation to subquotients. -/
structure PropLaw : Prop extends CogenLaw F G P where
  cancel_pre (U V W : S.Obj) {f : U.vb ⟶ᵥ V.vb} {a} :
    f.Surj → P U W (a.comp (F.map U V f)) → P V W a

variable {F G P} {ι : Type} [Fintype ι] [DecidableEq ι]

namespace CogenLaw

variable (h : CogenLaw F G P) (t : F.Hom G)

include h

theorem sub (U V : S.Obj) {f : U.vb ⟶ᵥ V.vb}
    (hf : f.Inj) (hV : P V V (t.app V)) : P U U (t.app U) :=
  h.cancel_post _ _ _ hf (t.naturality U V f ▸ h.pre U V V f hV)

theorem pi (b : ι → S.Obj) (hb : ∀ i, P (b i) (b i) (t.app (b i))) :
    let V : S.Obj := .ofVB (VB.pi fun i => (b i).vb)
    P V V (t.app V) := by
  intro V
  let B := fun i => (b i).vb
  have aux (s : Finset ι) : P V V ((t.app V).comp
      (F.map V V (∑ i ∈ s, (VB.single B i).comp (VB.proj B i)))) := by
    induction s using Finset.induction_on with
    | empty =>
      rw [Finset.sum_empty, map_zero, Obj.Hom.comp_zero]
      exact h.zero V V
    | @insert i s hi ih =>
      rw [Finset.sum_insert hi, map_add, Obj.Hom.comp_add]
      refine h.add ?_ ih
      rw [F.map_comp V (b i) V, ← Obj.Hom.assoc, t.naturality]
      exact h.pre _ _ _ _ (h.post _ _ _ _ (hb i))
  have hsum := aux .univ
  rwa [VB.sum_single_comp_proj, F.map_id V, Obj.Hom.comp_id] at hsum

theorem of_cogen {I : Type*} {b : I → S.Obj} (hb : Cogen b)
    (ht : ∀ i, P (b i) (b i) (t.app (b i))) (U : S.Obj) :
    P U U (t.app U) := by
  obtain ⟨i,n,f,hf⟩ := hb U.vb
  exact h.sub t _ (.ofVB _) hf (h.pi t (fun _ : Fin n => b i) fun _ => ht i)

end CogenLaw

namespace PropLaw

variable (h : PropLaw F G P) (t : F.Hom G)

include h

theorem quot (U V : S.Obj) {f : U.vb ⟶ᵥ V.vb}
    (hf : f.Surj) (hU : P U U (t.app U)) : P V V (t.app V) :=
  h.cancel_pre _ _ _ hf ((t.naturality U V f).symm ▸ h.post U U V f hU)

theorem of_subquot (b : ι → S.Obj) (hb : ∀ i, P (b i) (b i) (t.app (b i)))
    (U : S.Obj) {V : VB S.X}
    {i : V ⟶ᵥ (VB.pi fun j => (b j).vb)} {q : V ⟶ᵥ U.vb}
    (hi : i.Inj) (hq : q.Surj) : P U U (t.app U) :=
  h.quot t (.ofVB V) U hq (h.sub t _ (.ofVB _) hi (h.pi t b hb))

end PropLaw
end OAI.NumberTheory.BSD.LexMod
