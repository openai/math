module
public import OAI.NumberTheory.BSD.RADCOM.C12.Diag.Bake
public import OAI.NumberTheory.BSD.RADCOM.C12.Diag.Theory
public import OAI.NumberTheory.BSD.RADCOM.Cat.Conjugate
import OAI.NumberTheory.BSD.RADCOM.Cat.Maps.TotalTensor

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Diag
open Sheet Coh Arr
set_option linter.unusedSectionVars false

variable [UPTheory] {ι : Type 1} {U : Ultrafilter ι} {W V D : Coh}
variable [W.Here] [V.Here] [D.Here] {F : W.Strong V} {L : Joint U V D} [Pack.Family F L]
variable {Z : Type 1} [One Z] {S : Flavor F L Z}


/-- Strictness of an arrow, i.e. cokernel is bundle. -/
abbrev TrueImage (D : Coh) (f : D.C.Arr) := D.Saturated f.tgt f.im

class Flavor.Laws (S : Flavor F L Z) : Prop where
  bundle {c P B} : S.valid c P B → ∀ z, D.Bundle (B z)
  base {c P B} : S.valid c P B → ∀ z, D.η.ob (B z) = P.base
  plus {c P Q B C} : S.valid c P B → S.valid c Q C →
    S.valid c (P+Q) (fun z => B z ⊞ C z)
  mul {c d P Q B C} : S.valid c P B → S.valid d Q C →
    S.valid (c+d) (P*Q) (fun z => B z * C z)
  blank {P} : Pack.NL P → S.valid 0 P (fun _ => P.tgt)
  pre {c P B x} : S.valid c P B → P.Wit x → D.Reg (B 1) x →
    S.valid c (P.pre x) (fun z => D.pre (B z) x)
  post {c P B x} : S.valid c P B → P.Wit x → D.Reg (B 1) x →
    S.valid c (P.post x) (fun z => D.post (B z) x)
  tight {c P Q B C f} : S.valid c P B → S.valid c Q C →
    (f :ₒ B 1 ⟶ C 1) → P.Graph Q (D.η.arr f) → TrueImage D f →
    P.Tight Q (D.η.arr f)

variable [S.Laws] {c d : ι → ℝ} {x y w t : Lens F L Z}
variable {A B C E : Z → D.C.Ob} {f g : Z → D.C.Arr}

namespace Lens

def plus (x y : Lens F L Z) : Lens F L Z :=
  ⟨x.pack + y.pack, fun z => x.obj z ⊞ y.obj z, fun z => x.i z ⊞ y.i z⟩

def mul (x y : Lens F L Z) : Lens F L Z :=
  ⟨x.pack * y.pack, fun z => x.obj z * y.obj z, fun z => x.i z * y.i z⟩

def post (x : Lens F L Z) (f : Z → D.C.Arr) : Lens F L Z :=
  ⟨x.pack, x.obj, fun z => f z ⊚ x.i z⟩

def read (x y : Lens F L Z) (f : Z → D.C.Arr) (z : Z) :=
  D.η.arr (x.see y f z)

namespace Fits

variable (a : x.Fits S c A) (b : y.Fits S c B)

/-- Witnessed family of arrows, bundling typing information. -/
structure Has (_a : x.Fits S c A) (_b : y.Fits S c B) (f : Z → D.C.Arr) : Prop where
  on (z) : f z :ₒ A z ⟶ B z
  witness : x.Witness y f

include a

theorem bundle_obj (z) : D.Bundle (x.obj z) := Flavor.Laws.bundle a.valid z

theorem base (z) : D.η.ob (x.obj z) = x.pack.base := Flavor.Laws.base a.valid z

theorem plus (b : y.Fits S c B) : (x.plus y).Fits S c (fun z => A z ⊞ B z) :=
  ⟨Flavor.Laws.plus a.valid b.valid, fun z => (a.on z).plus (b.on z),
    fun z => (a.iso z).plus (b.iso z)⟩

theorem mul (b : y.Fits S d B) : (x.mul y).Fits S (c+d) (fun z => A z * B z) :=
  ⟨Flavor.Laws.mul a.valid b.valid, fun z => (a.on z).mul (b.on z),
    fun z => (a.iso z).mul (b.iso z)⟩

theorem post (h : ∀ z, f z :ₒ A z ⟶ B z) (e : ∀ z, (f z).Iso) :
    (x.post f).Fits S c B :=
  ⟨a.valid, fun z => (h z).comp (a.on z),
    fun z => (e z).comp (a.iso z) ((a.on z).tgt.trans (h z).src.symm)⟩

include b
variable {z : Z}

theorem see_on (_hf : f z :ₒ A z ⟶ B z) : x.see y f z :ₒ x.obj z ⟶ y.obj z := by
  have hb := b.on z
  have ha := a.on z
  have ib := b.iso z
  unfold see; wt

theorem read_on (hf : f z :ₒ A z ⟶ B z) : x.read y f z :ₒ x.pack.base ⟶ y.pack.base := by
  rw [← a.base z, ← b.base z]
  have := a.see_on b hf
  unfold read; wt

theorem square (hf : f z :ₒ A z ⟶ B z) :
    y.i z ⊚ x.see y f z = f z ⊚ x.i z := by
  have ha := a.on z
  have hb := b.on z
  have ib := b.iso z
  rwₒ [see, ← comp_assoc, ib.comp_inv, id_comp]

theorem conj (hf : f z :ₒ A z ⟶ B z) :
    Conj (x.i z) (y.i z) (x.see y f z) (f z) :=
  Conj.of_eq (a.square b hf)
    ((a.see_on b hf).tgt.trans (b.on z).src.symm) ((a.on z).tgt.trans hf.src.symm)
    (a.iso z) (b.iso z)

theorem see_eq (hf : f z :ₒ A z ⟶ B z)
    {p} (hp : p :ₒ x.obj z ⟶ y.obj z) (hp' : y.i z ⊚ p = f z ⊚ x.i z) :
    x.see y f z = p := by
  have hs := a.see_on b hf
  have hb := b.on z
  exact (b.iso z).mono.cancel (by wt) (by wt) ((a.square b hf).trans hp'.symm)

/-- Introduction via commuting square and graphed generic reads. -/
theorem shows (hf : ∀ z, f z :ₒ A z ⟶ B z)
    {p} (hp : x.pack.Graph y.pack p)
    (all : ∀ z, ∃ q, (q :ₒ x.obj z ⟶ y.obj z) ∧ y.i z ⊚ q = f z ⊚ x.i z ∧ D.η.arr q = p) :
    a.Has b f := by
  refine ⟨hf, p, hp, fun z => ?_⟩
  obtain ⟨q,hq,e,r⟩ := all z
  rw [a.see_eq b (hf z) hq e, r]

theorem zero : a.Has b (fun z => (A z).zero (B z)) := by
  refine a.shows b (fun z => ⟨rfl,rfl⟩) (Pack.Graph.zero ..) fun z => ?_
  refine ⟨(x.obj z).zero (y.obj z),⟨rfl,rfl⟩,?_,?_⟩
  · have ha := a.on z
    have hb := b.on z
    rwₒ [comp_zero, zero_comp, ha.src, hb.tgt]
  · rw [D.η.arr_zeroT, a.base, b.base]

theorem fst : (a.plus b).Has a (fun z => (A z).fst (B z)) := by
  refine shows _ _ (fun z => ⟨rfl,rfl⟩) (Pack.Graph.fst ..) fun z => ?_
  refine ⟨(x.obj z).fst (y.obj z),⟨rfl,rfl⟩,?_,?_⟩
  · have ha := a.on z
    have hb := b.on z
    dsimp [Lens.plus]
    rwₒ [fst_plus, ha.src, hb.src]
  · rw [D.η.arr_fstT, a.base, b.base]

theorem snd : (a.plus b).Has b (fun z => (A z).snd (B z)) := by
  refine shows _ _ (fun z => ⟨rfl,rfl⟩) (Pack.Graph.snd ..) fun z => ?_
  refine ⟨(x.obj z).snd (y.obj z),⟨rfl,rfl⟩,?_,?_⟩
  · have ha := a.on z
    have hb := b.on z
    dsimp [Lens.plus]
    rwₒ [snd_plus, ha.src, hb.src]
  · rw [D.η.arr_sndT, a.base, b.base]

theorem read_comp (e : w.Fits S c C)
    (hg : g z :ₒ B z ⟶ C z) (hf : f z :ₒ A z ⟶ B z) :
    x.read w (fun z => g z ⊚ f z) z = y.read w g z ⊚ x.read y f z := by
  have ha := a.on z
  have hb := b.on z
  have he := e.on z
  have f' := a.see_on b hf
  have g' := b.see_on e hg
  unfold read
  rwₒ [← D.η.arr_compT]
  apply congrArg
  apply a.see_eq e (hg.comp hf) (g'.comp f')
  rwₒ [← comp_assoc, b.square e hg, comp_assoc, a.square b hf, ← comp_assoc]

omit b

theorem id : a.Has a (fun z => (A z).id) := by
  refine a.shows a (fun _ => ⟨rfl,rfl⟩) (Pack.Graph.id _) fun z => ?_
  refine ⟨(x.obj z).id,⟨rfl,rfl⟩,?_,?_⟩
  · have := a.on z
    rwₒ [comp_id,id_comp]
  · rw [D.η.arr_idT, a.base]

theorem has_post (h : ∀ z, f z :ₒ A z ⟶ B z) (e : ∀ z, (f z).Iso) :
    a.Has (a.post h e) f := by
  refine shows _ _ h (Pack.Graph.id _) fun z => ?_
  refine ⟨(x.obj z).id,⟨rfl,rfl⟩,?_,?_⟩
  · exact comp_id ((a.post h e).on z).src
  · rw [D.η.arr_idT, a.base]

include a b
variable {a b} {e : w.Fits S c C}

namespace Has

theorem congr (h : a.Has b f) (eq : ∀ z, f z = g z) : a.Has b g :=
  funext eq ▸ h

theorem read_graph (h : a.Has b f) (z) : x.pack.Graph y.pack (x.read y f z) := by
  obtain ⟨p,hp,eq⟩ := h.witness.seen
  rwa [read, eq]

theorem read_eq (h : a.Has b f) (z z') : x.read y f z = x.read y f z' := by
  obtain ⟨_,_,eq⟩ := h.witness.seen
  rw [read, read, eq, eq]

theorem seen (h : a.Has b f) (z) : D.η.arr (x.see y f z) = x.read y f 1 := h.read_eq _ _

theorem comp (hg : b.Has e g) (hf : a.Has b f) : a.Has e (fun z => g z ⊚ f z) := by
  refine ⟨fun z => (hg.on z).comp (hf.on z),_,(hg.read_graph 1).comp (hf.read_graph 1), fun z => ?_⟩
  rw [← read, a.read_comp b e (hg.on z) (hf.on z), hg.read_eq z 1, hf.read_eq z 1]

theorem add (hf : a.Has b f) (hg : a.Has b g) : a.Has b (fun z => f z + g z) := by
  refine shows _ _ (fun z => ?_) ((hf.read_graph 1).add (hg.read_graph 1)) fun z => ?_
  · have := hf.on z; have := hg.on z; wt
  have hfz := hf.on z
  have hgz := hg.on z
  have f' := a.see_on b hfz
  have g' := a.see_on b hgz
  have ha := a.on z; have hb := b.on z
  refine ⟨x.see y f z + x.see y g z,by wt,?_,?_⟩
  · rwₒ [comp_add, add_comp, a.square b hfz, a.square b hgz]
  · rwₒ [D.η.arr_addT, hf.seen, hg.seen]

theorem pair (hf : a.Has b f) (hg : a.Has e g) :
    a.Has (b.plus e) (fun z => (f z).pair (g z)) := by
  refine shows _ _ (fun z => ?_) ((hf.read_graph 1).pair (hg.read_graph 1)) fun z => ?_
  · exact (hf.on z).pair (hg.on z)
  have hb := b.on z
  have he := e.on z
  have hfz := hf.on z
  have hgz := hg.on z
  have f' := a.see_on b hfz
  have g' := a.see_on e hgz
  refine ⟨_,f'.pair g',?_,?_⟩
  · dsimp [Lens.plus]
    rwₒ [plus_pair, pair_comp, a.square b hfz, a.square e hgz]
  · rwₒ [D.η.arr_pairT, hf.seen, hg.seen]

theorem copair (hf : a.Has e f) (hg : b.Has e g) :
    (a.plus b).Has e (fun z => (f z).copair (g z)) := by
  refine shows _ _ (fun z => ?_) ((hf.read_graph 1).copair (hg.read_graph 1)) fun z => ?_
  · exact (hf.on z).copair (hg.on z)
  have ha := a.on z
  have hb := b.on z
  have hfz := hf.on z
  have hgz := hg.on z
  have f' := a.see_on e hfz
  have g' := b.see_on e hgz
  refine ⟨_,f'.copair g',?_,?_⟩
  · dsimp [Lens.plus]
    rwₒ [comp_copair, copair_plus, a.square e hfz, b.square e hgz]
  · rwₒ [D.η.arr_copairT, hf.seen, hg.seen]

theorem mul {a' : w.Fits S d C} {b' : t.Fits S d E} (hf : a.Has b f) (hg : a'.Has b' g) :
    (a.mul a').Has (b.mul b') (fun z => f z * g z) := by
  refine shows _ _ (fun z => ?_) ((hf.read_graph 1).mul (hg.read_graph 1)) fun z => ?_
  · exact (hf.on z).mul (hg.on z)
  have ha := a.on z
  have hb := b.on z
  have ha' := a'.on z
  have hb' := b'.on z
  have hfz := hf.on z
  have hgz := hg.on z
  have f' := a.see_on b hfz
  have g' := a'.see_on b' hgz
  refine ⟨_,f'.mul g',?_,?_⟩
  · dsimp [Lens.mul]
    rwₒ [← comp_mul_comp, a.square b hfz, a'.square b' hgz, comp_mul_comp]
  · rw [D.η.arr_mulT, hf.seen, hg.seen]

end Has
end Fits
end Lens

end OAI.NumberTheory.BSD.RADCOM.Diag
