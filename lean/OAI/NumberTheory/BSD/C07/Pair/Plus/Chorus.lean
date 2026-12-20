module

public import OAI.NumberTheory.BSD.C07.Pair.Plus.AxisStep
public import OAI.NumberTheory.BSD.C06.Lex.Width
public import OAI.NumberTheory.BSD.AG.Marks.Defs
import OAI.NumberTheory.BSD.Cat.Compose

public section
noncomputable section

open OAI.NumberTheory.ShaFiniteness OAI.NumberTheory.ShaFiniteness.Stage OAI.NumberTheory.ShaFiniteness.Stage.Obj
open OAI.NumberTheory.RankCircuits.EC (Geo)

namespace OAI.NumberTheory.BSD

variable {C : Stage} {J : Scope} {E : Geo}

namespace C07

/-- Actions of one-axis sections. The scope is implicit in X. -/
@[ext]
structure Chorus (X : (J → ℚ) → C.Obj) where
  op (i : J) (a b : J → ℚ) : MarkVal → (X a ⟶ₒ X b)

namespace Chorus

variable {X Y : (J → ℚ) → C.Obj}

attribute [-instance] IntermediateField.instSMulSubtypeMem IntermediateField.instModuleSubtypeMem

@[expose] def Pencil (v : Chorus X) (i : J) (s t : MarkVal) (a b c : J → ℚ) : Prop :=
  ((v.op i a b s).prod (v.op i a b t)).Short ((- v.op i b c t).desc (v.op i b c s))

structure Valid (v : Chorus X) (E : Geo) (K : C.Scalars Kalg) (p : Set (J → ℚ)) : Prop where
  div : AllDiv J
  nonempty : p.Nonempty
  upper : IsUpperSet p
  one (i : J) {a} (ha : a ∈ p) : v.op i a a 1 = (X a).id
  add {i : J} {a b} (ha : a ∈ p) (hb : b ∈ p)
    (hab : AxisStep i a b) {s t}
    (hs : s ∈ marks E (i.val.w (b i-a i))) (ht : t ∈ marks E (i.val.w (b i-a i))) :
    v.op i a b (s+t) = v.op i a b s + v.op i a b t
  smul {i : J} {a b} (ha : a ∈ p) (hb : b ∈ p)
    (hab : AxisStep i a b) (r : Kalg) {s}
    (hs : s ∈ marks E (i.val.w (b i-a i))) :
    v.op i a b (r • s) = K.act r (v.op i a b s)
  mul {i : J} {a b c} (ha : a ∈ p) (hb : b ∈ p) (hc : c ∈ p)
    (hab : AxisStep i a b) (hbc : AxisStep i b c) {s t}
    (ht : t ∈ marks E (i.val.w (c i-b i))) (hs : s ∈ marks E (i.val.w (b i-a i))) :
    v.op i a c (t*s) = v.op i b c t ∘ₒ v.op i a b s
  basic {i : J} {a b c} (ha : a ∈ p) (hb : b ∈ p) (hc : c ∈ p)
    (hab : AxisStep i a b) (hbc : AxisStep i b c)
    (hb' : b i = a i + 2) (hc' : c i = b i + 2) :
    v.Pencil i (markZ E i ^ 2) (markX E i) a b c
  comm {i j : J} (hne : i ≠ j)
    {a b c d} (ha : a ∈ p) (hb : b ∈ p) (hc : c ∈ p) (hd : d ∈ p)
    (hab : AxisStep i a b) (hac : AxisStep j a c)
    (hbd : AxisStep j b d) (hcd : AxisStep i c d) {s t}
    (hs : s ∈ marks E (i.val.w (b i-a i))) (ht : t ∈ marks E (j.val.w (c j-a j))) :
    v.op i c d s ∘ₒ v.op j a c t = v.op j b d t ∘ₒ v.op i a b s

@[expose] def Intertwines (v : Chorus X) (w : Chorus Y) (E : Geo) (p : Set (J → ℚ))
    (f : ∀ d, X d ⟶ₒ Y d) : Prop :=
  ∀ ⦃i : J⦄ ⦃a b⦄, a ∈ p → b ∈ p → AxisStep i a b →
    ∀ ⦃s⦄, s ∈ marks E (i.val.w (b i-a i)) →
    f b ∘ₒ v.op i a b s = w.op i a b s ∘ₒ f a

variable {p p' : Set (J → ℚ)} {K : C.Scalars Kalg} {v : Chorus X}

theorem Valid.mono (hv : v.Valid E K p) (ne : p'.Nonempty) (up : IsUpperSet p') (h : p' ⊆ p) :
    v.Valid E K p' where
  div := hv.div
  nonempty := ne
  upper := up
  one i _ ha := hv.one i (h ha)
  add ha hb := hv.add (h ha) (h hb)
  smul ha hb := hv.smul (h ha) (h hb)
  mul ha hb hc := hv.mul (h ha) (h hb) (h hc)
  basic ha hb hc := hv.basic (h ha) (h hb) (h hc)
  comm hne _ _ _ _ ha hb hc hd := hv.comm hne (h ha) (h hb) (h hc) (h hd)

theorem Valid.zero (hv : v.Valid E K p) {i : J} {a b}
    (ha : a ∈ p) (hb : b ∈ p) (hab : AxisStep i a b) :
    v.op i a b 0 = 0 :=
  left_eq_add.mp (by
    simpa only [add_zero] using hv.add ha hb hab (Submodule.zero_mem _) (Submodule.zero_mem _))

namespace Intertwines

variable {Z : (J → ℚ) → C.Obj} {w : Chorus Y} {z : Chorus Z}
variable {f : ∀ d, X d ⟶ₒ Y d} {g : ∀ d, Y d ⟶ₒ Z d}

theorem refl : v.Intertwines v E p (fun d => (X d).id) :=
  fun _ _ _ _ _ _ _ _ => rfl

theorem mono (hf : v.Intertwines w E p f) (h : p' ⊆ p) :
    v.Intertwines w E p' f :=
  fun _ _ _ ha hb => hf (h ha) (h hb)

theorem comp (hg : w.Intertwines z E p g) (hf : v.Intertwines w E p f) :
    v.Intertwines z E p (fun d => g d ∘ₒ f d) := by
  intro i a b ha hb hab s hs
  rw [Hom.assoc, hf ha hb hab hs, ← Hom.assoc, hg ha hb hab hs, Hom.assoc]

theorem congr (hf : v.Intertwines w E p f)
    {f'} (h : ∀ d ∈ p, f d = f' d) :
    v.Intertwines w E p f' := by
  intro i a b ha hb hab s hs
  rw [← h a ha, ← h b hb]
  exact hf ha hb hab hs

end Intertwines
end Chorus
end C07

namespace LexMod

@[expose]
def chorus (F : LexMod (widthChart E J) C) :
    C07.Chorus (fun d : J → ℚ => F.eval (diagW d)) where
  op _ _ _ := F.act _ _

theorem Hom.intertwines_chorus {F G : LexMod (widthChart E J) C} (f : F.Hom G)
    {p : Set (J → ℚ)} :
    F.chorus.Intertwines G.chorus E p (fun d => f.eval (diagW d)) :=
  fun _ _ _ _ _ _ _ _ => f.naturality_act ..

end LexMod

namespace C07

namespace Chorus

variable {X : (J → ℚ) → C.Obj}
variable (v : Chorus X) (E : Geo) (K : C.Scalars Kalg) (p : Set (J → ℚ))

structure Score (F : LexMod (widthChart E J) C)
    (f : ∀ d, F.eval (diagW d) ⟶ₒ X d) : Prop where
  linear : F.IsLinear K
  good {d} (hd : d ∈ p) : F.Good (diagW d)
  inter : F.chorus.Intertwines v E p f
  bij {d} (hd : d ∈ p) : Function.Bijective (f d)

def build : LexMod (widthChart E J) C :=
  Classical.epsilon (fun F => ∃ f, v.Score E K p F f)

def buildMap : ∀ d, (v.build E K p).eval (diagW d) ⟶ₒ X d :=
  Classical.epsilon (v.Score E K p (v.build E K p))

variable {v E K p}

theorem build_spec (h : ∃ F f, v.Score E K p F f) :
    v.Score E K p (v.build E K p) (v.buildMap E K p) :=
  Classical.epsilon_spec (Classical.epsilon_spec h)

/-- Detection of morphisms on the specified tail. -/
structure Detector (p : Set (J → ℚ)) : Prop where
  lift {C : Stage} {E : Geo} {F G : LexMod (widthChart E J) C}
    (hk : J = ∅ → ∃ K : C.Scalars Kalg, F.IsLinear K ∧ G.IsLinear K)
    {f : ∀ d, F.eval (diagW d) ⟶ₒ G.eval (diagW d)}
    (h : F.chorus.Intertwines G.chorus E p f) :
    ∃ t : F.Hom G, ∀ d ∈ p, t.eval (diagW d) = f d
  ext {C : Stage} {E : Geo} {F G : LexMod (widthChart E J) C}
    {t t' : F.Hom G}
    (h : ∀ d ∈ p, t.eval (diagW d) = t'.eval (diagW d)) :
    t = t'
  iso {C : Stage} {E : Geo} {F G : LexMod (widthChart E J) C}
    (hk : J = ∅ → ∃ K : C.Scalars Kalg, F.IsLinear K ∧ G.IsLinear K)
    {f : ∀ d, F.eval (diagW d) ⟶ₒ G.eval (diagW d)}
    (h : F.chorus.Intertwines G.chorus E p f)
    (hf : ∀ d ∈ p, Function.Bijective (f d)) :
    ∃ t : F.Iso G, ∀ d ∈ p, t.hom.eval (diagW d) = f d

end Chorus

class ChorusAPI : Prop where
  valid {J : Scope} {C : Stage} {E : Geo}
      {F : LexMod (widthChart E J) C} {K : C.Scalars Kalg} (h : F.IsLinear K)
      (hd : AllDiv J) {p : Set (J → ℚ)} (hn : p.Nonempty) (hu : IsUpperSet p)
      (hg : ∀ d ∈ p, F.Good (diagW d)) :
    F.chorus.Valid E K p
  build {J : Scope} {C : Stage} {E : Geo} {X : (J → ℚ) → C.Obj}
      {v : Chorus X} {K : C.Scalars Kalg} {p : Set (J → ℚ)}
      (hv : v.Valid E K p) :
    v.Score E K p (v.build E K p) (v.buildMap E K p)
  detector {J : Scope} (hd : AllDiv J) {p : Set (J → ℚ)} (hn : p.Nonempty)
      (hu : IsUpperSet p) :
    Chorus.Detector p

alias _root_.OAI.NumberTheory.BSD.LexMod.IsLinear.valid_chorus := ChorusAPI.valid
alias Chorus.Valid.score := ChorusAPI.build
alias Chorus.detector := ChorusAPI.detector

namespace Chorus

variable {K : C.Scalars Kalg}
variable {X : (J → ℚ) → C.Obj} {v : Chorus X} {p : Set (J → ℚ)}
variable [ChorusAPI] (hv : v.Valid E K p)

include hv

theorem Valid.build_linear : (v.build E K p).IsLinear K :=
  (hv.score).linear

theorem Valid.build_good {d} (hd : d ∈ p) :
    (v.build E K p).Good (diagW d) :=
  (hv.score).good hd

@[expose] def Valid.buildIso {d} (hd : d ∈ p) :
    (v.build E K p).eval (diagW d) ≅ₒ X d :=
  ⟨_, (hv.score).bij hd⟩

theorem Valid.buildIso_hom {d} (hd : d ∈ p) :
    (hv.buildIso hd).hom = v.buildMap E K p d :=
  rfl

theorem Valid.detector : Detector p :=
  Chorus.detector hv.div hv.nonempty hv.upper

end Chorus
end C07
end OAI.NumberTheory.BSD
