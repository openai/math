module

public import OAI.NumberTheory.BSD.Prob.Label.Joint
public import OAI.NumberTheory.BSD.Prob.Label.Stage
public import OAI.NumberTheory.BSD.Prob.Label.Embed

/-! Joint labels along embeddings and intertwiners. -/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter OAI.NumberTheory.HeckeWeil.AR
open scoped ENNReal Topology

namespace OAI.NumberTheory.BSD

variable {L M : Type*} [RankLat L] [RankLat M]
variable {α : Type*} [MeasurableSpace α]
variable {β : Type*} [MeasurableSpace β]
variable {ι : Type*} {A : ι → Type*} [∀ i, MeasurableSpace (A i)]

namespace Label

section
variable {f : L → M} {c : ℝ}
variable {x : Label L α} {y : Label L β} {z : Label L (α × β)}

lemma IsPair.label (h : z.IsPair x y) (hf : IsCutHom f) :
    (hf.label z).IsPair (hf.label x) (hf.label y) :=
  h.of_push (hf.spec z) (hf.spec x) (hf.spec y)

lemma IsPair.embed (h : z.IsPair x y) (hf : ShaFiniteness.Embed c f) :
    (z.embed hf).IsPair (x.embed hf) (y.embed hf) :=
  h.label hf.isCutHom

lemma Comm.label_pair [StandardBorelSpace α] [StandardBorelSpace β]
    (h : x.Comm y) (hf : IsCutHom f) :
    hf.label (x.pair y) = (hf.label x).pair (hf.label y) :=
  (h.isPair.label hf).eq_pair

lemma Comm.embed_pair [StandardBorelSpace α] [StandardBorelSpace β]
    (h : x.Comm y) (hf : ShaFiniteness.Embed c f) :
    (x.pair y).embed hf = (x.embed hf).pair (y.embed hf) :=
  (h.isPair.embed hf).eq_pair

variable {a : ∀ i, Label L (A i)} {w : Label L (∀ i, A i)}

lemma IsJoint.label (h : w.IsJoint a) (hf : IsCutHom f) :
    (hf.label w).IsJoint (fun i => hf.label (a i)) :=
  h.of_push (hf.spec w) (fun i => hf.spec (a i))

lemma IsJoint.embed (h : w.IsJoint a) (hf : ShaFiniteness.Embed c f) :
    (w.embed hf).IsJoint (fun i => (a i).embed hf) :=
  h.label hf.isCutHom

lemma Compatible.label_joint [∀ i, StandardBorelSpace (A i)]
    (h : Compatible a) (hf : IsCutHom f) :
    hf.label (joint a) = joint (fun i => hf.label (a i)) :=
  (h.isJoint.label hf).eq_joint

lemma Compatible.embed_joint [∀ i, StandardBorelSpace (A i)]
    (h : Compatible a) (hf : ShaFiniteness.Embed c f) :
    (joint a).embed hf = joint (fun i => (a i).embed hf) :=
  (h.isJoint.embed hf).eq_joint

end

open ShaFiniteness.Stage ShaFiniteness.Stage.Obj

variable {C : ShaFiniteness.Stage} [C.Full] {X Y : C.Obj} {f : X ⟶ₒ Y} {g : Y ⟶ₒ X}
variable {u d n : X.Cut}

section
variable {x : Label X.Cut α} {y : Label X.Cut β} {z : Label X.Cut (α × β)}
variable {x' : Label Y.Cut α} {y' : Label Y.Cut β} {z' : Label Y.Cut (α × β)}

namespace IsPair
variable (h : z.IsPair x y)
include h

lemma intertwines (h' : z'.IsPair x' y')
    (hx : x.Intertwines f x') (hy : y.Intertwines f y') : z.Intertwines f z' := by
  rw [intertwines_iff_rel] at *
  exact h.rel h' (Cell.closed_intertwines f) hx hy

lemma viaMono (hg : Function.Injective g)
    (hx : x.Preserves g.range) (hy : y.Preserves g.range) :
    (z.viaMono g hg).IsPair (x.viaMono g hg) (y.viaMono g hg) :=
  h.of_push (((h.preserves hx hy).viaMono hg).push_mono hg)
    ((hx.viaMono hg).push_mono hg)
    ((hy.viaMono hg).push_mono hg)

lemma viaEpi (hf : Function.Surjective f)
    (hx : x.Preserves f.ker) (hy : y.Preserves f.ker) :
    (z.viaEpi f hf).IsPair (x.viaEpi f hf) (y.viaEpi f hf) :=
  h.of_push (((h.preserves hx hy).viaEpi hf).push_epi hf)
    ((hx.viaEpi hf).push_epi hf)
    ((hy.viaEpi hf).push_epi hf)

lemma sub (hx : x.Preserves u) (hy : y.Preserves u) :
    (z.sub u).IsPair (x.sub u) (y.sub u) :=
  h.of_push (h.preserves hx hy).sub hx.sub hy.sub

lemma quot (hx : x.Preserves u) (hy : y.Preserves u) :
    (z.quot u).IsPair (x.quot u) (y.quot u) :=
  h.of_push (h.preserves hx hy).quot hx.quot hy.quot

lemma interval (hxd : x.Preserves d) (hyd : y.Preserves d)
    (hxn : x.Preserves n) (hyn : y.Preserves n) :
    (z.interval d n).IsPair (x.interval d n) (y.interval d n) :=
  h.of_push ((h.preserves hxd hyd).interval (h.preserves hxn hyn))
    (hxd.interval hxn)
    (hyd.interval hyn)

end IsPair

namespace Comm
variable [StandardBorelSpace α] [StandardBorelSpace β] (h : x.Comm y)
include h

lemma intertwines_pair (h' : x'.Comm y')
    (hx : x.Intertwines f x') (hy : y.Intertwines f y') :
    (x.pair y).Intertwines f (x'.pair y') :=
  h.isPair.intertwines h'.isPair hx hy

lemma viaMono_pair (hg : Function.Injective g)
    (hx : x.Preserves g.range) (hy : y.Preserves g.range) :
    (x.pair y).viaMono g hg = (x.viaMono g hg).pair (y.viaMono g hg) :=
  (h.isPair.viaMono hg hx hy).eq_pair

lemma viaEpi_pair (hf : Function.Surjective f)
    (hx : x.Preserves f.ker) (hy : y.Preserves f.ker) :
    (x.pair y).viaEpi f hf = (x.viaEpi f hf).pair (y.viaEpi f hf) :=
  (h.isPair.viaEpi hf hx hy).eq_pair

lemma sub_pair (hx : x.Preserves u) (hy : y.Preserves u) :
    (x.pair y).sub u = (x.sub u).pair (y.sub u) :=
  (h.isPair.sub hx hy).eq_pair

lemma quot_pair (hx : x.Preserves u) (hy : y.Preserves u) :
    (x.pair y).quot u = (x.quot u).pair (y.quot u) :=
  (h.isPair.quot hx hy).eq_pair

lemma interval_pair (hxd : x.Preserves d) (hyd : y.Preserves d)
    (hxn : x.Preserves n) (hyn : y.Preserves n) :
    (x.pair y).interval d n = (x.interval d n).pair (y.interval d n) :=
  (h.isPair.interval hxd hyd hxn hyn).eq_pair

end Comm
end

section
variable {x : ∀ i, Label X.Cut (A i)} {z : Label X.Cut (∀ i, A i)}
variable {x' : ∀ i, Label Y.Cut (A i)} {z' : Label Y.Cut (∀ i, A i)}

namespace IsJoint
variable (h : z.IsJoint x)
include h

lemma intertwines (h' : z'.IsJoint x')
    (hx : ∀ i, (x i).Intertwines f (x' i)) : z.Intertwines f z' :=
  intertwines_iff_rel.mpr
    (h.rel h' (Cell.closed_intertwines f) (fun i => intertwines_iff_rel.mp (hx i)))

lemma viaMono (hg : Function.Injective g)
    (hx : ∀ i, (x i).Preserves g.range) :
    (z.viaMono g hg).IsJoint (fun i => (x i).viaMono g hg) :=
  h.of_push (((h.preserves hx).viaMono hg).push_mono hg)
    (fun i => ((hx i).viaMono hg).push_mono hg)

lemma viaEpi (hf : Function.Surjective f)
    (hx : ∀ i, (x i).Preserves f.ker) :
    (z.viaEpi f hf).IsJoint (fun i => (x i).viaEpi f hf) :=
  h.of_push (((h.preserves hx).viaEpi hf).push_epi hf)
    (fun i => ((hx i).viaEpi hf).push_epi hf)

lemma sub (hx : ∀ i, (x i).Preserves u) :
    (z.sub u).IsJoint (fun i => (x i).sub u) :=
  h.of_push (h.preserves hx).sub (fun i => (hx i).sub)

lemma quot (hx : ∀ i, (x i).Preserves u) :
    (z.quot u).IsJoint (fun i => (x i).quot u) :=
  h.of_push (h.preserves hx).quot (fun i => (hx i).quot)

lemma interval (hd : ∀ i, (x i).Preserves d)
    (hn : ∀ i, (x i).Preserves n) :
    (z.interval d n).IsJoint (fun i => (x i).interval d n) :=
  h.of_push ((h.preserves hd).interval (h.preserves hn))
    (fun i => (hd i).interval (hn i))

end IsJoint

namespace Compatible
variable [∀ i, StandardBorelSpace (A i)] (h : Compatible x)
include h

lemma intertwines_joint (h' : Compatible x')
    (hx : ∀ i, (x i).Intertwines f (x' i)) :
    (joint x).Intertwines f (joint x') :=
  h.isJoint.intertwines h'.isJoint hx

lemma viaMono_joint (hg : Function.Injective g)
    (hx : ∀ i, (x i).Preserves g.range) :
    (joint x).viaMono g hg = joint (fun i => (x i).viaMono g hg) :=
  (h.isJoint.viaMono hg hx).eq_joint

lemma viaEpi_joint (hf : Function.Surjective f)
    (hx : ∀ i, (x i).Preserves f.ker) :
    (joint x).viaEpi f hf = joint (fun i => (x i).viaEpi f hf) :=
  (h.isJoint.viaEpi hf hx).eq_joint

lemma sub_joint (hx : ∀ i, (x i).Preserves u) :
    (joint x).sub u = joint (fun i => (x i).sub u) :=
  (h.isJoint.sub hx).eq_joint

lemma quot_joint (hx : ∀ i, (x i).Preserves u) :
    (joint x).quot u = joint (fun i => (x i).quot u) :=
  (h.isJoint.quot hx).eq_joint

lemma interval_joint (hd : ∀ i, (x i).Preserves d)
    (hn : ∀ i, (x i).Preserves n) :
    (joint x).interval d n = joint (fun i => (x i).interval d n) :=
  (h.isJoint.interval hd hn).eq_joint

end Compatible
end

end Label

end OAI.NumberTheory.BSD
