module
public import OAI.NumberTheory.RankCircuits.HX.DimPi
public import OAI.NumberTheory.EllipticRank.HX.Splice
public import OAI.NumberTheory.EllipticRank.Flux.Fold

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Flux

open Gems FQ OAI.NumberTheory.RankCircuits NSA HX Growth
set_option synthInstance.maxSize 4096
attribute [local implicit_reducible] HX.Knobs.prod HX.Knobs.pi

variable {z : FQ.Input}

open HX.Obj
variable {m : Mill z} {α : Type*} {X Y : m.C.Obj} {r : Pool z}
variable {T : NSA.Obj.{0}}

/-- A layout offers a distance if supplied (up to additive constants)
 by a legal family of PP noises. -/
def Offer (r : Pool z) (a : Mold m α) (s : T → α → z.G.R) :=
  ∃ (N : T → a.carrier.Sub) (d : ∀ t, Shade r (N t)) (c : T → z.G.R),
    Legal N ∧ Legal d ∧ Legal c ∧
    ∀ t x, (a.cut x).travel (N t) = s t x + c t

namespace Offer
variable {a b : Mold m α} {s u : T → α → z.G.R}

theorem prod (h : Offer r a s) (k : Offer r b u) :
    Offer r (a.prod b) (fun t x => s t x + u t x) := by
  obtain ⟨M,e,p,hM,he,hp,h⟩ := h
  obtain ⟨N,d,c,hN,hd,hc,k⟩ := k
  refine ⟨fun t => (M t).prod (N t),fun t => Shade.prod (e t) (d t),
    fun t => p t + c t, by legal, by legal, by legal, fun t x => ?_⟩
  simp only [Mold.prod, Sub.travel_prod,h,k]; ring

theorem via (h : Offer r b s) (f : a.Folds b) (cv : Canvas r a.carrier) : Offer r a s := by
  obtain ⟨N,d,c,hN,hd,hc,k⟩ := h
  obtain ⟨f,w,⟨p⟩,e⟩ := f
  refine ⟨fun t => f.preimage (N t),fun t => (d t).preimage p cv.1,c,
    by legal, by legal, hc, fun t x => ?_⟩
  rw [←e,w.travel_preimage,k]

theorem const {N : b.carrier.Sub} {s : α → z.G.R}
    (d : Shade r N) (c : z.G.R) (e : ∀ x, (b.cut x).travel N = s x + c) :
    Offer r b (fun _ : T => s) :=
  ⟨fun _ => N,fun _ => d,fun _ => c,by legal,by legal,by legal,fun _ => e⟩

end Offer

theorem travel_graph (f : X ⟶ₕ Y) (U : X.Sub) (V : Y.Sub) :
    (U.prod V).travel f.graph =
      U.dim + V.dim - 2 * (U ⊓ f.preimage V).dim + X.dim := by
  let g := (Hom.id X).pair f
  have inj : g.Injective := by
    rw [Hom.injective_iff]
    intro x e
    simpa [g] using congrArg El.fst e
  have e : g.image (U ⊓ f.preimage V) = U.prod V ⊓ f.graph := by
    ext
    simp [g,hx_mem,El.ext_iff,and_assoc]
    exact fun _ e => by rw [e]

  rw [Sub.travel_inf, ←e, Sub.dim_prod, Hom.dim_graph, inj.dim_image]
  ring

theorem travel_graph_epi {f : X ⟶ₕ Y} (h : f.Surjective) (U : X.Sub) (V : Y.Sub) :
    (U.prod V).travel f.graph = U.travel (f.preimage V) + Y.dim := by
  have s := f.splice_dim ⊤ V
  rw [top_inf_eq, ← Hom.range,h.range,top_sup_eq,Sub.dim_top,Sub.dim_top] at s
  rw [travel_graph,Sub.travel_inf]
  linarith

theorem travel_graph_guard (f : X ⟶ₕ X) (U : X.Sub) :
    (U.prod U).travel f.graph = 2 * spill f U + X.dim := by
  rw [travel_graph,spill, Hom.leak_image,Sub.leak]; ring

variable {I : NSA.Obj.{0}} [z.G.Small I] {A B : I → m.C.Obj}

theorem travel_pi (u v : ∀ i, (A i).Sub) (hA : Legal A := by legal)
    (hu : Legal u := by legal) (hv : Legal v := by legal) :
    (Sub.pi u).travel (Sub.pi v) = Scale.sum fun i => (u i).travel (v i) := by
  unfold Sub.travel
  rw [Scale.sum_add (by legal) (by legal),Sub.leak_pi u v,Sub.leak_pi v u]

theorem travel_pow (U V : X.Sub) :
    (U.pow I).travel (V.pow I) = z.G.res (hcard I) * U.travel V := by
  rw [travel_pi (fun _ => U) (fun _ => V),Scale.sum_const]

theorem spill_block (f : ∀ i, A i ⟶ₕ A i) (u : ∀ i, (A i).Sub)
    (hA : Legal A := by legal) (hf : Legal f := by legal) (hu : Legal u := by legal) :
    spill (Hom.block f) (Sub.pi u) = Scale.sum fun i => spill (f i) (u i) := by
  unfold spill
  rw [Hom.image_block_pi hA hA hf hu]
  exact Sub.leak_pi _ _

def Shade.block {f : ∀ i, A i ⟶ₕ B i}
    (d : ∀ i, Shade r (f i).graph)
    (cv : Canvas r ((Πₕ i, A i) ×ₕ (Πₕ i, B i)))
    (hA : Legal A := by legal) (hB : Legal B := by legal)
    (hf : Legal f := by legal) (hd : Legal d := by legal) :
    Shade r (Hom.block f).graph :=
  ((Shade.pi d).preimage
    (.pi fun i => ((Spell.eval A i).comp (.fst ..)).pair
      ((Spell.eval B i).comp (.snd ..))) cv.1).move (by
        ext; simp (disch := licit) [El.pi_ext_iff])

theorem Mold.Folds.flip (a b : Mold m α) : (a.prod b).Folds (b.prod a) := by
  refine ⟨_, ?_,⟨(Spell.snd ..).pair (.fst ..)⟩,?_⟩
  · intro _ z; exact ⟨z.snd.pair z.fst,by simp⟩
  intro x; ext; simp [Mold.prod]; exact and_comm
