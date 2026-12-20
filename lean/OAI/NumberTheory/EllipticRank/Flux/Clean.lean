module
public import OAI.NumberTheory.EllipticRank.Flux.Charge

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Flux

open Gems FQ OAI.NumberTheory.RankCircuits NSA HX Growth
set_option synthInstance.maxSize 4096
attribute [local implicit_reducible] HX.Knobs.prod HX.Knobs.pi

variable {z : FQ.Input}

variable {m : Mill z} {X Y Z W : m.C.Obj}
variable {I : NSA.Obj.{0}} [z.G.Small I] {A B : I → m.C.Obj}

namespace Clean

variable {f : X ⟶ₕ Y}

theorem pair {g : X ⟶ₕ Z} (hf : Clean f) (hg : Clean g)
    (hx : Bare X) (hy : Bare Y) (hz : Bare Z) :
    Clean (f.pair g) := by
  let a := Spell.fst X (Y ×ₕ Z)
  let b := Spell.snd X (Y ×ₕ Z)
  have x := hx.prod (hy.prod hz)
  have h := hf.washed_graph.viaPre (a.pair ((Spell.fst Y Z).comp b)) x
  have k := hg.washed_graph.viaPre (a.pair ((Spell.snd Y Z).comp b)) x
  change Washed (f.pair g).graph
  convert h.inf k using 1
  ext; simp [HX.Obj.El.ext_iff]

theorem comp {g : Y ⟶ₕ Z} (hg : Clean g) (hf : Clean f)
    (hx : Bare X) (hz : Bare Z) : Clean (g.comp f) := by
  have hy : Bare Y := ⟨hg.zero_num,hf.zero_den⟩
  let p := Spell.fst X (Y ×ₕ Z)
  let q := Spell.snd X (Y ×ₕ Z)
  let r := (Spell.fst Y Z).comp q
  let s := (Spell.snd Y Z).comp q
  have x := hx.prod (hy.prod hz)
  have t := ((hf.washed_graph.viaPre (p.pair r) x).inf
    (hg.washed_graph.viaPre q x)).viaImage (p.pair s) (hx.prod hz)
  change Washed (g.comp f).graph
  convert t using 1
  ext
  simp [hx_mem,HX.Obj.El.exists_pair,HX.Obj.El.ext_iff,and_assoc]

theorem pi {g : ∀ i, X ⟶ₕ A i} (h : ∀ i, Clean (g i))
    (hx : Bare X) (ha : ∀ i, Bare (A i))
    (hA : Legal A := by legal) (hg : Legal g := by legal) :
    Clean (Hom.pi g) := by
  let p := Spell.fst X (Πₕ i, A i)
  let q := Spell.snd X (Πₕ i, A i)
  have k := (Washed.pi fun i => (h i).washed_graph).viaPre
    (Spell.pi (fun i => p.pair ((Spell.eval A i).comp q)))
    (hx.prod (Bare.pi ha))
  change Washed (Hom.pi g).graph
  convert k using 1
  ext
  simp (disch := licit) [hx_mem,HX.Obj.El.pi_ext_iff]

theorem block {g : ∀ i, A i ⟶ₕ B i} (h : ∀ i, Clean (g i))
    (ha : ∀ i, Bare (A i)) (hb : ∀ i, Bare (B i))
    (hA : Legal A := by legal) (hB : Legal B := by legal)
    (hg : Legal g := by legal) :
    Clean (Hom.block g) :=
  have x := Bare.pi ha
  pi (fun i => (h i).comp (.spell (.eval A i) x (ha i)) x (hb i)) x hb

theorem pow (hf : Clean f) (hx : Bare X) (hy : Bare Y) (I : NSA.Obj.{0}) [z.G.Small I] :
    Clean (f.pow I) :=
  block (fun _ => hf) (fun _ => hx) (fun _ => hy)

theorem add {g : X ⟶ₕ Y} (hf : Clean f) (hg : Clean g)
    (hx : Bare X) (hy : Bare Y) :
    Clean (f+g) :=
  have hp : Clean (Hom.plus Y) :=
    spell (Spell.ofDesc ((Descends.fst Y Y).add (Descends.snd Y Y))) (hy.prod hy) hy
  hp.comp (hf.pair hg hx hy hy) hx hy

theorem neg (hf : Clean f) (hx : Bare X) (hy : Bare Y) :
    Clean (-f) := by
  have t := hf.comp (Clean.spell (Spell.id X).neg hx hx) hx hy
  rwa [show f.comp (-(Hom.id X)) = -f by ext; simp] at t

theorem sub {g : X ⟶ₕ Y} (hf : Clean f) (hg : Clean g)
    (hx : Bare X) (hy : Bare Y) :
    Clean (f-g) := by
  rw [sub_eq_add_neg]
  exact hf.add (hg.neg hx hy) hx hy

theorem charge_image (h : Clean f) (hf : f.Injective) (U : X.Sub) :
    charge m (f.image U) = charge m U :=
  le_antisymm (h.charge_image_le U) (by
    have s := h.charge_preimage_le (f.image U)
    rwa [hf.preimage_image] at s)

theorem charge_preimage (h : Clean f) (hf : f.Surjective) (V : Y.Sub) :
    charge m (f.preimage V) = charge m V :=
  le_antisymm (h.charge_preimage_le V) (by
    have s := h.charge_image_le (f.preimage V)
    rwa [hf.image_preimage] at s)

theorem bare_src (h : Clean f) (hf : f.Injective) : Bare X := by
  have s := h.charge_image hf ⊥
  rw [Hom.image_bot,h.zero_den] at s
  exact ⟨h.zero_num,s.symm⟩

theorem bare_dst (h : Clean f) (hf : f.Surjective) : Bare Y := by
  have s := h.charge_preimage hf ⊤
  rw [Hom.preimage_top,h.zero_num] at s
  exact ⟨s.symm,h.zero_den⟩

theorem symm {e : X ≃ₕ Y} (h : Clean e.hom) : Clean e.symm.hom := by
  have k := h.washed_graph.viaPre ((Spell.snd Y X).pair (Spell.fst Y X))
    ((h.bare_dst e.surjective).prod (h.bare_src e.injective))
  change Washed e.symm.hom.graph
  convert k using 1
  ext; simp
  rw [←e.apply_inj,e.apply_symm_apply]
  exact eq_comm
