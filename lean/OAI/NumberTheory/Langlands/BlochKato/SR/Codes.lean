module

public import OAI.NumberTheory.Langlands.BlochKato.SR.Screen.Palette

/-!
# Ribbons for the pricing menu
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.BlochKato.SR

open Cal EN Lab Filter _root_.MeasureTheory
open scoped Topology

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K]
  {n m : ℕ} {B : Movie K n m} {S : Roll K} {T : Screen B S} {a : T.R}

namespace Screen.Ribbon

variable {i : T.I} {Y Z X : ALab finiteKit} (p : T.Ribbon i Y Z)

def pre (π : X →+ Y) : T.Ribbon i X Z where
  read g := (p.read g).comp π

theorem pre_tone (π : X →+ Y) (g) :
    (p.pre π).tone g = Tone.pull π (p.tone g) := rfl

variable {p}

theorem Full.pre (h : p.Full) (π : X →+ Y) (hp : Function.Surjective π) :
    (p.pre π).Full := fun g => (h g).comp hp

theorem Code.pre {v N} (h : p.Code v N) (π : X →+ Y) :
    (p.pre π).Code v N :=
  h.map (combine (fun f : Y →+ Z => f.comp π) (fun _ _ => rfl))


variable {ι : Type} [Finite ι] (q : ι → T.Ribbon i Y Z)

def layer : T.Ribbon i Y (.ofFinite (ι → Z)) where
  read g := AddMonoidHom.pi (fun j => (q j).read g)

theorem layer_code {v N} (h : ∀ j, (q j).Code v N) :
    (layer q).Code v N :=
  (Reel.Encoder.Realizes.pi h).map (combine AddMonoidHom.pi (fun _ _ => rfl))

end Screen.Ribbon

theorem MaskedTerm.code {o v i φ}
    (h : MaskedTerm T o v i φ) :
    ∃ p : T.Ribbon i (T.Y i) (T.tile i), p.Code v T.top ∧ ∀ g y, φ g y = p.read g y := by
  obtain ⟨e,he,c,b,h⟩ := h
  obtain ⟨p,hp,f⟩ := T.dye (i := i) v he o b (AddMonoidHom.id (T.Y i)) 0 0 c
  exact ⟨p,hp, fun g y => by rw [f,h]; simp [Screen.note]⟩

namespace Brush

variable {t : Brush T (T.reg · a)} {u : Brush T (T.plus · a)} {o v : Bool} {M : ℝ}

theorem Probe.code (h : u.Probe o v) (i) :
    ∃ p : T.Ribbon i (T.Y i) (T.tile i), p.Code v T.top ∧ ∀ g,
      u i g = Tone.single (A := (T.plus i a).lab) (fun x => p.read g x.1.1 + x.2) 1 := by
  obtain ⟨φ,t,r⟩ := h i
  obtain ⟨p,hp,f⟩ := t.code
  refine ⟨p,hp,fun g => ?_⟩
  rw [r]
  congr 1
  funext x
  rw [f, add_comm]

open Screen.Ribbon in
theorem Masked.code (h : t.Masked o v M) (i) :
    ∃ (ι : Type) (_ : Fintype ι) (p : T.Ribbon i (T.Y i) (T.stack i ι))
      (ν : (T.wire i a.ι) →+ T.stack i ι),
      M = Fintype.card ι ∧ p.Code v T.top ∧ Function.Surjective ν ∧
        t i = (p.shade ν).tone := by
  obtain ⟨ι,inst,rfl,h⟩ := h
  obtain ⟨ν,φ,onto,add,t,r⟩ := h i
  choose p hp f using fun j => (t j).code
  refine ⟨ι,inst,layer p,combine ν add,rfl,layer_code p hp,onto,?_⟩
  funext g
  rw [r, Screen.Ribbon.tone]
  change Tone.single (A := (T.reg i a).lab) _ _ = Tone.single (A := (T.reg i a).lab) (fun x j => (p j).read g x.1 + ν x.2 j) 1
  congr 1
  funext x j
  rw [f, add_comm]

theorem Bare.code (h : t.Bare o) (i) :
    ∃ p : T.Ribbon i (T.reg i a) (T.tile i),
      p.Code true B.d ∧ p.Full ∧ t i = p.tone := by
  obtain ⟨c,d,hc,hd,e⟩ := h i
  let y : (T.reg i a) →+ T.Y i := AddMonoidHom.fst _ _
  let a' : (T.reg i a) →+ T.Block i := (combine c hc).comp (AddMonoidHom.snd _ _)
  let b' : (T.reg i a) →+ T.Block i := (combine d hd).comp (AddMonoidHom.snd _ _)
  obtain ⟨p,hp,f,r⟩ := Screen.upper_dye o false y a' b'
    (fun z => ⟨(z,0),rfl,map_zero (combine c hc), map_zero (combine d hd)⟩)
  exact ⟨p,hp,f,funext fun g => (e g).trans (r g).symm⟩

theorem Launch.code (h : u.Launch o) (i) :
    ∃ p : T.Ribbon i (T.plus i a) (T.tile i),
      p.Code true B.d ∧ p.Full ∧ u i = p.tone := by
  obtain ⟨d,hd,e⟩ := h i
  let y : (T.plus i a) →+ T.Y i := combine (fun x => x.1.1) fun _ _ => rfl
  let c : (T.plus i a) →+ T.Block i :=
    combine (fun x => d x.1.2 + x.2) fun x x' => by
      change d (x.1.2+x'.1.2) + (x.2+x'.2) = _
      rw [hd, add_add_add_comm]
  have sec (z) : ∃ x, y x = z ∧ c x = 0 ∧ (0 : (T.plus i a) →+ T.Block i) x = 0 := by
    refine ⟨((z,0),0),rfl,?_,rfl⟩
    change (combine d hd) 0 + 0 = 0
    rw [map_zero, add_zero]
  obtain ⟨p,hp,f,r⟩ := Screen.upper_dye o true y c 0 sec
  refine ⟨p,hp,f,funext fun g => ?_⟩
  rw [e,r]
  congr 1
  funext x
  rw [add_assoc, AddMonoidHom.zero_apply,Matrix.mulVec_zero,add_zero]
  rfl

end Brush
end OAI.NumberTheory.Langlands.BlochKato.SR
