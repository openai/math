module

public import OAI.AlgebraicGeometry.Langlands.Betti.SmoothMV.VAPI
import OAI.AlgebraicGeometry.Langlands.Betti.Boom
import OAI.AlgebraicGeometry.Langlands.Betti.Tiny
import OAI.AlgebraicGeometry.Langlands.Betti.Sail
import OAI.AlgebraicGeometry.Langlands.Betti.LinPort.Pair.Quay

/-! Künneth on compact spaces. -/

noncomputable section
namespace OAI.AlgebraicGeometry.Langlands.Betti.Boom

open Form Function EtaleTheory TopologicalSpace

variable {X Y Z : Type} [TopologicalSpace X] [PlotSpace X] [TopologicalSpace Y] [PlotSpace Y]
  [TopologicalSpace Z] [PlotSpace Z]

section
variable {f : Z → X} {g : Z → Y} (hf : Holo f) (hg : Holo g)

def pair (hf : Holo f) (hg : Holo g) : (cx X).Pair (cx Y) (cx Z) where
  p := (pairCx Z).p.pre (pullCx hf).f (pullCx hg).f
  left r _ _ _ _ x y := val_injective (by
    change r • (pull hf (val x) * pull hg (val y)) = pull hf (r • val x) * _
    rw [map_smul,smul_mul_assoc]
    rfl)
  right r _ _ _ _ x y := val_injective (by
    change r • (pull hf (val x) * pull hg (val y)) = _ * pull hg (r • val y)
    rw [map_smul,mul_smul_comm]
    rfl)

lemma pairH : (pair hf hg).H = GAlg.cross (pullH hf) (pullH hg) := by
  have e : (pair hf hg).p.Comm (pairCx Z).p (pullCx hf).f (pullCx hg).f (cx Z).cx.id :=
    fun _ _ _ _ _ _ => rfl
  funext n i j w
  refine LinearMap.ext fun x => LinearMap.ext fun y => ?_
  have := e.H w x y
  rw [Cx.Hom.id_H] at this
  exact this
end

variable (Y)

abbrev patch (U : Opens X) := pre (continuous_fst (Y:=Y)) U

def α (U : Opens X) : patch Y U → U := via _ U
def β (U : Opens X) (y : patch Y U) : Y := y.val.snd

lemma ha (U) : Holo (α (X:=X) Y U) := holoVia holo_fst U
lemma hb (U) : Holo (β (X:=X) Y U) := holo_snd.comp holo_val

variable (X)

def chord : (root X).Pair (lin (continuous_fst (Y:=Y))) (cx Y) where
  app U := pair (ha Y U) (hb Y U)
  nat {U V} h _ _ _ _ x y := val_injective (by
    have i := le (continuous_fst (Y:=Y)) h
    change pull (holo i) (pull (ha Y U) (val x) * pull (hb Y U) (val y)) =
      pull (ha Y V) (pull (holo h) (val x)) * pull (hb Y V) (val y)
    rw [map_mul, ← pull_comp, ← pull_comp, ← pull_comp]
    rfl)

lemma chordH (U) : ((chord X Y).app U).H = GAlg.cross (pullH (ha Y U)) (pullH (hb Y U)) :=
  pairH _ _

variable {X}

lemma piece (U : Opens X) (x : U) (p : Flight (fun _ : U => x) id) :
    GMod.Kunneth (((chord X Y).app U).H) := by
  rw [chordH]
  refine Sail.plank _ _ p.tiny fun n => ?_
  have k := (ha Y U).prodMk (hb Y U)
  have t : Holo (fun z : U × Y => (⟨(z.1,z.2),z.1.property⟩ : patch Y U)) :=
    holo_subtype_iff.mpr ((holo_val.comp holo_fst).prodMk holo_snd)
  have q := Flight.two_iso k t (fun _ => rfl) (fun _ => rfl) n
  suffices ⇑(pullH (hb Y U) n) = (pullH k n) ∘ (pullH holo_snd n) by
    rw [this]; exact q.comp (p.snd_iso n)
  exact funext (pullH_comp holo_snd k)

variable {Y} [Nice X] [Nice Y] [CompactSpace X]

lemma top : GMod.Kunneth (GAlg.cross (pullH (ha Y (⊤ : Opens X))) (pullH (hb Y ⊤))) := by
  have h := (chord X Y).compact (good continuous_id) (good continuous_fst)
  rw [chordH] at h
  apply h
  intro U x hx
  obtain ⟨V,v,l,⟨p⟩⟩ := Flight.basis hx
  exact ⟨V,l,v,piece Y V _ p⟩

public lemma kunneth {f : Z → X} {g : Z → Y} {h : X × Y → Z}
    (hf : Holo f) (hg : Holo g) (hh : Holo h)
    (l : LeftInverse h (fun z => (f z, g z)))
    (r : RightInverse h (fun z => (f z, g z))) :
    GMod.Kunneth (GAlg.cross (pullH hf) (pullH hg)) := by
  let U : Opens X := ⊤
  have a : Holo (fun x : X => (⟨x,trivial⟩ : U)) := holo_subtype_iff.mpr holo_id
  have b : Holo (fun z => (⟨(f z,g z),trivial⟩ : patch Y U)) :=
    holo_subtype_iff.mpr (hf.prodMk hg)
  refine Sail.carry top (pullH a) (fun _ => LinearMap.id) (pullH b)
    (fun n => (Flight.two_iso a holo_val (fun _ => rfl) (fun _ => rfl) n).2)
    (fun _ => surjective_id)
    (Flight.two_iso b (hh.comp holo_val) l (fun z => Subtype.ext (r z.val))) ?_
  intro n i j e x y
  rw [GAlg.cross_apply,GAlg.cross_apply,GAlg.Hom.map_cup]
  exact congrArg₂ ((H Z).cup e · ·) ((pullH_comp (ha Y U) b x).symm.trans (pullH_comp a hf x))
    (pullH_comp (hb Y U) b y).symm

end OAI.AlgebraicGeometry.Langlands.Betti.Boom
