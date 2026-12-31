module

public import OAI.CategoryTheory.Langlands.ZoomProof.Whisk.ZoomWhisk

/-! Building action coherence given right action by objects. -/

@[expose] public section
noncomputable section
namespace OAI.CategoryTheory.Langlands.ZoomProof

open NumberTheory.Langlands

open Mor
open scoped Ac

variable {N C : Ac} [Tensor N] [Abel C] [Measured C] {F : AF N C}
  {A : Active F} {r : N → ℝ}

namespace Whisk

variable (W : Whisk A r)
variable {X Y : C} {i : N}

theorem mu (a b : N) :
    ∃ u : ∀ X, IsoA (W.l b (W.l a X)) (W.l (a ⊗ₒ b) X),
      ∀ ⦃i X⦄ (p : Mor (F i) X),
        Track ((W.gate b).pt ((W.gate a).pt p)) ((W.gate _).pt p)
          (u X).hom (tAssoc i a b).hom := by
  obtain ⟨u, h⟩ := ((W.gate a).seq (W.gate b)).extendIso
    (W.gate (a ⊗ₒ b)) W.cov (fun i => tAssoc i a b) (fun _ _ f => A.wr_assoc f a b)
  simp only [Gate.pt_seq] at h
  exact ⟨u, h⟩

theorem un :
    ∃ u : ∀ X, IsoA (W.l (tUnit N) X) X,
      ∀ ⦃i X⦄ (p : Mor (F i) X),
        Track ((W.gate (tUnit N)).pt p) p (u X).hom (tRUnit i).hom := by
  obtain ⟨u, h⟩ := (W.gate (tUnit N)).extendIso (.id _) W.cov
    tRUnit (fun _ _ f => A.wr_unit f)
  simp only [Gate.pt_id] at h
  exact ⟨u, h⟩

@[instance_reducible]
def act : ActionA C N where
  toBiAF := W.bi
  assoc X a b := (W.mu a b).choose X
  unit := W.un.choose
  assoc_nat {X Y a a' b b'} f g k := by
    obtain ⟨i, p, hp⟩ := W.cov X
    have h := Track.go p f
    exact ((W.track (W.track h g) k).seq ((W.mu _ _).choose_spec _)).eq
      (((W.mu a b).choose_spec p).seq (W.track h (g ⊗ₐ k)))
      ((W.gate b).epi ((W.gate a).epi hp)) (tAssoc_nat ..)
  unit_nat {X Y} f := by
    obtain ⟨i, p, hp⟩ := W.cov X
    have h := Track.go p f
    exact ((W.track h (aid (tUnit N))).seq (W.un.choose_spec _)).eq
      ((W.un.choose_spec p).seq h)
      ((W.gate _).epi hp) (tRUnit_nat ..)

theorem coherent : W.act.Coherent where
  pentagon X a b c := by
    obtain ⟨i, p, hp⟩ := W.cov X
    exact ((W.track ((W.mu a b).choose_spec p) (aid c)).seq
        (((W.mu _ c).choose_spec p).seq (W.track (.one p) (tAssoc a b c).hom))).eq
      (((W.mu b c).choose_spec ((W.gate a).pt p)).seq ((W.mu _ _).choose_spec p))
      ((W.gate c).epi ((W.gate b).epi ((W.gate a).epi hp))) (tPentagon ..)
  triangle X b := by
    obtain ⟨i, p, hp⟩ := W.cov X
    exact (((W.mu (tUnit N) b).choose_spec p).seq (W.track (.one p) (tLUnit b).hom)).eq
      (W.track (W.un.choose_spec p) (aid b))
      ((W.gate b).epi ((W.gate _).epi hp)) (tTriangle ..)

def zip : ActionA.ModData (.regular N) W.act F where
  move i a := (W.gate a).e i
  natural {i j a b} f g :=
    ((W.track (track_map F f) g).seq ((W.gate b).here j)).eq
      (((W.gate a).here i).seq (track_map F (f ⊗ₐ g)))
      ((W.gate a).epi (IsIso.aid _).epic) (by simp)
  assoc i a b :=
    ((W.track ((W.gate a).here i) (aid b)).seq
        (((W.gate b).here _).seq (track_map F (tAssoc i a b).hom))).eq
      (((W.mu a b).choose_spec (aid (F i))).seq ((W.gate _).here i))
      ((W.gate b).epi ((W.gate a).epi (IsIso.aid _).epic)) (by simp)
  unit i :=
    (((W.gate (tUnit N)).here i).seq (track_map F (tRUnit i).hom)).eq
      (W.un.choose_spec (aid (F i)))
      ((W.gate _).epi (IsIso.aid _).epic) (by simp)

def zoom : A.Zoom r where
  act := W.act
  coherent := W.coherent
  scales := W.bi_scales
  zip := W.zip
  wr f a := by
    change W.map f _ ≫ₐ _ = _
    rw [W.map_id]
    exact (W.gate a).law f

end Whisk
end OAI.CategoryTheory.Langlands.ZoomProof
