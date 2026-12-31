module

public import OAI.NumberTheory.Langlands.Active.Zoom.ZoomTrack

/-! Given extension of a move, upgrade it to respect the action. -/

@[expose] public section
noncomputable section
namespace OAI.CategoryTheory.Langlands.ZoomProof

open NumberTheory.Langlands

open Mor
open scoped Ac

variable {N C : Ac} [Tensor N] [Abel C] [Measured C] {F : AF N C}
  {A : Active F} {r : N → ℝ}

variable {S : Store} {D : Stored S A} {m : S.Move}

structure Shift (D : Stored S A) (m : S.Move) where
  cov : EpiGenerates F.obj
  l : AF C C
  scales : l.Scales 1
  g : Gate F l (fun x => x) (fun f => D.move m f)

namespace Shift

variable (H : Shift D m) (Z : A.Zoom r)
variable {X Y : C} {i j : N}

theorem track {p : Mor (F i) X} {q : Mor (F j) Y} {f : Mor X Y} {t : Mor i j}
    (h : Track p q f t) : Track (H.g.pt p) (H.g.pt q) (H.l.map f) t :=
  H.g.track h (D.move_passive m t)

theorem iso (a : N) :
    ∃ u : ∀ X, IsoA (Z.act (H.l X) a) (H.l (Z.act X a)), ∀ ⦃i X⦄ (p : Mor (F i) X),
      Track ((Z.gate a).pt (H.g.pt p)) (H.g.pt ((Z.gate a).pt p)) (u X).hom (aid _) := by
  obtain ⟨u, h⟩ := (H.g.seq (Z.gate a)).extendIso ((Z.gate a).seq H.g) H.cov
    (fun _ => IsoA.refl _) (fun _ _ f => by simp [D.move_wr])
  simp only [Gate.pt_seq] at h
  exact ⟨u, h⟩

@[instance_reducible]
def fn : ActionA.ModFun Z.act Z.act where
  toAF := H.l
  move X a := (H.iso Z a).choose X
  natural {X Y a b} f g := by
    obtain ⟨i, p, hp⟩ := H.cov X
    have h := Track.go p f
    exact ((Z.track (H.track h) g).seq ((H.iso Z b).choose_spec _)).eq
      (((H.iso Z a).choose_spec p).seq (H.track (Z.track h g)))
      ((Z.gate a).epi (H.g.epi hp)) (by simp)
  assoc X a b := by
    obtain ⟨i, p, hp⟩ := H.cov X
    exact ((Z.track ((H.iso Z a).choose_spec p) (aid b)).seq
        (((H.iso Z b).choose_spec _).seq (H.track (Z.trackAssoc p a b)))).eq
      ((Z.trackAssoc (H.g.pt p) a b).seq ((H.iso Z _).choose_spec p))
      ((Z.gate b).epi ((Z.gate a).epi (H.g.epi hp))) (by simp)
  unit X := by
    obtain ⟨i, p, hp⟩ := H.cov X
    exact (((H.iso Z _).choose_spec p).seq (H.track (Z.trackUnit p))).eq
      (Z.trackUnit (H.g.pt p))
      ((Z.gate _).epi (H.g.epi hp)) (by simp)

def zoomMove : D.ZoomMove Z m where
  fn := H.fn Z
  scales := H.scales
  here := H.g.e
  move := H.g.law
  whisk i a :=
    (((H.iso Z a).choose_spec (aid (F i))).seq
        ((H.track ((Z.gate a).here i)).seq (H.g.here _))).eq
      ((Z.track (H.g.here i) (aid a)).seq ((Z.gate a).here i))
      ((Z.gate a).epi (H.g.epi (IsIso.aid _).epic)) (by simp)

end Shift
end OAI.CategoryTheory.Langlands.ZoomProof
