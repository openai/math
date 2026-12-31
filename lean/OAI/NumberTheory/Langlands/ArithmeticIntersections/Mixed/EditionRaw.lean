module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed.PrivateEdition
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Suite.Raw.Birth

/-!
# Opening even an edition
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed

open Arith BX Suite

/-- The simultaneous system including the BX systems. For the release
of the edition, use the BX release on a valid Edition with Ordinary Plus.
For compatibility with all zooms and quotients use Panorama. -/
def JointStock [HaveSun] : Prop :=
  ∃ C : GField → ℝ, (∀ F, 0 ≤ C F) ∧
    ∀ (B : Base) [B.Valid] (T : PlaceTower) (u : Basis),
      ∃ (D : Edition B T C u) (x : Raw B T),
        D.Valid ∧ (∀ o, (D.ordinary o).Plus) ∧
        x.Valid ∧ x.physical = D.physical.system ∧ x.archive = D.archive ∧
        Marking.Joint (x.marking ⊔ editionMark D)

/-- Given a private pool publishing editions with a desired property,
spindle assembly gives such an edition jointly with a Raw. -/
class Weaver : Prop where
  stock [HaveSun] {B : Base} [B.Valid] {T C u}
      (Q : Edition B T C u → Prop) (P : Pool B)
      (g : P.Gathers) (ne : ∃ m ∈ P, Marking.Joint m)
      (publish : ∀ m ∈ P, Marking.Joint m →
        ∃ D : Edition B T C u,
          D.Valid ∧ (∀ o, (D.ordinary o).Plus) ∧ editionMark D ≤ m ∧ Q D) :
    ∃ (D : Edition B T C u) (x : Raw B T),
      D.Valid ∧ (∀ o, (D.ordinary o).Plus) ∧
      x.Valid ∧ x.physical = D.physical.system ∧ x.archive = D.archive ∧
      Marking.Joint (x.marking ⊔ editionMark D) ∧ Q D

theorem weaver_of [HaveGroupingKit] [AssemblyAPI] : Weaver where
  stock := by
    intro _ B _ T C u Q P g ne publish
    obtain ⟨m,hm,hj⟩ := ne
    obtain ⟨D,hD,_,le,_⟩ := publish m hm hj
    obtain ⟨o⟩ := (inferInstance : Nonempty (BX.Frame u))
    have le' : (D.ordinary o).marking ≤ m :=
      (le_iSup (fun o => (D.ordinary o).marking) o).trans (le_sup_right.trans le)
    obtain ⟨m',hm',s,d,hs,hd,hj'⟩ :=
      AssemblyAPI.weave (hD.ordinary o) g hm (hj.mono (sup_le le' le_rfl))
    obtain ⟨E,hE,hplus,le,QE⟩ := publish m' hm' (hj'.mono le_sup_right)
    have k := hj'.mono (sup_le_sup_left le _)
    let x : Raw B T := ⟨s,d,E.physical.system,E.archive⟩
    have a : E.archive.marking ≤ d.marking T ⊔ editionMark E :=
      le_sup_left.trans (le_sup_left.trans le_sup_right)
    have p : E.physical.marking ≤ d.marking T ⊔ editionMark E :=
      le_sup_right.trans (le_sup_left.trans le_sup_right)
    refine ⟨E,x,hE,hplus,
      Raw.born hE.physical hs hd hE.archive (k.mono (sup_le a (sup_le le_sup_left p))),
      rfl,rfl,k.mono ?_, QE⟩
    exact sup_le
      (sup_le a (sup_le le_sup_left (E.physical.portable_marking_le.trans p))) le_sup_right

theorem jointStock_of [HaveSun] [Weaver] [EditionPoolAPI] :
    JointStock := by
  obtain ⟨C,hc,t⟩ := EditionPoolAPI.pool
  refine ⟨C,hc,?_⟩
  intro B _ T u
  obtain ⟨P,g,ne,Q⟩ := t B T u
  obtain ⟨D,x,v,p,r,s,a,j,_⟩ :=
    Weaver.stock (fun _ : Edition B T C u => True) P g ne (by simpa using Q)
  exact ⟨D,x,v,p,r,s,a,j⟩

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed
