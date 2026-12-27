module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Epoch.Solar
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Epoch.Roster.Switch
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Epoch.Afterglow

/-!
# Qualitative hops

Sat criterion on a qualitative family (fixed stars, fixed cutoffs).
-/

@[expose] public section
noncomputable section

set_option maxHeartbeats 30000

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD
open _root_.CategoryTheory CategoryTheory Limits SharedCat P2 P3.Vol P4 BSD.Bound Log

variable {I J K : Type}


namespace P6.Epoch
open P3.Stars Cable

variable {e : Epoch} {s : Finset ℝ} {hs : e.Zone s}
variable {b : Bgt I} {c : Bgt J}
variable {k : I → Docking}
namespace Roster
variable {X Y : e.Roster hs b k} {p : Spend b}
variable {d t d' t' : Rise b.u}

open Time P6.Phase
variable {x : ℝ}

variable {F : Flavor I} {hx : x ∈ X.leaves} {w : (hs.wx b.u).Depth}

variable (e hs) (hk : b.Orb k)
variable {A B : Short s} {a q r : ℝ}


lemma fixed_leaf (le : A ≤ B) (ne : A.val.root ≠ B.val.root) :
    A.val.root ∈ (fixed e hs hk r B).leaves :=
  Finset.mem_erase.mpr ⟨ne,le.1 A.val.root_mem⟩

lemma glow_reprise (le : A ≤ B) (hx : A.val.root ∈ (fixed e hs hk r B).leaves) :
    (fixed e hs hk r B).Reprise hx ((fixed e hs hk r B).solar A.val.root)
      (e.glow hs hk r le) :=
  solar_of_fixed hk r B hx (fun _ => rfl)


/-- Fixed static switch. -/
abbrev fixedMove (H : Adm a q r A B) :
    (fixed e hs hk q A).Move (fixed e hs hk r B) :=
  ⟨a,fun _ => H⟩


variable {e hs hk}
variable {d₀ t₀ : Rise b.u}

lemma hop_stencil [Nonempty I] (H : Adm a q r A B)
    (g : (fixed e hs hk q A).Gate d t)
    (g₀ : (fixed e hs hk r B).Gate d₀ t₀)
    (g' : (fixed e hs hk r B).Gate d' t')
    (pay : (fixed e hs hk q A).Funded (fixed e hs hk r B) d t d₀ t₀)
    (ok : p.bi = false → 0 ≤ a)
    {hx : A.val.root ∈ (fixed e hs hk r B).leaves}
    (h : (fixed e hs hk r B).Tuned hx p w F)
    (eq : F = (fixed e hs hk r B).solar A.val.root)
    (ht : t₀ ≤ t') (fee : w ≤ (fixed e hs hk r B).room d₀ d') :
    Stencil p g g'
      (((p.rail.paint hs).push ((fixedMove e hs hk H).top d t d₀ t₀)).comp (note h))
      (e.hop hs hk q r H.le) := by
  rw [e.hop_adm hs hk H]
  subst F
  exact ((fixedMove e hs hk H).stencil g g₀ pay
    (fun b => (fixedMove e hs hk H).del (ok b))).comp
      ((glow_reprise e hs hk H.le hx).echo p h g₀ g' ht fee)


lemma hop_stencil_same [Nonempty I] (H : Adm a q r A B)
    (g : (fixed e hs hk q A).Gate d t)
    (g' : (fixed e hs hk r B).Gate d' t')
    (root : A.val.root = B.val.root) (hd : d' ≤ d) (ht : t ≤ t') (p : Spend b) :
    Stencil p g g'
      ((p.rail.paint hs).push (fixedMove e hs hk H).go)
      (e.hop hs hk q r H.le) := by
  rw [e.hop_same hs hk H root]
  exact (fixedMove e hs hk H).stencil_same g g' root hd ht p

lemma hop_stencil_bare [Nonempty I] (H : Adm a q r A B)
    (g : (fixed e hs hk q A).Gate d t)
    (g' : (fixed e hs hk r B).Gate d' t')
    (root : A.val.root = B.val.root) (w : (fixed e hs hk q A).w = (fixed e hs hk r B).w)
    (hd : d' ≤ d) (ht : t ≤ t') (p : Spend b) :
    Stencil p g g'
      ((p.rail.paint hs).push ((fixedMove e hs hk H).bare w))
      (e.hop hs hk q r H.le) := by
  rw [e.hop_same hs hk H root]
  exact (fixedMove e hs hk H).stencil_bare g g' root hd ht p w

lemma solar_of_zero (h : X.lag x = 0) : X.solar x = .exp 0 :=
  congrArg Flavor.exp h

end Roster
end P6.Epoch
end OAI.NumberTheory.BirchSwinnertonDyer.BSD
