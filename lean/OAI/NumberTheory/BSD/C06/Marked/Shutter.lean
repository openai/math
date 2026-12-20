module

public import OAI.NumberTheory.BSD.C04.Packet.Sys
public import OAI.NumberTheory.BSD.Cat.Arrow.Proj
import OAI.NumberTheory.BSD.C04.Panel.Stable

/-!
# Partition projectors

A shutter specifies a packet projector uniformly in the packet system.
Thus if a diagram, at a fixed column span, carries packets respected by
all arrows, a shutter induces a natural endomorphism there.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BSD.C06.Marked
open RankCircuits.EC ShaFiniteness Stage Obj HeckeWeil.AR OrderDual
open scoped HeckeWeil.AR.DualLen

structure Shutter where
  parts : Finset Dyad
  d : Dyad → ℝ
  other : Dyad
  fresh : other ∉ parts

namespace Shutter

variable {C : Stage} {X Y : C.Obj} (q : Shutter)
  (a : ℝ) (r : Dyad → ℝ → X.DCut)

def rest := a - ∑ i ∈ q.parts, max (q.d i) 0

def inside : X.Cut := q.parts.inf fun i => ofDual (r i (q.d i))

def outside : X.Cut := ofDual (r q.other (q.rest a))

open Classical in
def project : X ⟶ₒ X :=
  if h : IsCompl (q.inside r) (q.outside a r)
    then (q.inside r).project _ h
    else 0

def OK : Prop := ∀ q : Shutter, IsCompl (q.inside r) (q.outside a r)

lemma OK.subsingleton (h : Subsingleton X.DCut) : OK a r := by
  intro q
  have h' : Subsingleton X.Cut := h
  rw [h'.elim (q.inside r) ⊤, h'.elim (q.outside a r) ⊥]
  exact isCompl_top_bot

lemma OK.panel [C.Full] (P : Panel X.DCut Dyad) : OK P.width P.pkt := by
  intro q
  exact (P.isCompl_span q.d q.fresh).dual

variable {a r} {s : Dyad → ℝ → Y.DCut}

lemma OK.proj (hr : OK a r) : (q.project a r).IsProj (q.inside r) := by
  rw [project, dite_eq_left (hr q)]
  exact Cut.isProj_project ..

lemma OK.ker (hr : OK a r) : (q.project a r).ker = q.outside a r := by
  rw [project, dite_eq_left (hr q)]
  exact Cut.ker_project ..

lemma natural (hr : OK a r) (hs : OK a s)
    (f : X ⟶ₒ Y) (hf : ∀ i b, f.map (ofDual (r i b)) ≤ ofDual (s i b)) :
    f.comp (q.project a r) = (q.project a s).comp f := by
  rw [(hr.proj q).intertwines_iff (hs.proj q), hr.ker q, hs.ker q]
  refine ⟨Finset.le_inf fun i hi => ?_, hf _ _⟩
  exact (f.map_mono (Finset.inf_le hi)).trans (hf ..)

def one (i : Dyad) (b : ℝ) : Shutter where
  parts := {i}
  d _ := b
  other := (exists_ne i).choose
  fresh := fun h => (exists_ne i).choose_spec (Finset.mem_singleton.mp h)

lemma OK.proj_one (hr : OK a r) (i : Dyad) (b : ℝ) :
    ((one i b).project a r).IsProj (ofDual (r i b)) := by
  simpa only [inside,one,Finset.inf_singleton] using hr.proj (one i b)

private lemma dist {L : Type*} [Lattice L] [IsModularLattice L]
    {x a b c : L} (h : (x ⊓ a) ⊔ (x ⊓ b) = x) (hle : b ≤ c) :
    (x ⊔ c) ⊓ (x ⊔ a) = x ⊔ c ⊓ a := by
  have e : x ⊔ a = (x ⊓ b) ⊔ a := by
    calc
      _ = ((x ⊓ a) ⊔ (x ⊓ b)) ⊔ a := by rw [h]
      _ = _ := by rw [sup_comm (x ⊓ a), sup_assoc, sup_eq_right.mpr (inf_le_right : x ⊓ a ≤ a)]
  rw [sup_inf_assoc_of_le _ le_sup_left, e, inf_comm c,
    sup_inf_assoc_of_le _ (inf_le_right.trans hle), ← sup_assoc, sup_inf_self, inf_comm]

lemma stable [C.Full] (P : Panel X.DCut Dyad) (x : X.Cut)
    (h : ∀ q : Shutter, (q.project P.width P.pkt).Stable x) :
    P.Stable (toDual x) := by
  intro t d he
  classical
  let y (i : Dyad) := ofDual (P.pkt i (d i))
  have aux (s : Finset Dyad) (hle : (∑ i ∈ s, max (d i) 0) ≤ P.width) :
      s.inf (fun i => x ⊔ y i) = x ⊔ s.inf y := by
    induction s using Finset.induction_on with
    | empty => simp
    | @insert i s hi ih =>
      rw [Finset.sum_insert hi] at hle
      rw [Finset.inf_insert, Finset.inf_insert,
        ih ((le_add_of_nonneg_left (le_max_right ..)).trans hle)]
      let q : Shutter := ⟨s, d, i, hi⟩
      have hs := ((OK.panel P).proj q).split (h q)
      rw [(OK.panel P).ker] at hs
      exact dist hs (show P.pkt i (d i) ≤ P.pkt i (q.rest P.width) from
        P.mono i ((le_max_left ..).trans (le_sub_iff_add_le.mpr hle)))
  change t.inf (fun i => x ⊔ y i) = x
  have bot : t.inf y = ⊥ := P.span he.ge
  rw [aux t he.le, bot, sup_bot_eq]

lemma OK.packet [RFClosed] {S : ArithSys} {E : Geo} {ι : Type} [Finite ι]
    {M : PacketSys S E ι} {m c} (h : M.Base m c)
    (A : Herm ι ℚ) (B : Box) (w : ℝ) (v : Col ι)
    (hv : m.Column v)
    (ha : m.PD A → (A.span (v.vec ℚ) : ℝ) = a) :
    OK a (M.Y A B w v) := by
  by_cases hA : m.PD A
  · rw [← ha hA]
    exact panel (h.law hA hv B w).panel
  · exact subsingleton _ _ (h.subslot hA B w)

end Shutter
end OAI.NumberTheory.BSD.C06.Marked
