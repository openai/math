module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.RR.Exposure

/-!
Portraits of the bigger rectangle as expressions in the smaller one.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Studio.RR

open Pebble

variable {E : Point} {A F : Type} [AddCommGroup A] [Module E.R A]
  [AddCommGroup F] [Module E.R F] [Clear E A] [Clear E F]
variable {P : Type*} [AddCommGroup P] [Fuel P] [Lattice P] [Banks P]
  [IsOrderedAddMonoid P] [Flowing P]
  {t : Weight} {e : Chair} {B C D S T : Box P} {k : ℕ}
  {W : Box P → Pebble E A} {f : A →ₗ[E.R] F}
  {u : Weight} {V : Box P → Pebble E A} {a b : ℝ} {test : P → P → Prop}
  {V' : Box P → Pebble E F}

theorem Pebble.shade_lip (N) (x y : Pebble E A) :
    rdist (shade N x) (shade N y) ≤ rdist x y := by
  let w := shade N (x ⊔ y)
  have eq (z : Pebble E A) (l : z ≤ x ⊔ y) : shade N z = z ⊓ w := by
    apply ext_sub
    rw [sub_shade, sub_inf, sub_shade, ← inf_assoc, inf_eq_left.mpr (sub_le.mpr l)]
  rw [eq x le_sup_left, eq y le_sup_right]
  have h := rdist_sup_add_rdist_inf x w y w
  rw [rdist_self,add_zero] at h
  exact (le_add_of_nonneg_left (rdist_nonneg ..)).trans h

namespace Dip

variable (g : Dip t W u V e test a b)
include g

theorem negative (low : Low t e D) :
    Negative V V' (cavity W e D).proj.ker (film V' e test D).proj.ker := by
  rw [Lens.ker,Lens.ker]
  intro x y m
  apply Match.close
  intro ε ep
  obtain ⟨p,h,k⟩ := m ε ep
  refine ⟨_,_,?_,lt_of_le_of_lt (shade_lip _ _ _) h,lt_of_le_of_lt (shade_lip _ _ _) k⟩
  obtain ⟨T,l⟩ := p.finite.bddAbove
  have bd : p.eval V ≤ V T := p.le (fun _ i => g.rwV.mono (l i))
  have eq : shade (cavity W e D).den (p.eval V) = shade (film V e test D).den (p.eval V) := by
    apply le_antisymm _ (shade_mono g.film_cavity le_rfl)
    apply sub_le.mp
    rw [← Lens.ker, ← Lens.ker (film ..), shade_ker,shade_ker,Lens.ker,Lens.ker]
    exact fun _ h => ⟨h.1,g.film_mem low ((sub_le.mpr bd) h.1) h.2⟩
  rw [eq, ← Lens.ker, ← Lens.ker (film V' ..)]
  exact Lens.negative (tagged_exists ..) (Match.term p)

/-- Projection of W B at a good viewpoint D has a portrait matched
in *any* other diagram V'. No assumption of twinning needed here. -/
theorem portrait (m : Mild2 t e D B) : ∃ x y, Match V V' x y ∧
    send (cavity W e D).proj x = send (cavity W e D).proj (W B) := by
  obtain ⟨T,q,o⟩ := (g.low m.low).heart B
  let I := {k // k ∈ e.list} × Bool
  let : Nonempty I := ⟨⟨⟨_,e.hi⟩,false⟩⟩
  let E' (i : I) := turn D B i.1 i.2
  let x := ⨅ i, shade (cavity W e (E' i)).proj.ker (V T)
  let y := ⨅ i, shade (film V' e test (E' i)).proj.ker (V' T)
  refine ⟨x,y, Match.meet (fun i => g.negative (m.turn_low i.1 i.2) (Match.atom T)), ?_⟩
  have mem (z) : z ∈ x.sub ↔ ∀ i, z ∈ (V T).sub ∧ z ∈ (cavity W e (E' i)).den := by
    unfold x
    rw [sub_meet,Submodule.mem_iInf]
    exact forall_congr' (fun i => by rw [shade_ker,Lens.ker]; rfl)
  apply ext_sub
  rw [sub_send,sub_send]
  apply le_antisymm
  · rintro _ ⟨z,h,rfl⟩
    replace h := (mem _).mp h
    obtain ⟨b,bm,r⟩ := g.rwW.recover m o
      ((sub_le.mpr (g.sub T)) (h Classical.ofNonempty).1)
      (fun k hk s => (h ⟨⟨k,hk⟩,s⟩).2)
    rw [← Lens.ker, LinearMap.mem_ker,map_sub,sub_eq_zero] at r
    exact ⟨_,bm,r.symm⟩
  · rintro _ ⟨z,h,rfl⟩
    obtain ⟨r,rV,eq⟩ := g.snapshot m.low q.wide o h
    refine ⟨_,(mem r).mpr (fun i => ⟨rV,?_⟩),eq⟩
    have l : D ≤ E' i := m.turn_le i.1.property _
    rw [← Lens.ker,LinearMap.mem_ker,← Lens.further_ap (cavity_mono l),eq,
      Lens.further_ap, ← LinearMap.mem_ker, Lens.ker]
    exact turn_dead i.1.property i.2 h

end Dip
end OAI.NumberTheory.Langlands.BlochKato.TP.Studio.RR
