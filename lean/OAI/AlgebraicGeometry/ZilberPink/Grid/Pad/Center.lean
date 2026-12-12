module

public import OAI.AlgebraicGeometry.ZilberPink.Grid.Pad.Band

/-!
This follows the Hodge grid (§§L1–3) and wire calculus (§F) of the Zilber–Pink
manuscript and uses the formalization of *Arithmetic estimates*.
-/

@[expose] public noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.Grid
open OAI.NumberTheory.Transcendence.PeriodBounds

open Nonstandard ValuedLattice Set Filter
variable [M : World] [Arith M] {a : ★ Arena} {t : Temp}

theorem RegisterModel.Centers.residue [CenterKit M] {ρ : ★ ℝ} {b : RegisterModel ρ a t} {A B : Wire}
    {X : CircleFactor → b.Obj A} {X₀ L H : b.Obj A} (h : b.Centers X X₀)
    (box : ∀ w, X w ∈ Icc L H) (p : DropSpec A B)
    (eq : size (residue p H) - size (residue p L) = size H - size L) :
    b.Centers (fun w => residue p (X w)) (residue p X₀) := by
  have b0 : X₀ ∈ Icc L H :=
    ⟨(const L).le h (fun w => (box w).1), h.le (const H) fun w => (box w).2⟩
  obtain ⟨l,r⟩ := ((joint_pull p.i).ht_eq_comp_iff (joint_push p.q) (b0.1.trans b0.2)).mp eq
  refine (h.push p.q ?_).pull p.i ?_
  · intro w
    exact (sub_eq_sub_iff_sub_eq_sub.mpr ((joint_push p.q).ht_sub l (box w) b0))
  · intro w
    exact sub_eq_sub_iff_sub_eq_sub.mpr ((joint_pull p.i).ht_sub r
      ⟨push_mono _ (box w).1,push_mono _ (box w).2⟩
      ⟨push_mono _ b0.1,push_mono _ b0.2⟩)

namespace PadCalculus

variable [BandRules M] {k : ★ ℝ} {b : PadCalculus k a t} {I : Type} [FrameIx I] [Finite I]
variable {A B : b.Orb I} {K : Band}

theorem Resolved.hub (r : Resolved K A B) {u : Belt a t (ixOf I)} (tight : u.Tight)
    (X : CircleFactor → b.Orb I) (hx : ∀ w, b.Sound (u w) (X w)) (box : ∀ w, X w ∈ Icc A B) :
    ∃ X₀ ∈ Icc A B, b.Sound u.hub X₀ ∧
      b.Centers (fun w => band K (X w)) (band K X₀) := by
  obtain ⟨X₀,h₀,c⟩ := sound_hub tight X hx
  refine ⟨X₀,⟨le_of_frequently ?_,le_of_frequently ?_⟩,h₀,?_⟩
  · exact c.mono fun J e =>
      (RegisterModel.Centers.const _).le e fun w => band_mono J (box w).1
  · exact c.mono fun J e =>
      e.le (RegisterModel.Centers.const _) fun w => band_mono J (box w).2
  · obtain ⟨J,e,g⟩ := (c.and_eventually (eventually_ge_atTop K)).exists
    have p := e.residue (fun w => ⟨band_mono J (box w).1, band_mono J (box w).2⟩) (.band (ixOf I) g)
    simp only [residue_band, restrict_band g] at p
    exact p (r.eq.trans (r.mono g).eq.symm)

theorem Resolved.centers_of_near (r : Resolved K A B) (bd : K.Bounded (sLog k))
    {u : Belt a t (ixOf I)} (tight : u.Tight)
    {X : CircleFactor → b.Orb I} (hx : ∀ w, b.Sound (u w) (X w)) (box : ∀ w, X w ∈ Icc A B)
    {y} {Y : b.Orb I} (p : b.Sound y Y) (n : u.hub.Near (sLog k) y) :
    b.Centers (fun w => band K (X w)) (band K Y) := by
  obtain ⟨_,_,h,c⟩ := r.hub tight X hx box
  exact h.band_eq p n bd ▸ c

end PadCalculus

end OAI.AlgebraicGeometry.ZilberPink.Grid
