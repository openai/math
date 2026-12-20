module

public import OAI.AlgebraicGeometry.FunctionFieldBSD.OverconvergentLifts.Picture
public import OAI.AlgebraicGeometry.FunctionFieldBSD.OverconvergentLifts.Error

/-!
# A fleet of lifts

Single application of Tube lift_matches with a growth parameter
varying over all depths at once. All lifts thus obtained uniformly
approximate tangent coordinates.
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.FunctionFieldBSD.Tail.Picture

open La Depth Crystal OAI.NumberTheory.Transcendence ModPower Filter

variable {p : ℕ} [Fact p.Prime] (P : Picture p)

abbrev Harbor := P.c.Q (fleet p P.v P.Place).s
abbrev safe := (spring p P.v P.wing).near P.c

abbrev setOut (q : P.Harbor) : P.Tray :=
  fun a => P.c.adv (peak p P.v a) q

lemma launch :
    ∃ q ∈ P.safe, P.Accurate (P.setOut q) ∧
      ∀ᶠ t : Tick in fast, P.Fidelity (P.setOut q) t.pos t.j := by
  have wing (a) : P.wing a + P.r = a.j :=
    Nat.sub_add_cancel (by have := a.far; omega)
  obtain ⟨y,τ,z,m,hy,hz,sig⟩ := gather P.b P.v P.gap P.wing
    (fun a => by have := a.far; have := wing a; omega) (fun a => a.x)
    (fun a => by rw [wing]; exact a.mem)
  let z' : P.m.Idx → P.Place → O (k p) := Sum.elim (Function.swap z) 0
  choose t ht read using fun i => ticket P.r P.wing (z' i)
  let Z := spring p P.v P.wing
  obtain ⟨q,s,hq,dev,trc⟩ := Z.lift_matches P.c m t (fun i =>
    jointK _ _ (fun a => (ht _ a).trans (hz a i).symm))
  have acc : P.Accurate (P.setOut q) := by
    intro a
    rw [setOut,P.c.src_adv,hq]
    exact hy a
  refine ⟨q,s,acc,?_⟩
  have d := eventually_all.mpr (fun i => read i _ (dev i))
  have θ := eventually_all.mpr (fun i => first_order (d := P.wing) (trc i) P.r)
  filter_upwards [d,θ] with b hd hθ a ha
  have e : b.j = P.wing a + P.r := by rw [wing,ha]
  have dd := congrArg (vmk p b.n) (P.c.dev_adv (peak p P.v a) q)
  change P.d _ (P.go (P.setOut q) _ a) = _ at dd
  have tt := congrArg (vmk p b.n) (P.c.trc_adv (peak p P.v a) q)
  change P.θ _ (P.go (P.setOut q) _ a) = _ at tt
  refine ⟨?_,?_,?_⟩
  · rw [dd]
    exact band_vmk _ |>.mpr (fun i => (hd i a e).1)
  · rw [tt]
    exact band_vmk _ |>.mpr (fun i => (hθ i a e.le).mono (by omega))
  · rw [pt_go,acc,dd]
    have signal := sig a
    rw [← e] at signal
    convert signal using 1
    funext i
    rw [key, AddMonoidHom.mk'_apply,row_vmk]
    exact (hd _ a e).2

end OAI.AlgebraicGeometry.FunctionFieldBSD.Tail.Picture
