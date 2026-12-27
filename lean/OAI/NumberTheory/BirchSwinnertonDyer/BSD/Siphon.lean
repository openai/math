module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Ribbon.Surf
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Rack.FixedBand
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Branch.Fade
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Harvest

/-!
# Full-window direct resets, carried on a single pane
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

namespace BSD.P4.Ribbon


open _root_.CategoryTheory CategoryTheory P5

/-- A site for direct projection. -/
structure Siphon (X : Ribbon) (C : Context) (j : ℝ) : Prop where
  valid : X.Valid C
  scalar : X.coeff = 1
  leaf : j ∈ X.leaves
  nn : 0 ≤ X.width j
  lt : X.width j < (X.star.spoke j).mass

variable {C : Context} {X Y : Ribbon} {j : ℝ}

abbrev nozzle (X : Ribbon) (z : Zone) (j : ℝ) := X.ghost z.v {j}
abbrev brink (X : Ribbon) (z : Zone) (j : ℝ) :=
  (X.nozzle z j).adjust z.v.spare

namespace Siphon

variable (d : X.Siphon C j) (z : Zone)

lemma low : (X.nozzle z j).width j = X.width j := by
  unfold width
  rw [ghost_base_in _ _ (Set.mem_singleton j)]

include d

lemma solo : (X.nozzle z j).Solo C j :=
  ⟨d.valid.ghost ..,d.scalar, by
    ext; simp [nozzle]; rintro rfl; exact X.mem_leaves.mp d.leaf,
    (low z).ge.trans' d.nn⟩

lemma high : (X.brink z j).width j = (X.star.spoke j).mass :=
  (congrFun (width_reset ..) j).trans ((X.nozzle z j).target_leaf (d.solo z).mem)

lemma peak : (X.brink z j).Solo C j :=
  ⟨(d.solo z).valid.adjust _,d.scalar,(d.solo z).one,
    (d.high z).ge.trans' (Spoke.mass_nonneg _)⟩


def current : Current C (X.mirror z.v) z :=
  (d.peak z).flow (d.high z).ge (X.mirror_ghost ..) _

abbrev pulse : Pulse (d.current z) :=
  ⟨_,d.solo z, Reset.adjust ..,(low z).trans_lt d.lt⟩

@[reassoc]
lemma drain :
    (d.pulse z).inLow ≫ bandRes C (X.nozzle z j) X z =
    bandRes C (X.mirror z.v) X z := by
  let p := d.pulse z
  have a := d.valid.ghost_coincide z.v {j}
  have b := (p.lift.symm.coincide (d.peak z).valid (d.solo z).valid)
  rw [← p.up.tight.comp z (b.tight.trans a.tight),p.restore_assoc]
  exact ((d.current z).reach.tight (d.current z).board.valid
    (d.peak z).valid _).comp z (b.tight.trans a.tight)

/-- Square taking the pulse removal itself back to X. -/
lemma pipe
    (h : (d.pulse z).branch.Applies X Y) (y : Y.Valid C) :
    StrictLink C (X.nozzle z j).pane Y z.v ∧
    remove C (X.nozzle z j) (X.nozzle z j).pane (d.pulse z).branch ≫
      res C (X.nozzle z j).pane Y =
      res C (X.nozzle z j) X ≫ remove C X Y (d.pulse z).branch := by
  have r := h.run d.valid y
  let U := X.patch z.v.spare {j}
  let V := Y.patch z.v.spare {j}
  have t : (d.pulse z).branch.Run C U V := r.patch _ (Set.mem_singleton _)
  have base : U.base = V.base := by
    ext i : 1
    by_cases e : i = j
    · rw [e,X.patch_base_in _ (Set.mem_singleton j),
        Y.patch_base_in _ (Set.mem_singleton j),h.base]
    exact t.base_away _ e
  have ride : (d.pulse z).branch.Ride C (X.nozzle z j) (X.nozzle z j).pane U V :=
    ⟨(d.pulse z).run,t,rfl,congrFun base j⟩
  have pan : (X.nozzle z j).pane = V.pane :=
    (pane_iff ..).mpr ⟨t.root,base,t.coeff⟩
  have bot : Restrict (X.nozzle z j).pane V := pan.symm ▸ Restrict.pane V
  have top : Restrict (X.nozzle z j) U := Restrict.keep ..
  have a := top.tight (d.solo z).valid t.src z.v
  have b := bot.tight (d.solo z).board.valid t.tgt z.v
  have c : Coincide C U X z.v := (Reset.patch ..).symm.coincide t.src d.valid
  have e : Coincide C V Y z.v := (Reset.patch ..).symm.coincide t.tgt y
  refine ⟨b.trans e.tight,?_⟩
  rw [← b.toLink.comp e.toLink,← a.toLink.comp c.toLink,
    ← Category.assoc,ride.restrict top bot,Category.assoc,
    r.res_patch _ (Set.mem_singleton j),Category.assoc]


lemma discharge {b : Branch} (e : (d.pulse z).branch = b)
    (h : b.Applies X Y) (y : Y.Valid C)
    (r : Clear (remove C X Y b) z.v) :
    (d.pulse z).out ≫ bandRes C (X.mirror z.v) X z =
    bandRes C (X.mirror z.v) X z ≫ r.run z ≫ bandRes C Y X z := by
  subst b
  obtain ⟨a,k⟩ := d.pipe z h y
  have b := (d.valid.ghost_coincide z.v {j}).tight
  have u :
      (d.pulse z).spill ≫ bandRes C (X.nozzle z j).pane Y z =
      bandRes C (X.nozzle z j) X z ≫ r.run z := by
    rw [← a.run z, ← b.run z]
    exact Clear.square _ _ _ _ _ k
  have m := (d.pulse z).exit.restrict.tight
    (d.solo z).board.valid (d.current z).board.valid z.v
  rw [Pulse.out,Category.assoc,Category.assoc,
    m.comm z (d.valid.mirror_coincide _).tight a (h.restrict.tight y d.valid _),
    reassoc_of% u,d.drain_assoc]

end Siphon
end BSD.P4.Ribbon

namespace BSD.P5.Rack.Dock
open _root_.CategoryTheory CategoryTheory P4 Ribbon Slice.Test _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound

variable {C : Context} {r : Rack} {p : Nat.Primes} {a : Test r}
variable {j : ℝ} (g : Dock C r p (springPaddle p))
variable (k l : ℝ) (v : Spring C.R.b)

include g in
lemma pipe (h : a.Leaf j) (e : v.w = a.wind j) :
    (pier C 1 a).Siphon C j where
  valid := g.valid ..
  scalar := rfl
  leaf := (pier_leaf ..).mpr h
  nn := by rw [pier_width]; exact C.R.b_pos.le
  lt := by rw [pier_width,pier_mass,← e]; exact v.gap


lemma flush_one (h : a.Leaf j) (e : v.w = a.wind j) :
    let z := port p k l
    let X := pier C 1 a
    ((g.pipe v h e).pulse z).out ≫ bandRes C (X.mirror z.v) X z =
    bandRes C (X.mirror z.v) X z ≫ Ticket.reset (g.fixed 1 k l) (v.ok h e.le) := by
  intro z X
  have c : (a.erase h).Cover a j r.center (springPaddle p v).w :=
    ⟨a.graft_erase h,(a.erase h).root_mem,fun _ => e.le,
     fun n => (n (a.erase h).root.symm).elim⟩
  have b : ((g.pipe v h e).pulse z).branch =
      (springPaddle p v).branch j r.center := by
    change Branch.mk j a.center (fun _ => a.wind j) _ =
      Branch.mk j r.center (fun _ => v.w) _
    rw [e,a.root]
  rw [Ticket.reset,
    Ticket.run_direct (g.fixed_laws ..) _ c,
    show (v.atRoot r j).region r = Set.univ from rfl,
    (g.fixed_laws ..).cut_univ,Category.comp_id,g.fixed_arr]
  exact (g.pipe v h e).discharge z b (c.applies 1) (g.valid ..) (g.clear_remove 1 v c)

end BSD.P5.Rack.Dock

namespace BSD.P5.Rack

open _root_.CategoryTheory CategoryTheory P4 Ribbon Slice.Test _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound

variable {C : Context} {I : Type} {u : I → ℝ} {r : I → Rack} {p : I → Nat.Primes}
variable {M : I → Type} {d : ∀ i, M i → Paddle C.R.b} {k l : I → ℝ}

lemma Bubbles.recip {β : ℝ} (pos : 0 < β) {w : I → P3.Stars.Window}
    (b : ∀ i, Bubbles β (u i) (w i)) :
    ExpLin u (fun i => ((w i).mass - β)⁻¹) :=
  (((Lin.refl u).pace.expLin.pow 2).div_const β).of_le' fun i => by
    have h := pace_pos (u i)
    rw [abs_of_nonneg (inv_nonneg.mpr (sub_nonneg.mpr ((b i).gap pos).le))]
    calc
      _ ≤ (β * (pace (u i))⁻¹ ^ 2)⁻¹ := inv_anti₀ (by positivity) (by
            rw [le_sub_iff_add_le',← mul_one β]
            simpa [mul_add] using (show _ ≤ _ from b i))
      _ = _ := by rw [mul_inv_rev,inv_pow,inv_inv,div_eq_mul_inv]

lemma Tide.irrigated_aux (t : Tide C u p d k l) (g : ∀ i, Dock C (r i) (p i) (d i))
    (spare : ∀ i m, (d i m).place = (Place.finite (p i)).spare) :
    Irrigated u (fun i => (g i).aquifer 1 (k i) (l i) (spare i)) := by
  intro J _ a j v ha h
  have X := skinny g ha
  let z i := port (p i) (k i) (l i)
  have pipe i q := (g i).springs.pipe (v i q) ((h i).leaf q) ((h i).eq q)
  have ed : Eddy u (fun i q => (pipe i q).current (z i)) := by
    have H := X.mirror (fun i => (z i).v)
    refine ⟨t.small,H.board,H,?_,fun i => (h i).inj,
      (((X.comp _).ghost _ _).adjust (Skinny.size_spare _ _)).toGeo,.const _ (P2.Pole.width 0)⟩
    apply X.leaves_card.of_le'
    intro i
    rw [abs_of_nonneg (by positivity),Nat.cast_le,← Fintype.card_coe]
    exact Fintype.card_le_of_injective (fun q => ⟨_, (pipe i q).leaf⟩)
      (fun _ _ e => (h i).inj (congrArg Subtype.val e))
  have c i := (X.valid i).mirror_coincide (z i).v
  refine (ed.pulse (fun i q => (pipe i q).pulse _) ?_).shift_band c c (fun i =>
    nprod_natural _ fun q _ => (g i).springs.flush_one _ _ (v i q) ((h i).leaf q) ((h i).eq q))
  have w := Bubbles.recip (u:=u ∘ Sigma.fst (β:=J)) C.R.b_pos (fun s => (h s.1).bubbles s.2)
  refine w.congr ?_
  rintro ⟨i,q⟩
  change _ = (((pier C 1 (a i)).star.spoke (j i q)).mass -
    ((pier C 1 (a i)).nozzle (z i) (j i q)).width (j i q))⁻¹
  rw [Siphon.low,pier_mass,pier_width,← (h i).eq q]

end BSD.P5.Rack

end OAI.NumberTheory.BirchSwinnertonDyer
