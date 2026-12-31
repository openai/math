module

public import OAI.GroupTheory.Langlands.GC.LocalProof.ArithTheory
public import OAI.GroupTheory.Langlands.GC.Mark
public import OAI.GroupTheory.Langlands.GC.Frame

/-!
# A global trace
-/

public section
noncomputable section

namespace OAI.GroupTheory.Langlands.GC

namespace Trace

open NumberTheory.Langlands

open Topology Filter Function

variable {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L]
variable {p : ℕ} {S : Finset (Place K)} (d : GS.Descends S (roots K p))

abbrev inc : GMod.Hom (Out.abs d.down) (gm K) :=
  (GM.mu p).comp d.back

abbrev here (v : Place K) : GMod.Hom (d.down.res (GS.loc S v)) (gm v.Comp) :=
  (GM.push v.loc).comp ((inc d).res v.loc.galMap)

abbrev seq {n r} (e : n ∣ p ^ r) : KSeq n (Out.abs (d.down.tor n)) where
  i := (inc d).comp ((d.down.torIncl n).res (GS.pi S))
  inj := (KSeq.ofTor (K := K) p e).inj
  exact := (KSeq.ofTor (K := K) p e).exact

abbrev tor := seq d (show p ∣ p^1 by simp)

variable [CFT.LocalFormation]

abbrev val (v : Place K) : (d.down.res (GS.loc S v)).H 2 →+ QZ :=
  (invariant _).comp ((here d v).H 2)

set_option backward.isDefEq.respectTransparency.types false in
theorem val_loc (v : Place K) (x) :
    val d v (d.down.resH (GS.loc S v) 2 x) =
      Br.loc v ((inc d).H 2 (d.down.resH (GS.pi S) 2 x)) := by
  rw [Br.loc,Br.map,AddMonoidHom.comp_apply,AddMonoidHom.comp_apply,
    AddMonoidHom.comp_apply,GMod.resH_map,
    d.down.resH_comp,← GMod.Hom.comp_H]
  rfl

theorem val_tor {n r} [NeZero n] (e : n ∣ p ^ r) (v : Place K) (x) :
    val d v (((d.down.torIncl n).res (GS.loc S v)).H 2 x) =
      ((seq d e).res v.loc).val x := by
  rw [val,AddMonoidHom.comp_apply,← GMod.Hom.comp_H]; rfl

theorem val_inv (v : Place K) (x) :
    val d v x = LocalProof.inv _ p ((rootLocMap d v).H 2 x) := by
  have i : here d v = (GM.mu p).comp (rootLocMap d v) := by
    apply GMod.Hom.ext
    intro z
    apply GM.ext
    change GM.val ((GM.push _).f ((GM.mu _).f z)) =
      GM.val ((GM.mu p).f ((rootLocMap d v).f z))
    rw [GM.val_push,GM.val_mu,GM.val_mu,rootLocMap_val]
  rw [LocalProof.inv,AddMonoidHom.comp_apply,AddMonoidHom.comp_apply,← GMod.Hom.comp_H,← i]

variable [Fact p.Prime] [CFT.BrauerSum]

theorem sum (h : Ample p S) (x) :
    ∑ v : S, val d v.val (d.down.resH (GS.loc S v.val) 2 x) = 0 := by
  simp only [val_loc]
  refine Br.loc_sum _ _ (fun v hv ↦ ?_)
  rw [← val_loc,h.loc_zero _ v hv,map_zero]
  exact fun y ↦ let ⟨n,e⟩ := Mu.primary y; ⟨p^n,NeZero.ne _,e⟩


variable [Duality.LocalEuler] [Duality.ProjectiveDevissage]

theorem frame (h : Ample p S) : Nonempty (Frame S p) := by
  let d := h.desc
  obtain ⟨t,ht⟩ := exists_trace (L := GS.locs S) (D := d.down)
    (fun v ↦ val d v.val) (sum d h)
  refine ⟨⟨h.nonempty,d,fun _ ↦ LocalProof.theory _ _,t,fun x ↦ ?_⟩⟩
  rw [ht]
  exact Finset.sum_congr rfl fun v _ ↦ by rw [LocalProof.theory_inv,val_inv]

end Trace

end OAI.GroupTheory.Langlands.GC
