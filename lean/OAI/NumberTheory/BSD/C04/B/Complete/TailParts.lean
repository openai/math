module

public import OAI.NumberTheory.BSD.C04.B.Complete.TailLocal
public import OAI.NumberTheory.BSD.C04.Slot.Parts
import OAI.NumberTheory.BSD.Cat.CutPi
import OAI.NumberTheory.BSD.C04.Slot.Nodes

/-!
# Subdividing preliminary quotients
-/

public section
noncomputable section

open Function hiding id_comp comp_id comp_assoc
open Filter Topology OAI.NumberTheory.ShaFiniteness Stage Obj OAI.NumberTheory.HeckeWeil.AR

namespace OAI.NumberTheory.BSD.C04.TailData
open AC
open Bundle.Hom (comp_assoc id_comp comp_id red_sq red_comp)

theorem joint_of_indep {C : Stage} {ι : Type} [Fintype ι] {X : C.Obj} {Y : ι → C.Obj}
    (f : ∀ i, X ⟶ₒ Y i) (hf : ∀ i, Surjective (f i))
    (indep : Finset.univ.SupIndep fun i => OrderDual.toDual (f i).ker) :
    Surjective (Hom.pi f) := by
  classical
  intro y
  have diag (i : ι) : ∃ z, f i z = y i ∧ ∀ j, i ≠ j → f j z = 0 := by
    let t := Finset.univ.erase i
    let V := OrderDual.ofDual (t.sup fun j => OrderDual.toDual (f j).ker)
    have e : (f i).ker ⊔ V = ⊤ := codisjoint_iff.mp
      (indep (Finset.subset_univ t) (Finset.mem_univ i) (Finset.notMem_erase _ _))
    obtain ⟨x,hx⟩ := hf i (y i)
    have hx' : x ∈ (f i).ker ⊔ V := e.symm ▸ Cut.mem_top
    obtain ⟨a,ha,z,hz,rfl⟩ := Cut.mem_sup.mp hx'
    rw [map_add, Hom.mem_ker.mp ha, zero_add] at hx
    refine ⟨z,hx,fun j h => ?_⟩
    have hj : V ≤ (f j).ker :=
      Finset.le_sup (f := fun j => OrderDual.toDual (f j).ker) (show j ∈ t by simp [t,Ne.symm h])
    exact Hom.mem_ker.mp (hj hz)
  choose z hz hz' using diag
  refine ⟨∑ i, z i, funext fun j => ?_⟩
  rw [Hom.pi_apply, map_sum, Finset.sum_eq_single j]
  · exact hz j
  · exact fun i _ => hz' i j
  · simp

variable {A : AC} [A.Tensor] {pr : Set Nat.Primes} (H : TailData A pr)
variable {B D : Box} {a b c w t : ℝ}

theorem eval_ker_r (hw : B.m ≤ w) (p : pr) (t) :
    (H.r p t (H.eval B w)).ker = (H.v p).specL t (H.T.obj w) (H.K B w) :=
  congrArg ((H.v p).wrapR t (H.T.obj w)) (H.eval_ker_red hw p t)

variable (p : pr) {s : Finset Band}

theorem joint (hs : (s : Set Band).Pairwise Band.Apart)
    (fits : ∃ x, ∀ I ∈ s, x ≤ I.lo ∧ I.hi ≤ x + logp p)
    {h : ℝ} (hh : 0 < h) (hw : h * logp p ≤ w) (t : ℝ) :
    Surjective (Hom.pi fun i : s => H.r p t (H.eval ⟨i,h,hh⟩ w)) := by
  rcases le_or_gt t 0 with ht|ht
  · intro x
    refine ⟨0, funext fun i => ?_⟩
    exact ((H.v p).subsingleton_red ht (H.U ⟨i,h,hh⟩ w).obj).elim _ _
  apply joint_of_indep (fun i : s => H.r p t (H.eval ⟨i,h,hh⟩ w)) (fun i => H.eval_surj_red _ _ _ _)
  have hm (I : Band) : (Box.mk I h hh).m ≤ w := (crit _ p).trans hw
  simpa only [H.eval_ker_r (hm _)] using H.tail.period p hs fits hh hw ht

theorem period {x h : ℝ} (hs : Band.Parts s x (x + logp p)) (hh : 0 < h) (t : ℝ) :
    Bijective (Hom.pi fun i : s => H.r p t (H.eval ⟨i,h,hh⟩ (h * logp p))) := by
  apply bij_of_surj (H.joint p hs.apart ⟨x,fun _ => hs.bounds⟩ hh le_rfl t)
  rw [vol_pi, vol_R, H.tail.tape.rank, max_eq_left (mul_pos hh (logp_pos p)).le]
  have hr (i : s) := H.rank_U (crit ⟨i,h,hh⟩ p)
  simp only [vol_R, hr, ← Finset.mul_sum]
  rw [← Finset.attach_eq_univ, Finset.sum_attach s (fun I => (Box.mk I h hh).m),
      hs.sum_m, add_sub_cancel_left]

private theorem subdiv (hs : Band.Parts s B.band.lo B.band.hi)
    (hw : B.h * logp p ≤ w) (t : ℝ) :
    Bijective (Hom.pi fun i : s => H.r p t (H.res (hs.onBand_le i.2) w)) := by
  have bound := B.band.ell_le_logp p
  have fits : ∃ x, ∀ I ∈ s, x ≤ I.lo ∧ I.hi ≤ x + logp p :=
    ⟨B.band.lo, fun I h => ⟨(hs.bounds h).1,
       (hs.bounds h).2.trans (by unfold Band.ell at bound; linarith)⟩⟩
  apply bij_of_surj
  · intro y
    obtain ⟨x,rfl⟩ := H.joint p hs.apart fits B.pos hw t y
    refine ⟨H.r p t (H.eval B w) x, funext fun i => ?_⟩
    rw [Hom.pi_apply, ← Hom.comp_apply, ← r_comp, H.res_eval]
    rfl
  · rw [vol_pi, vol_R, H.rank_U ((crit B p).trans hw)]
    have hr (i : s) := H.rank_U ((crit (B.onBand i) p).trans hw)
    simp only [vol_R, hr, ← Finset.mul_sum]
    rw [← Finset.attach_eq_univ, Finset.sum_attach s (fun I => (B.onBand I).m), hs.sum_onBand_m]

theorem drop_sum (hs : Band.Parts s B.band.lo B.band.hi)
    (ha : B.h * logp p ≤ a) (hab : a ≤ b) (t) :
    (H.rad B p hab).drop (H.v p) t =
      ∑ i ∈ s, (H.rad (B.onBand i) p hab).drop (H.v p) t := by
  rw [← Finset.sum_attach, Finset.attach_eq_univ]
  simp only [drop_len]
  rw [← Cut.len_pi, ← Cut.piMap_ker]
  apply len_ker_sq _ (H.subdiv p hs ha t) (H.subdiv p hs (ha.trans hab) t).1
  exact Hom.ext fun x => funext fun i =>
    DFunLike.congr_fun (H.r_sq p t (H.res_rad (hs.onBand_le i.2) p hab)) x

end OAI.NumberTheory.BSD.C04.TailData
