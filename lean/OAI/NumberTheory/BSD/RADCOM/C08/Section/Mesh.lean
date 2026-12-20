module
public import OAI.NumberTheory.BSD.RADCOM.C08.Section.Cell
public import OAI.NumberTheory.BSD.RADCOM.C08.Section.Task
import OAI.NumberTheory.BSD.RADCOM.C08.Section.MeshAPI
import OAI.NumberTheory.BSD.RADCOM.C08.Section.Scaling
import OAI.NumberTheory.BSD.RADCOM.C08.Core.ActionBundle
import OAI.NumberTheory.BSD.RADCOM.C08.Core.Kernel
import OAI.NumberTheory.BSD.RADCOM.Pressure.Cap
import OAI.NumberTheory.BSD.RADCOM.Pressure.CapMap
import OAI.NumberTheory.BSD.RADCOM.C03.Clear.Batched

namespace OAI.NumberTheory.BSD.RADCOM
open Sheet OAI.NumberTheory.HeckeWeil.AR C09.SoftHard

variable {W : Coh} {G : QGroup} {Φ : CoreAction W G} {R : Rotor W G}

namespace CoreAction
variable {ι : Type} [Fintype ι]


/-- Simultaneous approximation of pressure and lift of competitors
at a finite set of widths. -/
public structure MeshApprox (Φ : CoreAction W G) (A : W.C.Ob) (X : W.G.Cut)
    (p : Pens ι W.G.Cut) (F : Finset ℝ) (ε : ℝ) (S : W.C.Ob) (D : W.G.Cut) : Prop where
  neutral : W.Neutral S
  rank : W.r S = 1
  code : Φ.Code (A * S) D
  approx (z : Z G) {t : ℝ} (ht : t ∈ F) :
    |W.cap (A * S) (Φ.tr (A * S) D z) (z.R*t) -
      ((W.D A).restrict (· ≤ Φ.tr A X z)).P (Φ.trPens A p z) (z.R*t)| ≤ z.R * ε
  lift (z : Z G) {t : ℝ} (ht : t ∈ F) {Y : W.G.Cut}
      (hy : W.Reg A Y) (hle : Y ≤ Φ.tr A X z) :
    ∃ Y', W.Reg (A * S) Y' ∧ Y' ≤ Φ.tr (A * S) D z ∧
      dist Y' (Y * (W.η.ob S).full) ≤ ε ∧
      (W.D A).pObj (Φ.trPens A p z) (z.R*t) Y ≤
        W.deg (A*S) Y' + z.R*t*len Y' + z.R*ε


variable {A : W.C.Ob} {X : W.G.Cut} {p : Pens ι W.G.Cut} {F : Finset ℝ} {ε : ℝ}

private lemma of_cells [Φ.Basic] [Φ.Scaling] [W.Core] [Service.{0}]
    (hx : Φ.Code A X) (hp : p.Nonneg) (hc : ∀ i, Φ.Code A (p.tgt i))
    {h K : ℝ} (hh : 0 ≤ h) (mesh : ∀ i, p.w i ≤ h)
    (hk : 0 ≤ K) (hd : ∀ i, -W.deg A (p.tgt i) ≤ K)
    {m : ℕ} (hm : 0 < m)
    (he : ∀ t ∈ F, error m t h (W.r A) K p.mass ≤ ε ∧ W.r A*h*p.mass ≤ ε ∧
      (K + (1 + max t 0)*W.r A)*h*p.mass ≤ ε)
    {T : ι → W.C.Ob} {J : ι → W.G.Cut}
    (ha : Pairwise (fun i j => (T i).Apart (T j)))
    (hj : ∀ i, Φ.Core (T i) (J i))
    (cell : ∀ i (z : Z G), Cell z.R (p.w i) (T i) (Φ.tr (T i) (J i) z)) :
    ∃ S D, Φ.MeshApprox A X p F ε S D := by
  have n := hx.core.neutral
  have cap : (W.D A).H 0 = 0 := by
    simpa only [n.cap_zero, neg_zero] using (n.bundle.cap_full 0).symm
  let pz (z) := p.map (fun Y => Φ.tr A Y z)
  let V (z) := fun i => Φ.tr (T i) (J i) z

  have b (z : Z G) : Bounds A (pz z) T (V z) z.R h (W.r A) K := by
    apply Setup.bounds
    exact {
      q_pos := z.R_pos
      h_nonneg := hh
      nonneg := hp
      mesh := mesh
      bundle := n.bundle
      reg := fun i => ((hc i).tr z).reg
      rank := le_rfl
      cap := cap.le.trans (mul_nonneg z.R_pos.le hk)
      deg := fun i => by
        change _ - W.deg A (Φ.tr A (p.tgt i) z) ≤ _
        rw [cap, zero_sub, (hc i).deg_tr, ← mul_neg]
        exact mul_le_mul_of_nonneg_left (hd i) z.R_pos.le
      apart := ha
      cell := fun i => cell i z }
  let S := Finset.univ.ten T
  have rank : W.r S = 1 :=
    Finset.ten_induction (fun Y => W.r Y = 1)
      (fun _ _ h k => by rw [W.r_mul,h,k,mul_one]) W.r_one (fun i _ => (cell i 1).rank)
  let D := hard A p.tgt T J X
  have c : Φ.Core (A * S) D := hx.core.hard (fun i => (hc i).core) hj ha
  have tr (z) : Φ.tr (A * S) D z = hard A (pz z).tgt T (V z) (Φ.tr A X z) :=
    hx.core.tr_hard (fun i => (hc i).core) hj ha z
  refine ⟨S,D,Coh.neutral_ten (fun i _ => (hj i).neutral),rank,⟨c,?_⟩,?_,?_⟩
  · rw [← c.tr_one,tr]
    exact ((b 1).shadow (hx.tr 1).reg 0).1

  · intro z t ht
    rw [tr]
    exact ((b z).approx (hx.tr z).reg.le t hm).trans
      (mul_le_mul_of_nonneg_left (he t ht).1 z.R_pos.le)
  · intro z t ht Y hy l
    rw [tr]
    obtain ⟨r,len',obj⟩ := (b z).shadow hy t
    refine ⟨_,r,meets_mono (mul_le_mul_left l _) (fun _ => le_rfl),?_,?_⟩
    · have l' : hard A (pz z).tgt T (V z) Y ≤ Y * (W.η.ob S).full := meets_le_self ..
      change d1 (hard _ _ _ _ _) (_ * _) ≤ ε
      rw [d1_of_le l',Cut.len_mul hy.le le_rfl]
      change len Y * W.r S - _ ≤ _
      rw [rank,mul_one]
      exact len'.trans (he t ht).2.1
    · exact obj.trans (add_le_add_right (mul_le_mul_of_nonneg_left (he t ht).2.2 z.R_pos.le) _)

private lemma MeshApprox.of_refine {n : ℕ} (hn : 0 < n) {S D}
    (h : Φ.MeshApprox A X (p.refine n) F ε S D) :
    Φ.MeshApprox A X p F ε S D := by
  refine ⟨h.neutral,h.rank,h.code,?_,?_⟩
  · intro z t ht
    simpa only [trPens,Pens.map_refine,Pens.scale_refine,Deg.P_refine _ _ hn]
      using h.approx z ht
  · intro z t ht Y hy l
    simpa only [trPens,Pens.map_refine,Pens.scale_refine,Deg.pObj_refine _ _ hn]
      using h.lift z ht hy l

variable [C08.CoreTheory] [C08.SectionTheory]
  [W.Core] [W.Scaled] [R.Law] [R.HasTapes]

private lemma exists_cells (hp : p.Nonneg) :
    ∃ (T : ι → W.C.Ob) (J : ι → W.G.Cut),
      Pairwise (fun i j => (T i).Apart (T j)) ∧ (∀ i, R.action.Core (T i) (J i)) ∧
      ∀ i (z : Z G), Cell z.R (p.w i) (T i) (R.action.tr (T i) (J i) z) := by
  obtain ⟨r,inj⟩ := Countable.exists_injective_nat ι
  obtain ⟨U,u,w,a⟩ := Rotor.HasTapes.exists_tape (R := R) 1 zero_le_one
  let T (i) := U.tag (r i)
  have t i : (T i).Normal R := ⟨u.tag _,a⟩
  choose P _ cell using fun i => (t i).exists_cell w (hp i)

  refine ⟨fun i => (T i).obj, fun i => (T i).ker (P i), ?_, fun i => (t i).core _, ?_⟩
  · intro i j h
    exact Ob.tag_apart _ _ (by exact_mod_cast inj.ne h)
  · intro i z
    rw [(t i).tr_ker]
    exact cell i z

open Filter

variable [Service.{0}]

public lemma Code.exists_mesh (hx : R.action.Code A X) (hp : p.Nonneg)
    (hc : ∀ i, R.action.Code A (p.tgt i)) (F : Finset ℝ) (he : 0 < ε) :
    ∃ S D, R.action.MeshApprox A X p F ε S D := by
  obtain ⟨k,hk⟩ := (Set.finite_range (fun i => -W.deg A (p.tgt i))).bddAbove
  obtain ⟨m,e,hm⟩ := ((eventually_error_le (W.r A) (max k 0) p.mass F he).and
    (eventually_gt_atTop 0)).exists
  obtain ⟨n,b,hn⟩ := (e.and (eventually_gt_atTop 0)).exists
  obtain ⟨T,J,ha,hj,cell⟩ := exists_cells (R := R) (hp.refine n)
  obtain ⟨S,D,h⟩ := of_cells hx (hp.refine n) (fun i => hc i.1)
    (div_nonneg hp.mass_nonneg (by positivity)) (hp.w_refine_le n) (le_max_right k _)
    (fun i => le_max_of_le_left (hk ⟨i.1,rfl⟩)) hm (F := F) (ε := ε)
    (by rw [p.mass_refine hn]; exact b) ha hj cell
  exact ⟨S,D,h.of_refine hn⟩

/-- Pressure scaling from mesh and hard scaling. -/
public lemma mesh_scaling (R : Rotor W G) [R.Law] [R.HasTapes] : R.action.PScaling where
  P_tr {A} n {_ p} hp hc z t := by
    rw [← sub_eq_zero, ← abs_eq_zero]
    refine le_antisymm (le_of_forall_pos_le_add fun ε he => ?_) (abs_nonneg _)
    have zp := z.R_pos
    let u := ε / 2 / z.R
    have ue : z.R * u = ε/2 := mul_div_cancel₀ _ zp.ne'
    obtain ⟨S,D,h⟩ := (n.code_full R.action).exists_mesh hp hc {t} (ε := u) (by unfold u; positivity)
    have a := h.approx 1 (Finset.mem_singleton_self t)
    rw [n.tr_full R.action,Coh.restrict_le_full,h.code.core.tr_one,
      R.action.trPens_one (fun i => (hc i).core),Z.R_one,one_mul,one_mul] at a
    have b := h.approx z (Finset.mem_singleton_self t)
    rw [n.tr_full R.action,Coh.restrict_le_full,h.code.core.cap_tr] at b
    rw [abs_le] at a b ⊢
    constructor
    · linear_combination z.R * a.1 + b.2 + 2 * ue
    · linear_combination z.R * a.2 + b.1 + 2 * ue

end CoreAction
end OAI.NumberTheory.BSD.RADCOM
