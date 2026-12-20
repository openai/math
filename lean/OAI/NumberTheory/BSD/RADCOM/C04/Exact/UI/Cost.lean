module

public import OAI.NumberTheory.BSD.RADCOM.C03.Loc.Subdivision
public import OAI.NumberTheory.BSD.RADCOM.Cat.Quotient.Basic

/-!
# Duration propagation and comparison of local image codimensions
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.Coh.Place
open Sheet Filter Topology

variable {W : Coh} [W.Strict] (v : W.Place) {d d' : ℝ} {f g i j : W.C.Arr}

def cost (d : ℝ) (f : W.C.Arr) : ℝ :=
  W.charge.codim (v.redArr d f).tgt (v.redArr d f).im

theorem cost_eq (d : ℝ) (f : W.C.Arr) :
    v.cost d f = W.d (v.red d (f.tgt.quot f.im)) := by
  have e : Exact f (f.tgt.proj f.im) := ⟨by wt,(Ob.ker_proj f.im_le_full).symm⟩
  have epi := f.tgt.epi_proj f.im
  have h := v.exact_redArr d e epi
  rw [cost,h.mid,h.eq,Charge.codim,charge_obj,W.d_epi_eq ⟨rfl,rfl⟩ (v.epi_redArr d epi),
    add_sub_cancel_right,tgt_redArr,Ob.tgt_proj]

theorem cost_nonneg (hd : 0 ≤ d) (f : W.C.Arr) : 0 ≤ v.cost d f := by
  rw [cost_eq]
  exact (v.tor_red hd _).d_nonneg


theorem cost_mono_duration (hd : 0 ≤ d) (le : d ≤ d') (f : W.C.Arr) :
    v.cost d f ≤ v.cost d' f := by
  rw [cost_eq,cost_eq,W.d_epi_eq (v.down_on hd le _) (v.epi_down ..)]
  exact le_add_of_nonneg_right (W.charge_nonneg (Arr.ker_le_full _) ((v.tor_red (hd.trans le) (f.tgt.quot f.im)).cut (by wt)))

theorem d_red_add_le (hd : 0 ≤ d) (hd' : 0 ≤ d') (A : W.C.Ob) :
    W.d (v.red (d+d') A) ≤ W.d (v.red d A) + W.d (v.red d' A) := by
  have l : d ≤ d + d' := le_add_of_nonneg_right hd'
  rw [W.d_epi_eq (v.down_on (sub_nonneg.mpr l) (sub_le_self _ hd) A) (v.epi_down ..),
    ← (v.exact_up_down hd l A).eq,add_comm,add_sub_cancel_left]
  refine add_le_add_left ?_ _
  have t := v.tor_red hd A
  rw [← t.d_shift v (d-(d+d')),← src_up,← W.charge_obj,
    ← W.charge.arr_add_ker, ← W.charge.im]
  apply le_add_of_nonneg_right
  exact W.charge_nonneg (Arr.ker_le_full _) ((t.shift v (d-(d+d'))).cut (by wt))

theorem cost_le (hd : 0 ≤ d) {n : ℕ} (l : d ≤ n) (f : W.C.Arr) :
    v.cost d f ≤ n * v.cost 1 f := by
  refine (v.cost_mono_duration hd l f).trans ?_
  clear l
  rw [cost_eq,cost_eq]
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.cast_succ,add_mul,one_mul]
    exact (v.d_red_add_le (by positivity) zero_le_one _).trans (add_le_add_left ih _)

theorem cost_square (hd : 0 ≤ d)
    (l : f.tgt = j.src) (r : i.tgt = g.src)
    (e : j ⊚ f = g ⊚ i) (epi : (v.redArr d j).Epi) :
    v.cost d g ≤ v.cost d f := by
  have t : j.tgt = g.tgt := by rw [← Arr.tgt_comp j f,e,Arr.tgt_comp]
  have l' : (v.redArr d f).im ≤ (v.redArr d j).comap (v.redArr d g).im := by
    rwₒ [← Arr.map_le_iff_le_comap,← Arr.im_comp,← redArr_comp,e,redArr_comp,Arr.im_comp]
    exact Arr.map_le_im ..
  rw [cost,cost,show (v.redArr d g).tgt = (v.redArr d j).tgt by wt,
    ← W.charge.codim_comap_epi epi (by wt),Charge.codim,Charge.codim,
    show (v.redArr d f).tgt = (v.redArr d j).src by wt]
  refine sub_le_sub le_rfl (W.charge_le l' (Arr.comap_le_full ..) ?_)
  rw [(v.tor_red hd j.src).cut (by wt),(v.tor_red hd j.src).cut (by wt)]

theorem cost_post (hd : 0 ≤ d) (epi : j.Epi) (l : f.tgt = j.src) :
    v.cost d (j ⊚ f) ≤ v.cost d f :=
  v.cost_square (i := f.src.id) hd l (by wt) (Arr.comp_id (by wt)).symm (v.epi_redArr d epi)

end OAI.NumberTheory.BSD.RADCOM.Coh.Place
