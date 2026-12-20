module
public import OAI.NumberTheory.BSD.RADCOM.C04.Exact.Proof.Stage
public import OAI.NumberTheory.BSD.RADCOM.C04.Slot.Affine
import OAI.NumberTheory.BSD.RADCOM.C03.Coh.Saturation
import OAI.NumberTheory.BSD.RADCOM.C03.Loc.Red
import OAI.NumberTheory.BSD.RADCOM.C03.Loc.Loss.Basic
import OAI.NumberTheory.BSD.RADCOM.C04.Slot.Period
import OAI.NumberTheory.BSD.RADCOM.C04.Slot.Rank
import OAI.NumberTheory.BSD.RADCOM.C04.Slot.DepthBasic

/-!
# Balanced SES: weak restrictions
-/

public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Sheet
open Ob Arr Filter Topology

section
variable {C : Sheet} {a b c i j q r : C.Arr}

lemma TransportSq.ker_top (h : TransportSq a b i j) (m : j.Mono) :
    a.ker = i.comap b.ker := by
  rw [← ker_comp h.left.tgt, ← h.sq, m.ker_comp h.right.src.symm]

lemma TransportSq.ker_bottom (k : TransportSq b c q r) (h : TransportSq a b i j)
    (l : ShortExact i q) (s : ShortExact j r) (ep : a.Epi) :
    c.ker = q.map b.ker := by
  have e : b.map q.ker = r.ker := by
    rw [← l.eq, ← im_comp, ← h.sq, ep.im_comp h.right.src.symm, s.eq]
  have := k.left
  rwₒ [← l.epi.map_comap (U := c.ker), ← ker_comp, ← k.sq,
    ker_comp k.right.src.symm, ← e, Arr.comap_map]
  rw [inf_eq_left.mpr (by wt), Arr.map_sup, map_ker, sup_bot_eq]

end

namespace Table

variable {W : Coh} [W.Here] {P : GoodSet} {F L R : W.C.RF} {u v : SlotV → W.C.Arr}

lemma Stage.mass_nonneg (h : F.Stage P) (B) : 0 ≤ W.d (F.S B B.mass) :=
  (h.tape.neutral B.mass).eq.ge.trans
    (Coh.Isogeny.d_le ⟨h.bundle_T _, h.bundle_S .., h.valid.eval B _, h.massIso B⟩)

lemma Stage.exists_bound [SlotAffine] (h : L.Stage P) (f : F.WeakRF P)
    (le : ∀ B, W.d (L.S B B.mass) ≤ W.d (F.S B B.mass)) :
    ∃ K, L.Bound K := by
  rcases eq_or_lt_of_le L.ρ_nonneg with z|pos
  · rw [h.ρ_eq_zero_iff.mp z.symm]
    refine ⟨0, fun _ _ => ?_⟩
    rw [ρ_zero, zero_mul, zero_mul]
    exact W.d_zero.le
  obtain ⟨k,bd⟩ := f.bound
  let K := F.ρ * (1 + k) / L.ρ
  have c : L.ρ * K = F.ρ * (1 + k) := by
    unfold K
    rw [mul_div_cancel₀ _ pos.ne']
  refine ⟨K, fun B w => ?_⟩
  calc
    _ = W.d (L.S B B.mass) + L.ρ * B.vol * (w - B.mass) := by
      rw [← h.degree_slope]; ring
    _ ≤ F.ρ * B.vol * (B.allowance + k * B.allowance) + L.ρ * B.vol * w := by
      refine add_le_add ((le B).trans ((bd ..).trans (mul_le_mul_of_nonneg_left ?_ ?_)))
        (mul_le_mul_of_nonneg_left (sub_le_self _ B.mass_nonneg) (mul_nonneg pos.le B.vol_nonneg))
      · gcongr; exact B.mass_le_allowance
      · exact mul_nonneg F.ρ_nonneg B.vol_nonneg
    _ = _ := by linear_combination -B.vol * B.allowance * c

structure Frame (P : GoodSet) (F L R : W.C.RF) (u v : SlotV → W.C.Arr) : Prop where
  left : L.Formed P
  right : R.Formed P
  first : L.IsHom F u
  second : F.IsHom R v
  exact (i) : ShortExact (u i) (v i)

namespace Frame
variable (t : Frame P F L R u v)
include t

section
omit [W.Here]

lemma inj : F.Inj u where
  mono i := (t.exact i).mono
  sat i := by
    rw [(t.exact i).eq]
    exact (t.right.bundle i).saturated_ker (t.second.on i)

lemma d_add (B w) : W.d (F.S B w) = W.d (L.S B w) + W.d (R.S B w) := by
  have e := W.d_shortExact (t.exact (.slot B w))
  rw [(t.first.on _).tgt, (t.first.on _).src, (t.second.on _).tgt] at e
  exact e

lemma rho_add : F.ρ = L.ρ + R.ρ := by
  have e := W.r_shortExact (t.exact (.tape 1))
  rw [(t.first.on _).tgt, (t.first.on _).src, (t.second.on _).tgt] at e
  exact e

end

lemma exact_red (i) (p : W.Place) (d) :
    ShortExact (p.redArr d (u i)) (p.redArr d (v i)) :=
  p.shortExact_redArr d (t.exact i)
    (by rw [(t.second.on i).tgt]; exact t.right.bundle i)

lemma weak [SlotTheory] [SlotAffine] (f : F.WeakRF P) :
    L.WeakRF P ∧ R.WeakRF P := by
  have l := f.stage.pre t.left t.first t.inj
  have r := f.stage.post t.right t.second fun i => (t.exact i).epi
  constructor
  · refine ⟨l.toSharpRF, l.exists_bound f (fun B => ?_), ?_⟩
    · rw [t.d_add]; exact le_add_of_nonneg_right (r.mass_nonneg B)
    · intro p hp d hd B A ha
      filter_upwards [f.crossing hp hd ha] with w hw
      have e (B) :=
        ((t.first.evalSq l.valid f.valid B w).red (W.place p) d).ker_top
          (t.exact_red ..).mono
      rw [e, e]
      exact Arr.comap_mono _ hw
  · refine ⟨r.toSharpRF, r.exists_bound f (fun B => ?_), ?_⟩
    · rw [t.d_add]; exact le_add_of_nonneg_left (l.mass_nonneg B)
    · intro p hp d hd B A ha
      filter_upwards [f.crossing hp hd ha, l.eventually_epi_red_eval hp B hd,
        l.eventually_epi_red_eval hp A hd] with w hw eb ea
      have e (B) :=
        ((t.second.evalSq f.valid r.valid B w).red (W.place p) d).ker_bottom
          ((t.first.evalSq l.valid f.valid B w).red (W.place p) d)
          (t.exact_red ..) (t.exact_red ..)
      rw [e B eb, e A ea]
      exact Arr.map_mono _ hw

end Frame
end Table
end OAI.NumberTheory.BSD.RADCOM.Sheet
