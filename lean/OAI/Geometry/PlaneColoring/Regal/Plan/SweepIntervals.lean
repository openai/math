module
import OAI.Geometry.PlaneColoring.Cover.BlockerProperties

public import OAI.Geometry.PlaneColoring.Regal.Semantics
public import OAI.Geometry.PlaneColoring.Fan.Frame.Angles

/-!
# Sweep intervals
-/

open OAI.Tactic

public section

namespace OAI.Geometry.PlaneColoring.Regal.Plan

open Fan Fan.Schema FiniteModel Filter _root_.Topology
open scoped InnerProductSpace

open Set

variable {p : Plan} (i : p.Slot) {d : D}

@[expose] def Moves (p : Plan) (d : D) : Prop := d.ok p.lot ∧ ¬ fixedPhase p.lot d.j

private lemma fixed_zero (p : Plan) : fixedPhase p.lot 0 := by
  rw [fixedPhase]
  by_cases hm : moving p.lot = 0
  · rw [hm]; decide
  rcases (p.valid.wave hm).2 with h|h <;> rw [h.2] <;> decide

lemma Moves.pos (hd : p.Moves d) : d.j ≠ 0 :=
  fun e => hd.2 (by rw [e]; exact fixed_zero p)

private lemma alternates (hm : moving p.lot ≠ 0) (hd : d.ok p.lot)
    (fix : fixedPhase p.lot d.j) : p.Moves (d.next p.lot) := by
  refine ⟨hd.next,?_⟩
  rcases (p.valid.wave hm).2 with h|h <;> {
    revert d
    simp only [D.ok,D.next,fixedPhase,h.1,h.2]
    decide +kernel }

private lemma same_step (hd : d.ok p.lot) (nz : (d.next p.lot).j ≠ 0) :
    d.j + 1 < h p.lot :=
  not_not.mp fun n => nz (hd.next_other n).1

private lemma prev_data (m : p.Moves d) :
    d.k = (d.prev p.lot).k ∧ d.j.toNat = (d.prev p.lot).j.toNat + 1 := by
  have h := m.1.prev
  have data := h.next_same (same_step h (by rw [m.1.next_prev]; exact m.pos))
  rwa [m.1.next_prev] at data

private lemma prev_lt (m : p.Moves d) : (d.prev p.lot).j < d.j := by
  rw [BitVec.lt_def,(prev_data m).2]
  exact Nat.lt_succ_self _

lemma Moves.left (m : p.Moves d) : p.angle i (d.prev p.lot) < p.angle i d := by
  rw [angle,angle,(prev_data m).1]
  exact add_lt_add_left (i.ordered.lt (prev_lt m) m.1.2) _

private lemma ne_lt {a b : J} (h : a < b) : a ≠ b := by revert a b; decide

private lemma vary (m : p.Moves d) (a : ℝ)
    (lo : ∀ j : J, j < d.j → i.α j < a)
    (hi : ∀ j : J, d.j < j → j < h p.lot → a < i.α j)
    (span : a < i.α 0 + 1) :
    ∃ i' : p.Slot, i'.α d.j = a ∧ p.angle i' (d.prev p.lot) = p.angle i (d.prev p.lot) := by
  let i' : p.Slot := {
    α := Function.update i.α d.j a
    ordered := {
      lt := by
        intro j k jk kh
        rw [Function.update_apply,Function.update_apply]
        split
        · subst j
          rw [ite_eq_right (ne_lt jk).symm]
          exact hi k jk kh
        · split
          · subst k; exact lo j jk
          · exact i.ordered.lt jk kh
      span := by
        intro j jh
        rw [Function.update_of_ne m.pos.symm, Function.update_apply]
        split
        · exact span
        · exact i.ordered.span jh
    }
    fix := by
      intro j hf
      have ne : j ≠ d.j := fun e => m.2 (e ▸ hf)
      rw [Function.update_of_ne ne, i.fix j hf]
  }
  exact ⟨i',Function.update_self ..,
    congrArg (· + _) (Function.update_of_ne (ne_lt (prev_lt m)) _ _)⟩

variable {H : Cover} (s : Pipes.Score H)

@[expose] def Window : D → Set ℝ :=
  fun d => Ioo (p.angle i (d.prev p.lot)) ((p.frame s i).nextAngle d)

lemma Moves.here (m : p.Moves d) : p.angle i d ∈ Window i s d :=
  ⟨m.left i,(p.frame s i).lt_nextAngle m.1⟩

lemma Moves.sweep_to (m : p.Moves d) {θ} (h : θ ∈ Window i s d) :
    ∃ i' : p.Slot, p.angle i' d = θ ∧ p.angle i' (d.prev p.lot) = p.angle i (d.prev p.lot) := by
  obtain ⟨lo,hi⟩ := h
  refine Exists.imp (fun j h => ⟨?_,h.2⟩) (vary i m (θ - d.k.toNat) ?_ ?_ ?_)
  · rw [angle,h.1]; simp
  · intro j hj
    have le : j ≤ (d.prev p.lot).j := by
      rw [BitVec.lt_def,(prev_data m).2] at hj; exact Nat.le_of_lt_succ hj
    have mono : i.α j ≤ i.α (d.prev p.lot).j := (p.frame s i).mono le m.1.prev.2
    rw [angle,← (prev_data m).1] at lo
    linarith
  · intro j hj jh
    have ok : (dir d.k j).ok p.lot := dir_ok.mpr ⟨m.1.k,jh⟩
    have lt : d < dir d.k j := by
      rw [BitVec.lt_def,d.toNat_parts,(dir _ _).toNat_parts,dir_k,dir_j]
      gcongr
      exact hj
    have le := (p.frame s i).nextAngle_le m.1 ok lt
    rw [frame_angle, angle, dir_j,dir_k] at le
    linarith
  · have le := (p.frame s i).next_upper m.1
    rw [frame_angle, angle, D.zero_j,D.zero_k] at le
    rw [show (0:J).toNat = 0 from rfl,Nat.cast_zero,add_zero] at le
    linarith

private lemma adjacent (hd : d.ok p.lot) (m : p.Moves (d.next p.lot)) :
    (p.frame s i).nextAngle d = p.angle i (d.next p.lot) := by
  have h := same_step hd m.pos
  rw [Frame.nextAngle, ite_eq_left h, angle,(hd.next_same h).1, add_zero]; rfl

private lemma some_gap (θ : ℝ) :
    ∃ d : D, d.ok p.lot ∧
      ∃ z ∈ Ico (p.angle i d) ((p.frame s i).nextAngle d), ray z = ray θ := by
  obtain ⟨b,hb,w,hw,e⟩ := (p.frame s i).exists_bin p.valid.lower (θ + 3/2)
  have k := (p.frame s i).bin_bounds hb hw
  rw [frame_angle] at k
  refine ⟨b.dir,hb.dir,w-3/2,⟨by linarith,by linarith⟩,?_⟩
  rw [ray_sub,e,←ray_sub]; simp

lemma letter_in_window (hm : moving p.lot ≠ 0) {x : ℂ} {q : Palette}
    (h : H.Letter x q) : ∃ d : D, p.Moves d ∧ ∃ z ∈ Window i s d, H.Reading x z q := by
  obtain ⟨θ,hθ⟩ := h
  obtain ⟨d,hd,z,⟨lo,hi⟩,e⟩ := some_gap i s θ
  have r := hθ.congr_ray e
  by_cases fix : fixedPhase p.lot d.j
  · have m := alternates hm hd fix
    obtain ⟨w,hw,rw⟩ := ((show ∀ᶠ w in 𝓝[>] z, w ∈ Ioo z ((p.frame s i).nextAngle d)
      from Ioo_mem_nhdsGT hi).and (r.eventually.filter_mono nhdsWithin_le_nhds)).exists
    rw [adjacent i s hd m] at hw
    refine ⟨_,m,w,⟨?_,hw.2.trans (m.here i s).2⟩,rw⟩
    rw [hd.prev_next]
    exact lo.trans_lt hw.1
  · have m : p.Moves d := ⟨hd,fix⟩
    exact ⟨d,m,z,⟨(m.left i).trans_le lo,hi⟩,r⟩

end OAI.Geometry.PlaneColoring.Regal.Plan
