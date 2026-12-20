module
public import OAI.NumberTheory.BSD.RADCOM.C02.Segment.Passive
public import OAI.NumberTheory.BSD.RADCOM.C02.Sep.Clipper

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.Sep.Hall

open OAI.NumberTheory.HeckeWeil AR G

open OAI.NumberTheory.BSD.RADCOM.C02

open OAI.NumberTheory.Transcendence.Schanuel.CAT

variable {H : Hall} {d i j : Slots}

lemma RowMap.trim_eq {f : H.Pt i → H.Pt j} (hf : RowMap f) (z x) :
    f (trim z x) = trim (f z) (f x) := by
  rw [trim, trim, hf.sup, hf.inf, hf.shift_eq, hf.shift_eq]

lemma RowMap.both_eq {f : H.Pt i → H.Pt j} (hf : RowMap f) (x y) :
    both (f x) (f y) = both x y := by
  funext t; rw [both, both, hf.call_eq, hf.call_eq]

private lemma dp_trim (k : Slots) (g : (k.prod d).GLQ)
    {z : H.Pt (d.prod i)} (hz : H.Passive z) (x) :
    H.dp k d i g (trim z x) =
    dist (trim (H.ap k z) (H.ap k x))
      (trim (H.ap k z) (H.act _ g (H.ap k x))) := by
  rw [dp_eq, (H.apRow k).trim_eq, (H.actRow _ g).trim_eq, (hz.ap k).act]

private lemma response_cross (d i k : Slots) (g : (k.prod d).GLQ) (B : H.Pt d) :
    both (H.ap k (H.cross i B)) (H.act _ g (H.ap k (H.cross i B))) =
      H.response d k B g := by
  rw [ap_cross, act_cross]
  exact (H.crossRow i).both_eq ..

private lemma response_swap (D : ℕ) [NeZero D] (B : H.Pt (fins D)) :
    both (H.cross (fins D) B) (H.rep (fins D) B) =
      H.response (fins D) (fins D) B (transpose D) := by
  have h : H.mix (i := (fins D).prod (fins D)) (transpose D)
      (H.rep (fins D) B) = H.cross (fins D) B :=
    by
      have he : (transpose D : ((fins D).prod (fins D)).GLQ) =
          SlotsLA.relabel ℚ (Equiv.prodComm ..) := LinearEquiv.ext fun _ => rfl
      rw [he, mix_relabel]
  change both _ _ = both _ (H.mix _ _)
  rw [h]
  funext t; exact add_comm ..

variable {q : Request}
local notation "dQ" => fins q.D

private lemma clip_upper {B : H.Pt dQ} (hb : H.Clipper q B) (j) :
    H.dp (fins (q.tests j).k) dQ dQ (q.tests j).g
      (trim (H.rep dQ B) (H.cross dQ B)) ≤ eps q.p / 2 + fee q.D (q.tests j).k := by
  rw [dp_trim _ _ (H.passive_rep _ _)]
  exact hb.upper _ _ _ _ (response_cross ..)

private lemma clip_lower {B : H.Pt dQ} (hb : H.Clipper q B) :
    0.18 ≤ H.dp dQ dQ dQ (transpose q.D) (trim (H.rep dQ B) (H.cross dQ B)) := by
  rw [dp_trim _ _ (H.passive_rep _ _)]
  refine hb.lower _ _ _ (response_cross ..) ?_ ?_
  · rw [(H.apRow _).both_eq, response_cross, response_swap]
  · have hp := ((H.passive_rep dQ B).ap dQ).act (transpose q.D)
    rw [response_cross, ← hp, (H.actRow _ _).both_eq, (H.apRow _).both_eq, response_swap]

/-- Centered segment with displacement bounds. -/
structure Segment (H : Hall) (q : Request) where
  i : Slots
  a : H.Pt ((fins q.D).prod i)
  b : H.Pt ((fins q.D).prod i)
  capA : Capped a
  capB : Capped b
  close : a ≤ shift b 20 ∧ shift b (-20) ≤ a
  passive : H.Passive a
  upper (t) (j) :
    H.dp (fins (q.tests j).k) (fins q.D) i (q.tests j).g (chord a b t) ≤
      t * (eps q.p / 2 + fee q.D (q.tests j).k)
  lower (t) :
    0.045 * t ≤ H.dp (fins q.D) (fins q.D) i (transpose q.D) (chord a b t)

lemma Clipper.segment {B : H.Pt dQ} (hB : H.Clipper q B) :
    Nonempty (Segment H q) := by
  let z := H.rep dQ B
  let b := trim z (H.cross dQ B)
  have pc := H.passive_rep dQ B
  have fix (t : ℝ) (g) : H.act dQ g (shift z t) = shift z t := by
    rw [(H.actRow _ _).shift_eq]
    exact congrArg (shift · t) (pc.act g)
  have hb : b ∈ Set.Icc (shift z (-10)) (shift z 10) :=
    ⟨le_sup_right, sup_le inf_le_right (monotone_shift _ (by norm_num))⟩
  have cap {t} := ((H.repRow dQ).capped hB.capped).shift t
  obtain ⟨a, ha, p, min⟩ := circumcenter (fix _) (fix _) hb
  refine ⟨⟨dQ, a, b, cap.of_between cap ha.1 ha.2, cap.of_between cap hb.1 hb.2,
    ⟨?_, ?_⟩, p, fun t j => ?_, fun t => ?_⟩⟩
  · refine ha.2.trans (le_trans ?_ (shift_mono 20 hb.1))
    norm_num [shift_shift]
  · refine (shift_mono (-20) hb.2).trans (le_trans ?_ ha.1)
    norm_num [shift_shift]
  · exact (p.dp_chord _ _ b t).trans
      (mul_le_mul_of_nonneg_left (clip_upper hB j) t.prop.1)
  · have h : 0.09 ≤ dist a b := by
      have k := H.dp_sub_le dQ (transpose q.D) b a
      rw [p.dp, dist_comm] at k
      have l : 0.18 ≤ H.dp dQ dQ dQ (transpose q.D) b := clip_lower hB
      linarith only [k, l]
    let y := chord a b t
    have r := min y (geoconvex_Icc _ _ ha hb t)
      ((1-(t : ℝ)) * dist a b + 2 * H.dp dQ dQ dQ (transpose q.D) y) fun g => by
        refine (dist_triangle _ (H.act dQ g y) _).trans (add_le_add ?_ ?_)
        · rw [(H.actRow _ _).dist_eq, dist_comm]
          exact (dist_chord_right ..).le
        · rw [dist_comm]; exact H.dist_act_le ..
    change 0.045 * (t : ℝ) ≤ H.dp _ _ _ _ y
    linarith only [r, mul_le_mul_of_nonneg_right h t.prop.1]

end OAI.NumberTheory.BSD.RADCOM.Sep.Hall
