module
public import OAI.NumberTheory.BSD.RADCOM.C06.Paired.Anti.Clash
public import OAI.NumberTheory.BSD.RADCOM.C06.Paired.Anti.Spectator
public import OAI.NumberTheory.BSD.RADCOM.Pencil.Cut.Rank
import OAI.NumberTheory.BSD.RADCOM.Pencil.Tens
import OAI.NumberTheory.BSD.RADCOM.Cat.LocLen.Basic

/-!
# Upper bound, by rank growth
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.Paired.Player

open Sheet Arr Ob Coh

variable {T : Tower} {W : Coh} [W.Zonal] [EvalTheory] {J : Type}
  {m : Matchup T W J} (L H : Player m)
  (f : HMat ℕ → W.C.Arr)

/-- Arena with spectator. -/
def plus := L.arena.tensR H.z

def cyl (u) := L.cut u * H.z.full

/-- Map from H to L (order of spectator reversed). -/
def cross (u) := f u * H.z.swap L.z

/-- Joint cut in target. -/
def joint (u) := L.cyl H u ⊔ (L.cross H f u).map (H.cyl L u)

private def pull (u) := (L.cross H f u).comap (L.cyl H u)

local notation "v" => W.place m.p

lemma killed_y (hd : 0 ≤ m.d) (u) : (v).Killed m.d (L.y.obj u) :=
  (v).killed_red hd _

lemma killed_z (hd : 0 ≤ m.d) : (v).Killed m.d L.z :=
  (v).killed_red hd _

lemma killed_arena (hd : 0 ≤ m.d) (u) : (v).Killed m.d (L.arena.obj u) :=
  (L.killed_y hd _).mul_right _

lemma killed_plus (hd : 0 ≤ m.d) (u) : (v).Killed m.d ((L.plus H).obj u) :=
  (L.killed_arena hd u).mul_right _

lemma loc (hd : 0 ≤ m.d) (u) : m.ω.len.Local ((L.plus H).obj u).full :=
  (L.killed_plus H hd u).loc _

lemma plus_obj (u) : (L.plus H).obj u = L.y.obj u * L.z * H.z := rfl

variable {L H f} {u : HMat ℕ}

lemma Plays.cyl_le (hL : L.Plays) (H : Player m) (hu : u ∈ L.y.dom) :
    L.cyl H u ≤ ((L.plus H).obj u).full := by
  change L.cut u * H.z.full ≤ (L.arena.obj u * H.z).full
  rw [full_mul]
  exact mul_le_mul' (hL.cut.le hu) le_rfl

namespace Link
variable (h : L.Link H f)
include h

lemma cross_on (hu : u ∈ H.y.dom) :
    L.cross H f u :ₒ (H.plus L).obj u ⟶ (L.plus H).obj u := by
  rw [cross, plus_obj, plus_obj, mul_assoc, mul_assoc]
  exact (h.hom.on hu).mul (swap_on ..)

lemma cross_epi (hu : u ∈ H.y.dom) : (L.cross H f u).Epi :=
  (h.epi hu).mul (iso_swap ..).epi

lemma cross_image (hu : u ∈ H.y.dom) :
    (L.cross H f u).map ((H.plus L).obj u).full = ((L.plus H).obj u).full := by
  rw [map_full (h.cross_on hu).src, (h.cross_epi hu).im, (h.cross_on hu).tgt]

lemma joint_le (hL : L.Plays) (hu : u ∈ H.y.dom) :
    L.joint H f u ≤ ((L.plus H).obj u).full :=
  sup_le (hL.cyl_le H (h.sub hu)) (by rw [← (h.cross_on hu).tgt]; exact map_le_full ..)

private lemma cross_hom :
    (H.plus L).HomOn (L.plus H) (L.cross H f) (H.plus L).dom where
  on := h.cross_on
  natural {u w x} hu hw hx := by
    have on := h.hom.on hu
    have on' := h.hom.on hw
    change L.y.map u w x * L.z.id * H.z.id ⊚ (f u * H.z.swap L.z) =
      f w * H.z.swap L.z ⊚ (H.y.map u w x * H.z.id * L.z.id)
    rwₒ [mul_assoc, mul_assoc (H.y.map ..), ← id_mul, ← id_mul, ← comp_mul_comp,
      ← comp_mul_comp, id_comp, comp_id, h.hom.natural hu hw hx]

private lemma gap_cross (hd : 0 ≤ m.d) (hu : u ∈ H.y.dom) (K) :
    m.ω.len.gap ((L.plus H).obj u).full K =
      m.ω.len.gap ((H.plus L).obj u).full ((L.cross H f u).comap K) := by
  rw [← h.cross_image hu]
  exact m.ω.len.gap_map _ (H.loc L hd u) (by rw [(h.cross_on hu).src]) K

end Link

private lemma Plays.cyl_lex (hd : 0 ≤ m.d) (hL : L.Plays) (hH : H.Plays) :
    (L.plus H).LexCut (L.cyl H) :=
  Place.cut_tensR_red (L.killed_arena hd) hL.cut hH.horiz_bundle

private lemma Plays.gap_cyl (hd : 0 ≤ m.d) (hL : L.Plays) (hH : H.Plays) (hu : u ∈ L.y.dom) :
    m.ω.len.gap ((L.plus H).obj u).full (L.cyl H u) =
      L.cost u * W.r H.horiz :=
  (L.killed_arena hd u).gap_cylinder _ (hL.cut.le hu) hH.horiz_bundle

namespace Clash
variable {s : ℝ} (c : L.Clash H f s)

local notation "gap" => LocLen.gap m.ω.len

include c

private lemma pull_lex : (H.plus L).LexCut (L.pull H f) :=
  (c.lo.cyl_lex c.duration.le c.hi).comap c.link.sub c.link.cross_hom

private lemma joint_gap (hu : u ∈ H.y.dom) :
    gap ((L.plus H).obj u).full (L.joint H f u) =
    H.cost u * W.r L.horiz - gap (L.pull H f u) (H.cyl L u) := by
  have le := c.hi.cyl_le L hu
  have loc := H.loc L c.duration.le u
  rw [c.link.gap_cross c.duration.le hu, joint, comap_sup_map, (c.link.cross_on hu).src,
    inf_eq_left.mpr le, ← c.hi.gap_cyl c.duration.le c.lo hu,
    m.ω.len.gap_eq_sup (loc.of_le (c.pull_lex.le hu)) (loc.of_le le),
    m.ω.len.gap_of_ge le, sub_sub_sub_cancel_right]
  exact m.ω.len.gap_of_ge (sup_le (c.pull_lex.le hu) le)

lemma upper [T.Laws] [Pen.Steps] :
    gap ((L.plus H).obj m.finish).full (L.joint H f m.finish) ≤
    200000 * m.d * s * W.r L.horiz * W.r H.horiz := by
  have hd := c.duration.le
  have start : gap ((L.plus H).obj m.mid).full (L.joint H f m.mid) ≤
      100000 * m.d * s * W.r L.horiz * W.r H.horiz := by
    apply le_trans _ (mul_le_mul_of_nonneg_right c.middle c.hi.horiz_pos.le)
    rw [← c.lo.gap_cyl hd c.hi c.lo.mid]
    exact m.ω.len.gap_anti_right (L.loc H hd _) le_sup_left
  have lex : (H.plus L).Lex :=
    Place.lex_tensR_red (H.killed_arena hd) c.hi.lex c.lo.horiz_bundle
  have monotoneGap := (c.hi.cyl_lex hd c.lo).gap_mono c.pull_lex.toStable lex.toSeparated
    (fun _ _ => H.loc L hd _) c.hi.mid c.hi.finish c.gain
  have g := mul_le_mul_of_nonneg_right c.growth c.lo.horiz_pos.le
  rw [c.joint_gap c.hi.finish]
  rw [c.joint_gap c.hi.mid] at start
  linarith only [start,g,monotoneGap]

end Clash
end OAI.NumberTheory.BSD.RADCOM.Paired.Player
