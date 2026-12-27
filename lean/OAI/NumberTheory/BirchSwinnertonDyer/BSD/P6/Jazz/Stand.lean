module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Jazz.Bass

/-!
# Positive stellar settings

Geometry for positive faces. In particular the slot lists match the
stellar pose cuts, the peaks sit above the actual (restored)
tip pitch, and the nominal cabinet geometry matches vertically.
-/

@[expose] public noncomputable section

set_option maxHeartbeats 20000

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Jazz

open _root_.CategoryTheory CategoryTheory SharedCat P2 P4 P4.Snake Perf Dawn Epoch Motion Cabinet

variable {e : Epoch} {T : Theme} {q : ℝ → ℝ}


namespace Clef

abbrev rest (c : Clef) (T : Theme) : Form :=
  match c with
  | .b | .l => 0
  | .y => T.restore

abbrev line (c : Clef) (T : Theme) :=
  Line.single (T := T) (o := c.voice) (c.sub T) (c.here T)

variable (c : Clef) (i : c.Faces T)

lemma reset : crop (c.axes T) (c.rest T) = crop (c.axes T) T.restore :=
  match c with
  | .b => (map_zero _).trans T.crop_restore_b.symm
  | .l => (map_zero _).trans T.crop_restore_l.symm
  | .y => rfl

abbrev tip := (c.line T).tip i

lemma axis : Note (c.axes T) T.posLists (apex i) :=
  ⟨c.in_pos i, c.here T (apex_in i)⟩

lemma tip_eq : c.tip i = .pos (c.axis i) := rfl

end Clef

namespace Era

variable (E : Era e T q)

section

open Log

variable {I J : Type} {v : I → ℝ} {u : J → ℝ}
  (r : Rhythm v) (s : Scale v (Budget.basic u).u)
  (c : Clef) (i : c.Faces T)

@[instance_reducible]
def stand :=
  E.roster s.place ((Budget.basic_lin u).trans s.cost) c i

lemma word :
    (E.perform r s).word (c.tip i) = (E.stand s c i).w :=
  rfl

lemma spoke (x k) :
    (E.stand s c i).spur x k = (E.perform r s).spoke (x,apex i) k := by
  ext g t
  have z := Docking.zoom_plate (s.place k) (c.star i).val x
  exact z.apply g t

private lemma keys :
    ((E.stand s c i).pose.nodes.map Subtype.val) = (fringe i).sort := by
  apply List.SortedLT.eq_of_mem_iff _ (Finset.sortedLT_sort _)
  · intro x
    rw [List.mem_map,Finset.mem_sort]
    exact ⟨by rintro ⟨a,h,rfl⟩; exact ((E.stand s c i).mem_pose _).mp h,
      fun h => ⟨_, (E.stand s c i).lx_pose x h, rfl⟩⟩
  · rw [List.sortedLT_iff_pairwise,List.pairwise_map]
    exact List.sortedLT_iff_pairwise.mp (E.stand s c i).pose_sorted

lemma holes :
    (E.perform r s).cuts (c.axes T) (rays i) = (E.stand s c i).ps := by
  rw [Perf.cuts,rays,arms,← keys E s c,List.map_map,List.map_map,
    (E.stand s c i).ps_eq]
  apply List.map_inj_left.mpr
  intro a ha
  have h : a.val ∈ fringe i := ((E.stand s c i).mem_pose _).mp ha
  have l : Live (c.axes T) (a.val,apex i) :=
    ⟨a.prop,(c.axis i).here,(mem_fringe.mp h).2⟩
  have z : (E.stand s c i).lay.seam a = ((E.perform r s).seam (a.val,apex i)).val :=
    Ctrl.ext (funext fun k =>
      ((E.stand s c i).lay.seam_apply ha k).trans
        (congrArg Spoke.seam (E.spoke r s c i a.val k)))
  apply Subtype.ext
  simp only [Function.comp_apply, Roster.edge]
  rw [Perf.cut_live _ l, WX.Pose.Lays.coe_cut,z]
  rfl

end

variable (c : Clef) (i : c.Faces T)

/-- Global roster. -/
@[instance_reducible] def post := E.stand Grid.scale c i

lemma post_word : E.X.word (c.tip i) = (E.post c i).w := rfl

lemma post_cuts :
    E.X.cuts (c.axes T) (rays i) = (E.post c i).ps :=
  E.holes ..

lemma open_post : (E.post c i).Gate E.deep (E.sky (apex i)) :=
  E.gate Grid.rhythm _ Grid.len_cost c i

lemma open_deeper : (E.post c i).Gate E.deeperX (E.sky (apex i)) :=
  E.gate' Grid.rhythm _ Grid.len_cost c i


lemma mask_nom {I : Type} {v : I → ℝ} (r : Rhythm v) (height : Rise v) :
    (E.song r).cap (apex i) = e.square (E.d r) height ∅ := by
  refine Ctrl.ext (funext fun k => ?_)
  rw [E.cap_pos r (c.in_pos i), e.square_apply]
  rfl

lemma mask :
    E.X.cap (apex i) = (E.post c i).cap E.deep (E.sky (apex i)) ∅ := by
  refine Ctrl.ext (funext fun k => ?_)
  rw [Perf.cap_apply,Roster.cap_val,Wide.Dilation.pole_eq]
  exact congrArg (_ • ·) (congrArg (fun f : Caps Grid.u => f k)
    (E.mask_nom c i _ (E.sky (apex i))))


lemma pitch :
    E.X.height (c.tip i) (c.rest T) = (E.post c i).hat E.deep (E.sky (apex i)) ∅ := by
  erw [height,← E.X.pitch_crop,c.reset,E.X.pitch_crop,Perf.pitch_restore,c.tip_eq,
    Perf.bias_pos,Perf.extra_pole,E.mask c i,Roster.hat_eq]
  rfl

@[instance_reducible] def standBy :=
  home e T q E.zone c i

@[instance_reducible] def treble : PCat (e.region (c.axes T)).stage :=
  (E.standBy c i).y


/-! ## Moving heights -/

lemma deepen_hat (m) :
    (E.post c i).hat E.deeperX (E.sky (apex i)) m ≤
      (E.post c i).hat E.deep (E.sky (apex i)) m :=
  (E.post c i).hat_mono (E.deeper _) le_rfl le_rfl

lemma turn_hat (r : Beat.Turn) (m) :
    (r.reach (E.X.zone c.voice)).tm
        ((E.post c i).hat E.deep (E.sky (apex i)) m) ≤
      (E.post c i).hat E.deep (E.sky (apex i)) m := by
  erw [(E.post c i).hat_pull r.change.budget]
  exact (E.post c i).hat_mono (E.deepen_turn r) (E.sky_turn r _) le_rfl


/-! ## Cabinet portrait -/

variable {R : Ray e.R.W.arch} (h : e.Covers R.G (c.axes T))

@[instance_reducible]
def portrait (_E : Era e T q) (c : Clef) (i : c.Faces T)
    (h : e.Covers R.G (c.axes T)) : e.Portrait R h :=
  ⟨q (apex i), c.star i⟩

lemma portrait_word :
    (E.tour R.toLens).word (c.tip i) = (E.portrait c i h).scene.w := rfl

lemma portrait_cuts :
    (E.tour R.toLens).cuts (c.axes T) (rays i) = (E.portrait c i h).scene.ps :=
  E.holes (visit R.toLens) (Scale.cab lamp R.t) ..

@[instance_reducible] def dome (L : Lens) (x) := E.high (visit L) x

lemma portrait_lit : (E.portrait c i h).Lit (E.swell R.toLens) (E.dome R.toLens (apex i)) :=
  (E.open_post c i).pull (Grid.measure R.toLens).budget


@[instance_reducible] def shade :=
  (E.portrait c i h).crest (E.swell R.toLens) (E.dome R.toLens (apex i))

lemma shade_mono : Monotone (E.shade c i h) :=
  fun _ _ m => e.emblem_mono _ le_rfl le_rfl m

lemma shade_low :
    E.shade c i h ∅ = (E.tour R.toLens).noteHeight (c.tip i) (c.rest T) := by
  symm
  change (E.song (visit R.toLens)).pitch (c.tip i) (c.rest T) = _
  rw [Song.pitch_eq,← level_crop,c.reset,level_crop,← Song.pitch_eq,Song.pitch_restore]
  exact congrArg (fun p => reference e.R lamp (c.axes T) + stake (c.axis i).axis p)
    (E.mask_nom c i (visit R.toLens) (E.dome R.toLens (apex i)))

lemma trace_hat (m) :
    (traceTo h).tm ((E.post c i).hat E.deep (E.sky (apex i)) m) =
      (E.portrait c i h).scene.hat ((E.swell R.toLens).cab R.t) ((E.dome R.toLens (apex i)).cab R.t) m :=
  (E.post c i).hat_pull (Grid.measure R.toLens).budget ..

lemma angle (m) :
    h.tm lamp (E.shade c i h m) =
      (traceTo h).tm ((E.post c i).hat E.deep (E.sky (apex i)) m) := by
  rw [trace_hat]
  exact (E.portrait c i h).tm_hat ..

end Era
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Jazz
