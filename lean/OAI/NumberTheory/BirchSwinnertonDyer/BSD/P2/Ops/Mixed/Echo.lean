module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Ops.Mu
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Package
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.PanelBasic
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Synchrony
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Trim
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Dip.Dip
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Pole.Pins

/-!
## Echoing intersections of piece images

Across field levels, the actual mixed images are stable
(`Descends`); they also admit arbitrarily close synchronized
approximations with the panel. Together this will let us echo
all intersection lengths, and hence transport inclusions.

Through an inclusion of rectangles we need synchronization to
persist. We use the common-gate masking apparatus of
[Synchrony](../../Synchrony.lean), working level by level. Our pairs need only
admit arbitrarily close synchronized pairs, for all sufficiently
large levels; the approximating pairs are free to depend on the level.
-/

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Ops.Mixed

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits SharedCat Filter
attribute [local instance 2000] Preorder.smallCategory

variable {K : Type} [Fintype K] [DecidableEq K]
variable {P : K → Pencil} {u : Factorial} (T : TilePackage u P)
variable {X Y : Rectangle K}

public section

abbrev sync (X : Rectangle K) (F) :=
  Synchrony.Sync (fun m => m.AtLevel F) (T.T.mark X) (leaf P u F X)

structure Echo (x : Subobject (T.T.W.obj X)) (y : ∀ F, Subobject (tape P u F X)) : Prop where
  base : Descends y
  approx : ∀ ε : ℝ, 0 < ε → ∀ᶠ F in atTop, ∃ a b,
    sync T X F a b ∧ dist x a < ε ∧ dist (y F) b < ε

variable {T} {x x' : Subobject (T.T.W.obj X)} {y y' : ∀ F, Subobject (tape P u F X)}

namespace Echo

lemma congr (h : Echo T x y) (e : ∀ᶠ F in atTop, y F = y' F) : Echo T x y' where
  base := h.base.congr e
  approx ε hε := by
    filter_upwards [e, h.approx ε hε] with F m
    rw [m]
    exact id

lemma inf (h : Echo T x y) (k : Echo T x' y') :
    Echo T (x ⊓ x') (fun F => y F ⊓ y' F) where
  base := h.base.inf k.base
  approx ε hε := by
    filter_upwards [h.approx _ (half_pos hε), k.approx _ (half_pos hε)] with F m n
    obtain ⟨a,b,hs,ha,hb⟩ := m
    obtain ⟨a',b',hs',ha',hb'⟩ := n
    refine ⟨_, _, hs.inf hs', ?_, ?_⟩
    · apply (dist_triangle _ (a ⊓ x') _).trans_lt
      exact (add_lt_add ((dist_inf_right_le ..).trans_lt ha)
        ((dist_inf_left_le ..).trans_lt ha')).trans_eq (add_halves _)
    · apply (dist_triangle _ (b ⊓ y' F) _).trans_lt
      exact (add_lt_add ((dist_inf_right_le ..).trans_lt hb)
        ((dist_inf_left_le ..).trans_lt hb')).trans_eq (add_halves _)

lemma of_sync (h : Descends y) (s : ∀ᶠ F in atTop, sync T X F x (y F)) : Echo T x y where
  base := h
  approx ε hε := s.mono fun _ t => ⟨_, _, t, by simpa, by simpa⟩

lemma bot : Echo T (X := X) ⊥ (fun _ => ⊥) := of_sync .bot (.of_forall fun _ => Synchrony.sync_bot)

lemma top : Echo T (X := X) ⊤ (fun _ => ⊤) := of_sync .top (.of_forall fun _ => Synchrony.sync_top)

lemma inf_finset {ι : Type*} {s : Finset ι} {x : ι → Subobject (T.T.W.obj X)}
    {y : ∀ F, ι → Subobject (tape P u F X)}
    (h : ∀ i ∈ s, Echo T (x i) (fun F => y F i)) :
    Echo T (s.inf x) (fun F => s.inf (y F)) := by
  induction s using Finset.cons_induction with
  | empty => simpa using top
  | cons i s _ ih =>
    simp only [Finset.inf_cons]
    refine (h i (by simp)).inf (ih ?_)
    exact fun j hj => h j (Finset.mem_cons_of_mem hj)

end Echo

variable [∀ i, (P i).IsArith]

omit [Fintype K] [DecidableEq K] in
lemma on_air (e : Term (Marker P)) :
    ∀ᶠ F in atTop, ∀ m ∈ e.vars, m.AtLevel F :=
  (eventually_all_finset _).mpr fun m _ => by
    cases m with
    | jet i x => exact Pencil.eventually_goodPoint ..
    | pin d => exact d.eventually_atLevel.mono fun _ h _ => h

lemma Echo.gate (e : Term (Marker P)) (t) :
    Echo T ((e.eval (T.T.mark X)).level t) (fun F => (e.eval (leaf P u F X)).level t) :=
  .of_sync (.gate e t) ((on_air e).mono fun _ he => Synchrony.sync_eval _ he t)

variable (T) in
lemma align {F} (h : (std X.1).Valid F) :
    Synchrony.Aligned (fun m => m.AtLevel F) (T.T.mark X) (leaf P u F X) := by
  intro e he t
  by_cases hx : X.Positive
  · rw [T.displays _ hx.2, Canvas.size_eval _ h he,
      Canvas.volume_eq_prod, Rectangle.factor_of_nonneg (fun i => (hx.2 i).le)]
    simp
  · have vp := T.diag.laws.len X
    have vq := tape_len P u F X
    rw [Rectangle.vol_eq_zero.mpr hx] at vp vq
    exact (le_antisymm ((size_le_len _).trans vp.le) (size_nonneg _)).trans
      (le_antisymm (size_nonneg _) ((size_le_len _).trans vq.le))

lemma Echo.size_eq (h : Echo T x y) : ∀ᶠ F in atTop, size x = size (y F) := by
  obtain ⟨r,hr⟩ := h.base.stable
  suffices size x = r from hr.mono fun _ e => this.trans e.symm
  suffices dist (size x) r ≤ 0 from dist_le_zero.mp this
  apply le_of_forall_pos_le_add
  intro ε hε
  obtain ⟨F,e,v,a,b,s,ha,hb⟩ :=
    (hr.and ((std_valid X.1).and (h.approx _ (half_pos hε)))).exists
  rw [zero_add, ← e]
  apply (dist_triangle _ (size a) _).trans
  nth_rw 2 [(align T v).size_eq s]
  rw [dist_comm (size b)]
  exact (add_le_add ((dist_size_le ..).trans ha.le)
    ((dist_size_le ..).trans hb.le)).trans_eq (add_halves _)

lemma Echo.le_iff (h : Echo T x y) (k : Echo T x' y') :
    ∀ᶠ F in atTop, x ≤ x' ↔ y F ≤ y' F := by
  filter_upwards [h.size_eq, (h.inf k).size_eq] with F m n
  rw [← dirDist_eq_zero, ← dirDist_eq_zero, dirDist, dirDist, m, n]

lemma Echo.le (h : Echo T x y) (k : Echo T x' y')
    (e : ∀ᶠ F in atTop, y F ≤ y' F) : x ≤ x' := by
  obtain ⟨F,k,m⟩ := ((h.le_iff k).and e).exists
  exact k.mpr m

lemma Echo.eq (h : Echo T x y) (k : Echo T x' y')
    (e : ∀ᶠ F in atTop, y F = y' F) : x = x' :=
  le_antisymm (h.le k (e.mono fun _ => le_of_eq)) (k.le h (e.mono fun _ => ge_of_eq))

omit [∀ i, (P i).IsArith] in
/-- Echo a piece cut out by an intersection of tests. On the
ordinary side it suffices to check eventual containment in each
test and arbitrarily small finite excesses. -/
lemma Echo.intersection {ι : Type*}
    {z : ι → Subobject (T.T.W.obj X)}
    {w : ∀ F, ι → Subobject (tape P u F X)}
    (d : Descends y)
    (h : ∀ i, Echo T (z i) (fun F => w F i))
    (incl : ∀ i, ∀ᶠ F in atTop, y F ≤ w F i)
    (tight : ∀ ε : ℝ, 0 < ε → ∃ s : Finset ι, ∀ᶠ F in atTop,
      size (s.inf (w F)) ≤ size (y F) + ε) :
    Echo T (⨅ i, z i) y where
  base := d
  approx ε hε := by
    obtain ⟨s,hs⟩ := tight _ (half_pos hε)
    obtain ⟨r,hr,hsr⟩ := (((tendsto_finset_inf z).eventually
      (Metric.ball_mem_nhds _ (half_pos hε))).and (eventually_ge_atTop s)).exists
    have m : Echo T (r.inf z) (fun F => r.inf (w F)) :=
      .inf_finset fun _ _ => h _
    have sub : ∀ᶠ F in atTop, ∀ i ∈ r, y F ≤ w F i :=
      (eventually_all_finset _).mpr fun _ _ => incl _
    filter_upwards [hs, sub, m.approx _ (half_pos hε)] with F hF subF hs
    obtain ⟨a,b,hab,ha,hb⟩ := hs
    refine ⟨a,b,hab, (dist_triangle _ (r.inf z) _).trans_lt ?_,
      (dist_triangle _ (r.inf (w F)) _).trans_lt ?_⟩
    · rw [dist_comm _ (r.inf z)]
      exact (add_lt_add hr ha).trans_eq (add_halves _)
    · refine (add_lt_add_of_le_of_lt ?_ hb).trans_eq (add_halves _)
      rw [dist_comm, dist_eq_size_sub (Finset.le_inf subF), sub_le_iff_le_add']
      exact (size_mono (Finset.inf_mono hsr)).trans hF

end

variable [∀ i, (P i).IsArith]
variable {T} {x : Subobject (T.T.W.obj X)} {y : ∀ F, Subobject (tape P u F X)}

variable (T) in
abbrev duet {F} (h : X ≤ Y) (j : tape P u F X ⟶ tape P u F Y) :=
  Synchrony.LowerPair (T.T.W.incl h) j (fun m => m.AtLevel F)
    (T.T.mark Y) (leaf P u F Y) (T.T.mark X) (leaf P u F X)

omit [∀ i, (P i).IsArith] in
lemma Echo.move_zero (h : X ≤ Y) (j : ∀ F, tape P u F X ⟶ tape P u F Y)
    (hz : ¬X.Positive) :
    Echo T (x.push (T.T.W.incl h)) (fun F => (y F).push (j F)) := by
  have sx : x = ⊥ := size_eq_zero.mp ((size_le_len _).trans
    ((T.diag.laws.len _).trans (Rectangle.vol_eq_zero.mpr hz)).le
    |>.antisymm (size_nonneg _))
  have sy (F) : y F = ⊥ := size_eq_zero.mp ((size_le_len _).trans
    ((tape_len ..).trans (Rectangle.vol_eq_zero.mpr hz)).le
    |>.antisymm (size_nonneg _))
  simp only [sx, sy, Subobject.push_bot]
  exact .bot

lemma Echo.move (a : Echo T x y) (h : X ≤ Y)
    (j : ∀ F, tape P u F X ⟶ tape P u F Y)
    (d : Descends (X := Y) (fun F => (y F).push (j F)))
    (m : ∀ᶠ F in atTop, Mono (j F))
    (l : ∀ᶠ F in atTop, duet T h (j F)) :
    Echo T (x.push (T.T.W.incl h)) (fun F => (y F).push (j F)) where
  base := d
  approx ε hε := by
    filter_upwards [m,l,std_valid Y.1,a.approx ε hε] with F m l v e
    obtain ⟨c,d,s,b,b'⟩ := e
    refine ⟨_, _, ?_, (dist_push_le _ _ _).trans_lt b, (dist_push_le _ _ _).trans_lt b'⟩
    unfold sync Synchrony.Sync
    rw [← closure_closure]
    change Prod.map (Subobject.push (T.T.W.incl h)) (Subobject.push (j F)) (c,d) ∈ _
    refine map_mem_closure ((continuous_push (T.T.W.incl h)).prodMap
      (continuous_push (j F))) s ?_
    rintro ⟨r,t⟩ ⟨g,hg,rfl,rfl⟩
    exact l.sync_level (align T v) g hg 0

open Canvas Synchrony

/-! Through a pure width inclusion: simultaneous gate as for
`trim`; shift every jet argument as usual. -/

section
variable (T)
variable {p : Pole} {a b : K → ℚ} (ha : 0 ≤ a) (h : a ≤ b)
  {F : Level}

abbrev widen (ha : 0 ≤ a) (h : a ≤ b) : Shift a b :=
  ⟨0,b-a,le_rfl,sub_nonneg.mpr h,ha,by simp⟩

abbrev out (ha : 0 ≤ a) (h : a ≤ b) : tape P u F (p,a) ⟶ tape P u F (p,b) :=
  (widen ha h).hom P (cv u F) (std p)

omit [∀ i, (P i).IsArith] [DecidableEq K] [Fintype K] in
lemma widen_offset (i x) :
    (widen ha h).offset P i x = (P i).baseline ((b-a) i) x := by
  simp [Shift.offset, Pencil.baseline_def]


lemma widen_lift (hp : (std p).Valid F) (m : Marker P) (hm : m.AtLevel F) :
    ∃ e : Term (Marker P), (∀ m ∈ e.vars, m.AtLevel F) ∧
      (∀ t, ((e.eval (T.T.mark (p,b))).level t).pull
        (T.T.W.incl (show (p,a) ≤ (p,b) from ⟨le_rfl,h⟩)) =
          (T.T.mark (p,a) m).level t) ∧
      (∀ t, ((e.eval (leaf P u F (p,b))).level t).pull (out ha h) =
        (leaf P u F (p,a) m).level t) := by
  cases m with
  | jet i x =>
    refine ⟨(Term.atom (.jet i x)).shift (-(P i).baseline ((b-a) i) x),
      by simpa using hm, fun t => ?_, fun t => ?_⟩ <;>
      rw [Term.eval, Term.eval, Score.level_shift, sub_neg_eq_add]
    · exact T.diag.laws.pull_jet ..
    · rw [← widen_offset ha h]
      exact (widen ha h).pull_jet (C := cv u F) (P := P) (i := i) (b := x) hp hm t
  | pin d =>
    have : Mono (out ha h : tape P u F (p,a) ⟶ _) := (widen ha h).mono P hp
    refine ⟨.atom (.pin d), by simpa using hm, ?_⟩
    by_cases hd : d.IsPin ∧ 0 < d
    · constructor <;> intro t
      · simp only [Term.eval, Panel.mark, Wire.mark_pin _ _ _ _ hd.1]
        change ((T.T.depth (p,b) d).level t).pull _ = (T.T.depth (p,a) d).level t
        rw [T.diag.laws.depth_level _ hd.2, T.diag.laws.depth_level _ hd.2, Sheet.pull_cut]
        exact Sheet.cut_congr _ _ _ (Prod.ext (inf_eq_left.mpr (Wire.depth_index_le _ hd.2.le t))
          (inf_eq_right.mpr h))
      · exact (widen ha h).pull_pin P hp ⟨hd.1,hm hd⟩ hd.2 t
    simp only [Term.eval, Panel.mark, Wire.mark_pin_of_neg _ _ _ _ hd,
      leaf, Canvas.mark, Count.pinScore_eq_zero hd, Score.level_zero]
    constructor <;> (intro t; split)
    all_goals
      first | rw [Subobject.pull_top]
            | rw [Subobject.pull_bot, Subobject.kernel_eq_bot_iff]; infer_instance

lemma widen_duet (hp : (std p).Valid F)
    (hg : ∀ m ∈ (trim P (b-a)).gate.vars, m.AtLevel F) :
    duet T (show (p,a) ≤ (p,b) from ⟨le_rfl,h⟩) (F := F) (out ha h) := by
  have hm : ((trim P (b-a)).gate.eval (T.T.mark (p,b))).level 0 =
      T.T.W.cut (show (p,a) ≤ (p,b) from ⟨le_rfl,h⟩) :=
    (level_trim_gate _ _ (T.diag.laws.jet_zero _)).trans (T.diag.laws.narrow p h).symm
  have hv : ((trim P (b-a)).gate.eval (leaf P u F (p,b))).level 0 =
      imageSubobject (out ha h (p := p)) := by
    rw [level_trim_gate_fin, out,
      Shift.image _ hp (fun i => (P i).divY.support)]
    · simp only [widen_offset]; rfl
    · exact fun i x hx => (widen_offset ..).trans ((P i).baseline_of_notMem _ hx)
    · exact fun i x hx => hg (.jet i x) ((mem_vars_trim_gate ..).mpr ⟨i,x,hx,rfl⟩)
  refine {
    gate := ⟨_,hg,hm,hv⟩
    bounded_v := fun _ _ => T.diag.mark_bounded ..
    bounded_w := fun _ _ => Canvas.mark_bounded ..
    atom := ?_
    lift := fun m hm => (widen_lift T ha h hp m hm).imp (fun _ k => ⟨k.1,k.2.1⟩)
  }
  intro m hd t
  obtain ⟨e,he,hw,hz⟩ := widen_lift T ha h hp m hd
  rw [← hw, ← hz, Subobject.push_pull, Subobject.push_pull]
  exact .inf (subset_closure ⟨_,hg,hm,hv⟩) (sync_eval _ he _)

end

abbrev ascend (P : K → Pencil) (u : Factorial) (X Y : Rectangle K) F :=
  mu u F X Y (0 : Twist P)

lemma Echo.ascend (a : Echo T x y) (h : X ≤ Y)
    (k : X.Positive → ∀ᶠ F in atTop, duet T h (Mixed.ascend P u X Y F)) :
    Echo T (x.push (T.T.W.incl h))
      (fun F => (y F).push (Mixed.ascend P u X Y F)) := by
  by_cases hz : X.Positive
  · exact a.move h _ (a.base.push (.zero h)) ((Maps.zero h).mono_mu u) (k hz)
  · exact move_zero _ _ hz

public lemma Echo.push (a : Echo T x y) (h : X ≤ Y) (ha : X.1.anchor = Y.1.anchor) :
    Echo T (x.push (T.T.W.incl h)) (fun F => (y F).push (mu u F X Y (0 : Twist P))) := by
  let Z : Rectangle K := (Y.1, X.2)
  have e : X ≤ Z := ⟨h.1,le_rfl⟩
  have f : Z ≤ Y := ⟨le_rfl,h.2⟩
  rw [← T.T.W.incl_trans e f, Subobject.push_comp]
  refine ((a.ascend e ?_).ascend f ?_).congr ?_
  · intro _
    filter_upwards [mu_pin P u h.1 X.2, std_valid X.1, std_valid Y.1] with F m vx vy
    rw [show Mixed.ascend P u X Z F = _ from m]
    exact Dip.lower (T.diag.laws.wire_lengths _) (T.diag.sig_restricts _)
      (cv u F) X.2 vx vy (std_mono h.1) h.1 (std_gap ha)
  · intro hz
    have hw : 0 ≤ X.2 := fun i => (hz.2 i).le
    filter_upwards [mu_shift P u (widen hw h.2) Y.1,
      std_valid Y.1, on_air (trim P (Y.2-X.2)).gate] with F m vy hg
    have k : Mixed.ascend P u Z Y F = out hw h.2 :=
      (mu_clears _ _ (Twist.Clears.shiftX_zero P).symm).trans m
    rw [k]
    exact widen_duet T hw h.2 vy hg
  · filter_upwards [mu_comp u (Maps.zero (P:=P) e) (Maps.zero f)] with F m
    rw [← Subobject.push_comp, Mixed.ascend, Mixed.ascend, m, add_zero]

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Ops.Mixed
