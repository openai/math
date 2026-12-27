module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Phase.Ready.API
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.RailCoherence
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Snake.Perf.Orchestra

/-!
# Install the seam phases in the arithmetic snake

Homogeneous placements preserve nominal times and scale the fees by the thickness factor.
The phase in the orchestra on each live edge is the physical standard phase.
-/

@[expose] public noncomputable section
set_option maxHeartbeats 40000

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Snake.Perf

open _root_.CategoryTheory CategoryTheory Limits SharedCat P2 _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound P6 P6.Phase Time

lemma times_mul (p : Seam) (a : ℝ) (ha : 0 < a) :
    (a • p).times = p.times :=
  Set.ext (fun _ => exists_congr (fun _ => mul_pos_iff_of_pos_left ha))

lemma envelope_mul {p : Seam} {H S} (h : Envelope p H S) (a : ℝ) (ha : 0 < a) :
    Envelope (a • p) (a * H) S where
  thickness z := (mul_left_comm _ _ _).le.trans
    (mul_le_mul_of_nonneg_left (h.thickness z) ha.le)
  nonneg := mul_nonneg ha.le h.nonneg
  span := by rw [times_mul _ _ ha]; exact h.span

variable {C : Context} {I J : Type} {T : Theme} {v : I → ℝ} {u : J → ℝ}
variable (X : Perf C T v u) (o : Voice)
variable {e : Edge ℝ} {F : List (Edge ℝ)} {P : Rail u}

/-- Physical crossing. -/
@[instance_reducible]
def cross (l : Live (o.axes T) e) : Crossing (X.W o) where
  x := l.src
  y := l.dst
  ne := l.lt'.ne
  p := (X.seam e).val
  nonneg := (X.seam e).property
  short := (X.spoke_ctrl e).short

lemma cuts_cross (l : Live (o.axes T) e) :
    X.cuts (o.axes T) [e] = [(X.cross o l).cut] :=
  congrArg (fun a => [a]) (X.cut_live l)

lemma forced_cross (l : Live (o.axes T) e)
    {w} (hw : (X.W o).Valid w) (r : T.scene.Covers F [e]) :
    Forced (X.cross o l) w (X.cuts (o.axes T) F) := by
  unfold Forced
  rw [← X.cuts_cross]
  exact X.restr_raw o hw r

lemma cross_seam (l : Live (o.axes T) e) (i : J) :
    (X.cross o l).p i = (X.place i).len • (T.clock e).seam :=
  (X.zoom e i).seam

lemma fuel_cross (l : Live (o.axes T) e) :
    charge (X.cross o l) (X.fee e) = X.fuel o l := rfl

lemma free (lit : Lit (o.axes T) F) (fr : Snake.Forest F) :
    Free (X.W o) (X.cuts (o.axes T) F) :=
  FreeForest.base (X.cuts_free _ (fun _ => id) lit fr)

/-- Width, positivity and fee reserve on nominal live edges. -/
structure Funded (P : Rail u) : Prop where
  paid {e : Edge ℝ} (l : Live T.all e) :
    ∃ H, Envelope (T.clock e).seam H (1/2) ∧
      P.Reserve (fun i => (X.place i).len * H) (X.fee e)
  positive {e : Edge ℝ} (l : Live T.all e) : ∀ t ∈ (T.clock e).seam.times, 0 ≤ t

namespace Funded
variable {X} (h : X.Funded P)

include h in
lemma ready (l : Live (o.axes T) e) :
    Ready P (X.cross o l) (X.fee e) (.exp 0) := by
  obtain ⟨H,env,pay⟩ := h.paid l.active
  obtain ⟨a,b,_,width,hb⟩ := env.span
  refine .ordinary ?_ pay ?_ (Fits.const P (max a 0) (fun _ => le_max_right ..))
  · intro i
    rw [X.cross_seam]
    exact envelope_mul env _ (X.place i).len_pos
  · intro i
    rw [X.cross_seam, times_mul _ _ (X.place i).len_pos]
    intro t ht
    obtain ⟨lt,rt⟩ := hb ht
    exact ⟨max_le lt (h.positive l.active t ht),lt_of_le_of_lt rt
      ((show b < a + 1 by linarith only [width]).trans_le
        (add_le_add_left (le_max_left _ _) _))⟩

def glow : X.Glow o (P.paint (X.zone o)) where
  edge l _ hw := (h.ready o l).on hw (forced_single _ _ (X.cuts_cross o l))

lemma descend (l : Live (o.axes T) e)
    {w} (hw : (X.W o).Valid w) (r : T.scene.Covers F [e]) :
    (h.glow o).descend l hw r =
      (h.ready o l).on hw (X.forced_cross o l hw r) :=
  (h.ready o l).descend hw (forced_single _ _ (X.cuts_cross o l)) _ _

lemma lawful : (h.glow o).Lawful where
  central lit fr _ l r _ _ hw hw' _ g := by
    rw [h.descend,h.descend]
    exact (h.ready o l).central (h.ready o l) rfl rfl (X.free o lit fr) hw hw'
      _ _ g le_rfl (add_comm ..).le
  swap lit fr _ _ a b r s _ hw := by
    rw [h.descend,h.descend]
    exact (h.ready o a).swap (h.ready o b) (X.free o lit fr) hw _ _
  tri lit fr _ _ _ a b c r s t _ hw := by
    rw [h.descend,h.descend,h.descend]
    exact (h.ready o a).triangle (h.ready o b) (h.ready o c) rfl rfl rfl (add_zero _)
      (X.free o lit fr) hw _ _ _ _ _

lemma exterior (d : Duet) :
    (h.glow d.left).Exterior (h.glow d.right) (h.glow d.out)
      (P.pair (X.zone d.out) (d.split T)) where
  left w _ l := by
    unfold Perf.pairStack
    simp only [glow]
    exact (h.ready d.left l).pair_left (d := d.split T) (hz := X.zone d.out)
      (h.ready d.out (l.mono (d.left_out T))) rfl rfl
      (X.edgeL w l) (X.cuts_cross ..) rfl (X.cuts_cross ..)
  right w _ l := by
    unfold Perf.pairStack
    simp only [glow]
    exact (h.ready d.right l).pair_right (d := d.split T) (hz := X.zone d.out)
      (h.ready d.out (l.mono (d.right_out T))) rfl rfl
      (X.edgeR w l) (X.cuts_cross ..) rfl (X.cuts_cross ..)

abbrev player : X.Player o where
  P := P.Cat C (o.axes T)
  paint := P.paint (X.zone o)
  glow := h.glow o
  lawful := h.lawful o

/-- Orchestra on the soft rail using exponential phases. -/
abbrev orchestra : X.Orchestra where
  player o := h.player o
  K d := P.tensor (X.zone d.out) (d.split T)
  pair d := P.pair (X.zone d.out) (d.split T)
  σ := P.assoc (X.zone .joint) (Duet.ba.split T) (Duet.al.split T) (Duet.bal.split T)
    (Duet.bal'.split T)
  exterior := h.exterior
  coherent := P.coherent (X.zone .joint) _ _ _ _

lemma phase (σ : State T (o.axes T)) (l : Live (o.axes T) e) :
    (h.orchestra.player o).phase σ l =
      (h.ready o l).on (X.valid_word o σ) (forced_single _ _ (X.cuts_cross _ l)) := rfl

section
variable {I' J' : Type} {v' : I' → ℝ} {u' : J' → ℝ} {Y : Perf C T v' u'}
  {Q : Rail u'} {r : J' → J}

include h in
lemma pass (hr : P.Pass Q r)
    (place : ∀ j, (X.place (r j)).len = (Y.place j).len)
    (fee : ∀ {e : Edge ℝ}, Live T.all e → ∀ j, X.fee e (r j) ≤ Y.fee e j) :
    Y.Funded Q where
  paid l := by
    obtain ⟨H,env,g⟩ := h.paid l
    refine ⟨H,env,(g.pass (fun i =>
      mul_nonneg (X.place i).len_pos.le env.nonneg) hr).mono ?_ (fee l)⟩
    intro j
    exact (congrArg (· * H) (place j)).ge
  positive := h.positive

private lemma crossing_ext {W : WX C} {a b : Crossing W}
    (x : a.x = b.x) (y : a.y = b.y) (p : ∀ i, a.p i = b.p i) :
    a = b := by
  have hp : a.p = b.p := Ctrl.ext (funext p)
  cases a; cases b; cases x; cases y; cases hp; rfl

variable (X Y)
lemma _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Snake.Perf.cross_step (hr : Lin u' (u ∘ r))
    (place : ∀ j, (X.place (r j)).len = (Y.place j).len)
    (l : Live (o.axes T) e) :
    (X.cross o l).step ((X.zone o).step r hr) = Y.cross o l := by
  refine crossing_ext rfl rfl (fun j => ?_)
  change (X.cross o l).p (r j) = _
  rw [cross_seam,cross_seam,place]

end
end Funded
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Snake.Perf
