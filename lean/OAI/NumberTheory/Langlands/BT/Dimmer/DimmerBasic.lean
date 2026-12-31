module

public import OAI.NumberTheory.Langlands.BT.Dimmer
public import OAI.NumberTheory.Langlands.BT.Frame.FrameEnds

/-! Restriction to compatible subwindows for bounded points. -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BT.Dimmer

variable {X Y : Type*} [Lattice X] [Ranked X] [BT X] [Lattice Y] [Ranked Y] [BT Y]
  {o : X} {p : Y} (d : Dimmer o p)
  {w : PosReal} {x z : X} {y : Y} {f g : Frame}

def pull (w : PosReal) (u : BTWin o w) : BTWin p w :=
  (d.onto (inf_le_right (a := u))).choose

theorem emb_pull (u : BTWin o w) : d.emb w (d.pull w u) = u ⊓ d.emb w ⊤ :=
  (d.onto inf_le_right).choose_spec

theorem adjoint (w : PosReal) : GaloisConnection (d.emb w) (d.pull w) := by
  intro a b
  rw [← d.le_iff, d.emb_pull, le_inf_iff, d.le_iff]
  simp

@[simp] theorem emb_bot : d.emb w ⊥ = ⊥ := (d.adjoint _).l_bot

theorem emb_injective : Function.Injective (d.emb w) :=
  fun _ _ h => le_antisymm (d.le_iff.mp h.le) (d.le_iff.mp h.ge)

theorem pull_emb (v : BTWin p w) : d.pull w (d.emb w v) = v :=
  d.emb_injective <| (d.emb_pull _).trans (inf_of_le_left (d.le_iff.mpr le_top))

theorem emb_inf (u v : BTWin p w) :
    d.emb w (u ⊓ v) = d.emb w u ⊓ d.emb w v := by
  have h := d.emb_pull (d.emb w u ⊓ d.emb w v)
  rwa [(d.adjoint w).u_inf, d.pull_emb, d.pull_emb,
    inf_of_le_left (inf_le_left.trans (d.le_iff.mpr le_top))] at h

theorem gap_emb (u v : BTWin p w) :
    gap (d.emb w u) (d.emb w v) = gap u v := by
  rw [gap, gap, ← d.emb_inf, d.rk_emb, d.rk_emb]

theorem gap_pull (u v : BTWin o w) :
    gap (d.pull w u) (d.pull w v) ≤ gap u v := by
  rw [← d.gap_emb, d.emb_pull, d.emb_pull]
  calc
    _ = gap (u ⊓ d.emb w ⊤) v := by
      rw [gap, gap, ← inf_assoc]
      rw [inf_of_le_left (inf_le_left.trans inf_le_right)]
    _ ≤ _ := gap_mono_left inf_le_left v

theorem exists_projects (f : Frame) (x : X) : ∃! y, d.projects f x y := by
  refine ⟨f.make (d.pull _ (f.view o x)), ⟨Frame.has_make _, ?_⟩, fun y ⟨hy, e⟩ => ?_⟩
  · rw [Frame.view_make, d.emb_pull]
  · exact hy.make_view.symm.trans (congrArg _ (d.emb_injective (e.trans (d.emb_pull _).symm)))

theorem projects_eq (h : d.projects f x y) : y = f.make (d.pull _ (f.view o x)) :=
  h.1.make_view.symm.trans (congrArg _ (d.emb_injective (h.2.trans (d.emb_pull _).symm)))

theorem view_emb (e : f ≤ g) (u : BTWin p g.w) :
    f.view o (g.make (d.emb g.w u)) = d.emb f.w (f.view p (g.make u)) := by
  rw [← Frame.view_layer e, ← Frame.view_layer e p,
    Frame.view_make, Frame.view_make, d.layer_emb (Frame.fits e)]

theorem view_roof (e : f ≤ g) :
    f.view o (g.make (d.emb g.w ⊤)) = d.emb f.w ⊤ := by
  rw [d.view_emb e, Frame.make_top]
  congr 1
  rw [Frame.view_top_iff (shift_mono_right _ (le_trans f.lo_lt_hi.le e.2))]
  exact shift_mono_right _ e.2

theorem view_projects (e : f ≤ g) (hx : g.Has o x) (h : d.projects g x y) :
    d.emb f.w (f.view p y) = f.view o (x ⊓ g.make (d.emb g.w ⊤)) := by
  rw [← h.1.make_view, ← d.view_emb e, h.2, Frame.make_inf, hx.make_view]

theorem view_projects_of_floor (e : f ≤ g) (hx : g.Has o x) (h : d.projects g x y)
    (a : shift o f.lo ≤ x) :
    d.emb f.w (f.view p y) = f.view o x ⊓ d.emb f.w ⊤ := by
  rw [d.view_projects e hx h, Frame.view_inf_of_floor a, d.view_roof e]

theorem shrink (e : f ≤ g) (hx : f.Has o x) (h : d.projects g x y) :
    d.projects f x y := by
  have g' := hx.mono e
  refine ⟨h.1.of_segments e (fun l le a => ?_) (fun l le a => ?_),
    d.view_projects_of_floor e g' h hx.1⟩
  · apply d.emb_injective
    rw [d.view_projects_of_floor le g' h, hx.view_top a, top_inf_eq]
    exact (shift_mono_right _ (l.lo_lt_hi.le.trans a)).trans hx.1
  · apply d.emb_injective
    rw [d.view_projects le g' h, d.emb_bot]
    apply bot_unique
    exact (l.monotone_view o inf_le_left).trans (hx.view_bot a).le

def snip (x : X) : Y :=
  letI : Inhabited Y := ⟨p⟩
  Classical.epsilon (fun y => ∀ f : Frame, f.Has o x → d.projects f x y)

theorem projects_snip (hx : f.Has o x) : d.projects f x (d.snip x) := by
  have : ∃ y, ∀ g : Frame, g.Has o x → d.projects g x y := by
    obtain ⟨y,h,uniq⟩ := d.exists_projects f x
    refine ⟨y, fun g hg => ?_⟩
    obtain ⟨l,a,b⟩ := exists_ge_ge f g
    obtain ⟨z,hz,_⟩ := d.exists_projects l x
    rw [← uniq z (d.shrink a hx hz)]
    exact d.shrink b hg hz
  exact Classical.epsilon_spec this _ hx

theorem snip_frame (hx : f.Has o x) :
    d.snip x = f.make (d.pull _ (f.view o x)) :=
  d.projects_eq (d.projects_snip hx)

theorem snip_make (f : Frame) (u : BTWin o f.w) :
    d.snip (f.make u) = f.make (d.pull _ u) := by
  rw [d.snip_frame (Frame.has_make _), Frame.view_make]

theorem snip_shift (hx : IsScalarBound o x) (a : ℝ) :
    d.snip (shift x a) = shift (d.snip x) a := by
  obtain ⟨f,h⟩ := (Frame.eventually_has hx).exists
  rw [d.snip_frame h, d.snip_frame (h.move a), Frame.view_move]
  exact Frame.make_move ..

theorem snip_base : d.snip o = p := by
  let f : Frame := ⟨0,1⟩
  have h := d.snip_make f ⊥
  have m : d.pull f.w ⊥ = ⊥ := d.emb_injective (by rw [d.emb_pull, bot_inf_eq, d.emb_bot])
  rw [m, Frame.make_bot, Frame.make_bot] at h
  simpa [f] using h

theorem snip_inf (hx : IsScalarBound o x) (hz : IsScalarBound o z) :
    d.snip (x ⊓ z) = d.snip x ⊓ d.snip z := by
  obtain ⟨f,a,b⟩ := ((Frame.eventually_has hx).and (Frame.eventually_has hz)).exists
  rw [d.snip_frame (a.inf b), d.snip_frame a, d.snip_frame b, a.view_inf b,
    (d.adjoint _).u_inf, Frame.make_inf]

theorem gap_snip (hx : IsScalarBound o x) (hz : IsScalarBound o z) :
    gap (d.snip x) (d.snip z) ≤ gap x z := by
  obtain ⟨f,a,b⟩ := ((Frame.eventually_has hx).and (Frame.eventually_has hz)).exists
  rw [← a.make_view, ← b.make_view, d.snip_make, d.snip_make, Frame.gap_make, Frame.gap_make]
  exact mul_le_mul_of_nonneg_left (d.gap_pull ..) f.w.property.le

open MeasureTheory

theorem d₂_snip (hx : IsScalarBound o x) (hz : IsScalarBound o z) :
    d₂ (d.snip x) (d.snip z) ≤ d₂ x z := by
  have moved {x z : X} (hx : IsScalarBound o x) (hz : IsScalarBound o z) (a : ℝ) :
      gap (d.snip x) (shift (d.snip z) a) ≤ gap x (shift z a) := by
    obtain ⟨f,h⟩ := (Frame.eventually_has hz).exists
    rw [← d.snip_shift hz]
    exact d.gap_snip hx (h.move a).bound
  exact Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left (add_le_add
    (integral_mono (BT.integrable_gap ..) (BT.integrable_gap ..) (moved hz hx))
    (integral_mono (BT.integrable_gap ..) (BT.integrable_gap ..) (moved hx hz))) (by norm_num))

end OAI.NumberTheory.Langlands.BT.Dimmer
