module
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.FrameG
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Section
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Time.Sounding

/-!
# Crossings in a model window

Short directed seams and their slots with markers. Regularity.
-/
@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Time
open _root_.CategoryTheory CategoryTheory Limits SharedCat Filter
open P2 P3.Vol BSD.Bound

variable {C : Context} {W : WX C}
variable {X Y : Daylit W} {d b c : W.T} {R S : W.arch.Cat}


namespace Marker
variable {ι : Type} {u : ι → ℝ}

/-- Depth of the marker. -/
def depth (a : Marker u) : Ctrl u ℝ := mass a.pole

/-- Filter of sufficiently deep markers. -/
def far (u : ι → ℝ) : Filter (Marker u) :=
  comap depth atTop

lemma eventually_far {p : Marker u → Prop} :
    (∀ᶠ a in far u, p a) ↔ ∃ d, ∀ a, d ≤ a.depth → p a := by
  rw [far,(atTop_basis.comap depth).eventually_iff]
  simp

lemma exists_deep (c : Ctrl u ℝ) :
    ∃ a : Marker u, c ≤ a.depth ∧ ∀ i, (a i).times ⊆ Set.Ico 0 1 :=
  deep c.controlled

lemma depth_mono {a b : Marker u} (h : a.pole ≤ b.pole) : a.depth ≤ b.depth :=
  OrderHomClass.mono mass h

instance : NeBot (far u) := by
  refine Filter.neBot_iff.mpr fun e => ?_
  obtain ⟨c,k⟩ := eventually_far.mp (show ∀ᶠ _ in far u, False from by simp [e])
  obtain ⟨a,h,_⟩ := exists_deep c
  exact k a h

lemma eventually_more {p : Marker u → Prop} (h : ∀ᶠ a in far u, p a) :
    ∀ᶠ a in far u, ∀ b : Marker u, a.pole ≤ b.pole → p b := by
  obtain ⟨d,k⟩ := eventually_far.mp h
  exact eventually_far.mpr ⟨d,fun _ ha b e => k b (ha.trans (depth_mono e))⟩

lemma exists_more {p : Marker u → Prop} (h : ∀ᶠ a in far u, p a) (b : Marker u) :
    ∃ a : Marker u, b.pole ≤ a.pole ∧ p a :=
  let ⟨a,k⟩ := (eventually_more h).exists
  ⟨a+b, a.right b, k _ (a.left b)⟩

end Marker

namespace Crossing
variable (e : Crossing W)
  {w : W.α → Wrd W.I} (hw : W.Valid w)

private lemma rooted : W.Rooted false [e.cut] [e.y] := by
  rw [← e.rev_cut]
  exact Rooted.edge e.rev.ne (.seam _ (Ctrl.Capped.of_edge e.rev.short))

include hw

lemma blankG (g : Glass C.R) : (e.tray w).BlankG g :=
  (W.loose_ord g).blankG hw e.rooted.forest

lemma blank : (e.tray w).Blank :=
  e.blankG hw _

lemma blankG_pin (g : Glass C.R) (p : Cut W.P) :
    ((e.tray w).cut (LegTwist.pinCut e.x p)).BlankG g :=
  (W.loose_ord g).blankG hw
    (e.rooted.cons_mark (LegTwist.Mark.pin (i:=e.x) p) (by simp [e.ne])).forest

lemma blankG_at (g : Glass C.R) (a : Marker W.b.u) :
    (e.trayAt w a).BlankG g :=
  e.blankG_pin hw g _

lemma blank_at (a : Marker W.b.u) :
    (e.trayAt w a).Blank :=
  e.blankG_at hw _ a

omit hw

variable (w)

/-- The slot on the crossing, in the exact real realization. -/
abbrev day : Daylit W :=
  (Sh.push (Obj.change W.toArch)).obj ((e.tray w).slotG (.rat _))

/-- Mark on x also. -/
abbrev atDay (a : Marker W.b.u) : Daylit W :=
  (Sh.push (Obj.change W.toArch)).obj ((e.trayAt w a).slotG (.rat _))

/-- Marking at a, glass coefficients.
Warning: the target is the tray slot; also defeq (not at instances)
to `QSlot ((e.tray w).slotG g) [a.atCut e.x]`. -/
def markG (g : Glass C.R) (a : Marker W.b.u) :
    (e.tray w).slotG g ⟶ (e.trayAt w a).slotG g :=
  QSlot.π ((e.tray w).slotG g) [a.atCut e.x]

/-- Marking at a. -/
abbrev mark (a : Marker W.b.u) : e.day w ⟶ e.atDay w a :=
  (Sh.push (Obj.change W.toArch)).map (e.markG w (.rat _) a)

lemma markG_factors (g : Glass C.R) {a b : Marker W.b.u} (h : a.pole ≤ b.pole) :
    ∃ f, e.markG w g b ≫ f = e.markG w g a :=
  ⟨QSlot.shrink ((e.tray w).slotG g) (Marker.atCut_mono _ _ e.x h),
    QSlot.π_res ..⟩

lemma mark_factors {a b : Marker W.b.u} (h : a.pole ≤ b.pole) :
    ∃ g, e.mark w b ≫ g = e.mark w a :=
  let ⟨f,hf⟩ := e.markG_factors w (.rat _) h
  ⟨(Sh.push (Obj.change W.toArch)).map f, by rw [mark,← CategoryTheory.Functor.map_comp,hf]⟩

end Crossing

lemma day_killed {x : W.Tray} {q : Cut W.T} (hq : q ∈ x.ps) :
    QSlot.Killed ((Sh.push (Obj.change W.toArch)).obj (x.slotG (.rat _))) q := by
  let F := (Functor.whiskeringRight (Chart W.I) _ _).obj (Obj.change W.toArch)
  have k : QSlot.Killed (x.slotG (.rat _)) q := QSlot.killed _ hq
  exact fun d => (congrArg F.map (k d)).trans (F.map_zero _ _)

namespace Crossing
variable (e : Crossing W) (w : W.α → Wrd W.I) (a : Marker W.b.u)

lemma killed_day : QSlot.Killed (e.day w) e.cut :=
  day_killed (List.mem_cons_self ..)

lemma killed_atDay : QSlot.Killed (e.atDay w a) e.cut :=
  day_killed (List.mem_cons_of_mem _ (List.mem_cons_self ..))

lemma marked_atDay : Marked (e.atDay w a) e.x :=
  ⟨a,day_killed (List.mem_cons_self ..)⟩

end Crossing

variable {V : WX C} (s : W.Step V)

lemma Marker.tm (a : Marker W.b.u) (x : W.I) :
    s.tm.cut (a.atCut x) = (a.reindex s.r s.linLe.lin).atCut (s.e x) :=
  s.tm_pinCut _ _

lemma _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX.Step.sync (x : W.I) :
    Sync s.tm s.r x (s.e x) :=
  sync_of_reindex _ _ s.linLe.lin (fun _ => Marker.tm s _ x)

lemma Ticks.Allowed.step {g : W.α → Ticks} (h : Ticks.Allowed W.b.u g) :
    Ticks.Allowed V.b.u (g ∘ s.r) :=
  (h.reindex s.r).mono s.linLe.lin.poly

namespace Crossing
variable (e : Crossing W)

def step : Crossing V where
  x := s.e e.x
  y := s.e e.y
  ne := fun h => e.ne (s.e.injective h)
  p := Ctrl.reindex s.r s.linLe.lin e.p
  nonneg j := e.nonneg (s.r j)
  short := e.short.reindex s.r s.linLe.lin

lemma tm : s.tm.cut e.cut = (e.step s).cut :=
  s.tm_edgeCut _ _ _

lemma match_tray {w : W.α → Wrd W.I} {v}
    (hw : s.word w = v) : s.MatchTray (e.tray w) ((e.step s).tray v) :=
  ⟨hw,List.Perm.of_eq (congrArg (fun a => [a]) (e.tm s))⟩

lemma match_at {w : W.α → Wrd W.I} {v}
    (hw : s.word w = v) (a : Marker W.b.u) :
    s.MatchTray (e.trayAt w a) ((e.step s).trayAt v (a.reindex s.r s.linLe.lin)) :=
  (e.match_tray s hw).cut (a.tm s _)

end Crossing

structure ClearSky (W : WX C) : Prop where
  sunlit {x : W.Tray} (hx : x.BlankG (.rat _)) :
    Sunlit ((Sh.push (Obj.change W.toArch)).obj (x.slotG (.rat _)))
  high (e : Crossing W) {w : W.α → Wrd W.I} (hw : W.Valid w)
      (f : Cut W.P) :
    ∀ᶠ d in W.rays.high, ∀ᶠ a in Marker.far W.b.u,
      Sounding (e.mark w a) e f d

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Time
