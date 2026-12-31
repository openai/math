module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Control.Gate.Paper
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRSOutwardHouseTiny

/-!
# Publishing the laser game

Construct the vertex selection and connectors.

* Along any track, the evaluations constitute a `Reliable` metric
  sequence and so have a shadow to all orders, given by `print`.
  Use this for vertex selection, and also for a whole family.
* In a synchronized family of tracks, at each order there is a
  grid representation. This gives the desired micro-continuity of
  the connector family.
* For connectors between two vertices we start with rebased tracks.
  At both tips **all orders** are retained when producing the
  synchronized family, so its metric shadow at the tip matches
  the corresponding vertex choice up to negligible error.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Control.Gate

set_option autoImplicit false

@[expose] public section

noncomputable section

open scoped Ultra.Grow

open Ultra Cyl Stab.Laser Stab.Laser.GlobalK Games

private lemma shadow {w : Theater} {f g : Hy Fabric}
    (hf : CdPoly w.site.K f) (hg : CdPoly w.site.K g)
    (h : ∀ n, 20 ≤ n → Close w.scale n f g) :
    CdNegl w.site.K (f - g) := by
  have hp := hf.sub hg
  refine hp.negl (fun x => ?_)
  by_cases hz : Ev (x = 0)
  · have e : Ev (‖(f - g) x‖ = 0) := by
      filter_upwards [hz, hp.isCd 0] with _ hz hfg
      rw [hz, hfg.at_zero, norm_zero]
    ugrow [e]
  · exact shadow_iff.mp h x (ev_not.mpr hz)

namespace Ink

variable {R : Type} [AddCommGroup R] [Module ℝ R]
  {i : Ink R} {m : Settle → Maker R} {F : Model} {w : Theater}

private def publish (i : Ink R) (s : Settle) (x : ℕ → ℝ → R) : Fabric :=
  print s.site.K s.site.ticks (fun n => i.eval s (x n))

private def press (i : Ink R) (m : Settle → Maker R) : Press :=
  fun s b => i.publish s (fun n => m s (14 * Way.L) n (Gain.tip b))

/-- A metric is available at a tip: a track is ready for producing
it up to negligible error. We use radius 13 for these tracks. -/
private def Ready (i : Ink R) (w : Theater) (b : Bool) (g : Hy Fabric) : Prop :=
  CdPoly w.site.K g ∧
    ∃ x : ℕ → Hist R, (i.slate w).Track (13 * Way.L) (Gain.tip b) x ∧
      ∀ n, 20 ≤ n → Close w.scale n g (i.read w (x n))

private lemma Scored.score (h : i.Scored w)
    {T : ℝ} (ht : ValidRadius T) {d : Hy Gain} (hd : Limited d)
    {x : ℕ → Hist R} (hx : (i.slate w).Track T d x) :
    i.Score w T d x (i.publish w.settle fun n => x n) := by
  have r : Reliable w.scale w.site.ticks (fun n => i.read w (x n)) := {
    stamp := fun n hn => h.stamp ht hn hd (hx.good n (by omega))
    next := fun n hn => h.shift ht hn hd
      (hx.good n (by omega)) (hx.good (n+1) (by omega)) (hx.shift n (by omega))
  }
  exact ⟨hx, r.print_stamp (fun _ => .of_forall rfl), r.print_close (fun _ => .of_forall rfl)⟩

namespace Valid

variable (h : i.Valid m F) (hw : w.Online)
include h hw

private lemma vertex_score (b : Bool) :
    i.Score w (14 * Way.L) (Gain.tip b)
      (fun n => m w.settle (14 * Way.L) n (Gain.tip b)) (i.press m w.settle b) :=
  (h.scored w hw).score .top (limited_const _)
    ((h.productive w hw).track _ _ ValidRadius.top.range (limited_const _))

private lemma vertex (b : Bool) : F w (Gain.tip b) (i.press m w.settle b) :=
  h.realizes w hw .top (limited_const _) (vertex_score h hw b)

private lemma self (b : Bool) : i.Ready w b (i.press m w.settle b) := by
  have s := h.vertex_score hw b
  have e : Tighten Way.L (14 * Way.L) (13 * Way.L) :=
    ⟨ValidRadius.top.range, ValidRadius.mid.range, by linarith only [Way.L_pos]⟩
  exact ⟨s.stamp.poly, _, (h.productive w hw).restrict e (limited_const _) s.track, s.close⟩

private lemma cross {v : Theater} (hv : v.Online) {b : Bool} (hx : w.Inherits v b) :
    i.Ready w b (i.press m v.settle b) := by
  have s := h.vertex_score hv b
  exact ⟨s.stamp.poly.of_poly_le (le_of_eq hx.poly.symm),
    h.rebase w v b hw hv hx _ s (h.vertex hv b)⟩

private lemma one {b : Bool} {g : Hy Fabric} (hg : i.Ready w b g) :
    ∃ y : Hy Fabric, F w (Gain.tip b) y ∧ CdNegl w.site.K (y - g) := by
  obtain ⟨p, x, hx, c⟩ := hg
  have s := (h.scored w hw).score .mid (limited_const _) hx
  exact ⟨_, h.realizes w hw .mid (limited_const _) s,
    shadow s.stamp.poly p (fun n hn => (s.close n hn).trans (c n hn).symm)⟩

private lemma pair {g : Bool → Hy Fabric} (hg : ∀ b, i.Ready w b (g b)) :
    ∃ f : Hy (Gain → Fabric), Leaf F w f ∧
      ∀ b : Bool, CdNegl w.site.K (f (Gain.tip b) - g b) := by
  choose x t c using (fun b => (hg b).2)
  have e : Tighten Way.L (13 * Way.L) (12 * Way.L) :=
    ⟨ValidRadius.mid.range, ValidRadius.bottom.range, by linarith only [Way.L_pos]⟩
  obtain ⟨z, hz⟩ := (h.productive w hw).span e t
  have k := h.scored w hw

  let f : Hy (Gain → Fabric) := fun d => i.publish w.settle (fun n => z n d)
  have s (d : Hy Gain) (hd : Limited d) :
      i.Score w (12 * Way.L) d (fun n => z n d) (f d) :=
    k.score .bottom hd (hz.track d hd)
  refine ⟨f, ⟨?_, fun hd => h.realizes w hw .bottom hd (s _ hd), ?_⟩, ?_⟩
  · have s₀ := s 0 (limited_const _)
    refine shadow s₀.stamp.poly k.raw.poly (fun n hn => ?_)
    refine (s₀.close n hn).trans (Close.trans (.of_ev ?_) (k.zero n))
    exact .of_forall (congrArg (i.eval w.settle) (hz.origin n (by omega)))
  · intro d d' hd hd' hdif
    refine shadow (s _ hd).stamp.poly (s _ hd').stamp.poly (fun n hn => ?_)
    obtain ⟨grid, hr⟩ := hz.reps n (by omega)
    refine ((s _ hd).close n hn).trans (Close.trans ?_ ((s _ hd').close n hn).symm)
    exact k.family (x := z n) grid .bottom hn hr
      (fun _ hl => (hz.track _ hl).good n (by omega)) d d' hd hd' hdif
  · intro b
    have sb := s (Gain.tip b) (limited_const _)
    refine shadow sb.stamp.poly (hg b).1 (fun n hn => ?_)
    refine (sb.close n hn).trans (Close.trans (.of_ev ?_) (c b n hn).symm)
    exact .of_forall (congrArg (i.eval w.settle) (hz.tip n (by omega) b))

end Valid

private lemma Valid.printed (h : i.Valid m F) : Printed F (i.press m) where
  vertex _ hw := h.vertex hw
  leaf _ hw := h.pair hw (h.self hw)
  edge _ hw _ hv hx := h.pair hw (fun b => h.cross hw (hv b) (hx b))
  single _ _ _ hw hv hx := h.one hw (h.cross hw hv hx)

end Ink

theorem makeAssembler : Assembler where
  publish _ _ _ h := ⟨_, h.printed⟩

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.PRS] attribute [instance] SmoothBranching.PRS.Control.Gate.makeAssembler

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Control.Gate
