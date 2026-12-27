module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Delta.Platform.Escalator
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Delta.Flyer
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Delta.Drive
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Coeff.LocalAccess

/-!
# Identification in the test

On any platform, read the dispatch in the phase test.
For a short edge and matching exponent this works one exponent
at a time. So also for **any** Power selecting it, a.e.-irrelevant
choices off the supported phases.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Delta
open _root_.CategoryTheory CategoryTheory P2 P3.Stars P4 SharedCat

variable {s : Setting} {X : Scene s} {P : Platform s} {i j c d : ℝ}


open Platform Filter

variable {U : Set s.k.Sky}

abbrev Scene.hours (X : Scene s) (U) := s.event X.face (s.time ⁻¹' U)

lemma Scene.hours_meas (X : Scene s) (m : MeasurableSet U) :
    MeasurableSet (X.hours U) :=
  s.expandMeas _ (s.readable m)

namespace Radio

variable (r : Radio s)

abbrev shed (h : r.P.Has X.face) (j d z) (U : Set s.k.Sky) :
    r.bit (r.P.ink j d) (r.P.cuts X) z ⟶ r.bit (r.P.ink j d) (r.P.cuts X) z :=
  (r.screen h (.lead j d) z).cut (X.hours U)

variable {f : WOp (r.P.ink i c) (r.P.ink j d)} {e b}
  (D : r.P.Dispatch X f e b)

/-- Effect of a dispatch on a beam and an event (sensor component
calculation, before restoring the cap). -/
def Effect (v x : s.V) (U : Set s.k.Sky) : Prop :=
  r.beam X i c v r.t ≫ r.act f _ (r.fee D) ≫ r.shed D.covers j d (r.z j b) U =
    r.inc 1 _ ((r.away D).le j) ≫ r.beam X j d x (r.z j b) ≫ r.shed D.covers j d _ U

@[reassoc] lemma beam_inc (z : r.Tz) (a : r.t ≤ z) (x) :
    r.beam X j d x r.t ≫ r.inc _ _ a = r.inc _ _ a ≫ r.beam X j d x z :=
  ((r.y.flash ..).naturality _).symm


lemma shed_inc (m : MeasurableSet U) :
    r.shed D.covers j d r.t U ≫ r.inc _ _ ((r.away D).le j) =
      r.inc _ _ ((r.away D).le j) ≫ r.shed D.covers j d _ U :=
  (r.tint (.lead j d)).raise (r.lit D.covers D.target) r.t_leg (r.z_leg ..) _ (X.hours_meas m)

lemma restore {v x} (m : MeasurableSet U) (t : r.Effect D v x U) :
    r.beam X i c v r.t ≫ r.take D ≫ r.shed D.covers j d r.t U =
      r.beam X j d x r.t ≫ r.shed D.covers j d r.t U := by
  have := r.up_iso D
  rw [← cancel_mono (r.inc _ _ ((r.away D).le j))]
  rw [Category.assoc,Category.assoc,Category.assoc,r.shed_inc D m,
    beam_inc_assoc,← Category.assoc (r.take D),r.take_inc D]
  exact t

variable (G : Blank X .stripe)
  (A : Blank X (.lead i c)) (B : Blank X (.lead j d))

lemma cleared {v x} (a : X.Clear c v) (b' : X.Clear d x)
    (m : MeasurableSet U) (t : r.Effect D v x U) :
    G.beam A v r.n ≫ (s.chip r.n).map (D.mail A B) ≫
        (B.spray r.n).cut (s.time ⁻¹' U) =
      G.beam B x r.n ≫ (B.spray r.n).cut (s.time ⁻¹' U) :=
  let h := B.gives_spray r D.covers (s.readable m)
  ((G.gives_beam A r _ a).comp ((r.gives_take D A B).comp h)).same
    ((G.gives_beam B r _ b').comp h) (r.restore D m t)

end Radio

namespace Platform

abbrev receiver (P : Platform s) (n : ℕ) : Radio s := ⟨P,n⟩

namespace Dispatch

variable {f : WOp (P.ink i c) (P.ink j d)} {e b}
  (D : P.Dispatch X f e b)

def Transfers (g : s.Endo) (U : Set s.k.Sky) : Prop :=
  ∀ v, ∀ᶠ k in atTop, ∀ n,
    (P.receiver n).Effect D (s.boost k v) (s.boost k (g v)) U

variable (A : Blank X (.lead i c)) (B : Blank X (.lead j d))

theorem piece {g : s.Endo} (m : MeasurableSet U) (h : D.Transfers g U) :
    s.peek (D.mail A B) ≫ B.mask.cut U = A.drive B g ≫ B.mask.cut U := by
  apply A.col_ext X.stripe
  intro v
  rw [Blank.col_drive_assoc,s.peek_lift,Blank.mask, MCut.push_cut, Blank.rain,
    Visa.mask_cut, Visa.comp]
  exact s.visa.square_right
    (((X.clear c v).and ((X.clear d (g v)).and (h v))).mono fun _ a =>
      Eventually.of_forall fun n =>
        (P.receiver n).cleared D X.stripe A B a.1 a.2.1 m (a.2.2 n))

lemma whole {g : s.Endo} (h : D.Transfers g Set.univ) :
    s.peek (D.mail A B) = A.drive B g := by
  simpa using D.piece A B .univ h

end Dispatch
end Platform


namespace Radio

variable (r : Radio s)

lemma paint {a : s.J} {e b} (D : r.P.Dispatch X (r.P.paint i i c d a) e b)
    (l : c ≤ d) {v : s.V} (h : X.Clear c v) :
    r.Effect D v (s.ψ a v) U := by
  have q :
      r.beam X i c v r.t ≫ r.act (r.P.paint i i c d a) _ (r.fee D) =
      r.inc _ _ ((r.away D).le i) ≫ r.beam X i d (s.ψ a v) (r.z i b) :=
    r.y.flash_coeff (X.flood r D.covers D.target) l a h ((r.away D).le i)
  rw [Effect,← Category.assoc,q,Category.assoc]

end Radio

lemma Platform.Dispatch.paint {a : s.J} {e b}
    (D : P.Dispatch X (P.paint i i c d a) e b) (l : c ≤ d)
    (A : Blank X (.lead i c)) (B : Blank X (.lead i d)) :
    s.peek (D.mail A B) = A.drive B (s.ψ a) :=
  D.whole A B fun v => (X.clear c v).mono fun k hv n => by
    rw [← s.map_boost]
    exact (P.receiver n).paint D l hv


lemma Platform.Dispatch.dye {e b} (D : P.Dispatch X (P.dye i j c d) e b)
    (z : i = j) (l : c ≤ d)
    (A : Blank X (.lead i c)) (B : Blank X (.lead j d)) :
    s.peek (D.mail A B) = A.drive B 1 := by
  subst j
  rw [D.paint l A B]
  congr 1
  exact LinearMap.ext fun v => Primary.forwardDC_id v

variable {w : Window} {p : s.Power}

/-- Condition for transfer along each power piece. -/
def Setting.Follow (s : Setting) (i j : ℝ) (w : Window) (p : s.Power) :=
  ∀ ⦃r h⦄, s.Match i j w r h → p r = h

lemma Setting.Match.flip {r h} (m : s.Match j i w.transpose r h) :
    s.Match i j w r (-h) := by
  have : s.span i j (-h) r = -s.span j i h r := by simp [Setting.span]; ring
  rw [Setting.Match,this]
  exact (mul_pos_iff_of_pos_left (Real.exp_pos _)).mp m

lemma Setting.Follow.flip (f : s.Follow i j w p) :
    s.Follow j i w.transpose (-p) := by
  intro r h m
  change -(p r) = h
  rw [f m.flip,neg_neg]

lemma Setting.Follow.wind (g : s.Small w) :
    s.Follow i j w (s.wind i j w) :=
  fun _ _ => Setting.wind_match g


variable (u : X.Route i j w)

lemma match_exponent (f : s.Follow i j w p) (h : ℤ) (z) (m : z ∈ X.hours (p ⁻¹' {h}))
    (k) (e : (prism w).val.Matches (z ⟨j,u.right⟩,z ⟨i,u.left⟩) k) :
    h = -k := by
  change (monochrome w).seam.transpose.Matches .. at e
  have b := e.transpose
  rw [Seam.transpose_transpose] at b
  obtain ⟨_,l⟩ := b.spoke
  rw [mono_apply] at l
  change p (s.time (s.expand X.face z)) = h at m
  rw [← m]
  apply f
  simp only [Setting.Match, Setting.span, Setting.time, s.expand_apply z u.left, s.expand_apply z u.right]
  exact l

namespace Radio

variable (r : Radio s)

include u in
lemma kill_prism :
    r.y.Killed (r.cuts (r.P.cuts X))
      (LegTwist.edgeCut (r.P.a j) (r.P.a i) (prism w)) := by
  rw [prism,LegTwist.edgeCut_rev]
  exact r.y.killed (List.mem_map.mpr ⟨_,u.edge r.P,r.rib_eq ..⟩)

-- Keep comparisons of atom and operation definitions away
-- from an instantiated cost.
private lemma effect_atom {g : WOp (r.P.ink i c) (r.P.ink j d)} {e b}
    (D : r.P.Dispatch X g e b)
    (a : WAtom (r.P.ink i c) (r.P.ink j d)) (l : g = a.op)
    {v x}
    (h : ∀ fee,
      r.beam X i c v r.t ≫ (a.eval r.y (r.cuts (r.P.cuts X))).app _ _ fee ≫
          r.shed D.covers j d (r.z j b) U =
        r.inc 1 _ ((r.away D).le j) ≫ r.beam X j d x (r.z j b) ≫ r.shed D.covers j d _ U) :
    r.Effect D v x U := by
  subst g
  have fee : r.t + STw.ofTT s.p a.cost ≤ r.z j b := by
    rw [← WOp.cost_atom]
    exact r.fee D
  exact h fee

include u in
lemma glide {e b} (D : r.P.Dispatch X (r.P.glide i j c d w) e b)
    (l : ReadyToFly w c d) (f : s.Follow i j w p)
    {N} (n : (prism w).val.Horizon s.p X.voltage N)
    {h v} (cv : s.Y.Clear s.p c N v) (cx : X.Clear d (s.spin h v)) :
    r.Effect D v (s.spin h v) (p ⁻¹' {h}) := by
  have ne : (⟨j,u.right⟩ : X.face) ≠ ⟨i,u.left⟩ :=
    fun z => u.ne.symm (congrArg Subtype.val z)
  refine r.effect_atom D
    (WAtom.tran s.Y (r.sel D.covers ⟨j,u.right⟩) (r.sel D.covers ⟨i,u.left⟩)
      d c (prism w) true (s.due w)) rfl (fun fee => ?_)
  refine r.y.flash_tran (E:=prism w) (P:=s.due w) (a:=r.sel D.covers)
    ((mono_spoke w).forward l) ((mono_spoke w).pays_transpose _) n
    (r.lit (q:=.stripe) D.covers trivial) ne (r.kill_prism u)
    (X.flood r D.covers u.right) ((X.flood r D.covers u.left).mono n.le) cx cv
    (X.hours_meas (p.measurableSet_fiber h)) ?_
    r.t_leg (r.z_leg j b) ((r.away D).le j) fee
  intro z m k s
  rw [match_exponent u f h z m k s]
  rfl

end Radio

include u in
theorem Platform.Dispatch.glide {e b} (D : P.Dispatch X (P.glide i j c d w) e b)
    (l : ReadyToFly w c d) (f : s.Follow i j w p)
    (A : Blank X (.lead i c)) (B : Blank X (.lead j d)) :
    s.peek (D.mail A B) = A.turn B p := by
  apply B.check_power p
  intro h
  rw [Blank.turn_piece A B p (p.measurableSet_fiber h) (h:=h) (fun _ _ m => m)]
  apply D.piece A B (p.measurableSet_fiber h)
  intro v
  obtain ⟨N,n⟩ : ∃ N, (prism w).val.Horizon s.p X.voltage N :=
    Seam.exists_horizon (mono_compact w).transpose _ _
  filter_upwards [s.Y.eventually_clear s.p c N v,X.clear d (s.spin h v)] with k cv cx
  rw [← s.map_boost] at cx ⊢
  exact fun m => (P.receiver m).glide u D l f n cv cx

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Delta
