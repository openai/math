module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Action.Energy.Grades

/-!
# The window lemma and slow propagation

We prove the main energy lemmas in abstract form here, not yet referring
to particular timelines and prices of the actual bootstrap. They support
the uniqueness, persistence and padding steps, and recovering full cost
control from the sharp temporal bounds. Compare ADS `xlocal` and `ydegree`.

* `window`: energy improvement on a window ending at `t`. Uses an incoming
  hypothesis if the actual equations and PEC condition aren't known through
  the whole window. Temporal energies are assumed controlled.
* `table`: propagation from incoming data through a possibly much longer
  interval. Also obtains the needed temporal bounds. It runs over times
  small compared with the inverse low amplitude scale.
* `Trial.estimate`: classical persistence/uniqueness bound on a compact
  interval, derived from `table`.

`V` is the state increment throughout, `Z` the encoded raw curvature.
Energy uses the curvature (`tank`). Converting its temporal norms back to
full state norms is the content of `window`: recover curvature spatial
norms (`save_Z`, `save_W`), then recover all the fields (`Ambient.recover`,
proved first).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Action.Energy

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open scoped RealLinear Ultra.Auction Ultra.Grow

open Ultra MeasureTheory Set CEFE Height
open Adapter (NL)
open scoped FastInstances FastInstances.Normed ContDiff

/-! ## Slab calculus -/

variable {E F : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  {k : ℕ} {σ : Strength} {w v : Box} {r s t b : Hy ℝ}
  {u u' : Hy (ESU → E)}
  {e : Grid} {f g : Hy History}

lemma vol_empty {l r : ℝ} (h : r ≤ l) : iSlabVol (Icc l r) = 0 := by
  rw [iSlabVol, Measure.restrict_eq_zero]
  change (volume.prod area3) (Icc l r ×ˢ north) = 0
  rw [Measure.prod_prod, Real.volume_Icc,
    ENNReal.ofReal_of_nonpos (sub_nonpos.mpr h), zero_mul]

lemma Cost.empty (h : Smooth u) (hw : Ev (w.r ≤ w.l)) : Cost σ w k u b :=
  ⟨h, Strength.rel.zero.pre (.of_ev_eq (hw.mono fun g => by
    simp [Box.fee, Box.vol, Box.I, vol_empty g, dNorm]))⟩

/-- Width `L` backward window. -/
abbrev back (L : ℝ) (t : Hy ℝ) : Box := ⟨t - L,t⟩
abbrev long := back 4

lemma back_wide {L : ℝ} (h : 1/4 ≤ L) : (back L t).Wide :=
  .of_forall (by intro; dsimp [back]; rlinear [h])

lemma back_short {L : ℝ} : (back L t).Short := by
  unfold Box.Short
  simp only [sub_sub_cancel]; ugrow []

lemma back_sub {L R : ℝ} (h : L ≤ R) : (back L t).Sub (back R t) :=
  .of_forall ⟨sub_le_sub_left h _, le_rfl⟩

lemma Cost.memory {T : (ESU → E) → ESU → F} (g : HalfGain T)
    {L R : ℝ} (hL : 0 ≤ L) (hR : L+1 = R)
    (h : Cost σ (back R t) k u b) :
    Cost σ (back L t) (k+1) (T u) b := by
  obtain ⟨C, -, hC⟩ := g.span k L
  refine ⟨h.sm.mono (fun e => g.cm e), h.fee.pre ?_⟩
  refine Bound.trans (y := C * (back R t).fee k u) (.of_le ((back L t).nn _ _) ?_) (by ugrow [])
  filter_upwards [h.sm] with i hu
  simp only [Box.fee, Box.vol, Box.I, ← hR, ← sub_sub]
  exact hC (by rlinear [hL]) (by rlinear []) hu

/-! ## Recovery -/

section

def highRes : NL Res (Tri LorAlg) := linear Res.G ⟨fun _ _ => rfl, fun _ _ => rfl⟩
def connRes : NL Res (Two TAlg) := linear Res.F ⟨fun _ _ => rfl, fun _ _ => rfl⟩

/-- Choice of the Regular case (tame connection norms) or the
Thin case (coefficients close at grade). -/
abbrev Mode (e : Grid) (w : Box) (f : Hy History) :=
  Big w e.top (a f) 1 ∨ e.α ≺ 1

/-- Recovery of the last quadratic term. It has the crucial factor `a`. -/
lemma Ambient.cross_term [RM.LocalPWAPI] [System] [API] [Adapter.SplitAPI]
    (h : Ambient e w f g) (hq : e.A ≺ e.q) (hm : Mode e w f)
    (hp : Tiny w e.top (pair ∘ (f-g)) e.n) :
    Tiny w e.top (cross f - cross g) e.n := by
  have hc := coeff h.short e.top grade.smooth_B₂
  by_cases ha : e.α ≺ 1
  · have h₁ := (Pair.diag hc).act h.avPair h.wide
    have h₂ : Pair e w (cross f) (cross g) (1 * e.α * e.A) := h₁.act (h.fields.clm red) h.wide
    exact h₂.delta.top.save (by ugrow [ha,e.finish])
  have hf := hm.resolve_right ha
  have hqa : 1 ≺ e.q := by ugrow [ha,hq,e.range.1]
  have ht := h.a_charge.save (show _ ≺₀ e.n by ugrow [hqa])
  have hx : Tiny w e.top (red ∘ (f-g)) e.n := ht.prod hp
  have h₁ := (hc.act hf h.wide e.hd le_rfl).act hx h.wide e.hd le_rfl
  have hg := (h.bg.down (show e.top ≤ _ by omega)).clm red
  have h₂ := hg.mult (hc.act ht h.wide e.hd le_rfl) h.wide e.hd le_rfl (app _ _).flip
  apply ((h₁.pay (by ugrow [])).add (h₂.pay (by ugrow [e.range.2.2]))).congr
  apply Ev.of_forall; intro; funext p
  change grade.B₂ _ _ (red (_ - _)) + grade.B₂ _ (_ - _) _ = _
  rw [map_sub, map_sub (grade.B₂ _)]; exact app_split

/-- Recovery hypotheses valid through the final time. -/
structure BoundPair [RM.Primitive] (t : ℝ) (f g : History) : Prop where
  good : ∀ p ∈ iSlab (Iic t), (f p).Good p ∧ (g p).Good p
  variation : PhaseVariation t (f - g)
  gauge : HalfGauged t (f - g)

private lemma Cost.sub_curv {u u' : Hy (ESU → Curv)}
    (h : Tiny w k u b) (g : Tiny w k u' b) : Tiny w k (u-u') b := h.sub g

lemma Cost.split {v : Hy (ESU → F)}
    (h : Tiny w k (fun p => (u p,v p)) b) :
    Tiny w k u b ∧ Tiny w k v b :=
  ⟨h.clm (ContinuousLinearMap.fst ℝ E F), h.clm (ContinuousLinearMap.snd ℝ E F)⟩

private lemma recover_a' [RM.Primitive] [Recovery] {t : ℝ} {u : History}
    (h : PhaseVariation t u) (g : HalfGauged t u) :
    EqOn (halfA₂ (connDiff (a u))) (a u) (iSlab (Iic t)) := by
  rw [show a u = (fun p => (u p).a) from rfl]
  exact (recover_conn h g).symm

lemma family_F (u : History) :
    high u - highDiff (pot ∘ u) = curv ∘ u := by
  rw [show high u = highDiff (pot ∘ u) + curv ∘ u from rfl]
  exact add_sub_cancel_left ..

private lemma recover_F' [RM.Primitive] [Recovery] {t : ℝ} {u : History}
    (h : PhaseVariation t u) (g : HalfGauged t u) :
    EqOn (halfC₃ (highDiff₂ (high u)) - halfR₂ (high u)) (curv ∘ u) (iSlab (Iic t)) :=
  (recover_F h g).symm

variable [RM.LocalPWAPI] [System] [API] [Adapter.SplitAPI]

lemma Ambient.gain_high (h : Ambient e w f g) (hq : e.A ≺ e.q)
    (hw : Tiny w e.k (W f - W g) e.n) :
    Tiny w e.k (high (f-g)) e.n := by
  have hb := (h.bendPair.delta.tag h.wide).top
  apply (hw.sub (hb.save (by ugrow [hq]))).congr
  filter_upwards [h.smf,h.bg.sm] with i hf hg
  rw [W_eq,W_eq,add_sub_add_comm,add_sub_cancel_right,high_sub hf hg]

lemma Ambient.gain_exterior (h : Ambient e w f g) (hq : e.A ≺ e.q)
    (hr : Tiny w e.k (residual f - residual g) e.n)
    (hp : Tiny w e.k (pair ∘ (f-g)) e.n) :
    Tiny w e.k (highDiff₂ (high (f-g))) e.n := by
  have hl := (coeff h.short _ grade.smooth_L₁).act hp h.wide e.hk' le_rfl
  have hn := (h.knotPair.delta.tag h.wide).top
  apply ((hr.clm highRes).add ((hl.pay (by ugrow [])).add
    (hn.save (by ugrow [hq])))).congr
  filter_upwards [h.smf,h.bg.sm] with i hf hg
  rw [high_sub hf hg]
  funext p
  rw [Adapter.highDiff₂_sub ((high_cm hf p).of_le (by decide))
    ((high_cm hg p).of_le (by decide)), exterior_high hf, exterior_high hg,
    add_sub_add_comm, add_sub_add_comm (grade.L₁ _ _), ← map_sub]
  rfl

variable [RM.Primitive]

omit [RM.Primitive] [RM.LocalPWAPI] [System] [API] in
private lemma into_conn {f g : History} (hf : Cm ESU ∞ f) (hg : Cm ESU ∞ g)
    (p : ESU) : (connDiff (a (f-g)) p, dual ((f-g) p)) =
        (connDiff (a f) p, (f p).b) - (connDiff (a g) p, (g p).b) := by
  have hd : connDiff (a (f-g)) p = connDiff (a f) p - connDiff (a g) p := by
    unfold a
    rw [show av ∘ (f-g) = av ∘ f - av ∘ g by exact funext fun _ => map_sub ..]
    exact Adapter.connDiff_sub (((hf.postcomp av.contDiff) p).of_le (by decide))
      (((hg.postcomp av.contDiff) p).of_le (by decide))
  rw [Prod.mk_sub_mk,hd,Pi.sub_apply,map_sub,show ⇑dual = Phase.b from rfl]

lemma Ambient.gain_conn (h : Ambient e w f g) (hq : e.A ≺ e.q) (hm : Mode e w f)
    (hb : Ev (BoundPair w.r f g))
    (hr : Tiny w e.top (residual f - residual g) e.n)
    (hp : Tiny w e.top (pair ∘ (f-g)) e.n) :
    Tiny w e.top (fun p => (connDiff (a (f-g)) p, dual ((f-g) p))) e.n := by
  have hl := (coeff h.short _ grade.smooth_L₂).act hp h.wide e.hd le_rfl
  have hn := h.cross_term hq hm hp
  have hs := h.boot.vals'.sm
  apply (((hr.clm connRes).prod .zero).add ((hl.pay (by ugrow [])).add hn)).eqOn
  · exact hs.mono fun h => (connDiff_cm (h.postcomp av.contDiff)).prodMk
      (h.postcomp dual.contDiff)
  filter_upwards [h.smf,h.bg.sm,hb] with i hf hg hb p hp
  have hp := hb.good p ⟨hp.1.2, hp.2⟩
  dsimp only [Pi.add_apply, Function.comp_apply, Pi.zero_apply]
  rw [into_conn hf hg p, connection hf hp.1, connection hg hp.2,
    add_sub_add_comm, add_sub_add_comm (grade.L₂ _ (pair (f p))),
    Prod.mk_sub_mk, sub_self, show Res.F = ⇑connRes from rfl]
  simp only [Pi.sub_apply, map_sub]

variable [Recovery]

/-- Recovery chain. -/
lemma Ambient.recover (h : Ambient e (long t) f g) (hq : e.A ≺ e.q)
    (hm : Mode e (long t) f)
    (hb : Ev (BoundPair t f g))
    (hr : Tiny (long t) e.top (residual f - residual g) e.n)
    (hw : Tiny (long t) e.k (W f - W g) e.n) :
    Tiny (back 1 t) e.top (V f g) e.n := by
  have hs := h.boot.vals'.sm
  have st : e.k ≤ e.top := Nat.le_succ _
  -- Recover potential and exterior derivative.
  have hu := h.gain_high hq hw
  have pot3 : Tiny (back 3 t) e.top (pot ∘ (f-g)) e.n :=
    (hu.memory gain_halfC₂ (by norm_num) (by norm_num)).eqOn (hs.comp pot.contDiff)
      (hb.mono fun b _ hp => (b.gauge.potential ⟨hp.1.2,hp.2⟩).symm)
  have s3 : (back 3 t).Sub (long t) := back_sub (by norm_num)
  have u3 := hu.shrink s3
  have curv3 : Tiny (back 3 t) e.k (curv ∘ (f-g)) e.n :=
    (u3.sub_curv pot3.high).congr (.of_forall (family_F _))
  have ext3 := (h.shrink s3 (back_wide (by norm_num))).gain_exterior hq
    ((hr.down st).shrink s3) ((pot3.down st).prod curv3)
  -- Recover field strength, then connection exterior derivative and dual.
  have curv2 : Tiny (back 2 t) e.top (curv ∘ (f-g)) e.n :=
    ((ext3.memory gain_halfC₃ (by norm_num) (by norm_num)).sub_curv
      (u3.memory gain_halfR₂ (by norm_num) (by norm_num))).eqOn (hs.comp curv.contDiff)
      (hb.mono fun b _ hp => recover_F' b.variation b.gauge ⟨hp.1.2,hp.2⟩)
  have pair2 : Tiny (back 2 t) e.top (pair ∘ (f-g)) e.n :=
    (pot3.shrink (back_sub (by norm_num))).prod curv2
  have s2 : (back 2 t).Sub (long t) := back_sub (by norm_num)
  have conn2 := (h.shrink s2 (back_wide (by norm_num))).gain_conn hq
    (hm.imp_left fun x => x.shrink s2) hb (hr.shrink s2) pair2
  obtain ⟨curl2, dual2⟩ := conn2.split
  -- Recover connection.
  have a1 : Tiny (back 1 t) (e.top+1) (a (f-g)) e.n :=
    (curl2.memory gain_halfA₂
      (by norm_num) (by norm_num)).eqOn (hs.comp av.contDiff)
      (hb.mono fun b _ hp => recover_a' b.variation b.gauge ⟨hp.1.2,hp.2⟩)
  have x1 : Tiny (back 1 t) e.top (f-g) e.n :=
    (a1.down (Nat.le_succ _)).prod ((dual2.prod pair2).shrink (back_sub (by norm_num)))
  exact x1.graph a1

end

/-! ## Incoming bounds -/

variable [System]

/-- Small curvature energy, known incoming (in particular Dirac
small one order lower). -/
structure Incoming (w : Box) (k : ℕ) (f g : Hy History) (b : Hy ℝ) : Prop where
  raw : Tiny w k (W f - W g) b
  spin : Tiny w k (Z f - Z g) b
  image : Tiny w (k-1) (Height.dir (a f) (Z f - Z g)) b

lemma Incoming.shrink (h : Incoming w k f g b) (s : v.Sub w) :
    Incoming v k f g b :=
  ⟨h.raw.shrink s, h.spin.shrink s, h.image.shrink s⟩

lemma Incoming.pay (h : Incoming w k f g b) (s : b ≲ r) :
    Incoming w k f g r :=
  ⟨h.raw.pay s, h.spin.pay s, h.image.pay s⟩

section
variable [RM.LocalPWAPI] [API]

omit [System] [API] in
lemma Cost.compose [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]
    (h : Big w k u 1) (hw : w.Wide) (hs : w.Short)
    (hk : 3 ≤ k) {H : E → F} (g : ContDiff ℝ ∞ H) :
    Big w k (H ∘ u) 1 :=
  ((h.comp hw hk .rfl (g.sub contDiff_const) (sub_self _)).add
    (Cost.const hs _ (H 0))).congr (.of_forall (funext fun _ => sub_add_cancel ..))

lemma Cost.dir {x : Hy (ESU → Gap)} {z : Hy (ESU → Signal)} (hx : Big w k x 1)
    (hz : Cost σ w k z b) (hw : w.Wide) (hs : w.Short) (hk : 6 ≤ k) :
    Cost σ w (k-1) (Height.dir x z) b :=
  .sum _ fun i =>
    (((hx.compose hw hs (by omega) (symb_smooth i)).act
      ((hz.down (by omega)).deriv i) hw hk (Nat.sub_le ..)).pay (by ugrow []))

variable [Adapter.SplitAPI]

omit [System] [API] [Adapter.SplitAPI] in
lemma Ambient.bg_a (h : Ambient e w f g) :
    Big w e.k (a g) 1 :=
  (h.avPair.bg.down (Nat.le_succ _)).pay e.range.2.2

/-- If the incoming high budget is already tiny, obtain the
incoming curvature estimates. -/
lemma Ambient.incoming (h : Ambient e w f g) (hm : Mode e w f)
    (hn : e.n ≺₀ b) :
    Incoming w e.k f g b := by
  have hz := h.estimate_Z.save hn
  refine ⟨h.estimate_W.save hn, hz, ?_⟩
  rcases hm with hf|ha
  · exact (hf.down (Nat.le_succ _)).dir hz h.wide h.short e.hk'
  · have hg := h.bg_a.dir hz h.wide h.short e.hk'
    exact (((h.switch_cost ha).pay hn.bound).add hg).congr (.of_forall (sub_add_cancel ..))

end

/-! ## Spatial estimate -/

/-- The chosen coefficient is everywhere in the validity band. -/
abbrev Fits (w : Box) (x : Hy (ESU → Gap)) :=
  Ev (∀ p ∈ w.S, ‖x p‖ ≤ band)

lemma Fits.shrink {x : Hy (ESU → Gap)} (h : Fits w x) (s : v.Sub w) : Fits v x := by
  filter_upwards [h,s] with i h s p hp
  exact h p ⟨Icc_subset_Icc s.1 s.2 hp.1,hp.2⟩

lemma Cost.control {x : Hy (ESU → Gap)} (h : Big w k x 1) (hw : w.Wide) (hf : Fits w x) :
    ∃ C : ℝ, Ev (Control k C w.l w.r x) := by
  obtain ⟨C,-,hc⟩ := h.ample
  refine ⟨C, ?_⟩
  filter_upwards [hw,hf,h.sm,hc] with i hw hf hx hc
  exact ⟨by rlinear [hw],hx,hf,(le_abs_self _).trans (by simpa [Box.fee] using hc)⟩

/-- The two temporal derivative norms needed for spatial recovery. -/
def Saved (w : Box) (k : ℕ) (z : Hy (ESU → Signal)) (b : Hy ℝ) : Prop :=
  Tiny w 0 z b ∧ Tiny w 0 (Ederivs (dt k) z) b

lemma spatial [API] {x : Hy (ESU → Gap)} {z : Hy (ESU → Signal)}
    (hx : Big w k x 1) (hw : w.Wide) (hf : Fits w x)
    (hk : 12 ≤ k) (hr : Ev (r ∈ w.I))
    (hp : Ev (∀ p ∈ iSlab (Icc r w.r), pec p (z p)))
    (h : Tiny w (k-1) z b) (ht : Tiny w 0 (Ederivs (dt k) z) b)
    (hd : Tiny w (k-1) (Height.dir x z) b)
    (hi : Tiny ⟨w.l,r⟩ k z b) :
    Tiny w k z b := by
  obtain ⟨a,ha⟩ := hx.control hw hf
  obtain ⟨C,-,hC⟩ := API.spatial hk a
  have hC' := @hC (k-1) (by omega)
  rw [Nat.sub_add_cancel (by omega)] at hC'
  refine ⟨h.sm, Bound.trans_little ?_ ((show C ≲ 1 by ugrow []).mul_little
    (((ht.small.add h.small).add hd.small).add hi.small) |>.trans_bound (by ugrow []))⟩
  refine .of_le (w.nn _ _) ?_
  filter_upwards [ha,h.sm,hr,hp] with i ha hz hr hp
  exact hC' ha hz _ hr.1 hr.2 hp

/-- Principal system hypotheses on the actual part. -/
structure Sound (w : Box) (k : ℕ) (f g : Hy History) (n : Hy ℝ) : Prop where
  align : Ev (∀ p ∈ w.S, aligned p (a f p))
  pec : Ev (∀ p ∈ w.S, pec p ((Z f - Z g) p))
  reco : Tiny w k (recoError f - recoError g) n
  dir : Tiny w k (dirError f - dirError g) n

lemma Sound.shrink (h : Sound w k f g b) (s : v.Sub w) : Sound v k f g b :=
  ⟨(h.align.and s).mono fun h p hp => h.1 p ⟨Icc_subset_Icc h.2.1 h.2.2 hp.1,hp.2⟩,
    (h.pec.and s).mono fun h p hp => h.1 p ⟨Icc_subset_Icc h.2.1 h.2.2 hp.1,hp.2⟩,
    h.reco.shrink s, h.dir.shrink s⟩

namespace Ambient

variable [RM.LocalPWAPI] [API] [Adapter.SplitAPI] (h : Ambient e w f g)
include h

lemma save_Z (hq : e.A ≺ e.q)
    (hf : Fits w (a f)) (hg : Fits w (a g)) (hm : Mode e w f)
    (hr : Ev (r ∈ w.I))
    (hi : Incoming ⟨w.l,r⟩ e.k f g e.n)
    (hs : Sound ⟨r,w.r⟩ e.k f g e.n)
    (ht : Saved w e.k (Z f - Z g) e.n) :
    Tiny w e.k (Z f - Z g) e.n := by
  have hz := h.estimate_Z.compact ht.1 h.wide
    (show e.k - 1 < _ by have := e.hk; omega)
  have s : Box.Sub ⟨r,w.r⟩ w := hr.mono fun h => ⟨h.1,le_rfl⟩
  have dir : Tiny w (e.k-1) (Height.dir (a f) (Z f - Z g)) e.n := by
    apply hi.image.glue
    have hq := h.source.low.save (show _ ≺₀ e.n by ugrow [hq])
    have hd : Tiny ⟨r,w.r⟩ (e.k-1) (force (a f) (Z f - Z g)) e.n :=
      ((hq.shrink s).add (hs.dir.down (Nat.sub_le ..))).congr (.of_forall (sub_add_cancel ..))
    exact (hd.add ((hz.shrink s).clm B₀)).congr (.of_forall (funext fun _ => sub_add_cancel ..))
  rcases hm with reg|thin
  · exact spatial (reg.down (Nat.le_succ _)) h.wide hf e.hk hr hs.pec hz ht.2 dir hi.spin
  · exact spatial h.bg_a h.wide hg e.hk hr hs.pec hz ht.2
      ((dir.sub (h.switch_cost thin)).congr (.of_forall (sub_sub_cancel ..))) hi.spin

lemma save_W (hq : e.A ≺ e.q) (hm : Mode e w f)
    (hr : Ev (r ∈ w.I))
    (hi : Incoming ⟨w.l,r⟩ e.k f g e.n)
    (hs : Sound ⟨r,w.r⟩ e.k f g e.n)
    (hz : Tiny w e.k (Z f - Z g) e.n) :
    Tiny w e.k (W f - W g) e.n := by
  have hc := h.change API.smooth_reco
  have h₁ : Tiny w e.k (fun p => reco (a f p) ((Z f - Z g) p)) e.n := by
    rcases hm with reg|thin
    · have hf := reg.compose h.wide h.short (le_trans (by decide) e.hd) API.smooth_reco
      exact (hf.act hz h.wide e.hd (Nat.le_succ _)).pay (by ugrow [])
    · have hg := (h.full API.smooth_reco).bg.act hz h.wide e.hd (Nat.le_succ _)
      have hd := h.tag_Z.soft hc h.wide (app _ _)
      exact ((hd.top.save (by ugrow [thin])).add (hg.pay (by ugrow []))).congr
        (.of_forall (funext fun _ => sub_add_cancel ..))
  have h₂ := hc.right (h.bg_Z.down (Nat.le_succ _)) h.wide (app _ _)
  have h₃ := h₁.add ((h₂.tag h.wide).top.save (by ugrow [hq,e.range.1]))
  have s : Box.Sub ⟨r,w.r⟩ w := hr.mono fun h => ⟨h.1,le_rfl⟩
  apply hi.raw.glue
  apply (hs.reco.add (h₃.shrink s)).congr
  apply Ev.of_forall; intro; funext p
  change (W f p - reco (a f p) _ - (W g p - reco (a g p) _)) +
    (reco (a f p) (_ - _) + (reco (a f p) - reco (a g p)) _) = _
  rw [app_split, sub_sub_sub_comm, sub_add_cancel]
  rfl

end Ambient

/-- Left end of the actual suffix. -/
abbrev pivot (r t : Hy ℝ) : Hy ℝ := max (t - 4) r

abbrev tail (r t : Hy ℝ) : Box := ⟨pivot r t,t⟩

omit [System] in
lemma tail_sub : (tail r t).Sub (long t) :=
  .of_forall ⟨le_max_left ..,le_rfl⟩

omit [System] in
/-- Saved energy via overlapping past/end windows. -/
lemma Saved.patch {z : Hy (ESU → Signal)} (hr : Ev (r ≤ t))
    (hi : Tiny (long r) k z b) (ht : Saved (tail r t) k z b) :
    Saved (long t) k z b := by
  have cov : Ev ((long t).I ⊆ (long r).I ∪ (tail r t).I) :=
    hr.mono fun h _ hx => (le_total _ _).imp
      (fun g => ⟨le_trans (sub_le_sub_right h _) hx.1,g⟩)
      (fun g => ⟨max_le hx.1 g,hx.2⟩)
  exact ⟨(hi.down (Nat.zero_le _)).join ht.1 cov, (hi.eds _ (by simp [dt])).join ht.2 cov⟩

section

variable [RM.LocalPWAPI] [API] [Adapter.SplitAPI]

lemma Ambient.empty (h : Ambient e w f g) (hr : Ev (r ≤ s)) :
    Incoming ⟨s,r⟩ e.k f g e.n :=
  ⟨.empty h.estimate_W.sm hr, .empty h.estimate_Z.sm hr,
    .empty (((h.smf.comp av.contDiff).and h.estimate_Z.sm).mono
      fun h => API.cm_dir h.1 h.2) hr⟩

/-- The window lemma. Improve boot bounds on the full state, if
temporal curvature energies are small. May overlap the initial
region: in that case pay incoming costs. -/
lemma window [RM.Primitive] [Recovery]
    (h : Ambient e (long t) f g) (hq : e.A ≺ e.q) (hm : Mode e (long t) f)
    (hb : Ev (BoundPair t f g))
    (hres : Tiny (long t) e.top (residual f - residual g) e.n)
    (hf : Fits (long t) (a f)) (hg : Fits (long t) (a g))
    (hr : Ev (r ≤ t))
    (hi : Ev (t-4 ≤ r) → Incoming (long r) e.k f g e.n)
    (hs : Sound (tail r t) e.k f g e.n)
    (ht : Saved (long t) e.k (Z f - Z g) e.n) :
    Tiny (back 1 t) e.top (V f g) e.n := by
  have hp : Ev (pivot r t ∈ (long t).I) :=
    hr.mono fun h => ⟨le_max_left ..,max_le (sub_le_self _ (by norm_num)) h⟩
  have hinc : Incoming ⟨t-4,pivot r t⟩ e.k f g e.n := by
    by_cases hle : Ev (t-4 ≤ r)
    · exact (hi hle).shrink ((hr.and hle).mono fun h =>
        ⟨sub_le_sub_right h.1 _,max_le h.2 le_rfl⟩)
    · exact h.empty ((ev_not.mpr hle).mono fun h => max_le le_rfl (le_of_not_ge h))
  exact h.recover hq hm hb hres
    (h.save_W hq hm hp hinc hs (h.save_Z hq hf hg hm hp hinc hs ht))

end

/-! ## Propagating tank bounds -/

section

omit [System]

private lemma drift_aux (z : ℝ → ℝ) (n : ℕ) {r s : ℝ} (hrs : r ≤ s) (hd : s-r ≤ n) :
    ∃ x y, r ≤ x ∧ x ≤ y ∧ y ≤ s ∧ y-x ≤ 1 ∧
      z s - z r ≤ (n : ℝ) * max (z y - z x) 0 := by
  induction n generalizing s with
  | zero =>
    push_cast at hd
    obtain rfl : r = s := by rlinear [hrs,hd]
    exact ⟨r,r,le_rfl,le_rfl,le_rfl,by simp,by simp⟩
  | succ n ih =>
    let t := max r (s - 1)
    have rt : r ≤ t := le_max_left ..
    have ts : t ≤ s := max_le hrs (by rlinear [])
    have td : s-t ≤ 1 := by rlinear [show s-1 ≤ t from le_max_right ..]
    push_cast at hd ⊢
    obtain ⟨x,y,hx,hxy,hy,w,g⟩ := ih rt (by
      rw [sub_le_iff_le_add]
      exact max_le (le_add_of_nonneg_left (by positivity)) (by rlinear [hd]))
    rcases le_total (z s - z t) (z y - z x) with h|h
    · refine ⟨x,y,hx,hxy,hy.trans ts,w,?_⟩
      rw [add_mul, one_mul]
      rlinear [g,h.trans (le_max_left _ 0)]
    · refine ⟨t,s,rt,ts,le_rfl,td,?_⟩
      have g' : z t - z r ≤ (n : ℝ) * max (z s - z t) 0 :=
        g.trans (mul_le_mul_of_nonneg_left (max_le_max_right _ h) (by positivity))
      rw [add_mul, one_mul]
      rlinear [g',le_max_left (z s - z t) 0]

lemma drift {z : Hy (ℝ → ℝ)} (hrs : Ev (r ≤ s))
    (step : ∀ x y : Hy ℝ, Ev (r ≤ x ∧ x ≤ y ∧ y ≤ s ∧ y-x ≤ 1) →
      max (z y - z x) 0 ≲ b) :
    max (z s - z r) 0 ≲ (s-r+1) * b := by
  have h : Ev (∃ x y, (r ≤ x ∧ x ≤ y ∧ y ≤ s ∧ y-x ≤ 1) ∧
      max (z s - z r) 0 ≤ (s-r+1) * max (z y - z x) 0) := by
    filter_upwards [hrs] with i hrs
    obtain ⟨x,y,h₁,h₂,h₃,h₄,h⟩ := drift_aux z _ hrs (Nat.le_ceil _)
    have hh : 0 ≤ s-r := sub_nonneg.mpr hrs
    exact ⟨x,y,⟨h₁,h₂,h₃,h₄⟩,max_le (h.trans (mul_le_mul_of_nonneg_right
      (Nat.ceil_lt_add_one hh).le (le_max_right ..))) (by positivity)⟩
  obtain ⟨x,hx⟩ := ev_exists.mp h
  obtain ⟨y,hy⟩ := ev_exists.mp hx
  exact (Bound.of_le (.of_forall (le_max_right ..)) (hy.mono fun h => h.2)).trans
    (Bound.rfl.mul (step x y (hy.mono fun h => h.1)))

private lemma mean {l r : ℝ} (h : l ≤ r) {z : ℝ → ℝ} (hz : Continuous z) :
    ∃ x ∈ Icc l r, (∫ t in Icc l r, z t) = (r-l) * z x := by
  rcases lt_or_eq_of_le h with lt|rfl
  swap; exact ⟨l,⟨le_rfl,le_rfl⟩,by simp⟩
  obtain ⟨x,hx,hz⟩ := exists_eq_setAverage (μ := volume) (isConnected_Icc h)
    hz.continuousOn hz.integrableOn_Icc (by simp) (by simpa using lt)
  exact ⟨x,hx,by rw [hz,setAverage_eq,Real.volume_real_Icc,
    max_eq_left (sub_nonneg.mpr h),smul_eq_mul,
    mul_inv_cancel_left₀ (sub_pos.mpr lt).ne']⟩

end

section
variable [API] {x : Hy (ESU → Gap)} {z : Hy (ESU → Signal)}

lemma sample (hx : Smooth x) (hz : Smooth z)
    (hw : Ev (w.l ≤ w.r)) (hf : Fits w x) (j : ℕ) :
    ∃ p : Hy ℝ, Ev (p ∈ w.I) ∧ Ev (0 ≤ tank j x z p) ∧
      w.fee 0 (Ederivs (dt j) z) ^ 2 ≐ (w.r - w.l) * tank j x z p := by
  obtain ⟨C, -, hC⟩ := API.tank_cost
  have h : Ev (∃ p ∈ w.I, 0 ≤ tank j x z p ∧
      w.fee 0 (Ederivs (dt j) z) ^ 2 ≤ C * ((w.r - w.l) * tank j x z p) ∧
      (w.r - w.l) * tank j x z p ≤ C * w.fee 0 (Ederivs (dt j) z) ^ 2) := by
    filter_upwards [hx,hz,hw,hf] with i hx hz hw hf
    obtain ⟨p,hp,e⟩ := mean hw (API.continuous_tank j hx.continuous hz)
    refine ⟨p,hp,API.tank_nonneg (fun q hq => hf (p,q) ⟨hp,hq⟩) _ _,?_⟩
    rw [← e]
    exact (hC j hx.continuous hz _ _ hf).symm
  obtain ⟨p,hp⟩ := ev_exists.mp h
  obtain ⟨hp,hpn,h₁,h₂⟩ := (ev_and.trans (and_congr_right (fun _ =>
    ev_and.trans (and_congr_right (fun _ => ev_and))))).mp hp
  exact ⟨p,hp,hpn,by ugrow [hw,hpn,h₁,h₂]⟩

/-- Propagate energy smallness to the final window. Drift of size
`α` per unit, and elapsed time much less than its reciprocal.
(The drift itself need not have small constant: even `α = 1` works
for infinitesimal elapsed time, since high energy concentrated on
very short time intervals is detected by an integral and not a sup.) -/
lemma propagate {α δ : Hy ℝ}
    (hd : Ev (0 < δ ∧ δ ≤ 1)) (hrt : Ev (r ≤ t))
    (ha : α * (t-r) ≺ 1)
    (hx : Smooth x) (hf : Fits (long r) x) (hf' : Fits (long t) x)
    (hi : Tiny (long r) k z (δ * b))
    (step : ∀ j ≤ k, ∀ p q : Hy ℝ, Ev (r-δ ≤ p ∧ p ≤ q ∧ q ≤ t ∧ q-p ≤ 1) →
      max (tank j x z q - tank j x z p) 0 ≲ α * b ^ 2) :
    Saved (long t) k z b := by
  apply Saved.patch hrt (hi.pay (by ugrow [hd]))
  suffices H : ∀ j ≤ k, Tiny (tail r t) 0 (Ederivs (dt j) z) b from ⟨H 0 (Nat.zero_le _),H k le_rfl⟩
  intro j hj
  -- sample on initial buffer
  let v : Box := ⟨r-δ,r⟩
  have vs : v.Sub (long r) := hd.mono fun h => ⟨sub_le_sub_left
    (h.2.trans (by norm_num)) _,le_rfl⟩
  obtain ⟨p,hp,-,eh⟩ := sample hx hi.sm (hd.mono fun h => sub_le_self _ h.1.le)
    (hf.shrink vs) j
  have start : tank j x z p ≺₀ b ^ 2 := by
    have low := ((hi.shrink vs).eds (j := 0) (dt j) (by simpa [dt])).small
    have e : Ev (v.r - v.l = δ) := .of_forall (sub_sub_cancel ..)
    ugrow [hd,eh,low,e]
  -- sample on final tail
  let w := tail r t
  have hw : Ev (r ≤ w.l ∧ w.l ≤ t ∧ t-4 ≤ w.l) :=
    hrt.mono fun h => ⟨le_max_right .., max_le (sub_le_self _ (by norm_num)) h, le_max_left ..⟩
  obtain ⟨q,hq,nn,eh⟩ := sample hx hi.sm (w := w) (hw.mono fun h => h.2.1)
    (hf'.shrink tail_sub) j
  have rng : Ev (r-δ ≤ p ∧ p ≤ r ∧ r ≤ q ∧ q ≤ t) := by
    filter_upwards [hp,hq,hw] with i hp hq hw
    exact ⟨hp.1,hp.2,hw.1.trans hq.1,hq.2⟩
  have dr : max (tank j x z q - tank j x z p) 0 ≲ (q-p+1) * (α * b ^ 2) := by
    apply drift (z := tank j x z) (rng.mono fun h => h.2.1.trans h.2.2.1)
    intro p' q' h
    apply step j hj
    filter_upwards [rng,h] with i g h
    exact ⟨g.1.trans h.1,h.2.1,h.2.2.1.trans g.2.2.2,h.2.2.2⟩
  have endB : (t-w.l) * tank j x z q ≺₀ b ^ 2 := by
    have short : t-w.l ≲ 1 := by aprice [hw]
    have length : (t-w.l) * (q-p+1) ≲ t-r := by
      have d : q-p+1 ≲ (t-r) + 2 := by aprice [rng,hd]
      have e : t-w.l ≲ t-r := by aprice [hw]
      ugrow [d,e,short]
    have le : Ev (tank j x z q ≤ max (tank j x z q - tank j x z p) 0 + tank j x z p) :=
      .of_forall (sub_le_iff_le_add.mp (le_max_left ..))
    ugrow [le,nn,dr,length,ha,short,start]
  change (w.r - w.l) * _ ≺₀ _ at endB
  refine ⟨hi.sm.eds _, ?_⟩
  change w.fee _ _ ≺₀ b
  ugrow [endB,eh]

end

/-! ## Slow continuation -/

variable {α δ n : Hy ℝ}

lemma Sound.pay (h : Sound w k f g b) (g' : b ≲ n) : Sound w k f g n :=
  ⟨h.align,h.pec,h.reco.pay g',h.dir.pay g'⟩

/-- Hypotheses during propagation on a single window ending at
`t`, actual on the suffix from `l`. -/
structure Plate (k : ℕ) (α n l t : Hy ℝ) (f g : Hy History) : Prop where
  bg : Big (long t) (k+3) g α
  high : Big (long t) (k+1) (V f g) n
  low : Big (long t) k (V f g) α
  fits₁ : Fits (long t) (a f)
  fits₂ : Fits (long t) (a g)
  sound : Sound (tail l t) k f g (α * n)

omit [System] in
lemma amplify (h : b ≺₀ n) (d : ℕ) :
    ∃ q : Hy ℝ, Ev (1 ≤ q) ∧ 1 ≺ q ∧ b ≲ n/q^d := by
  obtain ⟨q,hq,eq⟩ := overspill (fun j => |b| ≤ |n/(j+1:ℝ)^d|) (by
    intro j
    have p : 0 < (j+1:ℝ)^d := by positivity
    simp only [div_eq_inv_mul, abs_mul, abs_inv, abs_of_pos p]
    exact h (inv_pos.mpr p))
  refine ⟨(q:ℝ) + 1, .of_forall (le_add_of_nonneg_left (Nat.cast_nonneg _)), ?_, .of_abs_le eq⟩
  intro bound
  obtain ⟨C,hC⟩ := bound_one_iff.mp bound
  obtain ⟨j,hj⟩ := exists_nat_gt C
  obtain ⟨i,hi,hi'⟩ := (hC.and (near_atTop.mp hq j)).exists_point
  exact not_lt_of_ge ((Nat.cast_le.mpr hi').trans ((le_add_of_nonneg_right zero_le_one).trans
    ((le_abs_self _).trans hi))) hj

/-- A slow parameter. -/
structure Mild (k : ℕ) (α : Hy ℝ) : Prop where
  order : 12 ≤ k
  pos : Ev (0 < α)
  small : α ≲ 1

def Mild.palette (m : Mild k α) (n q : Hy ℝ) (hq : Ev (1 ≤ q)) : Grid where
  k := k
  hk := m.order
  A := α
  α := α
  n := n
  q := q
  freq := hq
  pos := m.pos.and m.pos
  range := ⟨.rfl, by ugrow [hq], m.small⟩

abbrev Mild.plain (m : Mild k α) (n : Hy ℝ) : Grid :=
  m.palette n 1 (.of_forall le_rfl)

namespace Plate

variable {l : Hy ℝ} (p : Plate k α n l t f g) (m : Mild k α)
include p

lemma reg : Big (long t) (k+1) (a f) α :=
  (p.low.conn.add ((p.bg.clm av).down (by omega))).congr (.of_forall (sub_add_cancel ..))

include m

variable [RM.LocalPWAPI]

lemma ambient (q : Hy ℝ) (hq : Ev (1 ≤ q))
    (hi : Big (long t) (k+1) (V f g) b)
    (hl : Big (long t) 0 (V f g) (b/q^(k+1))) :
    Ambient (m.palette b q hq) (long t) f g := by
  have w : (long t).Wide := back_wide (by norm_num)
  have hc := p.low.cap w (le_trans (by decide) m.order)
  refine ⟨w, back_short, p.bg, hi, hl.pay ?_, hc, (hc.clm vals).clm av⟩
  change _ ≲ α * (b / (α * q^(k+1)) * q^0)
  simp only [pow_zero,mul_one]
  ugrow [m.pos]

lemma plain (hi : Big (long t) (k+1) (V f g) b) :
    Ambient (m.plain b) (long t) f g :=
  p.ambient m 1 _ hi (by simpa using hi.down (Nat.zero_le _))

variable [API] [Adapter.SplitAPI]

lemma prepare (hi : Tiny (long t) (k+1) (V f g) b) :
    Incoming (long t) k f g b :=
  (p.plain m (.self _ _ hi.sm)).incoming (.inl (p.reg.pay m.small)) hi.small

lemma rise (hv : v.Sub (tail l t)) (hle : Ev (v.l ≤ v.r))
    {j : ℕ} (hj : j ≤ k) :
    max (tank j (a f) (Z f - Z g) v.r - tank j (a f) (Z f - Z g) v.l) 0 ≲ α * n ^ 2 := by
  let w := long t
  let z : Hy (ESU → Signal) := Z f - Z g
  have hs := p.sound.shrink hv
  have sub : v.Sub w := hv.mono fun h => ⟨(le_max_left ..).trans h.1,h.2⟩
  have h := p.plain m p.high
  have ha : Big w k (a f) α := p.reg.down (Nat.le_succ _)
  have hz : Big w j z n := h.estimate_Z.down hj
  have hq : Big v j (force (a f) z) (α * n) := by
    have hd := h.source.top
    have hd' := (hd.down hj).shrink sub
    refine ((hd'.pay ?_).add (hs.dir.big.down hj)).congr (.of_forall (sub_add_cancel ..))
    change α * (α * 1) * n / (α * 1) ≲ _
    ugrow []
  obtain ⟨B,hB⟩ := (ha.pay m.small).control h.wide p.fits₁
  obtain ⟨C,c,hC⟩ := API.temporal m.order B
  refine Bound.trans (y := C * v.fee j z * (v.fee j (force (a f) z) +
    w.fee k (a f) * w.fee j z)) (.of_le (.of_forall (le_max_right ..)) ?_) ?_
  · filter_upwards [hB,hz.sm,sub,hle,hs.align,hs.pec] with i hB hz sub hle ha hp
    refine max_le (sub_le_iff_le_add'.mpr
      (hC j hj hB hz _ _ sub.1 hle sub.2 ha hp)) ?_
    unfold Box.fee
    exact mul_nonneg (mul_nonneg c.le dNorm_nonneg)
      (add_nonneg dNorm_nonneg (mul_nonneg dNorm_nonneg dNorm_nonneg))
  · ugrow [ha.ample,hz.ample,(hz.shrink sub).ample,hq.ample]

end Plate

lemma Plate.choose [RM.LocalPWAPI] {l : Hy ℝ}
    (p : Plate k α n l t f g) (m : Mild k α) (ha : α * (t-r) ≺ 1)
    (hi : Tiny (long r) (k+1) (V f g) n) (hrt : Ev (r ≤ t)) :
    ∃ q : Hy ℝ, ∃ hq : Ev (1 ≤ q), α ≺ q ∧
      Ambient (m.palette n q hq) (long t) f g := by
  by_cases h : α ≺ 1
  · exact ⟨1,.of_forall le_rfl,h,p.plain m p.high⟩
  -- Compact-time: the last tail is infinitesimally short,
  -- so we automatically have the L² bound with a frequency
  -- gain for some (slow growing) infinite frequency.
  have small : t-r ≺ 1 := by ugrow [ha,h]
  have low : Tiny (long t) 0 (V f g) n := by
    have hc := p.high.cap (back_wide (by norm_num))
      (le_trans (by decide) (Nat.le_succ_of_le m.order))
    have hd : t - pivot r t ≺ 1 := by
      have e : Ev (r ≤ pivot r t ∧ pivot r t ≤ t) :=
        hrt.mono fun h => ⟨le_max_right .., max_le (sub_le_self _ (by norm_num)) h⟩
      aprice [e,small]
    have ht : Tiny (tail r t) 0 (V f g) n :=
      ((hc.shrink tail_sub).ltwo p.high.sm).save (by
        change n * Real.sqrt (t - pivot r t) ≺₀ _; ugrow [hd])
    exact (hi.down (Nat.zero_le _)).join ht
      (hrt.mono fun h _ hx => (le_total _ _).imp
        (fun g => ⟨le_trans (sub_le_sub_right h _) hx.1,g⟩)
        (fun g => ⟨max_le hx.1 g,hx.2⟩))
  obtain ⟨q,hq,inf,fee⟩ := amplify low.small (k+1)
  exact ⟨q,hq,m.small.trans_strict inf,p.ambient m q hq p.high ⟨low.sm, fee⟩⟩

/-- Slow propagation theorem for the full state.
See also `Plate`, the hypotheses to be checked on each window. -/
lemma table [RM.LocalPWAPI] [API] [Adapter.SplitAPI] [RM.Primitive] [Recovery]
    (m : Mild k α) (ha : α * (t-r) ≺ 1)
    (hd : Ev (0 < δ ∧ δ ≤ 1)) (hrt : Ev (r ≤ t))
    (hb : Ev (BoundPair t f g))
    (hi : Tiny (long r) (k+1) (V f g) (δ * n))
    (hr : Tiny (long t) (k+1) (residual f - residual g) n)
    (hp : ∀ s : Hy ℝ, Ev (s ∈ Icc r t) → Plate k α n (r-δ) s f g) :
    Tiny (back 1 t) (k+1) (V f g) n := by
  have pr := hp r (hrt.mono fun h => ⟨le_rfl,h⟩)
  have pt := hp t (hrt.mono fun h => ⟨h,le_rfl⟩)
  have inc := pr.prepare m hi
  have fee : δ * n ≲ n := by ugrow [hd]
  obtain ⟨q,hq,inf,amb⟩ := pt.choose m ha (hi.pay fee) hrt
  have snd : Sound (tail r t) k f g n :=
    (pt.sound.pay (by ugrow [m.small])).shrink
      (hd.mono fun h => ⟨max_le_max_left _ (sub_le_self _ h.1.le),le_rfl⟩)
  apply window amb inf (.inl (pt.reg.pay m.small)) hb hr pt.fits₁ pt.fits₂ hrt
    (fun _ => inc.pay fee) snd
  apply propagate hd hrt ha pt.reg.sm pr.fits₁ pt.fits₁ inc.spin
  intro j hj x y hy
  have hs : Ev (max r y ∈ Icc r t) :=
    (hrt.and hy).mono fun h => ⟨le_max_left .., max_le h.1 h.2.2.2.1⟩
  refine (hp _ hs).rise m (v := ⟨x,y⟩) ?_ (hy.mono fun h => h.2.1) hj
  filter_upwards [hd,hy] with i hd hy
  refine ⟨max_le (sub_le_iff_le_add.mpr (max_le ?_ ?_)) hy.1,le_max_right ..⟩
  · change r ≤ x + 4
    rlinear [hd.2,hy.1]
  · change y ≤ x + 4
    rlinear [hy.2.2.2]

/-! ## Classical persistence

In a comparison on a fixed bounded time interval, the total high
cost is controlled by the incoming high and error costs. Lower
bounds on the background quality and on the comparison quality
one derivative lower are fixed. We give the ultrafilter proof so
we can use the same estimation tools. Failure of such an estimate
would require fast growth over a short subinterval; apply slow
propagation on this subinterval.
-/

omit [System] in
private lemma chain {δ a : ℝ} (hd : 0 ≤ δ) (ha : 0 ≤ a)
    {F : ℝ → ℝ} {s t : ℝ} (h : s ≤ t)
    {j : ℕ} (ht : t-s ≤ j * δ) (hf : a^j * F s < F t) :
    ∃ x y, s ≤ x ∧ x ≤ y ∧ y ≤ t ∧ y-x ≤ δ ∧ a * F x < F y := by
  induction j generalizing t with
  | zero =>
    simp only [Nat.cast_zero, zero_mul] at ht
    obtain rfl : s = t := by rlinear [h,ht]
    simp at hf
  | succ j ih =>
    let u := max s (t-δ)
    have su : s ≤ u := le_max_left ..
    have ut : u ≤ t := max_le h (by rlinear [hd])
    rcases lt_or_ge (a * F u) (F t) with lt|ge
    · exact ⟨u,t,su,ut,le_rfl,by rlinear [show t-δ ≤ u from le_max_right ..], lt⟩
    · have us : u-s ≤ j * δ := by
        rw [Nat.cast_succ,add_mul] at ht
        exact sub_le_iff_le_add.mpr (max_le (le_add_of_nonneg_left (by positivity)) (by rlinear [ht]))
      rw [pow_succ',mul_assoc] at hf
      obtain ⟨x,y,hx,hxy,hy,d,e⟩ := ih su us (lt_of_mul_lt_mul_left (hf.trans_le ge) ha)
      exact ⟨x,y,hx,hxy,hy.trans ut,d,e⟩

variable [RM.Primitive]

omit [System] in
lemma BoundPair.earlier {s t : ℝ} {f g : History} (h : BoundPair t f g)
    (hst : s ≤ t) : BoundPair s f g :=
  let sub : iSlab (Iic s) ⊆ iSlab (Iic t) := fun _ hp => ⟨le_trans hp.1 hst,hp.2⟩
  ⟨fun p hp => h.good p (sub hp),
    ⟨h.variation.smooth,fun p hp => h.variation.fixes p (sub hp),
      fun p hp => h.variation.wall p (hp.trans hst)⟩,
    ⟨h.gauge.conn.mono sub,h.gauge.potential.mono sub⟩⟩

/-- Inputs on the compact slab `[l,t]`. Start at `s` with
a positive buffer `δ`. Length (from start) at most `L`. -/
structure Trial (k : ℕ) (l s δ L A : ℝ) where
  t : ℝ
  time : s ≤ t
  duration : t-s ≤ L
  f : History
  g : History
  smooth_f : Cm ESU ∞ f
  smooth_g : Cm ESU ∞ g
  fits_f : ∀ p ∈ iSlab (Icc l t), ‖a f p‖ ≤ band
  fits_g : ∀ p ∈ iSlab (Icc l t), ‖a g p‖ ≤ band
  pair : BoundPair t f g
  align : ∀ p ∈ iSlab (Icc (s-δ) t), aligned p (a f p)
  wall : ∀ p ∈ iSlab (Icc (s-δ) t), pec p ((Z f - Z g) p)
  bg : cost (k+3) (Icc l t) g ≤ A
  low : cost k (Icc l t) (V f g) ≤ A
  price : ℝ
  pre : cost (k+1) (Icc l s) (V f g) ≤ price
  res : cost (k+1) (Icc l t) (residual f - residual g) ≤ price
  reco : cost k (Icc (s-δ) t) (recoError f - recoError g) ≤ price
  dir : cost k (Icc (s-δ) t) (dirError f - dirError g) ≤ price

omit [System] [RM.Primitive] in
lemma Smooth.big (h : Smooth u) (le : Ev (cost k (Icc w.l w.r) u ≤ b)) : Big w k u b :=
  ⟨h,.of_le (w.nn _ _) le⟩

omit [System] [RM.Primitive] in
lemma Smooth.save (h : Smooth u) (hb : b ≺₀ n) (le : Ev (cost k (Icc w.l w.r) u ≤ b)) :
    Tiny w k u n :=
  (h.big le).save hb

namespace Trial

variable {l s₀ d L A : ℝ}

def load (x : Trial k l s₀ d L A) (s : ℝ) :=
  cost (k+1) (Icc l s) (V x.f x.g) + x.price

lemma price_nonneg (x : Trial k l s₀ d L A) : 0 ≤ x.price :=
  le_trans dNorm_nonneg x.pre

lemma price_le (x : Trial k l s₀ d L A) (s) : x.price ≤ x.load s :=
  le_add_of_nonneg_left dNorm_nonneg

lemma cost_le (x : Trial k l s₀ d L A) (s) :
    cost (k+1) (Icc l s) (V x.f x.g) ≤ x.load s :=
  le_add_of_nonneg_right x.price_nonneg

lemma load_nonneg (x : Trial k l s₀ d L A) (s) : 0 ≤ x.load s :=
  x.price_nonneg.trans (x.price_le s)

variable [API] [Adapter.SplitAPI] [RM.LocalPWAPI] [Recovery]

private lemma no_jump (hk : 12 ≤ k) (hd : 0 < d) (hd' : d ≤ 1) (hl : l + 4 ≤ s₀)
    (x : Hy (Trial k l s₀ d L A))
    (time : Ev (s₀ ≤ r ∧ r ≤ t ∧ t ≤ x.t)) (h : t-r ≺ 1) :
    x.load t ≲ x.load r := by
  by_contra jump
  have jump : x.load r ≺ x.load t := jump
  let n : Hy ℝ := x.load t
  have save : x.price ≺₀ n :=
    (Bound.of_le (.of_forall x.price_nonneg) (.of_forall (x.price_le r))).trans_little jump.little
  let w : Box := ⟨l,x.t⟩
  let v : Box := ⟨s₀-d,x.t⟩
  have sm : Smooth (V x.f x.g) := .of_forall (graph_cm (x.smooth_f.sub x.smooth_g))
  have pre : Tiny ⟨l,r⟩ (k+1) (V x.f x.g) n :=
    sm.save jump.little (.of_forall (x.cost_le r))
  have res : Tiny w (k+1) (residual x.f - residual x.g) n :=
    Smooth.save (.of_forall ((residual_cm x.smooth_f).sub (residual_cm x.smooth_g)))
      save (.of_forall x.res)
  have raw : Sound v k x.f x.g n :=
    ⟨.of_forall x.align, .of_forall x.wall,
     Smooth.save (.of_forall ((API.cm_recoError x.smooth_f).sub
       (API.cm_recoError x.smooth_g))) save (.of_forall x.reco),
     Smooth.save (.of_forall ((API.cm_dirError x.smooth_f).sub
       (API.cm_dirError x.smooth_g))) save (.of_forall x.dir)⟩
  have bg : Big w (k+3) x.g A :=
    Smooth.big (.of_forall x.smooth_g) (.of_forall x.bg)
  have low : Big w k (V x.f x.g) A :=
    sm.big (.of_forall x.low)
  have fits₁ : Fits w (a x.f) := .of_forall x.fits_f
  have fits₂ : Fits w (a x.g) := .of_forall x.fits_g
  have lr : Ev (l ≤ r-4) := time.mono fun h => by rlinear [hl,h.1]
  have lt : (long t).Sub w := time.mono fun h =>
    ⟨show l ≤ t-4 by rlinear [hl,h.1,h.2.1], h.2.2⟩
  have tip : Tiny (back 1 t) (k+1) (V x.f x.g) n := by
    apply table (α := 1) (n := n) ⟨hk, .of_forall zero_lt_one, .rfl⟩ (by simpa) (.of_forall ⟨hd,hd'⟩)
      (time.mono fun h => h.2.1) (time.mono fun h => x.pair.earlier h.2.2)
      ((pre.shrink (v := long r) (lr.mono fun h => ⟨h,le_rfl⟩)).pay (by ugrow [hd]))
      (res.shrink lt)
    intro s hs
    have high : Big ⟨l,t⟩ (k+1) (V x.f x.g) n := sm.big (.of_forall (x.cost_le t))
    have sub : (long s).Sub ⟨l,t⟩ := (lr.and hs).mono fun h =>
      ⟨h.1.trans (sub_le_sub_right h.2.1 _), h.2.2⟩
    have sub' : (long s).Sub w := (sub.and time).mono fun h =>
      ⟨h.1.1,h.1.2.trans h.2.2.2⟩
    have actual : (tail (r-d) s).Sub v := (time.and sub').mono fun h =>
      ⟨(sub_le_sub_right h.1.1 _).trans (le_max_right ..), h.2.2⟩
    exact ⟨(bg.pay (.const _)).shrink sub', high.shrink sub,
      (low.pay (.const _)).shrink sub', fits₁.shrink sub',fits₂.shrink sub',
      (raw.shrink actual).pay (by ugrow [])⟩
  have all : Tiny ⟨l,t⟩ (k+1) (V x.f x.g) n := by
    apply pre.join tip
    have e : Ev (t-1 ≤ r) := by aprice [h]
    exact e.mono fun h _ hz => (le_total _ _).imp (fun g => ⟨hz.1,g⟩)
      (fun g => ⟨h.trans g,hz.2⟩)
  have fee : cost (k+1) (Icc l t) (V x.f x.g) ≺₀ n := all.small
  have self : x.load t ≺₀ n := fee.add save
  exact self.strict jump.nz Bound.rfl

/-- Classical persistence estimate, for every fixed compact setup. -/
theorem estimate (hk : 12 ≤ k) (hd : 0 < d) (hd' : d ≤ 1) (hl : l + 4 ≤ s₀)
    (L A : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ x : Trial k l s₀ d L A,
      cost (k+1) (Icc l x.t) (V x.f x.g) ≤ C * x.price := by
  by_contra! bad
  obtain ⟨q,hq,hq',_⟩ := amplify (b := 0) (n := 0) .zero 0
  let δ : Hy ℝ := q⁻¹
  have h : Ev (∃ x : Trial k l s₀ d L A, ∃ r t,
      (s₀ ≤ r ∧ r ≤ t ∧ t ≤ x.t) ∧ t-r ≤ δ ∧ q * x.load r < x.load t) := by
    filter_upwards [hq] with i hq
    have p : 0 < q := one_pos.trans_le hq
    have dpos := inv_pos.mpr p
    obtain ⟨j,hj⟩ := exists_nat_gt (L/δ)
    obtain ⟨x,hx⟩ := bad (q^j * 2) (by positivity)
    have fail : q^j * x.load s₀ < x.load x.t := by
      apply lt_of_le_of_lt _ (lt_of_lt_of_le hx (x.cost_le _))
      rw [mul_assoc,two_mul]
      exact mul_le_mul_of_nonneg_left (add_le_add_left x.pre _) (by positivity)
    obtain ⟨r,t,hr,hrt,ht,w,fail⟩ := chain dpos.le p.le x.time
      (x.duration.trans (((div_lt_iff₀ dpos).mp hj).le)) fail
    exact ⟨x,r,t,⟨hr,hrt,ht⟩,w,fail⟩
  obtain ⟨x,h⟩ := ev_exists.mp h
  obtain ⟨r,h⟩ := ev_exists.mp h
  obtain ⟨t,h⟩ := ev_exists.mp h
  obtain ⟨time,h⟩ := ev_and.mp h
  obtain ⟨w,h⟩ := ev_and.mp h
  have ht : t-r ≺ 1 := by unfold δ at w; aprice [time,w,hq,hq']
  have g := no_jump hk hd hd' hl x time ht
  have nn : Ev (0 ≤ x.load r) := .of_forall (x.load_nonneg _)
  aprice [g,h,hq,hq',nn]

end Trial

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Action.Energy
