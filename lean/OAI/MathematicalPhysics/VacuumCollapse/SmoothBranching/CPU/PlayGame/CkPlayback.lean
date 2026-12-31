module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.PlayOptic
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.Low.API
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.CkMapAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.CkQuart
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.PacketNarrowAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.WriteGlowAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.Write.TerminalAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.Write.Realise
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.Write.TonesAPI
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.VGrow
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.UPar

/-!
# Changing the arriving signals at a write stamp

Ck. For a near-horizon test at replay frequency r, a quartet compatible in
position and frequency must have first label u₀ at least as large as h^(1−r)
(on our power scale). This is key since then we can charge the envelope
penalty. Thus where we can't afford to make a change *pointwise* we can just
exclude waves on both sides of the change.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.PlayGame

set_option autoImplicit false
@[expose] public section
noncomputable section

open scoped Ultra.Grow Ultra.UPar

open Ultra Param Code Cal Stab Ribbons PlayHinge PlayOptic
open scoped FastInstances FastInstances.Normed

section
variable [Clock] [Drum] [Scale]

structure Watch (b : Hy Beam) (r : Hy ℝ) : Prop where
  ch : InCh b.x
  seen : Seen b
  freq : Freq b.k r
  hi : Ev (0.998 ≤ r)
  cap : Ev (r ≤ 1)

namespace Watch
variable {b : Hy Beam} {r : Hy ℝ} (w : Watch b r)
include w

lemma neg : Watch b.neg r where
  ch := w.ch
  seen := by
    rcases w.seen with ⟨s,t,f,m,⟨n,g⟩,d⟩
    exact ⟨s,t,f,m,⟨n.mono neg_ne_zero.mpr, by simpa only [Beam.gap_neg_left] using g⟩,d⟩
  freq := w.freq.neg
  hi := w.hi
  cap := w.cap

lemma ok : Scale.Ok := w.ch.ok
lemma std : Std YY r := w.freq.std
lemma resolved : hh ^ (0.05 : ℝ) ≺[sub] hh ^ (1-r) :=
  (w.ok.rpow_lt_rpow (.const _) (w.std.map _)).mpr (by upar [w.hi])

lemma freq_norm : ‖b.k‖ ≐[sub] hh ^ (-r) := w.freq.same_norm w.ok (by upar [w.hi])

lemma volume {h : Hy ℝ} (same : h ≐[sub] hh) :
    ‖h • b.k‖ ≐[sub] hh ^ (1-r) := by
  have e : Ev (hh ^ (1-r) = hh * hh ^ (-r)) :=
    w.ok.pos.mono fun p => by rw [sub_eq_add_neg,Real.rpow_add p,Real.rpow_one]
  simp only [norm_smul,Real.norm_eq_abs]
  ugrow [e,w.freq_norm,same]

end Watch
end

section
variable [Scale] [Fact Scale.Ok]

lemma roof {x : Hy ℝ} {a d : Hy ℝ} (h : x ≲[sub] hh ^ a) (e : Ev (d ≤ a)) :
    x ≲[sub] hh ^ d :=
  h.trans ((Fact.out : Scale.Ok).rpow_le e)

lemma rpow_small (a : ℝ) (pos : 0 < a) : hh ^ a ≺[sub] 1 :=
  (Fact.out : Scale.Ok).strict_rpow (.const _) (.of_forall pos)

lemma pow_flat {x : Hy ℝ} (h : x ≲[sub] hh ^ (0.69 * δ)) :
    x ^ (J-1) ≲[sub] hh ^ (0.05 : ℝ) := by
  refine roof (a := (0.69 * δ) * ((J-1 : ℕ):ℝ)) ?_ (by upar)
  have s : Std YY (J-1) := by upar
  have p : sub.PowClosed (J-1) := fun _ g =>
    sub.bound_one.mpr (sub_powers.pow_ok s (sub.bound_one.mp g))
  exact (h.pow_of_closed p).trans (.of_ev_eq ((Fact.out : Scale.Ok).pos.mono fun pos =>
    (Real.rpow_mul_natCast pos.le ..).symm))
end

/-- Tests near a write. -/
structure Glance [Clock] [Drum] [Scale] (l : Hy Hinge) (z : Hy RedFuse)
    (b : Hy Beam) (r : Hy ℝ) : Prop extends Watch b r where
  mic : Mic 0 l.mark b.x
  writes : Hinge.Writes l z
  strong : ‖z.Y b.x‖ ≲[sub] hh ^ (0.69 * δ) →
    ‖z.V b.x‖ ≲[sub] hh ^ (0.10 : ℝ) ∧ axisErr b.k (redpole z b.x) ≲[sub] hh ^ (0.05 : ℝ)
  locate {d : Hy ℝ} :
    hh ^ (0.15 : ℝ) ≲[sub] d → ‖sp (l.U b.x)‖ ≲[sub] d → ‖b.x-l.mark‖ ≲[sub] d
  space : ‖b.k‖ ≲[sub] ‖sp b.k‖

section
variable [Clock] [Drum] [Scale] {b : Hy Beam} {r : Hy ℝ}
  {l : Hy Hinge} {z : Hy RedFuse}

structure Row (l : Hy Hinge) (z : Hy RedFuse) (b : Hy Beam) (r : Hy ℝ) : Prop
    extends Glance l z b r where
  label : ‖sp (l.U b.x)‖ ≲[sub] hh ^ (0.69 * δ)

namespace Glance
variable (g : Glance l z b r)
include g

lemma spatial : Freq (sp b.k) r := by
  refine ⟨g.std, ?_⟩
  have d : ‖sp b.k‖ ≲[sub] ‖b.k‖ :=
    .of_le (.of_forall (norm_nonneg _)) (.of_forall (norm_sp_le _))
  ugrow [g.freq.same,d,g.space]

lemma adjust {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : Hy (V 4 → E)} (m : Mild J l.mark f)
    {y : Hy (V 4)} (hy : Mic (1/3) b.x y) :
    ‖f y - f b.x‖ ≲[sub] hh ^ (1/3:ℝ) :=
  letI := g.ok.fact
  ((m.one.lip g.mic.tiny (g.mic.trans hy.zero).tiny).mono level_le_sub).trans hy.2

lemma label_diff {y : Hy (V 4)} (hy : Mic (1/3) b.x y) (j : Fin 4) :
    l.U y j - l.U b.x j ≲[sub] hh ^ (1/3:ℝ) :=
  .trans (.of_abs_le (.of_forall ((norm_le_pi_norm (l.U y - l.U b.x) j).trans
    (le_abs_self _)))) (g.adjust (Writes.mildU g.writes) hy)

lemma neg : Glance l z b.neg r where
  toWatch := g.toWatch.neg
  writes := g.writes
  mic := g.mic
  locate := g.locate
  strong := by simpa only [Beam.neg_x,Beam.neg_k,axisErr_neg_left] using g.strong
  space := by simpa only [Beam.neg_k,sp_neg,norm_neg] using g.space

lemma envelope (label : hh ^ (1-r) ≲[sub] l.U b.x 0) :
    ∃ bonus : Hy ℝ, Std YY bonus ∧
      Ev ((σE - (1-r)) * S ≤ bonus) ∧
      ∀ y : Hy (V 4), Mic (1/3) b.x y → EnvTag 0 (l.U y 0) bonus := by
  by_cases e : Ev (1-r ≤ σE)
  · have sE : Std YY σE := by upar
    have s : Std (α := ℝ) YY S := by upar
    refine ⟨_,(sE.map₂ g.std (fun x y => x - (1-y))).map₂ s (· * ·),
      .of_forall le_rfl, fun y hy =>
        .inr ⟨rfl,_,g.std.map (1 - ·),(g.cap.mono sub_nonneg.mpr).and e,?_,.of_forall rfl⟩⟩
    have e := (g.label_diff hy 0).trans (g.ok.rpow_le (b := 0.05) (by upar))
    ugrow [label,g.resolved,e]
  · exact ⟨0,.const _,by upar [ev_not.mpr e],fun _ _ => .inl (.of_forall rfl)⟩

end Glance

namespace Row
variable (g : Row l z b r)
include g

lemma bound : ‖b.x-l.mark‖ ≲[sub] hh ^ (0.69 * δ) :=
  g.locate (g.ok.rpow_le (by upar)) g.label

lemma y : ‖z.Y b.x‖ ≲[sub] hh ^ (0.69 * δ) := by
  refine .trans (.of_ev_eq ?_) ((((Writes.mildY g.writes).one.lip
    Halo.refl g.mic.tiny).mono level_le_sub).trans g.bound)
  exact g.writes.Y_zero.mono fun e => by rw [e,sub_zero]

lemma v : ‖z.V b.x‖ ≲[sub] hh ^ (0.10 : ℝ) := (g.strong g.y).1

lemma rem : |z.V b.x| + ‖b.x - l.mark‖ ^ (J - 1) ≲[sub] hh ^ (0.05 : ℝ) :=
  letI := g.ok.fact
  (roof g.v (by upar)).add (pow_flat g.bound)

lemma off :
    ‖alt l b.x - drop z b.x • redpole z b.x‖ ≲[sub] hh ^ (0.05 : ℝ) :=
  ((Writes.off_axis g.writes g.mic.tiny).mono level_le_sub).trans g.rem

lemma lag : z.T b.x - l.U b.x 0 ≲[sub] hh ^ (0.05 : ℝ) :=
  ((Writes.lag g.writes g.mic.tiny).mono level_le_sub).trans g.rem

set_option backward.isDefEq.respectTransparency.types false in
lemma first : 1 ≲[sub] ‖spikes l b.x 0‖ := by
  let c : Hy (V 4) := Pi.single 0 1
  have d := ((Writes.recovered g.writes g.mic.tiny (drop z b.x) c 0).1 1).mono level_le_sub
  have sign : Hb.sign 1 = 1 := rfl
  simp [trail,miss,c,sign,Pi.single_apply,ite_smul] at d
  vgrow! [d,g.off,g.ok.strict_rpow (.const 0.05) (.of_forall (by norm_num))]

variable {h : Hy ℝ}

lemma project (same : h ≐[sub] hh) :
    ∃ t : Hy ℝ, ‖t • redpole z b.x - h • b.k‖ ≲[sub] hh ^ (0.05 : ℝ) := by
  obtain ⟨u,s⟩ := Clef.strike b.k (redpole z b.x)
  use h * Clef.weight u b.k (redpole z b.x)
  have m : hh ^ (1-r) ≲[sub] 1 := by
    simpa using g.ok.rpow_le (g.cap.mono sub_nonneg.mpr)
  refine .trans (.of_ev_eq ?_) (.mul_left ((g.volume same).1.trans m) (g.strong g.y).2)
  filter_upwards [s] with _ e
  rw [← smul_smul,← smul_sub,norm_smul,norm_smul,Clef.weight_residual,e,mul_assoc]

/-- Recovering harmonic coincidence from the beam test. -/
lemma resolves (same : h ≐[sub] hh) (c : Hy (V 4)) (lim : c 0 ≲[sub] 1)
    (hit : ‖(∑ j, c j • spikes l b.x j) - h • b.k‖ ≲[sub] hh ^ (0.05 : ℝ)) :
    hh ^ (1-r) ≲[sub] l.U b.x 0 ∧
    ∀ j : Fin 4, c j - Hb.sign j * c 0 ≲[sub] hh ^ (0.05 : ℝ) := by
  obtain ⟨t,e⟩ := g.project same
  have patch : ‖trail l b.x (redpole z b.x) (drop z b.x) c t‖ ≲[sub] hh ^ (0.05 : ℝ) := by
    unfold trail miss
    have both : ‖((∑ j, c j • spikes l b.x j) - h • b.k) - (t • redpole z b.x - h • b.k)‖
        ≲[sub] hh ^ (0.05 : ℝ) := by vgrow [e,hit]
    simp only [sub_sub_sub_cancel_right] at both
    vgrow [both,g.off,lim]
  rcases Writes.recovered g.writes g.mic.tiny (drop z b.x) c t with ⟨coeff,p⟩
  refine ⟨?_,fun j => ((coeff j).mono level_le_sub).trans patch⟩
  have pe := (p.mono level_le_sub).trans patch
  unfold drop at pe
  have pole := (Writes.redpole_unit g.writes g.mic.tiny).1.mono level_le_sub
  have amp := g.writes.a_unit.1.mono level_le_sub
  vgrow! [g.volume same,g.resolved,e,pole,pe,amp,g.lag,lim]

omit [Clock] [Drum] g in
lemma combines (h : Hy ℝ) (c : Hy (V 4)) (k : Hy (Fin 4 → V 4))
    (sum : Ev (∑ j, k j = b.k))
    (near : ∀ j : Fin 4,
      ‖c j • spikes l b.x j - h • k j‖ ≲[sub] hh ^ (0.05 : ℝ)) :
    ‖(∑ j, c j • spikes l b.x j) - h • b.k‖ ≲[sub] hh ^ (0.05 : ℝ) := by
  have all : ∑ j, ‖c j • spikes l b.x j - h • k j‖ ≲[sub] hh ^ (0.05 : ℝ) := by
    simp only [Fin.sum_univ_four]
    exact (((near 0).add (near 1)).add (near 2)).add (near 3)
  refine .trans (.of_le (.of_forall (norm_nonneg _)) ?_) all
  exact sum.mono fun e => by
    rw [← e,Finset.smul_sum,← Finset.sum_sub_distrib]
    exact norm_sum_le ..

def aimAt (k p : V 4) : Bool :=
  decide (dirErr k p = axisErr k p)

omit g [Clock] [Drum] [Scale] in
lemma aim_good (k p : V 4) : dirErr (Clef.flip (aimAt k p) k) p = axisErr k p := by
  by_cases e : dirErr k p = axisErr k p
  · rw [aimAt, decide_eq_true e]; exact e
  · rw [Clef.dir_flip_move, aimAt, decide_eq_false e]
    exact ((axisErr_cases k p).resolve_left (e ∘ Eq.symm)).symm

/-- Four aligned inputs. -/
lemma hear (k : Hy (Fin 4 → V 4))
    (sum : Ev (∑ j, k j = b.k))
    (near : ∀ j : Fin 4, axisErr (k j) (spikes l b.x j) ≲[sub] hh ^ (0.05 : ℝ))
    (lim : ∀ j : Fin 4, hh * ‖k j‖ ≲[sub] 1) :
    hh ^ (1-r) ≲[sub] l.U b.x 0 := by
  let p : Hy (Fin 4 → V 4) := spikes l b.x
  let c : Hy (V 4) := fun j => hh * Clef.weight (aimAt (k j) (p j)) (k j) (p j)
  refine (g.resolves ⟨.rfl,.rfl⟩ c ?_ (combines hh c k sum ?_)).1
  · have e : Ev (|c 0| = |hh| * (‖k 0‖ * ‖spikes l b.x 0‖⁻¹)) :=
      .of_forall (by intro; unfold c p; rw [abs_mul, Clef.abs_weight])
    ugrow [e,g.first,lim 0]
  · intro j
    refine .trans (.of_ev_eq ?_) (.mul_left (lim j) (near j))
    exact g.ok.pos.mono fun pos => by
      unfold c p
      rw [← smul_smul, ← smul_sub, norm_smul, Real.norm_eq_abs, abs_of_pos pos,
          Clef.weight_residual, aim_good, mul_assoc]

end Row
end

/-! ## Regularity for quartic emission -/

open scoped ContDiff

section
variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [Clock] [Scale]

structure Supply (a : Hy ℝ) (f : Hy (V 4 → E)) : Prop where
  smooth : Ev (ContDiff ℝ ∞ f)
  typed {x : Hy (V 4)} : InCh x → Typed 1 a f x

namespace Supply
variable {a c : Hy ℝ} {f g : Hy (V 4 → E)} {x : Hy (V 4)}

lemma of_ch (h : Ch 1 a f) : Supply a f :=
  ⟨h.cd, h.typed⟩

lemma less (h : Supply a f) (e : Ev (c ≤ a)) : Supply c f :=
  ⟨h.smooth, fun hx => letI := hx.ok.fact; (h.typed hx).mono_cost e⟩

lemma cont (h : Supply a f) {p : Hy ℝ} : MicCont p f x :=
  fun _ _ => h.smooth.mono fun e => e.continuous.continuousAt

lemma diff (h : Supply a f) (d : Supply a g) :
    Supply a (f-g) :=
  ⟨(h.smooth.and d.smooth).mono fun e => e.1.sub e.2,
    fun hx => letI := hx.ok.fact; (h.typed hx).sub (d.typed hx)⟩

lemma map (m : E →L[ℝ] F) (h : Supply a f) :
    Supply a (fun x => m (f x)) :=
  ⟨h.smooth.mono fun e => m.contDiff.comp e,
    fun hx => letI := hx.ok.fact; (h.typed hx).map m⟩

lemma smul {z : Hy ℝ} (h : Supply a f) (hz : z ≲[sub] 1) :
    Supply a (z • f) :=
  ⟨h.smooth.mono fun e => contDiff_const.smul e,
    fun hx => letI := hx.ok.fact; (h.typed hx).const_smul hz⟩

lemma sum {I : Type} [Nonempty I] {s : Hy (Finset I)} {u : Hy (I → V 4 → E)}
    (hs : s.card ≲[sub] hh ^ c) (h : ∀ i : Hy I, Ev (i ∈ s) → Supply a (u i)) :
    Supply (a + c) (∑ i ∈ s, u i) := by
  constructor
  · have : Ev (∀ i ∈ s, ContDiff ℝ ∞ (u i)) :=
      ev_forall.mpr fun i => ev_imp.mpr fun hi => (h i hi).smooth
    exact this.mono fun e => by simpa only [Finset.sum_fn] using ContDiff.sum e
  · intro x hx
    let := hx.ok.fact
    simp only [Finset.sum_fn]
    exact Typed.sum (fun i hi => (h i hi).typed hx) hs

end Supply
end

section

/-- Twice-real-part as a bundled linear map. -/
noncomputable def realOut : EAlg.Ten ℂ →L[ℝ] EAlg.Ten ℝ :=
  {(LinearMap.mk (AddHom.mk (fun x i => 2 * (x i).re)
    (fun _ _ => funext fun _ => by simp [mul_add]))
    (fun c x => funext fun _ => by simp; ring)) with
    cont := by fun_prop}

/-- Emission with amplitude. -/
noncomputable def print [Quartic] : Hy (ℝ → Fld → Terms → Fld) :=
  fun m n X => m • twiceReal (qRoot n X)

noncomputable def middle (X Y : Terms) (i : Fin 4) : Terms :=
  fun j => if j < i then X j else if i = j then X j - Y j else Y j

variable [Clock] [Scale] {u : Hy ℝ} {X Y : Hy Terms}

lemma window (s : Std YY u) (h : ∀ j : Fin 4, Supply u (X j)) (t : Hy ℝ) :
    RootWindow t X :=
  ⟨u,s,fun _ hx _ j => ⟨(h j).typed hx,(h j).smooth.mono fun e => e.contDiffAt⟩⟩

lemma middle_supply (x : ∀ j : Fin 4, Supply u (X j)) (y : ∀ j : Fin 4, Supply u (Y j))
    (i j : Fin 4) : Supply u (middle X Y i j) := by
  unfold middle
  by_cases e : j < i
  · simpa only [ite_eq_left e] using x j
  by_cases d : i = j
  · simpa only [ite_eq_right e,ite_eq_left d] using (x j).diff (y j)
  simpa only [ite_eq_right e,ite_eq_right d] using y j

variable [ClockOK] [Drum] [Quartic] [RootOK]
  {n : Hy Fld} {m : Hy ℝ} {x : Hy (V 4)}

lemma continuous_print (sx : InCh x) (hn : ValidN n)
    (s : Std YY u) (h : ∀ j : Fin 4, Supply u (X j)) :
    Ev (ContinuousAt (print m n X) x) := by
  have w := window s h (x 0)
  have cd := (RootOK.point (d := fun _ => u) sx hn w (fun _ => s)
    (fun _ hy j => ((h j).typed (sx.mic hy)).val)).2
  exact cd.mono fun e => continuousAt_const.smul
    (realOut.continuous.continuousAt.comp e.continuousAt)

omit [Scale] [ClockOK] in
lemma telescope :
    Ev (qRoot n X - qRoot n Y = ∑ i, qRoot n (middle X Y i)) := by
  filter_upwards [RootOK.multilinear] with _ m
  obtain ⟨f,e⟩ := m n
  rw [e]
  simpa using! f.map_sub_map_piecewise X Y Finset.univ

omit [ClockOK] in
lemma variation {a e : Hy ℝ} {d : Hy (Fin 4 → ℝ)}
    (sx : InCh x) (hn : ValidN n) (mCost : m ≲[sub] hh ^ a)
    (s : Std YY u) (sX : ∀ j : Fin 4, Supply u (X j)) (sY : ∀ j : Fin 4, Supply u (Y j))
    (sd : ∀ j : Fin 4, Std YY (d j)) (se : Std YY e) (ep : Ev (0 ≤ e))
    (bounds : ∀ y : Hy (V 4), Mic (1/3) x y → ∀ j : Fin 4,
      ‖X j y‖ ≲[sub] hh ^ d j ∧ ‖X j y - Y j y‖ ≲[sub] hh ^ (d j + e)) :
    ‖print m n X x - print m n Y x‖ ≲[sub] hh ^ (a + ((∑ j, d j) + e - rootFee)) := by
  let D : Hy ℝ := (∑ j, d j) + e - rootFee
  have mid (i : Fin 4) : ‖qRoot n (middle X Y i) x‖ ≲[sub] hh ^ D := by
    let p : Hy (Fin 4 → ℝ) := fun j => d j + (if i = j then e else 0)
    have sp (j : Fin 4) : Std YY (p j) :=
      (sd j).map₂ se (fun x y => x + (if i = j then y else 0))
    have w := window s (middle_supply sX sY i) (x 0)
    refine (RootOK.point sx hn w sp ?_).1.val.trans (.of_ev_eq ?_)
    · intro y hy j
      rcases bounds y hy j with ⟨hx,hd⟩
      by_cases eq : i = j
      · subst j; simpa [middle,p] using hd
      simp only [middle,p,ite_eq_right eq,add_zero]
      by_cases l : j < i
      · simpa only [ite_eq_left l] using hx
      simp only [ite_eq_right l]
      vgrow! [hx,hd.trans (sx.ok.rpow_le (ep.mono le_add_of_nonneg_right))]
    · exact .of_forall (by intro; simp [p,D,Finset.sum_add_distrib])
  have diff : ‖qRoot n X x - qRoot n Y x‖ ≲[sub] hh ^ D := by
    have sum : ‖∑ i, qRoot n (middle X Y i) x‖ ≲[sub] hh ^ D := by
      simp only [Fin.sum_univ_four]
      vgrow [mid 0,mid 1,mid 2,mid 3]
    refine .trans (.of_ev_eq ?_) sum
    filter_upwards [telescope (X := X) (Y := Y) (n := n)] with _ e
    rw [← Pi.sub_apply,e,Finset.sum_apply]
  change ‖m • realOut (qRoot n X x) - m • realOut (qRoot n Y x)‖ ≲[sub] hh ^ (a + D)
  simp only [← smul_sub, ← map_sub, norm_smul, Real.norm_eq_abs]
  refine (mCost.abs.mul (.trans (.of_le (.of_forall (norm_nonneg _))
    (.of_forall (realOut.le_opNorm _))) (.mul_left (.const _) diff))).trans
    (.of_ev_eq (sx.ok.pos.mono fun p => (Real.rpow_add p ..).symm))

end

/-! ## The label bound on actual emission -/

lemma orient_norm (X : Terms) (j : Fin 4) (x : V 4) :
    ‖orient X j x‖ = ‖X j x‖ := by unfold orient; split <;> simp

lemma finite_ev {I : Type} [Finite I] (j : Hy I) : ∃ i : I, Ev (j = i) := by
  by_contra! h
  have : Ev (∀ i : I, j ≠ i) :=
    Filter.eventually_all.mpr fun i => ev_not.mpr (h i)
  obtain ⟨_,h⟩ := Filter.Eventually.exists this
  exact h _ rfl

lemma body {l : Hy Hinge} {x : Hy (V 4)} {B : Budget} {c : Hy ℝ}
    (h : ∀ j : Fin 4, j ≠ 0 → l.U x j ≲[B] c) :
    ‖sp (l.U x)‖ ≲[B] c := by
  refine BoundTo.vec_bound fun j => ?_
  obtain ⟨i,e⟩ := finite_ev j
  exact .trans (.of_ev_eq (e.mono fun e => by rw [e]; rfl))
    (h i.succ (Fin.succ_ne_zero _))

section
variable [Clock] [Drum] [Quartic] [Scale]
  {b : Hy Beam} {m d c : Hy ℝ} {n : Hy Fld} {X : Hy Terms}

lemma listen (ok : Scale.Ok) (mCost : m ≲[sub] hh ^ c)
    (h : NarrowR (print m n X) b d) :
    Narrow (qRoot n X) b (d - c) ∨ Narrow (qRoot n X) b.neg (d - c) :=
  narrowR_iff.mp <| NarrowK.of_clm_const realOut <|
    NarrowK.of_smul_cost (z := m) h ok mCost.abs

end

/-- Price we use for comparison (a little better than needed). -/
@[upar_def] def tab : Hy (ℝ → ℝ) := fun r => r * S + 1.85 * A

lemma std_tab {r : Hy ℝ} (s : Std YY r) : Std YY (tab r) :=
  (s.map₂ (show Std (α := ℝ) YY S by upar) (· * ·)).map₂
    (show Std (α := ℝ) YY (1.85 * A) by upar) (· + ·)

section
variable [Device] [Built] [Ribbons] [Drum] [Scale]
  {g : Hy Gate} {i : Hy ℤ} {Y : Hy Terms}

lemma fresh_supply (arr : Receipt .write (-mapFee) Y) (j : Fin 4) :
    Supply (-mapFee) (orient Y j) := by
  by_cases e : j < 2
  · simpa only [orient, ite_eq_left e] using Supply.of_ch (arr.ball j)
  simpa only [orient, ite_eq_right e] using!
    (Supply.of_ch (arr.ball j)).map (starL' ℝ).toContinuousLinearMap

lemma fresh_axis (arr : Receipt .write (-mapFee) Y) (t : StampOn .write g i)
    (j : Fin 4) {p : Hy ℝ} {β : Hy Beam} (here : Mic 0 (mark g i) β.x)
    (sp : Std YY p) (lo : Ev (p < -mapFee + 0.001 * S))
    (h : Narrow (orient Y j) β p) :
    axisErr β.k (spikes (hinge g i) β.x j) ≲[sub] hh ^ (0.2 : ℝ) := by
  have align {b : Hy Beam} (mic : Mic 0 (mark g i) b.x) (h : Narrow (Y j) b p) :
      axisErr b.k (spikes (hinge g i) b.x j) ≲[sub] hh ^ (0.2 : ℝ) :=
    .trans (.of_le (.of_forall (axisErr_nonneg ..)) (.of_forall (axisErr_le_dirErr ..)))
      (arr.align j rfl t mic sp lo h)
  by_cases e : j < 2
  · exact align here (by simpa only [orient, ite_eq_left e] using h)
  simp only [orient, ite_eq_right e] at h
  simpa only [Beam.neg_k,Beam.neg_x,axisErr_neg_left] using
    align (b := β.neg) here ((narrow_star_iff t.ok).mp h)

variable
  [BoxChartAPI] {z : Hy RedFuse} {b : Hy Beam} {r : Hy ℝ}

lemma fresh_label (arr : Receipt .write (-mapFee) Y) (t : StampOn .write g i)
    (G : Glance (hinge g i) z b r)
    (j : Fin 4) (nz : j ≠ 0) {k : Hy (V 4)} {p : Hy ℝ}
    (sp : Std YY p) (lo : Ev (p < -mapFee + 0.001 * S))
    (h : Narrow (orient Y j) ⟨b.x,k⟩ p) :
    (hinge g i).U b.x j ≲[sub] hh ^ (0.69 * δ) := by
  let := t.ok.fact
  by_contra bad
  have high : Ev (-mapFee + 0.001 * S + 4 * (1/3) ≤ p) := by
    refine h.price G.ch sp (by upar) (fresh_supply arr j).cont fun y hy => ?_
    simp only [orient_norm]
    refine arr.tail j rfl t (G.mic.trans hy.zero) nz ?_
    change hh ^ _ ≺[sub] |(hinge g i).U y j|
    have e := roof (G.label_diff hy j) (d := 0.69 * δ) (by upar)
    ugrow [bad,e]
  obtain ⟨_,x,y⟩ := Filter.Eventually.exists (lo.and high)
  exact not_le.mpr x ((le_add_of_nonneg_right (by norm_num)).trans y)

variable [DeviceOK] [FocusTheory] [Quartic] [RootOK]
  {n : Hy Fld}

lemma fresh_quart (arr : Receipt .write (-mapFee) Y) (t : StampOn .write g i)
    (G : Glance (hinge g i) z b r) (hn : ValidN n)
    (hit : Narrow (qRoot n (orient Y)) b (tab r - 4 * aW)) :
    hh ^ (1-r) ≲[sub] (hinge g i).U b.x 0 := by
  let := t.ok.fact
  have s : Std YY (-mapFee) := by upar
  obtain ⟨k,p,sp,sum,total,h⟩ := RootOK.narrow G.ch hn (window s (fresh_supply arr) _)
    ((std_tab G.std).map₂ (show Std YY (4 * aW) by upar) (· - ·)) hit
  have paid (j : Fin 4) : Ev (-mapFee + 4 * (1/3) ≤ p j) :=
    (h j).price G.ch (sp j) s (fresh_supply arr j).cont fun _ hy =>
      ((fresh_supply arr j).typed (G.ch.mic hy)).val
  have low (j : Fin 4) : Ev (p j < -mapFee + 0.001 * S) := by
    have rem : Ev (3 * (-mapFee) + p j ≤ ∑ i, p i) := by
      filter_upwards [Filter.eventually_all.mpr paid] with _ paid
      rw [← Finset.sum_erase_add _ _ (Finset.mem_univ j)]
      refine add_le_add_left ?_ _
      simpa [Finset.card_erase_of_mem] using
        (Finset.sum_le_sum (s := Finset.univ.erase j) fun i _ =>
          le_trans (le_add_of_nonneg_right (by norm_num)) (paid i))
    unfold tab at total
    upar [rem,total,G.cap]
  have row : Row (hinge g i) z b r :=
    ⟨G,body fun j nz => fresh_label (k := k j) arr t G j nz (sp j) (low j) (h j)⟩
  refine row.hear k sum (fun j => roof
    (fresh_axis (β := ⟨b.x,k j⟩) arr t j G.mic (sp j) (low j) (h j)) (by upar)) fun j => ?_
  have m := (h j).freq G.ch (sp j) (.const 1) (.of_forall zero_le_one)
    ⟨_,s,fun _ hy => (fresh_supply arr j).typed (G.ch.mic hy)⟩
  norm_num at m
  ugrow [m,G.ok.pos]

/-! ## The replacement -/

structure Replica (g : Hy Gate) (i : Hy ℤ) (Y X : Hy Terms) : Prop where
  supply (j : Fin 4) : Supply (-mapFee) (X j)
  near (x : Hy (V 4)) (j : Fin 4) : Ev (X j x ≠ 0) → Mic σ0 (mark g i) x
  diff {x : Hy (V 4)} (hx : Mic σ0 (mark g i) x) (j : Fin 4) {a : Hy ℝ}
    (tag : EnvTag j ((hinge g i).U x j) a) :
    ‖orient Y j x - X j x‖ ≲[sub] hh ^ (1.90 * A + a)

namespace Replica
variable {X : Hy Terms} {m : Hy ℝ}
  (rep : Replica g i Y X) (arr : Receipt .write (-mapFee) Y)
  (t : StampOn .write g i)
include rep arr t

omit [BoxChartAPI] [DeviceOK] [FocusTheory] [Quartic] [RootOK] in
lemma tagged {x : Hy (V 4)} (hx : Mic 0 (mark g i) x) (j : Fin 4) {a : Hy ℝ}
    (tag : EnvTag j ((hinge g i).U x j) a) :
    ‖orient Y j x - X j x‖ ≲[sub] hh ^ (1.90 * A + a) := by
  by_cases loc : Mic σ0 (mark g i) x
  · exact rep.diff loc j tag
  have zx : Ev (X j x = 0) :=
    of_not_not fun e => loc (rep.near _ j (ev_not.mpr e))
  have zy : Ev (Y j x = 0) :=
    of_not_not fun e => loc (arr.near j t.toStamp hx (ev_not.mpr e))
  refine .of_le (.of_forall (norm_nonneg _)) ?_
  filter_upwards [zx,zy,t.ok.pos] with _ x y p
  rw [x,sub_zero,orient_norm,y,norm_zero]
  exact (Real.rpow_pos_of_pos p _).le

lemma replace (G : Glance (hinge g i) z b r) (hn : ValidN n)
    (mc : m ≲[sub] hh ^ (4 * aW))
    (visible : NarrowR (print m n X) b (tab r) →
      hh ^ (1-r) ≲[sub] (hinge g i).U b.x 0) :
    ¬NarrowR (print m n (orient Y) - print m n X) b (tab r) := by
  intro hit
  have label : hh ^ (1-r) ≲[sub] (hinge g i).U b.x 0 := by
    rcases hit.of_sub with y|x
    · rcases listen G.ok mc y with h|h
      · exact fresh_quart arr t G hn h
      · exact fresh_quart (b := b.neg) arr t G.neg hn h
    · exact visible x
  obtain ⟨a,s,bonus,env⟩ := G.envelope label
  let := G.ok.fact
  have base : Std YY (-mapFee) := by upar
  suffices Ev (tab r + 4 * (1/3) ≤ tab r) by
    obtain ⟨_,e⟩ := Filter.Eventually.exists this
    exact not_lt_of_ge e (lt_add_of_pos_right _ (by norm_num))
  refine hit.price G.ch (std_tab G.std) (std_tab G.std) ?_ ?_
  · intro x hx
    have ch := G.ch.mic hx
    exact ((continuous_print ch hn base (fresh_supply arr) (m := m)).and
      (continuous_print ch hn base rep.supply (m := m))).mono fun p => p.1.sub p.2
  · intro x hx
    let d : Hy (Fin 4 → ℝ) := fun j => -mapFee + (if j = 0 then a else 0)
    refine roof (variation (d := d) (G.ch.mic hx) hn mc base (fresh_supply arr) rep.supply
      (fun j => base.map₂ s (fun x y => x + (if j = 0 then y else 0)))
      (show Std (α := ℝ) YY (1.90 * A) by upar) (by upar) ?_) ?_
    · intro y hy j
      have here := hx.trans hy
      have mic := G.mic.trans here.zero
      have et : EnvTag j ((hinge g i).U y j) (if j = 0 then a else 0) := by
        by_cases e : j = 0
        · subst j; simpa using env y here
        exact .inl (.of_forall (ite_eq_right e))
      simp only [orient_norm]
      exact ⟨arr.env j rfl t mic et,
        roof (rep.tagged arr t mic j et) (by unfold d; upar)⟩
    · simp only [d, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ,
        ite_true,Finset.sum_const, Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
      upar [bonus]

end Replica
end

/-! ## Pure light -/

open Write Bridge
local notation "patch" k:arg l:arg => hinge (jobGate k l) (cal.write k)

section
variable [Device] [Scale] {k : Hy ℤ} {n m : Hy Harm}

def tone : Hy (ℤ → Harm → Fin 4 → ℝ) :=
  fun k n i => Hb.sign i * Write.Q k n

lemma tone_bound (hk : AliveStack k) (hn : Ev (n ∈ harmonics k)) (i : Fin 4) :
    tone k n i ≲[sub] 1 := by
  have e : Q k n - 1 ≲[sub] 1 := by
    simpa using ((Q_close hk hn).mono level_le_sub).trans
      (hk.ok.rpow_le (b := 0) (by upar))
  unfold tone
  ugrow [e]

lemma tone_resolves (hk : AliveStack k) (hn : Ev (n ∈ harmonics k)) (hm : Ev (m ∈ harmonics k))
    (i : Fin 4)
    (hit : tone k n i - Hb.sign i * tone k m 0 ≲[sub] hh ^ (0.05 : ℝ)) :
    Ev (n = m) := by
  by_contra h
  have low := Q_sep hk hn hm (ev_not.mpr h)
  have gap : hh ^ (0.05 : ℝ) ≺[sub] hh ^ (0.02 : ℝ) :=
    (hk.ok.rpow_lt_rpow (.const _) (.const _)).mpr (by upar)
  have unit : Ev (|Hb.sign i| = 1) := .of_forall (by intro; unfold Hb.sign; split <;> norm_num)
  have pos : Ev (0 < Write.h k ^ (0.02 : ℝ)) := .of_forall (Real.rpow_pos_of_pos (h_pos _) _)
  simp only [tone,sign0,one_mul,← mul_sub] at hit
  have cost : hh ^ (0.02 : ℝ) ≲[sub] Write.h k ^ (0.02 : ℝ) :=
    (hk.same_rpow (.const 0.02)).2.mono level_le_sub
  have e : Ev (|Q k n - Q k m| < Write.h k ^ (0.02 : ℝ)) := by ugrow [unit,hit,gap,pos,cost]
  obtain ⟨_,x,y⟩ := Filter.Eventually.exists (low.and e)
  exact y.not_ge x

end

section
variable [Device] [Scale] [Built] [Cal.Program] [Bench] [Stock] [Annual] [Colors] [Ribbons]
  [StampOK] [RibbonsOK]

lemma phase {g : Hy Gate} {j : Hy ℤ} (t : Stamp g j)
    {x : Hy (V 4)} (hx : Mic 0 (mark g j) x) (i : Fin 4) :
    Typed 0.01 0 (inFace g j i).phase x ∧ Jet 2 0 0 (inFace g j i).phase x := by
  let := t.ok.fact
  have here := (Mic.of_eq (t.inCenter i)).trans hx
  have soft : SoftFace (inFace g j i) :=
    RibbonsOK.soft t.alive (t.mem.mono fun e => circuit.arm_mem_sockets.mpr
      (circuit.into_mem_arms.mpr (circuit.mem_terms.mpr e)))
  constructor
  · obtain ⟨_,s,p,d⟩ := soft.soft
    exact (d.phase x ((OnPatch.small_lt here.tiny s p).mono le_of_lt)).2.mono_p (by upar)
  · obtain ⟨_,s,p,d⟩ := soft.sharp
    have jet := d.phase x ((OnPatch.small_lt here.tiny s p).mono le_of_lt)
    rw [Jet.zero_iff]
    simp only [Real.rpow_zero]
    exact (jet.mono_budget level_le_sub).of_le (by upar)

variable [WriterMap] [WriterOK] [Drum] [NarrowAPI]

lemma carrier {k : Hy ℤ} {l : Hy Lane} {n : Hy Harm} (job : Job k l)
    (hn : Ev (n ∈ harmonics k)) {i : Fin 4} {f : Hy CFld} (w : Swatch k l n i f)
    {b : Hy Beam} {a : Hy ℝ} (here : Mic 0 (gateMark k l) b.x)
    (ch : InCh b.x) (s : Std YY a) (hit : Narrow f b a) :
    ‖tone k n i • spikes (patch k l) b.x i - h k • b.k‖ ≲[sub] hh ^ (0.05 : ℝ) := by
  let := ch.ok.fact
  let φ : Hy (V 4 → ℝ) := tone k n i • (inFace (jobGate k l) (cal.write k) i).phase
  let demod : Hy CFld := fun y => Micro.cis (-(φ y / h k)) • f y
  have cost := tone_bound job.year hn i
  have same : h k ≐[sub] hh := ⟨job.year.same.1.mono level_le_sub,job.year.same.2.mono level_le_sub⟩
  have hit' : Narrow (fun y => Micro.cis (φ y / h k) • demod y) b a := by
    have e (t : ℝ) : Micro.cis t * Micro.cis (-t) = 1 := by simp [Micro.cis, ← Complex.exp_add]
    simpa only [demod, smul_smul, e, one_smul] using hit
  have d := NarrowK.carrier hit' ch s (.const 0.8) (by upar) (.const (-20)) same fun _ hy =>
    let ⟨t,j⟩ := phase job.stamp.toStamp (here.trans hy.zero) i
    ⟨t.const_smul cost, j.const_smul cost, w.demod _⟩
  refine .trans (.of_ev_eq ?_) (roof d (.of_forall (by norm_num)))
  exact .of_forall (by
    intro
    have e : grad φ b.x = tone k n i • spikes (patch k l) b.x i :=
      funext fun _ => pd_const_smul _
    rw [e, norm_sub_rev])

end
section
variable [Device]

def tablet : Hy (ℤ → Finset (Fin 4 → Harm)) :=
  fun k => Fintype.piFinset fun _ => harmonics k

lemma member {k : Hy ℤ} {t : Hy (Fin 4 → Harm)} (ht : Ev (t ∈ tablet k)) (i : Fin 4) :
    Ev (t i ∈ harmonics k) :=
  ht.mono fun e => Fintype.mem_piFinset.mp e i

variable [Scale] {k p : Hy ℤ} {l : Hy Lane} {q : Hy ℝ} {n : Hy Fld}

lemma card_cost (alive : AliveStack k) :
    (tablet k).card ≲[sub] hh ^ (-1 : ℝ) := by
  let := alive.ok.fact
  simp only [tablet,Fintype.card_piFinset, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    Nat.cast_pow]
  refine roof (a := -(2.02*α)*4) ?_ (by upar)
  ugrow [harmonics_size alive, level_le_sub, alive.ok.pos]

open Low
variable [Playback]

structure Docket (k : Hy ℤ) (l : Hy Lane) (p : Hy ℤ) (q : Hy ℝ) : Prop where
  job : Job k l
  page : Ev (p ∈ pages (dest k))
  exp : PageExp k p q

namespace Docket
variable (d : Docket k l p q)
include d

lemma std : Std YY q := d.exp.1

lemma ok : Scale.Ok := d.job.year.ok

lemma window [Pitch] : Ev (1 - 1.03 * δ ≤ q ∧ q ≤ 1 - 0.97 * δ) :=
  Pitch.window d.job.year d.page d.exp

lemma hsame : h k ≐[sub] hh :=
  ⟨d.job.year.same.1.mono level_le_sub, d.job.year.same.2.mono level_le_sub⟩

variable [WriterMap] [Ribbons]

section
variable [Pitch] [Built] [WriterOK] [StampOK] [DeviceOK]

lemma aim : h k * K k l p ≐[sub] hh ^ (1-q) := by
  ugrow [d.ok.pos,d.hsame,d.job.K d.exp]

lemma ink_cost : inkScale k l p ≲[sub] 1 := by
  simpa using (d.job.inkScale d.page d.exp).trans (d.ok.rpow_le (b := 0) (by upar [d.window]))

lemma coat_cost : coat k l p ≲[sub] 1 := by
  simpa using (d.job.coat d.page d.exp).trans (d.ok.rpow_le (b := 0) (by upar [d.window]))

end

variable [Glow] [GlowOK]
    {t : Hy (Fin 4 → Harm)} (hn : ValidN n) (ht : Ev (t ∈ tablet k))
include hn ht

lemma swatch (i : Fin 4) : Swatch k l (t i) i (leaf k l n p t i) := by
  by_cases e : i = 0
  · subst i; simpa [leaf] using (GlowOK.first d.job hn d.page (member ht 0)).1
  simpa only [leaf,ite_eq_right e] using (GlowOK.rest d.job hn e (member ht i)).1

lemma leaf_supply (i : Fin 4) : Supply (-20) (leaf k l n p t i) :=
  .of_ch (d.swatch hn ht i).ch

variable [Pitch] [Built] [WriterOK] [StampOK] [DeviceOK]
  [Drum] [BoxChartAPI]
  {b : Hy Beam} {r : Hy ℝ}

lemma leaf_size {z : Hy RedFuse} (g : Glance (patch k l) z b r)
    (hit : ∀ i : Fin 4, ∃ (w : Hy (V 4)) (a : Hy ℝ), Narrow (leaf k l n p t i) ⟨b.x,w⟩ a) :
    ((patch k l).U b.x 0 ≐[sub] hh ^ (1-q)) ∧
    ‖sp ((patch k l).U b.x)‖ ≲[sub] hh ^ (0.89 * δ) := by
  let := d.ok.fact
  have point (i : Fin 4) :
      ∃ y : Hy (V 4), Mic (1/3) b.x y ∧ Ev (leaf k l n p t i y ≠ 0) := by
    obtain ⟨_,_,hit⟩ := hit i
    obtain ⟨y,hy,v⟩ := hit.value g.ch (d.leaf_supply hn ht i).cont
    refine ⟨y,hy,(v.nz ?_).mono fun e => norm_ne_zero_iff.mp e⟩
    exact d.ok.pos.mono fun e => (Real.rpow_pos_of_pos e _).ne'
  constructor
  · obtain ⟨y,hy,ne⟩ := point 0
    simp only [leaf,ite_true] at ne
    have e : (patch k l).U y 0 ≐[sub] h k * K k l p :=
      (GlowOK.first d.job hn d.page (member ht 0)).2 ne
    have gap : hh ^ (1/3 : ℝ) ≺[sub] hh ^ (1-q) :=
      (d.ok.rpow_lt_rpow (.const _) (d.std.map _)).mpr (by upar [d.window])
    ugrow [d.aim,gap,e,g.label_diff hy 0]
  · refine body fun i nz => ?_
    obtain ⟨y,hy,ne⟩ := point i
    simp only [leaf,ite_eq_right nz] at ne
    have e : (patch k l).U y i ≲[sub] hh ^ (0.89 * δ) :=
      (GlowOK.rest d.job hn nz (member ht i)).2 ne
    ugrow [e,roof (g.label_diff hy i) (d := 0.89*δ) (by upar)]

variable [Quartic] [RootOK] [Cal.Program] [Bench] [Stock] [Annual] [Colors]
  [RibbonsOK] [NarrowAPI]
  {a : Hy ℝ}

structure Flash (k : Hy ℤ) (l : Hy Lane) (q r : Hy ℝ) (x : Hy (V 4)) : Prop where
  size : hh ^ (1-r) ≲[sub] (patch k l).U x 0
  freq : Ev (r ≤ q)
  core : Core k l (0.875 * δ) 0.071 (1.075 * δ) x

def Common (t : Fin 4 → Harm) := ∀ i, t i = t 0

lemma leaf_detected (g : Glance (patch k l) (jobRed k l) b r)
    (s : Std YY a) (hit : Narrow (qRoot n (leaf k l n p t)) b a) :
    Ev (Common t) ∧ Flash k l q r b.x := by
  let := d.ok.fact
  obtain ⟨w,u,std,sum,_,hits⟩ := RootOK.narrow g.ch hn
    (PlayGame.window (.const _) (d.leaf_supply hn ht) _) s hit
  obtain ⟨at0,body⟩ := d.leaf_size hn ht g (fun i => ⟨_,_,hits i⟩)
  have row : Row (patch k l) (jobRed k l) b r := ⟨g,roof body (by upar)⟩
  let c : Hy (V 4) := fun i => tone k (t i) i
  obtain ⟨size,sync⟩ := row.resolves d.hsame c (tone_bound d.job.year (member ht 0) 0)
    (Row.combines _ _ w sum fun i => carrier (b := ⟨b.x,w i⟩) d.job (member ht i)
      (d.swatch hn ht i) g.mic g.ch (std i) (hits i))
  refine ⟨Filter.eventually_all.mpr fun i =>
      tone_resolves d.job.year (member ht i) (member ht 0) i (sync i),
    size, ?_, ⟨⟨g.mic.tiny,?_⟩,by ugrow [roof row.v (d := 0.071) (by upar)],?_⟩⟩
  · have e := (d.ok.rpow_le_rpow (g.std.map (1-·)) (d.std.map (1-·))).mp (size.trans at0.1)
    upar [e]
  · exact g.locate (d.ok.rpow_le (by upar)) (roof body (by upar))
  · have e := d.ok.rpow_le (show Ev (1-q ≤ 1.075 * δ) by upar [d.window])
    ugrow [e,size,g.resolved,at0,row.lag]

lemma printed (g : Glance (patch k l) (jobRed k l) b r)
    (s : Std YY a)
    (hit : NarrowR (print (inkScale k l p) n (leaf k l n p t)) b a) :
    Ev (Common t) ∧ Flash k l q r b.x := by
  have cost : inkScale k l p ≲[sub] hh ^ (0 : ℝ) := by simpa using d.ink_cost
  rcases listen g.ok cost hit with h|h
  · exact d.leaf_detected hn ht g (s.map (·-0)) h
  · exact d.leaf_detected (b := b.neg) hn ht g.neg (s.map (·-0)) h

end Docket

/-! ## Expanding -/

def amp : Hy (ℤ → ℝ) := fun k => h k ^ (4 * aW)

noncomputable def reOut : CFld →ₗ[ℝ] Fld where
  toFun f x := realOut (f x)
  map_add' _ _ := funext fun _ => map_add realOut ..
  map_smul' _ _ := funext fun _ => map_smul realOut ..

variable [WriterMap] [Ribbons] [Glow]

noncomputable def score [Quartic] : Hy (ℤ → Lane → Fld → ℤ → (Fin 4 → Harm) → Fld) :=
  fun k l n p t => print (inkScale k l p) n (leaf k l n p t)

noncomputable def pile [Quartic] : Hy (ℤ → Lane → Fld → ℤ → Fld) :=
  fun k l n p => ∑ t ∈ tablet k, score k l n p t

section
variable [UIdx]
omit [Scale]

def side (k : ℤ) (l : Lane) (p : ℤ) (i : Fin 4) :=
  if i = 0 then coat k l p else h k ^ 4

omit [Glow] in
lemma weight (k : ℤ) (l : Lane) (p : ℤ) :
    amp k * (∏ i, side k l p i) = inkScale k l p := by
  simp [Fin.prod_univ_four, side, coat, amp, Real.rpow_add (h_pos _)]
  have pos := Real.rpow_pos_of_pos (h_pos k) (4 * aW)
  have pos' := h_pos k
  field_simp

lemma expand (k : ℤ) (l : Lane) (n : Fld)
    (m : MultilinearMap ℝ (fun _ : Fin 4 => CFld) Fld) :
    amp k • m (castLight k l n) =
      ∑ p ∈ pages (dest k), ∑ t ∈ tablet k, inkScale k l p • m (leaf k l n p t) := by
  let x p i j := leaf k l n p (fun _ => j) i
  let Y (p : ℤ) : Terms := fun i => ∑ j ∈ harmonics k, x p i j
  let f p := side k l p 0 • Y p 0
  let X := castLight k l n
  have base : castLight k l n = Function.update X 0 (∑ p ∈ pages (dest k), f p) := by
    funext i
    by_cases e : i = 0
    · subst i; rw [Function.update_self]; simp only [castLight, ite_true]; rfl
    · rw [Function.update_of_ne e]
  rw [base, m.map_update_sum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun p _ => ?_
  have branch : Function.update X 0 (f p) = fun i => side k l p i • Y p i := by
    funext i
    by_cases e : i = 0
    · subst i; rw [Function.update_self]
    · rw [Function.update_of_ne e]; simp only [X,castLight,Y,x,leaf,side,ite_eq_right e]
  have mm : m (Y p) = ∑ t ∈ tablet k, m (leaf k l n p t) :=
    m.map_sum_finset (x p) (fun _ => harmonics k)
  rw [branch, m.map_smul_univ, smul_smul, weight, mm, Finset.smul_sum]

end

omit [Scale] in
lemma expand_print [Quartic] [Drum] [RootOK] :
    Ev (print (amp k) n (castLight k l n) = ∑ p ∈ pages (dest k), pile k l n p) := by
  filter_upwards [RootOK.multilinear] with _ ml
  obtain ⟨f,e⟩ := ml n
  unfold pile score print
  rw [e]
  exact expand k l n (reOut.compMultilinearMap (f.restrictScalars ℝ))

open Classical in
noncomputable def common : Hy (ℤ → Finset (Fin 4 → Harm)) :=
  fun k => (tablet k).filter Docket.Common

omit [Scale] in
lemma diagonal [UIdx] [Quartic] (k : ℤ) (l : Lane) (n : Fld) (p : ℤ) :
    bill k l n p = ∑ t ∈ common k, score k l n p t := by
  classical
  unfold bill
  change _ • reOut (∑ _ ∈ _, _) = _
  rw [map_sum, Finset.smul_sum]
  refine Finset.sum_bij (fun j _ _ => j) (fun j h => Finset.mem_filter.mpr
    ⟨Fintype.mem_piFinset.mpr (fun _ => h), fun _ => rfl⟩)
    (fun _ _ _ _ e => congrFun e 0) ?_ (fun _ _ => rfl)
  intro t h
  obtain ⟨inTab,c⟩ := Finset.mem_filter.mp h
  exact ⟨t 0,Fintype.mem_piFinset.mp inTab 0,(funext c).symm⟩

end
open Low

variable [Device] [Scale] {k p : Hy ℤ} {l : Hy Lane} {q r a : Hy ℝ} {n : Hy Fld} {b : Hy Beam}

lemma pages_small [DatesOk] (hk : AliveStack k) :
    (pages (dest k)).card ≲[sub] 1 :=
  (DatesOk.span (DatesOk.dates hk).dest_alive).card

omit [Device] [Scale] in
lemma cont_sum {I : Type} [Nonempty I] {s : Hy (Finset I)} {f : Hy (I → Fld)} {x : Hy (V 4)}
    (h : ∀ i : Hy I, Ev (i ∈ s) → Ev (ContinuousAt (f i) x)) :
    Ev (ContinuousAt (∑ i ∈ s, f i) x) := by
  have e : Ev (∀ i ∈ s, ContinuousAt (f i) x) :=
    ev_forall.mpr fun i => ev_imp.mpr (h i)
  exact e.mono fun e => by rw [Finset.sum_fn]; exact tendsto_finsetSum _ e

lemma scatter [Drum] {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {I : Type} {s : Hy (Finset I)} (f : Hy (I → V 4 → E))
    (h : NarrowR (∑ i ∈ s, f i) b a)
    (ok : Scale.Ok) (cost : s.card ≲[sub] hh ^ (-1 : ℝ)) :
    ∃ i : Hy I, Ev (i ∈ s) ∧ NarrowR (f i) b (a+1) := by
  simp only [Finset.sum_fn] at h
  exact h.of_sum ok cost

lemma scatter_small [Drum] {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {I : Type} {s : Hy (Finset I)} (f : Hy (I → V 4 → E))
    (h : NarrowR (∑ i ∈ s, f i) b a)
    (ok : Scale.Ok) (cost : s.card ≲[sub] 1) :
    ∃ i : Hy I, Ev (i ∈ s) ∧ NarrowR (f i) b a := by
  simp only [Finset.sum_fn] at h
  exact h.of_sum_small ok cost

section
variable [Playback]

lemma docket [Pitch] (job : Job k l) (pg : Ev (p ∈ pages (dest k))) :
    ∃ q : Hy ℝ, Docket k l p q :=
  let ⟨_,e⟩ := Pitch.exp job.year pg; ⟨_,job,pg,e⟩

variable [WriterMap] [Ribbons] [Glow] [GlowOK]

namespace Docket
variable [DeviceOK] [Quartic] [Drum] [RootOK]
  (d : Docket k l p q) (hn : ValidN n)
include d hn

lemma pile_cont {x : Hy (V 4)} (hx : InCh x) :
    Ev (ContinuousAt (pile k l n p) x) :=
  cont_sum (f := score k l n p) fun _ ht =>
    continuous_print hx hn (.const _) (d.leaf_supply hn ht)

lemma bill_cont {x : Hy (V 4)} (hx : InCh x) :
    Ev (ContinuousAt (bill k l n p) x) := by
  classical
  simp only [diagonal]
  exact cont_sum fun _ ht => continuous_print hx hn (.const _) (d.leaf_supply hn
    (ht.mono fun e => (Finset.mem_filter.mp e).1))

variable [Pitch] [Built] [WriterOK] [StampOK] [BoxChartAPI]
  [Cal.Program] [Bench] [Stock] [Annual] [Colors] [RibbonsOK] [NarrowAPI]
  (g : Glance (patch k l) (jobRed k l) b r) (sa : Std YY a)
include g sa

lemma pile_flash (hit : NarrowR (pile k l n p) b a) :
    Flash k l q r b.x := by
  unfold pile at hit
  obtain ⟨t,ht,h⟩ := scatter (score k l n p) hit g.ok (card_cost d.job.year)
  exact (d.printed hn ht g (sa.map (·+1)) h).2

lemma off_diagonal : ¬ NarrowR (pile k l n p - bill k l n p) b a := by
  classical
  let T : Hy (Finset (Fin 4 → Harm)) := tablet k \ common k
  intro hit
  have h : NarrowR (∑ t ∈ T, score k l n p t) b a :=
    hit.congr_ev (.of_forall (by
      intro; unfold T; rw [pile, diagonal, Finset.sum_sdiff_eq_sub (show common k ⊆ tablet k from Finset.filter_subset _ _)]))
  have card : T.card ≲[sub] hh ^ (-1 : ℝ) :=
    .trans (.of_le (.of_forall (Nat.cast_nonneg _))
      (.of_forall (Nat.cast_le.mpr (Finset.card_le_card Finset.sdiff_subset)))) (card_cost d.job.year)
  obtain ⟨t,ht,z⟩ := scatter (score k l n p) h g.ok card
  have const := (d.printed hn (ht.mono fun e => Finset.sdiff_subset e) g (sa.map (·+1)) z).1
  obtain ⟨_,ht,c⟩ := Filter.Eventually.exists (ht.and const)
  obtain ⟨ht,off⟩ := Finset.mem_sdiff.mp ht
  exact off (Finset.mem_filter.mpr ⟨ht,c⟩)

omit d in
lemma print_size [DatesOk] (job : Job k l)
    (hit : NarrowR (print (amp k) n (castLight k l n)) b a) :
    hh ^ (1-r) ≲[sub] (patch k l).U b.x 0 := by
  have h := hit.congr_ev expand_print
  obtain ⟨p,hp,z⟩ := scatter_small (pile k l n) h g.ok (pages_small job.year)
  obtain ⟨_,d⟩ := docket job hp
  exact (d.pile_flash hn g sa z).size

end Docket

end

/-! ## The light is localized -/

structure Seal (x : Hy (V 4)) (a : Hy ℝ) (f : Hy CFld) : Prop where
  supply : Supply a f
  off {y : Hy (V 4)} : ¬Mic σ0 x y → Ev (f y = 0)

namespace Seal
variable {x : Hy (V 4)} {f : Hy CFld}

lemma less (h : Seal x a f) {c : Hy ℝ} (e : Ev (c ≤ a)) : Seal x c f :=
  ⟨h.supply.less e, h.off⟩

lemma near (h : Seal x a f) {y : Hy (V 4)} (e : Ev (f y ≠ 0)) : Mic σ0 x y :=
  of_not_not fun bad => ev_not.mp e (h.off bad)

lemma smul (h : Seal x a f) {c : Hy ℝ} (cost : c ≲[sub] 1) :
    Seal x a (c • f) :=
  ⟨h.supply.smul cost, fun e => (h.off e).mono fun z => by rw [Pi.smul_apply,z,smul_zero]⟩

lemma sum {I : Type} [Nonempty I] {s : Hy (Finset I)} {u : Hy (I → CFld)} {c : Hy ℝ}
    (cost : s.card ≲[sub] hh ^ c) (h : ∀ i : Hy I, Ev (i ∈ s) → Seal x a (u i)) :
    Seal x (a+c) (∑ i ∈ s, u i) where
  supply := Supply.sum cost fun i hi => (h i hi).supply
  off {y} e := by
    have z : Ev (∀ i ∈ s, u i y = 0) :=
      ev_forall.mpr fun i => ev_imp.mpr fun hi => (h i hi).off e
    exact z.mono fun z => by rw [Finset.sum_apply]; exact Finset.sum_eq_zero z

lemma from_slot [WriterMap] [Ribbons] {i : Fin 4} {m : Hy Harm}
    (sw : Swatch k l m i f) : Seal (gateMark k l) (-20) f :=
  ⟨.of_ch sw.ch, fun e => of_not_not fun ne => e (sw.patch (ev_not.mpr ne))⟩

lemma cast [Playback] [WriterMap] [Ribbons] [Glow] [GlowOK] [Built] [WriterOK]
    [StampOK] [DeviceOK] [Pitch] [DatesOk]
    (job : Job k l) (hn : ValidN n) (i : Fin 4) :
    Seal (gateMark k l) (-mapFee) (castLight k l n i) := by
  have card := (harmonics_size job.year).1.mono level_le_sub
  unfold castLight
  by_cases e : i = 0
  · simp only [ite_eq_left e]
    have pagesCard : (pages (dest k)).card ≲[sub] hh ^ (0 : ℝ) := by simpa using pages_small job.year
    refine less (sum (a := -20 + -(2.02*α)) pagesCard fun p hp => ?_) (by upar)
    obtain ⟨_,d⟩ := docket job hp
    exact smul (sum card fun m hm => from_slot (GlowOK.first job hn hp hm).1) d.coat_cost
  · simp only [ite_eq_right e]
    refine less (smul (sum card fun m hm => from_slot (GlowOK.rest job hn e hm).1) ?_) (by upar)
    exact .of_le (.of_forall (pow_nonneg (h_pos _).le _))
      (.of_forall (pow_le_one₀ (h_pos _).le (cal.h_le_one _)))

end Seal

variable [Built] [Ribbons] [Drum]

section
open Geo
variable [Bench] [Stock] [Colors] [Annual] [Cal.Program] [Badges] [RibbonsOK] [PoseOK]

lemma watch_glance (w : Watch b r) {g : Hy Gate} {i : Hy ℤ} (t : StampOn .write g i)
    (here : Mic 0 (mark g i) b.x) :
    Glance (hinge g i) (red g i) b r where
  toWatch := w
  writes := PlayHinge.writing t
  mic := here
  strong := PoseOK.strong t here w.seen
  space := (PoseOK.space t here w.seen).mono level_le_sub
  locate := PoseOK.locate t here w.seen

lemma job_glance [WriterMap] [WriterOK] (w : Watch b r) (job : Job k l)
    (here : Mic 0 (gateMark k l) b.x) :
    Glance (patch k l) (jobRed k l) b r := by
  have e : @Eq (Hy RedFuse) (jobRed k l) (red (jobGate k l) (cal.write k)) := by
    funext _
    unfold jobRed red
    rw [Calendar.label, Calendar.macroOfCycle, cal.stackOfCycle_write]
    rfl
  rw [e]
  exact watch_glance w job.stamp here

end

/-! ## Actual arrival, including in the absence of pages -/

omit [Device] [Scale] [Built] [Ribbons] [Drum] in
lemma orient_dist (Y X : Terms) (i : Fin 4) (y : V 4) :
    ‖orient Y i y - orient X i y‖ = ‖Y i y - X i y‖ := by
  unfold orient
  split
  · rfl
  · simp [← star_sub]

variable [WriterMap]

def Off (g : Hy Gate) (i : Hy ℤ) : Prop :=
  ¬ ∃ (k : Hy ℤ) (l : Hy Lane), Job k l ∧ Ev (g = jobGate k l ∧ i = cal.write k)

variable [Glow] [Playback]

structure Returns (n : Hy Fld) (Y : Hy Terms) : Prop where
  off {g : Hy Gate} {i : Hy ℤ} (t : StampOn .write g i) (h : Off g i) :
    Replica g i Y 0
  job {k : Hy ℤ} {l : Hy Lane} (job : Job k l) :
    Replica (jobGate k l) (cal.write k) Y (castLight k l n)

open Spec

variable [Servo] [Signals] [LiveGate] [Annual] [Cabinet] [Schedule] [RunsModel]

omit [Drum] in
lemma returns [GlowOK] [GlowMid] [Transfer] [WriterOK] [StampOK] [DeviceOK] [Pitch] [DatesOk]
    {e : Hy (Fld → Fld → Terms)} (ok : TransferOK e)
    {R f : Hy Fld} (hR : Force A R) (hf : Ch 1 (10 * (S : ℝ)) f)
    (hn : ValidN (softN R)) :
    Returns (softN R) (qOut (softN R) .write (e R f)) := by
  let n : Hy Fld := softN R
  let Y : Hy Terms := qOut n .write (e R f)
  have close {g : Hy Gate} {i : Hy ℤ} (t : StampOn .write g i) {y : Hy (V 4)}
      (hy : Mic σ0 (mark g i) y) (j : Fin 4) {a : Hy ℝ}
      (tag : EnvTag j ((hinge g i).U y j) a) :
      ‖orient Y j y - orient (mid g i n) j y‖ ≲[sub] hh ^ (1.90 * A + a) := by
    let := t.ok.fact
    simp only [orient_dist]
    exact roof (ok.agree hR hf t hy j tag) (by upar)
  change Returns n Y
  constructor
  · intro g i t off
    exact {
      supply _ := ⟨.of_forall contDiff_const,fun hx => letI := hx.ok.fact; Typed.zero⟩
      near _ _ h := (ev_not.mp h (.of_forall rfl)).elim
      diff {y} hy j a tag := .trans (.of_ev_eq ((Transfer.mid_zero t off n).mono fun m =>
        by rw [m]; simp [orient])) (close t hy j tag)}
  · intro k l job
    refine ⟨fun j => (Seal.cast job hn j).supply, fun _ j => (Seal.cast job hn j).near, ?_⟩
    intro y hy j a tag
    exact .trans (.of_le (.of_forall (norm_nonneg _)) (.of_forall (norm_sub_le_norm_sub_add_norm_sub ..)))
      ((close job.stamp hy j tag).add (GlowMid.mid job hn hy j tag))

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.PlayGame
