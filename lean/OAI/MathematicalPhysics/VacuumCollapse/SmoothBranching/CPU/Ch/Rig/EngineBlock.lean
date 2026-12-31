module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.Ch.Rig.EngineReach

/-!
# Sharp bounds by limited blocks

Pinning to a coarse initial cell allows sharp control throughout
a block. We may taper around a single path, by reachability
and stability to jumps. This allows applying the single-step
approximation simultaneously at all steps. Scalar contractions
commute through the matrices, leaving precisely the matrix cost.

For reassembly: a live cross product at either end forces paths
meeting there (use a second pin and the adjacent pair test).
This forces the paths to start close together, so different cells
of one color are almost orthogonal.

The resulting bound on limited blocks is uniform in block size,
so upon iteration over the full line the only cost to leading order
is the stated exponential in elapsed time. Peel the outermost steps
to convert this into a kernel bound.

-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.Ch.Rig

set_option autoImplicit false

@[expose] public section

noncomputable section

open scoped VacuumCollapse.Extensions.Matrix DecArith FilterAll

open Ultra Param Filter Bichar MeasureTheory SpK
open scoped FastInstances FastInstances.Normed
open scoped Matrix Matrix.Norms.Elementwise FastInstances.Elementwise
sb_fix_matrix

/-! ## Live cross products -/

theorem adj_comp {K W : SpK} (h : K.Nice) (g : W.Nice) :
    (K.comp W).adj = W.adj.comp K.adj := by
  funext x y
  change flipM (K.comp W y x) = _
  rw [h.comp_eq g,g.adj.comp_eq h.adj]
  have hc : Continuous (fun z => K y z * W z x) :=
    (h.ct continuous_const continuous_id).mul (g.ct continuous_id continuous_const)
  have hi : Integrable (fun z => K y z * W z x) :=
    hc.integrable_of_hasCompactSupport (compact_zero compact_disk (by
      intro z hz; rw [h.right hz,zero_mul]))
  rw [← flipM.integral_comp_comm hi]
  exact integral_congr_ae (.of_forall (fun _ => Matrix.conjTranspose_mul ..))

variable [Scale]

def Current (K : Hy SpK) : Prop :=
  ∃ x y : Hy (V 3), Live (K x y)

variable {K W : Hy SpK}

namespace Current

theorem congr (h : Current K) (e : Ev (K=W)) : Current W :=
  let ⟨x,y,g⟩ := h
  ⟨x,y,g.eq e⟩

theorem of_adj (h : Current K.adj) : Current K :=
  let ⟨x,y,g⟩ := h
  ⟨y,x,g.map flipM⟩

theorem of_toward {b : Bool} (h : Current (toward b K)) : Current K := by
  cases b
  · exact of_adj h
  exact h

theorem adj (h : Current K) : Current K.adj :=
  of_adj (h.congr (.of_forall (adj_adj _).symm))

theorem split (h : Current (K.comp W)) (hk : Holds K) (hw : Holds W) :
    Current K ∧ Current W :=
  let ⟨x,y,g⟩ := h
  let ⟨z,l,r⟩ := hk.split hw g
  ⟨⟨x,z,l⟩,⟨z,y,r⟩⟩

theorem swap (h : Current (K.adj.comp W)) (hk : Holds K) (hw : Holds W) :
    Current (W.adj.comp K) := by
  refine h.adj.congr ?_
  filter_upwards [hk.nice,hw.nice] with _ k w
  rw [adj_comp k.adj w,adj_adj]

theorem peel {U : Hy SpK} (h : Current (K.comp (W.comp U))) (hk : Holds K) (hw : Holds W)
    (hu : Holds U) :
    Current (K.comp W) :=
  ((h.congr (filter_all _ => ((¡hk.nice).comp_assoc ¡hw.nice ¡hu.nice).symm)).split
    (hk.comp hw) hu).1

end Current

theorem Holds.toward (h : Holds K) (b : Bool) : Holds (toward b K) := by
  cases b
  · exact h.adj
  exact h

def port (G : Grid) : Bool → ℕ
  | true => G.hi-1
  | false => G.lo

variable [Scene] {R S : Hy Reel} {b : Bool}

namespace Runs

variable (h : Runs R)
include h

theorem port_mem (b : Bool) : Member R (port R.G b) := by
  cases b
  · exact h.lo
  exact h.last

theorem peel (hk : Holds K) (g : Current (K.comp (toward b (R.chain film)))) :
    Current (K.comp (toward b (R.tap film (port R.G b)))) := by
  rcases h.cases with ho|hm
  · refine g.congr ?_
    cases b
    · exact ho.chain.mono fun e => congrArg (fun z => K.comp (toward false z)) e
    · exact ho.chain_last.mono fun e => congrArg _ e
  cases b
  · have a := h.tap h.lo
    have u := h.strip hm.tail
    refine Current.peel (g.congr ?_) hk a.adj u.adj
    filter_upwards [h.first hm,u.nice,a.nice] with _ e u a
    rw [e,toward,adj_comp u a,port]
  · exact Current.peel ((show Current (K.comp (R.chain film)) from g).congr
      ((h.final hm).mono (congrArg _))) hk (h.tap h.last) (h.strip hm.init)

theorem thread (g : Current (R.chain film)) : ∃ w : Hy Thread, Path R w :=
  let ⟨_,_,l⟩ := g
  h.path l

end Runs

def Crosses (R S : Hy Reel) (b : Bool) : Prop :=
  Current (cross b b (R.chain film) (S.chain film))

namespace Crosses

variable (g : Crosses R S b) (h : Runs R) (f : Runs S)
include g h f

theorem threads :
    (∃ w : Hy Thread, Path R w) ∧ (∃ w : Hy Thread, Path S w) :=
  let ⟨l,r⟩ := Current.split g (h.holds.toward b).adj (f.holds.toward b)
  ⟨h.thread l.of_adj.of_toward, f.thread r.of_toward⟩

theorem clash :
    Current (cross b b (R.tap film (port R.G b)) (S.tap film (port S.G b))) := by
  have a := h.holds.toward b
  have u := f.holds.toward b
  have al := (h.tap (h.port_mem b)).toward b
  exact f.peel al.adj ((h.peel u.adj (Current.swap g a u)).swap u al)

omit h f in
theorem pin {i j : Hy ℕ} (hi : Member R i) (hj : Member S j) :
    ∃ n m : Hy Label, Crosses (R.pin i 0.49 n) (S.pin j 0.49 m) b := by
  obtain ⟨x,y,l⟩ := g
  obtain ⟨n,l⟩ := l.pin_chain (evalK x y ∘ₗ crossR b b (S.chain film)) trace_pos hi
  obtain ⟨m,l⟩ := l.pin_chain (evalK x y ∘ₗ crossL b b ((R.pin i 0.49 n).chain film))
    trace_pos hj
  exact ⟨n,m,x,y,l⟩

end Crosses

omit [Scale] [Scene] in
theorem tight : (0:ℝ) < 0.488 := by darith

omit [Scale] [Scene] in
theorem wide : (0:ℝ) < 0.486 := by darith

def Reel.base (R : Reel) (m : Label) :=
  R.pin R.G.lo 0.486 m

theorem Runs.base (h : Runs R) (m : Hy Label) :
    Runs (R.base m) :=
  h.pin _ wide (.of_forall (by intro; darith)) m

theorem Runs.tag (h : Runs R) (i : Hy ℕ) (n : Hy Label) :
    Runs (R.pin i 0.49 n) :=
  h.pin i trace_pos (.of_forall le_rfl) n

variable {l m : Hy Label}

theorem Crosses.back (g : Crosses (R.base l) (R.base m) b)
    (h : Runs R) :
    ∃ (w u : Hy Thread) (e : Hy ℝ),
      Path (R.base l) w ∧ Path (R.base m) u ∧
      Pitch e (w (port R.G b)).2 ∧
      Tie e (0.488*e) (w (port R.G b)) (u (port R.G b)) := by
  let i : Hy ℕ := port R.G b
  have hi := h.port_mem b
  obtain ⟨n,r,c⟩ := g.pin (i := i) (j := i) hi hi
  have a := (h.base l).tag i n
  have d := (h.base m).tag i r
  obtain ⟨⟨w,t⟩,⟨u,s⟩⟩ := c.threads a d
  obtain ⟨x,y,k⟩ := c.clash a d
  obtain ⟨e,p,q,gp,gq,hp,hq,tie,_⟩ := link (a := b) (b := b)
    (a.ready (i := i) hi).fine (d.ready (i := i) hi).fine k
  change TestedAt R e i _ at hp hq
  have pair : Tie e (0.499*e) p q := by
    cases b
    · exact hp.of_entry hq tie
    · exact hp.of_exit hq tie
  have ep := hp.pitch.epos
  have le₁ : Ev (0.488*e ≤ 0.49*e) :=
    ep.mono fun g => mul_le_mul_of_nonneg_right (by darith) g.le
  have le₂ : Ev (0.488*e ≤ 0.499*e) :=
    ep.mono fun g => mul_le_mul_of_nonneg_right (by darith) g.le
  have p₁ := ((pin_cover gp).tie trace_pos hp.pitch (t.covers hi)).weak le₁
  have q₁ := ((pin_cover gq).tie trace_pos hq.pitch (s.covers hi)).weak le₁
  exact ⟨w,u,e,t.unpin,s.unpin,p₁.pitch hp.pitch (hp.pitch.fine.mul_left _ tight),
    p₁.symm.trans ((pair.weak le₂).trans q₁)⟩

theorem Crosses.label (g : Crosses (R.base l) (R.base m) b) (h : Runs R) (hs : Short R)
    (he : Ev (hue l = hue m)) :
    Ev (l=m) := by
  obtain ⟨w,u,e,t,s,p,k⟩ := g.back h
  have a := p.fine.mul_left _ tight
  have tie := t.unpin.compare h hs s.unpin a (.of_forall le_rfl) (h.port_mem b) h.lo p k
  exact tie.same_label (t.unpin.persist h hs (h.port_mem b) h.lo p) wide a
    (p.epos.mono fun hp => mul_lt_mul_of_pos_right (by darith) hp)
    (t.covers h.lo) (s.covers h.lo) he

theorem Runs.layer (h : Runs R) (hs : Short R) {M : Hy ℝ} (hm : Ev (1 ≤ M))
    (hb : ∀ m : Hy Label, Ev (‖((R.base m).chain film).op‖ ≤ M)) :
    Ev (‖(R.chain film).op‖ ≤ tax * M) := by
  refine layering (catalog_small _) hm (fun m => (R.base m).chain film)
    (pin_partition wide h.lo) (fun m => (h.base m).chain_nice) hb
    (fun b l m ne he x y hl => ?_)
  have g : Crosses (R.base l) (R.base m) b := ⟨x,y,hl⟩
  exact ev_not.mp ne (g.label h hs he)

/-! ## Around a single path

Taper to a neighborhood of this path, paying only a negligible
error, since any competing path stays in step with it.
-/

omit [Scale] [Scene] in
theorem broad : (0:ℝ) < 0.484 := by darith

def iris (q : Phase) := tile 0.484 (pivot 0.484 q)

def taper (R : Reel) (w : Thread) : Masks :=
  fun i => if i = R.G.lo then 1 else (iris (w i)).band

def Reel.clip (R : Reel) (m : Label) (w : Thread) : Reel :=
  (R.base m).trim (taper R w)

variable {w : Hy Thread}

theorem taper_veil (R S : Hy Reel) (w : Hy Thread) :
    Veil 0.49 S (taper R w) := by
  intro i _
  by_cases e : Ev (i=R.G.lo)
  · exact Dye.one.congr (e.mono fun g => (ite_eq_left g).symm)
  · exact (Dye.tile broad (.of_forall (by intro; darith)) (pivot _ (w i))).congr
      ((ev_not.mpr e).mono fun g => (ite_eq_right g).symm)

namespace Runs

variable (h : Runs R) (hs : Short R) (t : Path (R.base m) w)
include h

theorem clip (m : Hy Label) (w : Hy Thread) : Runs (R.clip m w) :=
  (h.base m).veil (taper_veil _ _ _)

include hs t

theorem taper_one {u : Hy Thread} (s : Path (R.base m) u) {i : Hy ℕ} (hi : Member R i) :
    Ev (atGate (R.base m).G (taper R w) i (u i) = 1) := by
  obtain ⟨_,p⟩ := t.unpin.pitch h h.lo
  have a := p.fine.mul_left _ wide
  have tie := t.unpin.compare h hs s.unpin a
    (p.epos.mono fun g => mul_le_mul_of_nonneg_right (by darith) g.le) h.lo hi p
    ((t.covers h.lo).tie wide p (s.covers h.lo))
  have e := tie.pivot_one (t.unpin.persist h hs h.lo hi p) broad a
    (p.epos.mono fun g => mul_lt_mul_of_pos_right (by darith) g)
  filter_upwards [e] with _ g
  rw [atGate,taper]
  split
  · rfl
  exact g

theorem clip_dead :
    Dead ((R.base m).chain film - (R.clip m w).chain film) := by
  intro x y l
  obtain ⟨i,hi,g⟩ := (h.base m).tear_live (b := taper R w) (x := x) (y := y) l
  obtain ⟨u,s⟩ := Runs.path ((h.base m).tear (taper_veil _ _ _) hi) g
  exact ev_not.mp (active_pass (s.pass hi)).2 (h.taper_one hs t s.untrim hi)

theorem clip_flat :
    Flat (((R.base m).chain film).op - ((R.clip m w).chain film).op) :=
  let a := (h.base m).chain_nice
  let d := (h.clip m w).chain_nice
  ((h.clip_dead hs t).op (filter_all _ => (¡a).sub ¡d)).congr
    (filter_all _ => (¡a).op_sub ¡d)

end Runs

def shutter (R : Reel) (m : Label) (w : Thread) (i : ℕ) : Window :=
  if i = R.G.lo then cell 0.486 m else iris (w i)

omit [Scale] [Scene] in
theorem shutter_eq (R : Reel) (m : Label) (w : Thread) (i : ℕ) :
    (R.clip m w).take i = (R.take i).trim (shutter R m w i).band := by
  suffices e : (R.M i * markAt R.G.lo (pane 0.486 m) i) * taper R w i =
      R.M i * (shutter R m w i).band from
    congrArg (Take.mk _ _ _) e
  unfold markAt taper shutter
  split
  · subst i
    rw [Masks.put_eq,mul_one]
    rfl
  · rename_i he
    rw [Masks.put_ne _ _ _ he,Pi.one_apply,mul_one]

variable {i : Hy ℕ} {e : Hy ℝ}

omit [Scene] in
theorem Localized.congr {a : Hy ℝ} {p : Hy Phase} {W V : Hy Window}
    (l : Localized e a p W) (he : Ev (V=W)) :
    Localized e a p V where
  valid := filter_all _ => (¡he).symm ▸ (¡l.valid)
  x z g := l.x z (filter_all _ => (¡he) ▸ (¡g))
  k z g := l.k z (filter_all _ => (¡he) ▸ (¡g))

theorem shutter_localized (h : Runs R) (t : Path (R.base m) w)
    (p : Pitch e (w i).2) :
    Localized e (0.484*e) (w i) (shutter R m w i) := by
  by_cases he : Ev (i=R.G.lo)
  · have c := (t.covers h.lo).congr (he.mono fun g => congrArg w g.symm)
    have l := (c.localized wide p).weak (p.epos.mono fun g =>
      mul_le_mul_of_nonneg_right (show (0.484:ℝ) ≤ 0.486 by darith) g.le)
    exact l.congr (he.mono fun e => ite_eq_left e)
  · exact (foot_localized broad p (.of_forall (foot_pivot ..))).congr
      ((ev_not.mpr he).mono fun g => ite_eq_right g)

theorem clip_close (h : Plays 0.41 R) (t : Path (R.base m) w)
    (hi : Member R i) (p : Pitch e (w i).2) :
    Close (0.02*e) (R.factor film w i) ((R.clip m w).tap film i) := by
  simp only [Reel.tap, shutter_eq]
  exact close_sharp (h.ready hi) (t.unpin.tested h hi p)
    (passes_disk (t.unpin.pass hi)) (shutter_localized h.runs t p)

/-! ## Multiplying -/

section

omit [Scale] [Scene]

theorem Shrink.mul {U V : Op} (h : Shrink U) (g : Shrink V) : Shrink (U*V) where
  small := (norm_mul_le U V).trans ((mul_le_of_le_one_left (norm_nonneg V) h.small).trans g.small)
  comm B := by rw [mul_assoc,g.comm,←mul_assoc,h.comm,mul_assoc]

def Almost (A : Op) (B : Mtx) (ε : ℝ) : Prop :=
  ∃ U : Op, Shrink U ∧ ‖A - actM B * U‖ ≤ ε

theorem actM_one : actM 1 = 1 := by
  exact ContinuousLinearMap.ext fun f => H.ext fun x => by
    rw [actM_apply,Matrix.one_mulVec]
    rfl

theorem Almost.one {ε : ℝ} (h : 0 ≤ ε) : Almost 1 1 ε :=
  ⟨1,⟨ContinuousLinearMap.norm_id_le, fun _ => by rw [one_mul,mul_one]⟩,
    by rw [mul_one,actM_one,sub_self]; exact (norm_zero (E := Op)).le.trans h⟩

theorem Almost.norm {A : Op} {B : Mtx} {ε : ℝ} (h : Almost A B ε) :
    ‖A‖ ≤ factor * ‖B‖ + ε := by
  obtain ⟨U,g,e⟩ := h
  rw [add_comm]
  exact (norm_le_norm_sub_add A _).trans (add_le_add e (g.act B))

theorem Almost.mul {A C : Op} {B D : Mtx} {M ε N : ℝ} (he : 0 ≤ ε) (hle : ε ≤ 1)
    (h : Almost A B ε) (g : Almost C D (N*ε))
    (ha : ‖A‖ ≤ M) (hc : ‖C‖ ≤ N) :
    Almost (A*C) (B*D) ((M+2)*N*ε) := by
  obtain ⟨U,u,a⟩ := h
  obtain ⟨V,v,d⟩ := g
  have m := (norm_nonneg A).trans ha
  have hm : ‖actM B * U‖ ≤ M+1 := by
    have a' := (norm_sub_rev _ A).le.trans a
    rw [add_comm]
    exact (norm_le_norm_sub_add _ A).trans (add_le_add (a'.trans hle) ha)
  refine ⟨U*V,u.mul v,?_⟩
  rw [actM_mul,mul_assoc,← mul_assoc (actM D),← u.comm,mul_assoc U,
    ← mul_assoc (actM B)]
  refine (norm_sub_le_norm_sub_add_norm_sub _ ((actM B * U) * C) _).trans ?_
  rw [← sub_mul,← mul_sub]
  rw [show (M+2)*N*ε = ε*N + (M+1)*(N*ε) by ring]
  exact add_le_add
    ((norm_mul_le _ C).trans (mul_le_mul a hc (norm_nonneg C) he))
    ((norm_mul_le (actM B * U) _).trans
      (mul_le_mul hm d (norm_nonneg (C-actM D * V)) (by positivity)))

theorem almost_prod {i j : ℕ} (hle : i ≤ j) (A : ℕ → Op) (B : ℕ → Mtx)
    {ε M : ℝ} (he : 0 ≤ ε) (he' : ε ≤ 1) (hm : 0 ≤ M)
    (ha : ∀ k ∈ Finset.Ico i j, ‖A k‖ ≤ M)
    (h : ∀ k ∈ Finset.Ico i j, Almost (A k) (B k) ε) :
    Almost (liftProd A i j) (liftProd B i j) ((M+2)^(j-i)*ε) := by
  induction j,hle using Nat.le_induction with
  | base =>
    rw [liftProd_self,liftProd_self]
    exact .one (by positivity)
  | succ j hj ih =>
    rw [liftProd_last _ hj,liftProd_last _ hj,Nat.succ_sub hj,pow_succ']
    have sub := Finset.Ico_subset_Ico (le_refl i) (Nat.le_succ j)
    have g := Finset.mem_Ico.mpr ⟨hj,Nat.lt_succ_self _⟩
    exact (h _ g).mul he he' (ih (fun k hk => ha k (sub hk)) (fun k hk => h k (sub hk)))
      (ha _ g)
      (liftProd_bound hj (by positivity)
        (fun k hk => (ha k (sub hk)).trans (le_add_of_nonneg_right (by positivity))))

end

theorem Close.almost {B : Hy Mtx} {K : Hy SpK} {d : Hy ℝ} (h : Close d B K)
    (hd : Fine d) : Ev (Almost K.op B (hh ^ (0.5*d))) := by
  obtain ⟨U,u,g⟩ := h
  have l := g.diff.strict hd.std (hd.std.map (0.5 * ·))
    (hd.pos.mono fun p => by darith [p])
  have he : Ev (‖K.op - actM B * U‖ ≤ hh ^ (0.5*d)) :=
    by_contra fun c => l (.of_le ((ok.rpow_pos _).mono le_of_lt)
      ((ev_not.mpr c).mono le_of_not_ge))
  exact filter_all _ => ⟨U,¡u,¡he⟩

theorem Runs.close_chain (h : Runs R) (hs : Short R) {d : Hy ℝ} (hd : Fine d)
    (B : Hy (ℕ → Mtx))
    (hb : ∀ i : Hy ℕ, Member R i → Close d (B i) (R.tap film i)) :
    Ev (‖(R.chain film).op‖ ≤ factor * ‖liftProd B R.G.lo R.G.hi‖ + 1) := by
  obtain ⟨M,hM,hm,ha⟩ := ceiling (fun i => i ∈ R.G.steps)
    (fun i => ‖(R.tap film i).op‖) fun _ hi => (h.ready hi).size
  have l := (Budget.level_powers YY) (h.std_length hs) (hM.add (.const 2))
  let ε : Hy ℝ := hh ^ (0.5*d)
  have dd := hd.mul_left 0.5 (by darith)
  have q : Quote (0.5*d) ε := Rate.pow_h.weak
  have q' : Quote (0.5*d) ((M+2)^(R.G.hi-R.G.lo)*ε) :=
    Quote.of_real ((l.mono level_le_sub).mul_left q.real)
  have g : Ev (∀ i ∈ R.G.steps, Almost (R.tap film i).op (B i) ε) :=
    ev_forall.mpr fun i => ev_imp.mpr fun hi => (hb i hi).almost hd
  filter_upwards [h.op,h.lt,g,hm,ha,show Ev (0<ε) from ok.rpow_pos _,
    q.tiny_lt dd _ one_pos,q'.tiny_lt dd _ one_pos] with _ o hl g hm ha hp e e'
  rw [o]
  exact (almost_prod hl.le (fun i => (R.tap film i).op) B hp.le
    ((le_abs_self _).trans e.le) hm ha g).norm.trans
      (add_le_add le_rfl ((le_abs_self _).trans e'.le))

namespace Plays

variable (h : Plays 0.41 R) (hs : Short R)
include h hs

theorem clip_norm (t : Path (R.base m) w) :
    Ev (‖((R.clip m w).chain film).op‖ ≤ factor * ‖R.prod film w‖ + 1) := by
  obtain ⟨e,p⟩ := t.unpin.pitch h h.lo
  exact (h.runs.clip m w).close_chain hs (p.fine.mul_left 0.02 (by darith))
    (R.factor film w) fun _ hi => clip_close h t hi (t.unpin.persist h hs h.lo hi p)

theorem block {D : Hy ℝ} (hd : Ev (0 ≤ D))
    (hw : ∀ w : Hy Walk, Ev (WalkOK air film 1 R.imp R.G w) →
      Ev (‖w.prod air film R.imp R.G‖ ≤ D)) :
    Ev (‖(R.chain film).op‖ ≤ tax * (factor * D + 2)) := by
  have hm : Ev (1 ≤ factor * D + 2) :=
    hd.mono fun g => by darith [mul_nonneg factor_nonneg g]
  refine h.runs.layer hs hm fun m => ?_
  have r := h.runs.base m
  rcases flat_or_live ((R.base m).chain film).op with f|l
  · exact filter_all _ => (¡f.unit).trans ¡hm
  obtain ⟨w,t⟩ := r.thread (l.op r.chain_nice)
  have g := hw (R.walk film w) ((t.unpin.walk h).mono Spun.one)
  filter_upwards [g,t.unpin.prod h,h.clip_norm hs t,(h.runs.clip_flat hs t).unit]
    with _ g e c u
  rw [e] at g
  have b := c.trans (add_le_add (mul_le_mul_of_nonneg_left g factor_nonneg) le_rfl)
  rw [show factor * D + 2 = 1 + (factor * D + 1) by ring]
  exact (norm_le_norm_sub_add ((R.base m).chain film).op ((R.clip m w).chain film).op).trans
    (add_le_add u b)

end Plays

/-! ## Iteration -/

section

omit [Scale] [Scene]

structure ChainFee (lo hi : ℕ) (c : ℕ → ℕ → ℝ) : Prop where
  length : lo < hi
  nonneg (i j : ℕ) : 0 ≤ c i j
  split (i j k : ℕ) : lo ≤ i → i < j → j < k → k ≤ hi →
    c i k ≤ c j k * c i j

open Real

theorem ChainFee.iterate {lo hi : ℕ} {c : ℕ → ℕ → ℝ} (h : ChainFee lo hi c)
    {M ε : ℝ} (hm : 0 ≤ M) (hp : 0 < ε) {d : ℕ} (hd : 0 < d) (he : M ≤ exp (d*ε))
    (g : ∀ i j, lo ≤ i → i < j → j ≤ hi → j-i ≤ d → c i j ≤ M) :
    c lo hi ≤ M * exp (↑(hi-lo)*ε) := by
  suffices aux : ∀ j : ℕ, lo < j → j ≤ hi → c lo j ≤ M * exp (↑(j-lo)*ε) from
    aux hi h.length le_rfl
  intro j
  induction j using Nat.strong_induction_on with
  | h j ih =>
    intro hl hu
    by_cases short : j-lo ≤ d
    · exact (g lo j le_rfl hl hu short).trans
        (le_mul_of_one_le_right hm (one_le_exp (by positivity)))
    obtain ⟨k,rfl⟩ : ∃ k, j=k+d := ⟨j-d,by omega⟩
    have lk : lo < k := by omega
    have kj : k < k+d := by omega
    refine (h.split _ _ _ le_rfl lk kj hu).trans ?_
    rw [show k+d-lo=d+(k-lo) by omega,Nat.cast_add,add_mul,exp_add,mul_left_comm M]
    exact mul_le_mul ((g k (k+d) lk.le kj hu (by omega)).trans he)
      (ih k kj lk (by omega)) (h.nonneg ..) (exp_pos _).le

end

open Real

omit [Scale] [Scene] in
theorem block_size {M ε : Hy ℝ} (hM : Lim M) (hp : Fine ε) :
    ∃ d : Hy ℕ, Std YY d ∧ Ev (0 < d) ∧ Ev (M ≤ exp (d*ε)) := by
  obtain ⟨c,hc,e⟩ := level_cap hM (.of_forall zero_le_one)
  refine ⟨⌈c/ε⌉₊+1,hc.std.map₂ hp.std (fun x y => ⌈x/y⌉₊+1),
    .of_forall (Nat.succ_pos _),?_⟩
  filter_upwards [e,hp.pos] with _ e p
  rw [mul_one] at e
  refine e.trans ((show c ≤ ↑(⌈c/ε⌉₊+1)*ε from ?_).trans
    ((le_add_of_nonneg_right zero_le_one).trans (add_one_le_exp _)))
  rw [← div_le_iff₀ p]
  exact (Nat.le_ceil _).trans (Nat.cast_le.mpr (Nat.le_succ _))

theorem iterate_fee {c : Hy (ℕ → ℕ → ℝ)} (hf : Ev (ChainFee R.G.lo R.G.hi c))
    (hn : ↑(R.G.hi-R.G.lo) ≲[Budget.level YY] L) {M : Hy ℝ} (hM : Lim M)
    (hm : Ev (0 ≤ M))
    (g : ∀ i j : Hy ℕ, Piece R i j → Std YY (j-i) → Ev (c i j ≤ M)) :
    c R.G.lo R.G.hi ≲[sub] 1 := by
  suffices s : c R.G.lo R.G.hi ≲[sub] hh ^ (0:ℝ) by simpa using s
  obtain ⟨r,hr,e⟩ := cap_L hn
  refine ok.bound_iff.mpr fun a ha p => ?_
  let ε : Hy ℝ := a / (1+r)
  have pp : Ev (0 < 1+r) := hr.pos.mono (add_pos zero_lt_one)
  have hp : Fine ε := ⟨ha.map₂ hr.std (fun a r => a/(1+r)),filter_all _ => div_pos ¡p ¡pp⟩
  obtain ⟨d,hd,dpos,he⟩ := block_size hM hp
  have small : Ev (∀ i j, R.G.Piece i j → j-i ≤ d → c i j ≤ M) :=
    ev_forall.mpr fun i => ev_forall.mpr fun j => ev_imp.mpr fun hp =>
      ev_imp.mpr fun hl => g i j hp (hd.of_le hl)
  filter_upwards [hf,hm,hp.pos,dpos,he,small,ok.hugeL _ (hd.map (Nat.cast (R := ℝ))),
    e,pp,exp_L a] with _ f m p dpos he sm dlt e pp ex
  rw [abs_of_nonneg (f.nonneg ..),zero_sub,← ex]
  refine (f.iterate m p dpos he (fun i j h₁ h₂ h₃ => sm i j ⟨h₁,h₂,h₃⟩)).trans
    ((mul_le_mul_of_nonneg_right he (exp_pos _).le).trans ?_)
  rw [← exp_add, exp_le_exp,← add_mul]
  refine (mul_le_mul_of_nonneg_right (add_le_add dlt.le e) p.le).trans_eq ?_
  rw [show L + r * L = L * (1+r) by ring,mul_assoc]
  change L * ((1+r) * (a/(1+r))) = a*L
  rw [mul_div_cancel₀ _ pp.ne',mul_comm]

def Reel.fee (R : Reel) (F : Sym) (r : ℝ) (i j : ℕ) :=
  ‖(R.strip F i j).op‖ / exp (r * (R.G.sub i j).span)

namespace Plays

variable (h : Plays 0.41 R) {r : Hy ℝ}
include h

theorem feeLaw (r : Hy ℝ) :
    Ev (ChainFee R.G.lo R.G.hi (R.fee film r)) := by
  have split : Ev (∀ i j k, R.G.Piece i j → R.G.Piece j k →
      R.fee film r i k ≤ R.fee film r j k * R.fee film r i j) := by
    refine ev_forall.mpr fun i => ev_forall.mpr fun j => ev_forall.mpr fun k =>
      ev_imp.mpr fun hp => ev_imp.mpr fun hq => ?_
    filter_upwards [h.join hp hq,h.strip_nice hp,h.strip_nice hq] with _ e p q
    have s : (R.G.sub i k).span = (R.G.sub j k).span + (R.G.sub i j).span :=
      (sub_add_sub_cancel (R.G.time k) (R.G.time j) (R.G.time i)).symm
    unfold Reel.fee
    rw [e,q.op_comp p,s,mul_add,exp_add,div_mul_div_comm]
    exact div_le_div_of_nonneg_right (norm_mul_le (R.strip film j k).op (R.strip film i j).op)
      (by positivity)
  filter_upwards [h.lt,split] with _ hl sp
  exact ⟨hl,fun _ _ => div_nonneg (norm_nonneg (R.strip film _ _).op) (exp_pos _).le,
    fun i j k a b c d => sp i j k ⟨a,b,c.le.trans d⟩ ⟨a.trans b.le,c,d⟩⟩

variable (g : Sharp room air film r)
include g

theorem span_exp : Ev (1 ≤ exp (r*R.G.span)) :=
  filter_all _ => one_le_exp (mul_nonneg (¡g.pos).le ¡h.good.span_nonneg)

theorem rate : R.fee film r R.G.lo R.G.hi ≲[CPU.sub] 1 := by
  obtain ⟨B,hB,hp,hb⟩ := g.bound R.G h.good
  have f := factor_nonneg
  have τ := tax_nonneg
  have hl : Lim (tax * (factor*B + 2)) :=
    (Budget.Bound.const _).mul_left (((Budget.Bound.const _).mul_left hB).add (.const _))
  refine iterate_fee (R := R) (h.feeLaw r) (h.good.length_bound motor.valid) hl
    (hp.mono fun b => by positivity) fun i j ij hd => ?_
  have p := h.sub ij
  have hs : Short (R.sub i j) :=
    (p.good.short_iff motor.valid).mpr ((hd.map _).level_bound)
  have pos : Ev (0 ≤ B * exp (r*(R.G.sub i j).span)) :=
    hp.mono fun b => mul_nonneg b.le (exp_pos _).le
  have block := p.block hs pos (hb i j ij hs (R.sub i j).imp)
  filter_upwards [block,strip_chain ij,p.span_exp g] with _ b e s
  rw [Reel.fee,e,div_le_iff₀ (exp_pos _)]
  refine b.trans ?_
  rw [mul_assoc tax (factor * B + 2),add_mul,mul_assoc factor]
  exact mul_le_mul_of_nonneg_left
    (add_le_add le_rfl (le_mul_of_one_le_right (by positivity) s)) τ

theorem op_bound : ‖(R.chain film).op‖ ≲[CPU.sub] exp (r*R.G.span) :=
  Budget.Bound.trans (.of_ev_eq (.of_forall (div_mul_cancel₀ _ (exp_pos _).ne').symm))
    ((h.rate g).mul_left .rfl)

theorem mid {i j : Hy ℕ} (hp : Piece R i j) :
    ‖(R.strip film i j).op‖ ≲[CPU.sub] exp (r*R.G.span) := by
  refine Budget.Bound.trans (.of_ev_eq ((strip_chain hp).mono
    fun e => congrArg (fun K : SpK => ‖K.op‖) e))
    (((h.sub hp).op_bound g).trans (.of_le (.of_forall (exp_pos _).le) ?_))
  exact filter_all _ => exp_le_exp.mpr (mul_le_mul_of_nonneg_left
    ((¡h.good.fits).span_sub ¡hp) (¡g.pos).le)

theorem cost (x y : Hy (V 3)) :
    ‖R.chain film x y‖ ≲[CPU.sub] exp (r*R.G.span) * hh ^ (-10 * room.top) := by
  have top := motor.valid.one_le
  have big : 1 ≲[CPU.sub] hh ^ (-3 * room.top) := by
    have le : Ev (-3 * room.top ≤ 0) := top.mono fun t => by darith [t]
    simpa only [Real.rpow_zero] using ok.rpow_le le
  refine (h.peel big (.of_le (.of_forall zero_le_one) (h.span_exp g))
    (fun _ hi => (h.ready hi).tap_bound) (fun _ _ => h.mid g) x y).trans ?_
  have le : Ev (-10 * room.top ≤ -3 * room.top + -3 * room.top) :=
    top.mono fun t => by darith [t]
  refine Budget.Bound.trans (.of_ev_eq ?_)
    ((Budget.Bound.refl (exp (r*R.G.span))).mul (ok.rpow_le le))
  filter_upwards [ok.pos] with _ p
  rw [Real.rpow_add p,mul_comm]

end Plays

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.Ch.Rig
