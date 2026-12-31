module

public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.BufferedCylinder.Dynamics.Symmetry


open OAI.Analysis.AsymptoticField.AnalyticDisc OAI.Analysis.AsymptoticField.PlanarIsometry
open OAI.Analysis.AsymptoticField.SeparatedParameters OAI.Analysis.AsymptoticField.Signature
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace HarmonicTransfer.BufferedCylinder.Dynamics
open Analysis.AsymptoticField Set Voxel Filter
open scoped FastCol Matrix Matrix.Norms.Elementwise Topology

namespace Roll

variable [Scale]

/-!
## Admissibility of the driving vector field, including clocks
-/

section

variable {T : Tube} {p q : Drive} {k l : Set 𝓡}
variable {I : Type} {I₀ : ℕ → Type} [Model I I₀] {D : Set I}

lemma family_comp {σ : 𝓡 → Stage} (h : Stage.Family T σ k)
    {a} (n : NearlyInternalOn a D) (m : MapsTo a D k) :
    Stage.Family T (fun i => σ (a i)) D where
  stress := h.stress.comp n m
  pos := h.pos.comp ((n.comp NearlyInternalOn.id.fst mapsTo_fst_prod).prod NearlyInternalOn.id.snd)
    (fun _ hi => ⟨m hi.1, hi.2⟩)

lemma family_turn {σ} (h : Stage.Family T σ D) {g : I → O2} (n : NearlyInternalOn g D) :
    Stage.Family T (fun i => (σ i).orient (g i)) D where
  stress := h.stress
  pos := by
    have u : NearlyInternalOn (fun x => g x.1)
      (D ×ˢ T.dom) := n.comp NearlyInternalOn.id.fst mapsTo_fst_prod
    exact NearlyInternalOn.actO2 u (h.pos.comp
      (NearlyInternalOn.id.fst.prod (NearlyInternalOn.id.snd.fst.prod
        (NearlyInternalOn.actO2 (NearlyInternalOn.inv_o2 u) NearlyInternalOn.id.snd.snd)))
      (fun x hx => ⟨hx.1, dom_turn (g x.1)⁻¹ hx.2⟩))

variable [Params] {s : Straight} {u : State}

lemma good_affine (h : p.Good T k)
    {a d} (m : MapsTo (fun t => a + t*d) l k) (hd : ‖d‖ ≤ 1) :
    (p.affine a d).Good T l where
  good ht := h.good (m ht)
  family := family_comp h.family (by fun_prop) m
  clock := (NearlyInternalOn.const _).mul (h.clock.comp (by fun_prop) m)
  small ht := by
    change ‖d * _‖ ≤ _
    rw [norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) hd).trans (h.small (m ht))

/-- Pure time substitution (for derivative 1). -/
def pre (p : Drive) (f : 𝓡 → 𝓡) : Drive := ⟨p.stage ∘ f, p.clock ∘ f⟩

lemma good_pre (h : p.Good T k) {f} (m : MapsTo f l k) (n : NearlyInternalOn f l) :
    (pre p f).Good T l :=
  ⟨fun ht => h.good (m ht), family_comp h.family n m, h.clock.comp n m,
    fun ht => h.small (m ht)⟩

structure Kit (T : Tube) (s : Straight) : Prop where
  ready : T.Ready
  straight : s.Good T

lemma kit (h : State.Good T s u) : Kit T s := ⟨h.ready, h.straight⟩

lemma Kit.total (r : Kit T s) (h : Box T s u) : State.Good T s (u + s.initial) :=
  ⟨r.ready, r.straight, by rwa [add_sub_cancel_right]⟩

variable [DynamicAPI]

lemma good_orient (r : T.Ready) (h : p.Good T k) (g : O2) :
    (p.orient g).Good T k :=
  ⟨fun ht => orient_stage r (h.good ht) g, family_turn h.family (.const _), h.clock, h.small⟩

lemma Kit.reg (r : Kit T s) : RegularOn s.initial T.dom :=
  (initial_admissible r.ready r.straight).reg

lemma Kit.ni (r : Kit T s) :
    NearlyInternalOn (fun v => s.initial v.2) (D ×ˢ T.dom) :=
  r.reg.ni.comp NearlyInternalOn.id.snd (fun _ hx => hx.2)

lemma Kit.disk (r : Kit T s) : Sig.LocalBox T.dom (Box T s) :=
  localBox r.ready r.straight

/-- Nearly internal drive RHS. -/
lemma Kit.stable (r : Kit T s) {p : I → Drive}
    {t : I → 𝓡} {v : I → State}
    (g : ∀ i ∈ D, ((p i).stage (t i)).Good T)
    (f : Stage.Family T (fun i => (p i).stage (t i)) D)
    (c : NearlyInternalOn (fun i => (p i).clock (t i)) D)
    (h : ∀ i ∈ D, Box T s (v i))
    (n : NearlyInternalOn (fun x => v x.1 x.2) (D ×ˢ T.dom)) :
    NearlyInternalOn (fun x => (p x.1).op T s (t x.1) (v x.1) x.2) (D ×ˢ T.dom) := by
  have e := ni_rhs (X := fun i => v i + s.initial)
    (fun i hi => r.total (h i hi)) g (n.add r.ni) f
  exact (c.comp NearlyInternalOn.id.fst mapsTo_fst_prod).smul e

lemma plot_op {T₀ : Tube} {T : 𝓡 → Tube} {s : 𝓡 → Straight}
    {p : 𝓡 → Drive} {t : 𝓡 → 𝓡} {v : 𝓡 → State}
    (e : ∀ z, ‖z‖ < 1 → (T z).R = T₀.R)
    (r : ∀ z, ‖z‖ < 1 → Kit (T z) (s z))
    (ps : Straight.Plot s)
    (g : ∀ z, ‖z‖ < 1 → ((p z).stage (t z)).Good (T z))
    (f : Stage.Plot T₀ (fun z => (p z).stage (t z)))
    (c : Disc (fun z => (p z).clock (t z)))
    (h : ∀ z, ‖z‖ < 1 → Box (T z) (s z) (v z))
    (n : Sig.Plot T₀.dom v) :
    Sig.Plot T₀.dom (fun z => (p z).op (T z) (s z) (t z) (v z)) :=
  fun _ hx => c.smul (plot_rhs e (fun z hz => (r z hz).total (h z hz)) g
    (fun y hy => (n y hy).add (plot_initial ps y hy)) f _ hx)

omit [DynamicAPI] [Params] in
lemma const_stage (T : Tube) (σ : Stage) : Stage.Plot T (fun _ => σ) :=
  ⟨.const _, fun _ => .const _, fun _ _ _ _ => rfl⟩

omit [DynamicAPI] [Params] in
lemma const_straight (s : Straight) : Straight.Plot (fun _ => s) :=
  ⟨fun _ => .const _, fun _ => .const _, fun _ => .const _⟩

lemma match_op (r : Kit T s) {a b}
    (g : (p.stage a).Good T) (e : p.Match T a q b) (h : Box T s u) :
    EqOn (p.op T s a u) (q.op T s b u) T.dom := by
  intro x hx
  rw [Drive.op, Drive.op, Pi.smul_apply, Pi.smul_apply, e.clock,
    congr_rhs (r.total h) g (eqOn_refl _ _) e.pos e.stress hx]

abbrev gain := dscale (-0.001)

variable [FarApart]

omit [DynamicAPI] in
lemma gain_ok : Sig.Gain gain := ⟨norm_pos_iff.mp (by trop []), by trop []⟩

lemma small_op (r : Kit T s) (h : p.Good T k) {t} (ht : t ∈ k) (hu : Box T s u) :
    Box T s (gain⁻¹ • p.op T s t u) := by
  let c := dscale 0.002
  have cn : c ≠ 0 := norm_pos_iff.mp (by unfold c; trop [])
  have m : ‖gain⁻¹ * p.clock t * c⁻¹‖ ≤ 1 := by unfold c; trop [h.small ht]
  have b := r.disk.smul m (small_rhs (r.total hu) (h.good ht))
  rw [mul_smul, inv_smul_smul₀ cn, mul_smul] at b
  exact b

/-- Pass from instantaneous dynamics to an analytic evolution
in a local box. The state variable is the deviation from straight;
gain here includes paying for the drive clock. -/
lemma Kit.evo (r : Kit T s) (h : p.Good T k) (k₀ : Sig.TimeSet k) :
    Sig.Evo T.dom (Box T s) k gain (p.op T s) where
  box := r.disk
  time := k₀
  gain := gain_ok
  small _ ht _ := small_op r h ht
  ni _ _ _ _ _ _ m n := r.stable (p := fun _ => p) (fun _ hi => h.good (m hi))
    (family_comp h.family n m) (h.clock.comp n m)
  plot t ht _ := plot_op (p := fun _ => p) (t := fun _ => t) (T := fun _ => T)
    (fun _ _ => rfl) (fun _ _ => r) (const_straight _)
    (fun _ _ => h.good ht) (const_stage ..) (.const _)

end

/-!
## Solving for a given drive on a short interval
-/

section

variable [Params]
variable {T : Tube} {s : Straight} {p q : Drive} {k l : Set 𝓡}
variable {X Y : 𝓡 → State} {a : 𝓡} {A : State}

section
omit [Params]
/-- Center time about a prescribed instant. -/
def rel (k : Set 𝓡) (a : 𝓡) : Set 𝓡 := (a + ·) ⁻¹' k

lemma rel_mem {t} (ht : t ∈ k) : t - a ∈ rel k a := by
  change a + (t - a) ∈ k; simpa using ht

lemma time_rel (hk : Short k) (ha : a ∈ k) : Sig.TimeSet (rel k a) where
  zero := by simpa [rel]
  conn := by
    rw [ordConnected_def]
    intro x hx y hy z hz
    exact hk.conn.out hx hy ⟨add_le_add le_rfl hz.1, add_le_add le_rfl hz.2⟩
  norm t ht := by simpa using hk.small (show a + t ∈ k from ht) ha

abbrev shifted (p : Drive) (a : 𝓡) := pre p (a + ·)

end

lemma tracks_retime (h : Tracks T s p k X) {f} (m : MapsTo f l k) (n : NearlyInternalOn f l)
    {d} (e : ∀ t ∈ l, HasDerivWithinAt f d l t) :
    Tracks T s ⟨p.stage ∘ f, fun t => d * p.clock (f t)⟩ l (fun t => X (f t)) where
  state ht := h.state (m ht)
  ni := h.ni.comp ((n.comp NearlyInternalOn.id.fst mapsTo_fst_prod).prod NearlyInternalOn.id.snd)
    (fun _ ht => ⟨m ht.1, ht.2⟩)
  deriv {t x} ht hx := by
    have d' := (h.deriv (m ht) hx).scomp t (e t ht) m
    rw [← mul_smul] at d'
    exact d'

lemma tracks_pre (h : Tracks T s p k X) {f} (m : MapsTo f l k) (n : NearlyInternalOn f l)
    (d : ∀ t ∈ l, HasDerivWithinAt f 1 l t) :
    Tracks T s (pre p f) l (fun t => X (f t)) := by
  have e := tracks_retime h m n d
  simp only [one_mul] at e
  exact e

lemma tracks_affine (h : Tracks T s p k X) {a d}
    (m : MapsTo (fun t => a + t*d) l k) :
    Tracks T s (p.affine a d) l (fun t => X (a + t*d)) :=
  tracks_retime h m (.add (.const _) (.mul .id (.const _))) fun t _ => by
    simpa using (((hasDerivWithinAt_id t _).mul_const d).const_add a)

lemma tracks_shift (h : Tracks T s p k X) (a) :
    Tracks T s (shifted p a) (rel k a) (fun t => X (a + t)) :=
  tracks_pre h (fun _ ht => ht) (.add (.const _) .id)
    (fun t _ => (hasDerivWithinAt_id t _).const_add a)

lemma tracks_back (h : Tracks T s (shifted p a) (rel k a) X) :
    Tracks T s p k (fun t => X (t - a)) := by
  have e : pre (shifted p a) (· - a) = p := by
    cases p
    simp [shifted, pre, Function.comp_def]
  rw [← e]
  exact tracks_pre h (fun _ => rel_mem) (.sub .id (.const _))
    (fun t _ => (hasDerivWithinAt_id t _).sub_const _)

variable [DynamicAPI]

lemma tracks_match (g : p.Good T k) (h : Tracks T s p k X)
    (e : ∀ t ∈ k, p.Match T t q t) : Tracks T s q k X where
  state ht := h.state ht
  ni := h.ni
  deriv {t x} ht hx := by
    rw [← (e t ht).clock, ← congr_rhs (h.state ht) (g.good ht)
      (eqOn_refl _ _) (e t ht).pos (e t ht).stress hx]
    exact h.deriv ht hx

lemma state_rotate (h : State.Good T s A) (g : O2) :
    State.Good T s (A.orient g) := by
  refine ⟨h.ready, h.straight, ?_⟩
  have e : A.orient g - s.initial = (A - s.initial).orient g := by
    calc
      _ = A.orient g - s.initial.orient g := by rw [orient_initial h.straight]
      _ = _ := by funext _; simp [State.orient]
  rw [e]
  exact orient_box h.ready h.straight h.box g

lemma tracks_orient (r : p.Good T k) (h : Tracks T s p k X) (g : O2) :
    Tracks T s (p.orient g) k (fun t => (X t).orient g) where
  state ht := state_rotate (h.state ht) g
  ni := (h.ni.comp (NearlyInternalOn.id.fst.prod
    ((regular_turn g⁻¹).ni.after NearlyInternalOn.id.snd))
    (fun _ hx => ⟨hx.1, dom_turn _ hx.2⟩)).clm (orient g)
  deriv {t x} ht hx := by
    change HasDerivWithinAt _ (p.clock t • rhs T ((p.stage t).orient g) _ x) k t
    rw [orient_rhs (h.state ht) (r.good ht) g hx, State.orient, ← map_smul]
    exact (orient g).hasFDerivAt.comp_hasDerivWithinAt t (h.deriv ht (dom_turn _ hx))

abbrev Sol (T : Tube) (s : Straight) (p : Drive) (k : Set 𝓡) :=
  Sig.Solution T.dom (Box T s) k (p.op T s)

lemma solution (h : Tracks T s p k X) (z : 0 ∈ k) (e : EqOn (X 0) A T.dom) :
    Sol T s p k (A - s.initial) (fun t => X t - s.initial) where
  mem _ ht := (h.state ht).box
  ni := h.ni.sub (kit (h.state z)).ni
  start := fun _ hx => congrArg (· - _) (e hx)
  deriv t ht x hx := by
    rw [Drive.op, sub_add_cancel]
    exact (h.deriv ht hx).sub_const _

lemma tracks_solution (r : Kit T s) (h : Sol T s p k A X) :
    Tracks T s p k (fun t => X t + s.initial) where
  state ht := r.total (h.mem _ ht)
  ni := h.ni.add r.ni
  deriv ht hx := (h.deriv _ ht _ hx).add_const _

omit [Params] [DynamicAPI] in
lemma same_of_sub {A B C : State} (e : EqOn (A - C) (B - C) T.dom) :
    EqOn A B T.dom :=
  fun _ hx => sub_left_inj.mp (e hx)

variable [FarApart]

lemma evo_shift (hk : Short k) (h : p.Good T k) (r : Kit T s) (ha : a ∈ k) :
    Sig.Evo T.dom (Box T s) (rel k a) gain ((shifted p a).op T s) :=
  r.evo (good_pre h (fun _ hx => hx) (.add (.const _) .id)) (time_rel hk ha)

variable [Sig.SolveTheory]

lemma unique_tracks (hk : Short k) (h : p.Good T k)
    (hX : Tracks T s p k X) (hY : Tracks T s p k Y)
    (ha : a ∈ k) (e : EqOn (X a) (Y a) T.dom) (t) (ht : t ∈ k) :
    EqOn (X t) (Y t) T.dom := by
  have z := (time_rel hk ha).zero
  have u := Sig.solution_unique (evo_shift hk h (kit (hX.state ha)) ha)
    (solution (A := Y a) (tracks_shift hX a) z (by rwa [add_zero]))
    (solution (tracks_shift hY a) z (by rw [add_zero]; exact eqOn_refl _ _))
    (t - a) (rel_mem ht)
  rw [add_sub_cancel] at u
  exact same_of_sub u

omit [Params] [FarApart] [DynamicAPI] [Sig.SolveTheory] in
lemma follow_eq (p : Drive) (T : Tube) (s : Straight) (a) (A) :
    p.follow T s a A =
      fun t => Sig.solve ((shifted p a).op T s) (A - s.initial) (t - a) + s.initial := rfl

lemma tracks_follow (hk : Short k) (h : p.Good T k) (ha : a ∈ k) (hA : State.Good T s A) :
    Tracks T s p k (p.follow T s a A) ∧ EqOn (p.follow T s a A a) A T.dom := by
  rw [follow_eq]
  have v := Sig.solve_solution (evo_shift hk h (kit hA) ha) hA.box
  refine ⟨tracks_back (tracks_solution (kit hA) v), ?_⟩
  simp only [sub_self]
  intro x hx
  rw [Pi.add_apply, v.start hx, Pi.sub_apply, sub_add_cancel]

lemma follow_tracks (hk : Short k) (h : p.Good T k)
    (hX : Tracks T s p k X) (ha : a ∈ k) {t} (ht : t ∈ k) :
    EqOn (p.follow T s a (X a) t) (X t) T.dom := by
  obtain ⟨w, e⟩ := tracks_follow hk h ha (hX.state ha)
  exact unique_tracks hk h w hX ha e t ht

end

/-!
## Dependence on parameters; time analyticity
-/

section

variable [Params] [FarApart] [DynamicAPI] [Sig.SolveTheory] {k : Set 𝓡}

/-- Plots of solutions propagated in time, even as some of
the underlying cylinder data vary (`Tube`, `Straight`, ...).
The plots assume analytic stage positions directly, plus
pair distances for convolution via `Stage.Plot`. -/
lemma plot_tracks {T₀ : Tube} {T : 𝓡 → Tube} {s : 𝓡 → Straight}
    {p : 𝓡 → Drive} {X : 𝓡 → 𝓡 → State}
    (e : ∀ z, ‖z‖ < 1 → (T z).R = T₀.R)
    (hk : Short k)
    (h : ∀ z, ‖z‖ < 1 → (p z).Good (T z) k)
    (hX : ∀ z, ‖z‖ < 1 → Tracks (T z) (s z) (p z) k (X z))
    (ps : Straight.Plot s)
    (stage : ∀ t ∈ k, Stage.Plot T₀ (fun z => (p z).stage t))
    (clock : ∀ t ∈ k, Disc (fun z => (p z).clock t))
    {a} (ha : a ∈ k) (pa : Sig.Plot T₀.dom (fun z => X z a)) :
    ∀ t ∈ k, Sig.Plot T₀.dom (fun z => X z t) := by
  let F z := (shifted (p z) a).op (T z) (s z)
  let A z := X z a - (s z).initial
  have dom z (hz : ‖z‖ < 1) : (T z).dom = T₀.dom := by
    unfold Tube.dom Tube.space; rw [e z hz]
  have r z hz := kit ((hX z hz).state ha)
  have ev z (hz : ‖z‖ < 1) :
      Sig.Evo T₀.dom (Box (T z) (s z)) (rel k a) gain (F z) := by
    rw [← dom z hz]
    exact evo_shift hk (h z hz) (r z hz) ha
  intro t ht x hx
  have i := plot_initial (T := T₀) ps
  have d := Sig.plot_solve (a := A) ev
    (fun z hz => ((hX z hz).state ha).box)
    (fun y hy => (pa y hy).sub (i y hy))
    (fun u hu _ => plot_op (p := fun z => shifted (p z) a) (t := fun _ => u)
      e r ps (fun z hz => (h z hz).good hu) (stage _ hu) (clock _ hu))
    (t-a) (rel_mem ht) x hx
  refine (d.add (i x hx)).congr fun z hz => ?_
  have eqn := follow_tracks hk (h z hz) (hX z hz) ha ht
  rw [follow_eq] at eqn
  exact eqn ((dom z hz).symm ▸ hx)

variable {T : Tube} {s : Straight} {p : Drive} {X : 𝓡 → State} {R : ℝ}

omit [Params] [FarApart] [DynamicAPI] [Sig.SolveTheory] in
private lemma member (hf : p.Fluent T k R) {t d} (ht : t ∈ k) (hd : ‖d‖ ≤ R)
    {z : 𝓡} (hz : ‖z‖ < 1) : t + z*d ∈ k := by
  apply hf.mem ht
  rw [norm_mul]
  exact (mul_le_mul_of_nonneg_left hd (norm_nonneg _)).trans_lt
    (mul_lt_of_lt_one_left hf.pos hz)

lemma plot_time (hk : Short k) (h : p.Good T k)
    (hX : Tracks T s p k X) (hf : p.Fluent T k R)
    {t d} (ht : t ∈ k) (hd : ‖d‖ ≤ R) :
    Sig.Plot T.dom (fun z => X (t + z*d)) := by
  let A := X t - s.initial
  let q := shifted p t
  have r := kit (hX.state ht)
  have solve : Sig.Plot T.dom (fun z => Sig.solve (q.op T s) A (z*d)) := by
    refine Sig.plot_solve_time (evo_shift hk h r ht) (hX.state ht).box
      (fun z => z*d) (.mul .id (.const d)) (fun _ => member hf ht hd) ?_
    intro y hy u m pu
    have h' : ‖y*d‖ ≤ R := by
      rw [norm_mul]
      exact (mul_le_of_le_one_left (norm_nonneg _) (Sig.timeSet_unit.norm y hy)).trans hd
    simp_rw [mul_left_comm y _ d]
    exact plot_op (p := fun _ => q) (t := fun z => z*(y*d)) (T := fun _ => T)
      (fun _ _ => rfl) (fun _ _ => r) (const_straight _)
      (fun _ hz => h.good (member hf ht h' hz))
      (hf.stage ht h') (hf.clock ht h') m pu
  intro x hx
  refine ((solve x hx).add (.const (s.initial x))).congr fun z hz => ?_
  have eqn := follow_tracks hk h hX ht (member hf ht hd hz)
  rw [follow_eq] at eqn
  simp only [add_sub_cancel_left] at eqn
  exact eqn hx

/-- Joint regularity of the solution by analytic lines
in time or in space; using the unit bound for deviations. -/
lemma reg_tracks (hk : Short k) (h : p.Good T k)
    (hX : Tracks T s p k X) (hf : p.Fluent T k R) :
    RegularOn (fun x => X x.1 x.2) (k ×ˢ T.dom) := by
  rcases k.eq_empty_or_nonempty with e | ⟨a, ha⟩
  · rw [e, empty_prod]
    exact (RegularOn.const 0).congr (fun _ hx => hx.elim)
  have r := kit (hX.state ha)
  have rp : DiscRegion 𝓡 k {d | ‖d‖ ≤ R} :=
    ⟨(DiscRegion.univ_norm (K := 𝓡) hf.pos).nhds, fun _ _ hx hv _ hz => member hf hx hv hz⟩
  have bound {t x} (ht : t ∈ k) (hx : x ∈ T.dom) : ‖(X t - s.initial) x‖ ≤ 1 :=
    boxBound r.ready r.straight (hX.state ht).box _ hx
  have rf : RegularOn (fun x => (X x.1 - s.initial) x.2) (k ×ˢ T.dom) := by
    refine DiscMap.regOn (DiscMap.of_separate rp region
      (f := fun x => (X x.1 - s.initial) x.2) (A := 1) ?_
      (fun t ht => tame_map (hX.state ht).box.tame (fun _ => bound ht)))
      (rp.prod region) (hX.ni.sub r.ni)
    intro x hx t ht d hd
    exact ((plot_time hk h hX hf ht hd _ hx).sub (.const _)).bdisc
      fun _ hz => bound (member hf ht hd hz) hx
  have rs : RegularOn (fun x => s.initial x.2) (k ×ˢ T.dom) :=
    r.reg.comp RegularOn.id.snd (fun _ hx => hx.2)
  exact (rf.add rs).congr (fun x _ => (sub_add_cancel (X x.1 x.2) (s.initial x.2)).symm)

end

/-!
## Symmetry at the endpoint of a schedule replay
-/

section

variable {T : Tube}

private lemma stage_mul (σ : Stage) (g h : O2) :
    σ.orient (g * h) = (σ.orient h).orient g := by
  simp [Stage.orient, O2.mul_act]

private lemma drive_mul (p : Drive) (g h : O2) :
    p.orient (g * h) = (p.orient h).orient g := by
  simp [Drive.orient, stage_mul]

private lemma drive_one (p : Drive) : p.orient 1 = p := by
  cases p; simp [Drive.orient, Stage.orient]

private lemma drive_periodic (p : Drive) :
    p.orient (O2.proper 1) = p := by
  have z : (1 : 𝓡) ∈ cInt := one_mem _
  cases p
  simp [Drive.orient, Stage.orient, ← O2.proper_neg, O2.act_proper_int z,
    O2.act_proper_int (neg_mem z)]

private lemma stage_compose {σ} (p : Stage.Plot T σ) {θ : 𝓡 → 𝓡} (h : Disc θ)
    (m : ∀ z, ‖z‖ < 1 → ‖θ z‖ < 1) :
    Stage.Plot T (fun z => σ (θ z)) where
  stress := p.stress.compose_open h m
  pos hx := (p.pos hx).compose_open h m
  pair hz hd hx hy := (p.pair (m _ hz) hd hx hy).trans
    (p.pair (m _ (by simp)) hd hx hy).symm

/-- Test-leg operator indexed by horizontal orientation.
Plot property by `plot_op`, including analytic variation
in angle (thanks to `plot_turn`). -/
private def leg (T : Tube) (s : Straight) (p : Drive) : Sig.Leg Pair Voxel :=
  fun g _ => (p.orient g).op T s

private lemma match_turn {p q : Drive} {a b}
    (e : p.Match T a q b) (g : O2) :
    (p.orient g).Match T a (q.orient g) b where
  pos := fun _ hx => congrArg (⇑g.act) (e.pos (dom_turn g⁻¹ hx))
  stress := e.stress
  clock := e.clock

variable [Params] {s : Straight} {p F R : Drive}
variable [DynamicAPI] (r : Kit T s)

include r

private lemma leg_ok [FarApart] (h : p.Good T (Icc 0 1)) :
    Sig.LegOK T.dom (Box T s) gain (leg T s p) where
  box := r.disk
  gain := gain_ok
  small g _ _ ht _ := small_op r (good_orient r.ready h g) ht
  periodic _ _ _ _ _ _ := by
    rw [leg, drive_mul, drive_periodic]
    exact eqOn_refl _ _
  plot g _ t ht θ _ d m :=
    plot_op (T := fun _ => T) (p := fun z => p.orient (O2.proper (θ z) * g))
      (t := fun _ => t) (fun _ _ => rfl) (fun _ _ => r) (const_straight _)
      (fun _ _ => orient_stage r.ready (h.good ht) _)
      (by
        simp_rw [drive_mul]
        exact stage_compose (plot_turn r.ready (orient_stage r.ready (h.good ht) g)) d m)
      (.const _)
  ni _ _ _ _ g _ t _ ng _ m n :=
    r.stable (p := fun i => p.orient (g i)) (t := t)
      (fun _ hi => orient_stage r.ready (h.good (m hi)) _)
      (family_turn (family_comp h.family n m) ng)
      (h.clock.comp n m)

private lemma leg_slot {g₀ : O2} {a t} (ht : t ∈ Icc 0 1)
    (h : F.Good T (Icc 0 1)) (e : p.Match T a (F.orient g₀) t)
    (g : O2) (b : Bool) {u} (hu : Box T s u) :
    EqOn ((p.orient g).op T s a u) (leg T s F (g * g₀) b t u) T.dom := by
  have m : (F.orient (g * g₀)).Match T t (p.orient g) a := by
    rw [drive_mul]
    exact match_turn ⟨e.pos.symm, e.stress.symm, e.clock.symm⟩ g
  exact (match_op r (orient_stage r.ready (h.good ht) (g * g₀)) m hu).symm

variable {s₀ : Sig.Schedule}

private lemma replays (hF : F.Good T (Icc 0 1)) (hR : R.Good T (Icc 0 1))
    (e : Replays T s₀ F R p) (g : O2) :
    Sig.Replays T.dom (Box T s) s₀ g false (leg T s F) (leg T s R)
      ((p.orient g).op T s) where
  first _ hi _ ht _ := leg_slot r ht hF (e.first _ hi _ ht) g _
  second _ hi ne _ ht _ := leg_slot r ht hR (e.second _ hi ne _ ht) g _

omit r
variable [FarApart] [Sig.FlowTheory]

/-- If conjugating by `g` doesn't change the initial state on-domain,
then compare the original evolution with its conjugate. Both are
following the same schedule, up to the overall orientation.
Thus their terminal values agree as well. -/
lemma symmetric_finish (hs : s₀.symm) (hn : ‖s₀.n‖ < dn 0.001)
    (h : p.Good T (Icc 0 1)) (hF : F.Good T (Icc 0 1)) (hR : R.Good T (Icc 0 1))
    (e : Replays T s₀ F R p)
    {X} (hX : Tracks T s p (Icc 0 1) X)
    (g : O2) (start : EqOn ((X 0).orient g) (X 0) T.dom) :
    EqOn ((X 1).orient g) (X 1) T.dom := by
  have z := Sig.timeSet_unit.zero
  have k := kit (hX.state z)
  have b : ‖s₀.n‖ * ‖gain‖ < 1 := by trop [hn]
  have v := replays k hF hR e 1
  rw [drive_one] at v
  exact same_of_sub (Sig.symmetrize hs (leg_ok k hF) (leg_ok k hR) b
    (replays k hF hR e g) v
    (solution (tracks_orient h hX g) z start)
    (solution hX z (eqOn_refl _ _)))

end

end Roll

end HarmonicTransfer.BufferedCylinder.Dynamics

end

end OAI.MathematicalPhysics.NavierStokes
