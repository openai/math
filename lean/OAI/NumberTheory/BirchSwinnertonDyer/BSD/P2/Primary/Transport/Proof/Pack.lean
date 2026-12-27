module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Primary.Transport.Proof.Shape


@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Primary.Transport.Proof

open SharedCat Score Filter Topology Set

variable {u : Ultrafilter ℕ} {X : ℕ → Type*} [∀ n, CompleteLattice (X n)]
    [∀ n, MetricSpace (X n)] [∀ n, LengthLattice (X n)] [∀ n, CompleteSpace (X n)]
    {Y : Type*} [CompleteLattice Y] [MetricSpace Y] [LengthLattice Y] [CompleteSpace Y]

variable (tr : Transport u X Y) (R : ∀ n, Score (X n))

structure GoodRamp : Prop where
  recovers : tr.Rec R
  nonpos : ∀ᶠ n in u, R n ≤ 0
  splits : ∀ᶠ n in u, (R n).Split
  cut : tr.cut (fun n => (R n).level 0) = (tr.bar R).level 0

structure PackWitness (x : ∀ n, Score (Iic ((R n).level 0)))
    (y : Score (Iic ((tr.send R).level 0))) (z : Score (Iic ((tr.bar R).level 0)))
    (a b ε m : ℝ) where
  f : ∀ n, Score (X n)
  uf : Uniform u f
  sx : ∀ᶠ n in u, Shape (R n) a b m (x n) (f n)
  sz : Shape (tr.bar R) a b m z (tr.bar f)
  g : Score Y
  ug : g.Bounded
  sy : Shape (tr.send R) a b m y g
  h : Score Y
  uh : h.Bounded
  gh : g ≤ h
  compare : tr.send f ≤ h
  gap : h.trace - g.trace ≤ ε

def Packs (x : ∀ n, Score (Iic ((R n).level 0)))
    (y : Score (Iic ((tr.send R).level 0))) (z : Score (Iic ((tr.bar R).level 0))) : Prop :=
  ∃ A B : ℝ, ∀ a b ε, a ≤ A → B ≤ b → a < b → 0 < ε →
    ∀ᶠ m in atTop, Nonempty (PackWitness tr R x y z a b ε m)

variable {tr R}
variable (x x' : ∀ n, Score (Iic ((R n).level 0)))
    (y y' : Score (Iic ((tr.send R).level 0))) (z z' : Score (Iic ((tr.bar R).level 0)))

variable {x y z x' y' z'}

lemma Packs.trace (p : Packs tr R x y z) (hR : GoodRamp tr R) : z.trace ≤ y.trace := by
  obtain ⟨A,B,p⟩ := p
  refine le_of_forall_pos_le_add fun ε hε => ?_
  obtain ⟨a,ha⟩ := exists_lt (min A B)
  obtain ⟨m,⟨w⟩⟩ :=
    (p a B ε (le_trans ha.le (min_le_left ..)) le_rfl (lt_of_lt_of_le ha (min_le_right ..)) hε).exists
  have e : (((tr.send R).scale m).shift B ⊓ const a).trace =
      (((tr.bar R).scale m).shift B ⊓ const a).trace := by
    apply trace_eq
    rw [law_inf_const, law_inf_const, law_shift, law_shift,
      law_scale _ w.sy.pos.le, law_scale _ w.sy.pos.le, hR.recovers.law]
  have h : (tr.bar w.f).trace ≤ w.g.trace + ε :=
    (trace_le_send tr w.uf).trans ((trace_mono (tr.send_bounded w.uf).l1 w.uh.l1 w.compare).trans
      (by linarith [w.gap]))
  rw [w.sz.trace (tr.bar_bounded w.uf), w.sy.trace w.ug, e, size_level hR.recovers] at h
  linarith

lemma GoodRamp.send_nonpos (hR : GoodRamp tr R) : tr.send R ≤ 0 := by
  rw [← tr.send_zero]
  exact (rec_const tr 0).mono hR.recovers.uniform hR.nonpos

variable {a b : ℝ}
omit [∀ n, MetricSpace (X n)] [∀ n, LengthLattice (X n)] [∀ n, CompleteSpace (X n)] in
lemma ujump (R : ∀ n, Score (X n)) (hab : a ≤ b) :
    Uniform u (fun n => jump ((R n).level 0) a b) :=
  ⟨a,b, .of_forall fun _ => jump_bounds _ hab⟩


lemma GoodRamp.bar_jump (hR : GoodRamp tr R) (hab : a ≤ b) :
    tr.bar (fun n => jump ((R n).level 0) a b) = jump ((tr.bar R).level 0) a b := by
  ext t
  rw [tr.level_bar (ujump R hab), (jump _ _ _).left]
  refine iInf_congr fun s => iInf_congr fun _ => ?_
  simp only [level_jump]
  split_ifs <;> first | exact tr.cut_top | exact hR.cut | exact tr.cut_bot

lemma GoodRamp.ucap (hR : GoodRamp tr R) (hab : a ≤ b) (m) :
    Uniform u (fun n => cap (R n) a b m) :=
  ((hR.recovers.uniform.scale m).shift b).inf (ujump R hab)

lemma GoodRamp.bar_cap (hR : GoodRamp tr R) (hab : a ≤ b) (m) :
    tr.bar (fun n => cap (R n) a b m) = cap (tr.bar R) a b m := by
  unfold cap
  rw [bar_inf _ ((hR.recovers.uniform.scale m).shift b) (ujump R hab),
    bar_shift _ (hR.recovers.uniform.scale m), bar_scale _ hR.recovers.uniform, hR.bar_jump hab]

lemma Packs.leaf {f} (hR : GoodRamp tr R) (hf : tr.Rec f) :
    Packs tr R (fun n => (f n).restrict ((R n).level 0))
      ((tr.send f).restrict ((tr.send R).level 0))
      ((tr.bar f).restrict ((tr.bar R).level 0)) := by
  obtain ⟨A,B,h⟩ := hf.uniform
  refine ⟨A,B,?_⟩
  intro a b ε ha hb hab hε
  have h' : ∀ᶠ n in u, const a ≤ f n ∧ f n ≤ const b :=
    h.mono fun _ hn => ⟨(const_mono ha).trans hn.1, hn.2.trans (const_mono hb)⟩

  have hbR := tr.send_bounded hR.recovers.uniform
  filter_upwards [eventually_gt_atTop 0, cheapCap hbR hR.send_nonpos hab hε] with m hm hm'
  have hu := (hR.ucap hab.le m).inf hf.uniform
  have hc := cap_bounded hbR hab.le m
  have hs := tr.send_bounded hf.uniform
  have ht := (hbR.scale m).shift b
  refine ⟨{
    f := fun n => cap (R n) a b m ⊓ f n
    uf := hu
    sx := h'.mono fun _ => leaf_shape _ hab.le hm
    sz := ?_
    g := cap (tr.send R) a b m ⊓ tr.send f
    ug := hc.inf hs
    sy := leaf_shape _ hab.le hm (tr.send_bounds h')
    h := ((tr.send R).scale m).shift b ⊓ tr.send f
    uh := ht.inf hs
    gh := inf_le_inf inf_le_left le_rfl
    compare := ?_
    gap := (traceGapInf hc hs ht hs inf_le_left le_rfl).trans (by simpa using hm')
  }⟩
  · rw [bar_inf _ (hR.ucap hab.le _) hf.uniform, hR.bar_cap hab.le]
    apply leaf_shape _ hab.le hm
    rw [← tr.bar_const, ← tr.bar_const]
    exact ⟨tr.bar_mono (.const _) hf.uniform (h'.mono fun _ => And.left),
      tr.bar_mono hf.uniform (.const _) (h'.mono fun _ => And.right)⟩
  · refine le_inf ?_ (hf.mono hu (.of_forall fun _ => inf_le_right))
    rw [← send_scale _ hR.recovers.uniform, ← send_shift _ (hR.recovers.uniform.scale m)]
    exact (rec_shift (rec_scale hR.recovers m) b).mono hu
      (.of_forall fun _ => inf_le_of_left_le inf_le_left)


lemma Packs.const (hR : GoodRamp tr R) (c : ℝ) :
    Packs tr R (fun _ => Score.const c) (Score.const c) (Score.const c) := by
  simpa only [send_const, bar_const, Score.restrict, Score.map_const] using Packs.leaf hR (rec_const tr c)

lemma Packs.shift (p : Packs tr R x y z) (c) :
    Packs tr R (fun n => (x n).shift c) (y.shift c) (z.shift c) := by
  obtain ⟨A,B,p⟩ := p
  refine ⟨A+c,B+c,?_⟩
  intro a b ε ha hb hab hε
  filter_upwards [p (a-c) (b-c) ε (by linarith) (by linarith) (by linarith) hε] with m ⟨w⟩
  exact ⟨{
    f := fun n => (w.f n).shift c
    uf := w.uf.shift c
    sx := w.sx.mono fun _ h => h.shift
    sz := by rw [bar_shift _ w.uf]; exact w.sz.shift
    g := w.g.shift c
    ug := w.ug.shift c
    sy := w.sy.shift
    h := w.h.shift c
    uh := w.uh.shift c
    gh := shift_mono w.gh le_rfl
    compare := by rw [send_shift _ w.uf]; exact shift_mono w.compare le_rfl
    gap := by rw [trace_shift w.uh.l1, trace_shift w.ug.l1]; linarith [w.gap]
  }⟩

lemma Packs.scale (p : Packs tr R x y z) (hR : GoodRamp tr R) (c) :
    Packs tr R (fun n => (x n).scale c) (y.scale c) (z.scale c) := by
  rcases le_or_gt c 0 with hc|hc
  · simp_rw [scale_of_nonpos _ hc]
    exact .const hR 0
  obtain ⟨A,B,p⟩ := p
  refine ⟨A*c,B*c,?_⟩
  intro a b ε ha hb hab hε
  have ht : Tendsto (fun m => m/c) atTop atTop := tendsto_id.atTop_div_const hc
  filter_upwards [ht.eventually (p (a/c) (b/c) (ε/c) ((div_le_iff₀ hc).mpr ha)
    ((le_div_iff₀ hc).mpr hb) ((div_lt_div_iff_of_pos_right hc).mpr hab) (div_pos hε hc))]
    with m ⟨w⟩
  exact ⟨{
    f := fun n => (w.f n).scale c
    uf := w.uf.scale c
    sx := w.sx.mono fun _ h => h.scale hc
    sz := by rw [bar_scale _ w.uf]; exact w.sz.scale hc
    g := w.g.scale c
    ug := w.ug.scale c
    sy := w.sy.scale hc
    h := w.h.scale c
    uh := w.uh.scale c
    gh := scale_mono _ w.gh
    compare := by rw [send_scale _ w.uf]; exact scale_mono _ w.compare
    gap := by
      rw [trace_scale _ hc.le, trace_scale _ hc.le]
      linarith [(le_div_iff₀ hc).mp w.gap]
  }⟩

lemma PackWitness.split {ε m} (w : PackWitness tr R x y z a b ε m)
    (hR : GoodRamp tr R) (hx : ∀ᶠ n in u, (x n).Split) :
    ∀ᶠ n in u, (w.f n).Split := by
  filter_upwards [w.sx,hR.splits,hx] with n h
  exact h.split


lemma Packs.inf (p : Packs tr R x y z) (q : Packs tr R x' y' z')
    (hR : GoodRamp tr R) (hx : ∀ᶠ n in u, (x n).Split) (hx' : ∀ᶠ n in u, (x' n).Split) :
    Packs tr R (fun n => x n ⊓ x' n) (y ⊓ y') (z ⊓ z') := by
  obtain ⟨A,B,p⟩ := p
  obtain ⟨A',B',q⟩ := q
  refine ⟨min A A', max B B', ?_⟩
  intro a b ε ha hb hab hε
  rw [le_min_iff] at ha
  rw [max_le_iff] at hb
  filter_upwards [p a b _ ha.1 hb.1 hab (half_pos hε), q a b _ ha.2 hb.2 hab (half_pos hε)]
    with m ⟨w⟩ ⟨v⟩
  have hu := w.uf.inf v.uf
  exact ⟨{
    f := fun n => w.f n ⊓ v.f n
    uf := hu
    sx := (w.sx.and v.sx).mono fun _ h => h.1.inf h.2
    sz := by rw [bar_inf _ w.uf v.uf]; exact w.sz.inf v.sz
    g := w.g ⊓ v.g
    ug := w.ug.inf v.ug
    sy := w.sy.inf v.sy
    h := w.h ⊓ v.h
    uh := w.uh.inf v.uh
    gh := inf_le_inf w.gh v.gh
    compare := le_inf
      ((tr.send_mono hu w.uf (w.split hR hx) (.of_forall fun _ => inf_le_left)).trans w.compare)
      ((tr.send_mono hu v.uf (v.split hR hx') (.of_forall fun _ => inf_le_right)).trans v.compare)
    gap := (traceGapInf w.ug v.ug w.uh v.uh w.gh v.gh).trans (by linarith [w.gap,v.gap])
  }⟩

lemma Packs.add (p : Packs tr R x y z) (q : Packs tr R x' y' z') :
    Packs tr R (fun n => x n + x' n) (y + y') (z + z') := by
  obtain ⟨A,B,p⟩ := p
  obtain ⟨A',B',q⟩ := q
  refine ⟨min A A' * 2, max B B' * 2, ?_⟩
  intro a b ε ha hb hab hε
  rw [← div_le_iff₀ zero_lt_two, le_min_iff] at ha
  rw [← le_div_iff₀ zero_lt_two, max_le_iff] at hb
  have hab' : a/2 < b/2 := by linarith
  have ht : Tendsto (fun m : ℝ => m/2) atTop atTop := tendsto_id.atTop_div_const zero_lt_two
  filter_upwards [ht.eventually (p _ _ _ ha.1 hb.1 hab' (half_pos hε)),
    ht.eventually (q _ _ _ ha.2 hb.2 hab' (half_pos hε))] with m ⟨w⟩ ⟨v⟩
  exact ⟨{
    f := fun n => w.f n + v.f n
    uf := w.uf.add v.uf
    sx := (w.sx.and v.sx).mono fun _ h => h.1.add h.2
    sz := by rw [bar_add _ w.uf v.uf]; exact w.sz.add v.sz
    g := w.g + v.g
    ug := w.ug.add v.ug
    sy := w.sy.add v.sy
    h := w.h + v.h
    uh := w.uh.add v.uh
    gh := add_mono w.gh v.gh
    compare := (tr.send_add_le w.uf v.uf).trans (add_mono w.compare v.compare)
    gap := by
      rw [trace_add w.uh.l1 v.uh.l1, trace_add w.ug.l1 v.ug.l1]
      linarith [w.gap,v.gap]
  }⟩

/-! ## Concluding boost by the same marginal-to-pair comparison -/

section
variable {L : Type*} [CompleteLattice L] [MetricSpace L] [LengthLattice L] [CompleteSpace L]
    {K : Type*} [CompleteLattice K] [MetricSpace K] [LengthLattice K] [CompleteSpace K]

lemma transfer {ι : Type*} (v : ι → Score L) (w : ι → Score K)
    (hv : ∀ i, (v i).Bounded) (hw : ∀ i, (w i).Bounded)
    (hm : size (⊤ : L) = size (⊤ : K))
    (hl : ∀ i, (v i).law = (w i).law)
    (h : ∀ e : Term ι, (e.eval v).trace ≤ (e.eval w).trace)
    (e₁ e₂ : Term ι) :
    (e₁.eval v).law = (e₁.eval w).law ∧
      (e₁.eval v).pair (e₂.eval v) = (e₁.eval w).pair (e₂.eval w) := by
  have c (e : Term ι) : Clips (e.eval v) (e.eval w) := fun t => h (e.inf (.const t))
  let Law (e : Term ι) := (e.eval v).law = (e.eval w).law
  have linf {d e} (hd : Law d) (he : Law e) : Law (d.inf e) :=
    cmpInf hm (d.bounded_eval hv) (e.bounded_eval hv) (d.bounded_eval hw) (e.bounded_eval hw)
      hd he (c (.inf d e)) (fun t => c (.add ((d.shift t).inf (.const 0))
        ((e.shift t).inf (.const 0))))
  have lshift {d} (hd : Law d) (t) : Law (d.shift t) := by
    unfold Law at *
    rw [Term.eval, Term.eval, law_shift, law_shift, hd]

  have lp {d e} (hd : Law d) (he : Law e) :
      (d.eval v).pair (e.eval v) = (d.eval w).pair (e.eval w) :=
    pair_of_inf fun a b => linf (lshift hd a) (lshift he b)
  have lc (t) : Law (.const t) := by simp only [Law,Term.eval,law_const,hm]
  have all (e) : Law e := by
    induction e with
    | atom i => exact hl i
    | const t => exact lc t
    | shift _ t hd => exact lshift hd t
    | scale _ t hd =>
      unfold Law at hd ⊢
      rw [Term.eval, Term.eval]
      rcases le_total 0 t with ht|ht
      · rw [law_scale _ ht, law_scale _ ht, hd]
      · rw [scale_of_nonpos _ ht, scale_of_nonpos _ ht]
        exact lc 0
    | inf _ _ hd he => exact linf hd he
    | add _ _ hd he =>
      unfold Law
      rw [Term.eval,Term.eval,law_add,law_add,lp hd he]
  exact ⟨all _,lp (all _) (all _)⟩

end

variable (tr R) {ι : Type*}

theorem boost
    (hR : tr.Rec R) (hR0 : ∀ᶠ n in u, R n ≤ 0)
    (hRs : ∀ᶠ n in u, (R n).Split)
    (hP : tr.cut (fun n => (R n).level 0) = (tr.bar R).level 0)
    (xs : ι → ∀ n, Score (X n))
    (hx : ∀ i, tr.Rec (xs i))
    (hsplit : ∀ e : Term ι, ∀ᶠ n in u,
      (e.eval (fun i => (xs i n).restrict ((R n).level 0))).Split)
    (e₁ e₂ : Term ι) :
    let ys i := (tr.send (xs i)).restrict ((tr.send R).level 0)
    let zs i := (tr.bar (xs i)).restrict ((tr.bar R).level 0)
    (∀ a, size ((e₁.eval ys).level a) = size ((e₁.eval zs).level a)) ∧
      (e₁.eval ys).pair (e₂.eval ys) = (e₁.eval zs).pair (e₂.eval zs) := by
  intro ys zs
  have gr : GoodRamp tr R := ⟨hR,hR0,hRs,hP⟩
  have hp (e : Term ι) : Packs tr R
      (fun n => e.eval (fun i => (xs i n).restrict ((R n).level 0))) (e.eval ys) (e.eval zs) := by
    induction e with
    | atom i => exact .leaf gr (hx i)
    | const c => exact .const gr c
    | shift _ c p => exact p.shift c
    | scale _ c p => exact p.scale gr c
    | inf d e p q => exact p.inf q gr (hsplit d) (hsplit e)
    | add _ _ p q => exact p.add q
  obtain ⟨m,p⟩ := transfer zs ys
    (fun i => (tr.bar_bounded (hx i).uniform).map (isMap_restrict _))
    (fun i => (tr.send_bounded (hx i).uniform).map (isMap_restrict _))
    (size_level hR 0).symm (fun i => restrict_law (pair (hx i) hR).symm 0)
    (fun e => (hp e).trace gr) e₁ e₂
  exact ⟨law_eq_iff_level.mp m.symm, p.symm⟩

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Primary.Transport.Proof
