module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.PairTest.Split.PairPlays
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.PairStable
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.PairTest.Split.PairPeak

/-!
# Bins give stable tests

One arbitrary bin of the plan. Its x-step is itself a stable test of
right rate given by catalyst movement. Its contribution to the play
decomposition is thus bounded by `ceiling` using that test.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed

open _root_.MeasureTheory Filter
open scoped Ac NNReal Topology

variable {C : Ac.{0}} [Tensor C]

namespace PairTest.Split

open Probability.Langlands

open Real Dress Pricing Pricing.Duel

variable {k : Kit C} {s : Scroll C} {c e : ℝ≥0}

variable {I : Type} {t : Timer I} {o : Observation I C} {A B : I → C} {U V : Duo I C}
  {D : Label I}

variable {σ ρ r : ℝ}

theorem fat {u : Tank I C} (h : u.Valid t k) :
    ∀ᶠ i in t.fl, Fat k (u.obj i) := by
  filter_upwards [h.stable.good, h.sized.pos] with i a b
  exact ⟨a,b⟩

theorem size_ratio {f g e : I → ℝ} (hf : Size t f e) (hg : Size t g e) :
    ∃ a b, 0 < a ∧ ∀ᶠ i in t.fl, f i / g i ∈ Set.Icc a b := by
  obtain ⟨m,hm,hf⟩ := hf
  obtain ⟨n,hn,hg⟩ := hg
  have q : Tendsto (fun i => f i / g i) t.fl (𝓝 (m/n)) := by
    exact (hf.div hg hn.ne').congr (fun i => mul_div_mul_right _ _ (exp_ne_zero _))
  obtain ⟨a,ha,h⟩ := exists_between (div_pos hm hn)
  exact ⟨a, _, ha, q.eventually (Icc_mem_nhds h (lt_add_one _))⟩

private theorem size_rate {f g e d : I → ℝ} (hf : Size t f e) (hg : Size t g d)
    (h : Rate t (e-d) r) :
    Rate t (fun i => Real.log (f i / g i)) r := by
  have v := (hg.rate.symm.trans h).trans hf.rate
  rw [neg_zero, zero_add, add_zero] at v
  apply v.congr
  filter_upwards [hf.pos, hg.pos] with i p q
  exact (Real.log_div p.ne' q.ne').symm

private theorem card_size {f g e : I → ℝ} (hf : Size t f e) (hg : Size t g e)
    (h : Slack t D σ) :
    ∀ᶠ i in t.fl, Fintype.card (D i) * f i ≤ exp (t.N i * σ) * g i := by
  obtain ⟨a,h₁,s⟩ := h
  obtain ⟨b,h₂,h₃⟩ := exists_between h₁
  have r := size_rate hf hg (r := 0) (by rw [sub_self]; exact rate_zero _)
  filter_upwards [s.bound.plain h₂, r.upper (sub_pos.mpr h₃), hf.pos, hg.pos] with i c q p v
  rw [Label.card, Nat.card_eq_fintype_card] at c
  apply (div_le_iff₀ v).mp
  rw [mul_div_assoc]
  apply (mul_le_mul c ((log_le_iff_le_exp (div_pos p v)).mp q)
    (div_pos p v).le (exp_pos _).le).trans
  rw [← exp_add, ← add_mul, add_sub_cancel, mul_comm]

private theorem run_good {x : XStep D A B U V} (h : x.Valid t k r) :
    ∀ᶠ i in t.fl, (run x i).Good k := by
  filter_upwards [fat h.srcA, fat h.srcB, fat h.tgtA, fat h.tgtB, h.free] with i a b c d f
  exact ⟨a.good,b.good,c.good,d.good,a.pos,b.pos,c.pos,d.pos,fun j => (f j).1,
    fun j => (k.free_braid ..).1.seq (f j).2⟩

private theorem run_stable {x : XStep D A B U V} (h : x.Valid t k r) (s : Small t D σ) :
    StableBound t k (run x) r σ where
  good := run_good h
  ratio := by
    have src : Size t (fun i => (run x i).source k) U.energy :=
      h.srcA.sized.mul h.srcB.sized
    rw [h.balance] at src
    exact size_ratio (h.tgtA.sized.mul h.tgtB.sized) src
  rate := size_rate h.tgtB.sized h.srcB.sized h.rateB
  slack η hη := by
    filter_upwards [s.bound.plain hη] with i c
    rwa [mul_comm, ← Nat.card_eq_fintype_card]
  stable_X := h.srcA.stable
  stable_Y := h.srcB.stable
  stable_U := h.tgtA.stable
  stable_V := h.tgtB.stable

variable {bin : Bin D A B U V}

theorem stable (h : bin.Valid t k) (s : Small t D σ) : ∃ r, StableBound t k (test bin) r σ := by
  cases bin <;> obtain ⟨r,x,_⟩ := h <;> exact ⟨r,run_stable x s⟩

theorem sourced (h : bin.Valid t k) :
    Size t (fun i => (test bin i).source k) U.energy := by
  cases bin with
  | xy =>
    obtain ⟨_,x,_⟩ := h
    exact x.srcA.sized.mul x.srcB.sized
  | yx =>
    obtain ⟨_,x,y⟩ := h
    rw [y.balance]
    exact x.srcA.sized.mul x.srcB.sized

theorem bills (h : bin.Valid t k) (s : Slack t D σ)
    (ha : U.a.energy = V.a.energy) (hb : U.b.energy = V.b.energy) (c e) :
    ∀ᶠ i in t.fl, ∀ {l : Scroll C} {T : PairTest (A i) (B i)} {f : Mor (A i) (B i)} {x z},
      l.Law k → T.Good k → Probe l k c e f x z →
      Bill l (bg i T U c e) (fg i T V c e) (play i T f bin)
        x z (ceiling l k c e f T (test bin i) (exp (t.N i * σ)) x z) := by
  cases bin with
  | xy =>
    obtain ⟨_,u,v⟩ := h
    have q := v.tgtA.sized
    rw [← ha] at q
    filter_upwards [run_good u, v.tgtA.stable.good, v.tgtB.stable.good,
        card_size q u.srcA.sized s, v.free] with i good hm hn rank steps
    intro _ _ _ _ _ law g p
    rw [play_xy]
    exact test_first law g good p hm hn rank (fun j => (steps j).1) (fun j => (steps j).2)
  | yx =>
    obtain ⟨_,u,v⟩ := h
    have q := v.srcB.sized
    rw [hb] at q
    filter_upwards [run_good u, v.srcA.stable.good, v.srcB.stable.good,
        card_size q u.tgtB.sized s, v.free] with i good hl hr rank steps
    intro _ _ _ _ _ law g p
    rw [play_yx]
    exact test_second law g good p hl hr rank (fun j => (steps j).1) (fun j => (steps j).2)

/-! ## Boundary call comparison -/

private theorem gather_change (h : s.Law k)
    {X Y L R} (hx : k.good X) (hy : k.good Y) (hl : k.good L) (hr : k.good R) (c e) :
    s.Change k (((duet X Y c e).pair (.leaf L c)).pair (.leaf R e)) (face X Y L R c e)
      (gather X Y L R) :=
  have xy := (valid_leaf hx c).pair (valid_leaf hy e)
  have l := valid_leaf hl c
  have r := valid_leaf hr e
  h.trans (h.assoc' xy l r)
    (h.trans (h.braid' xy (l.pair r)) (slide_change h hl hr hx hy c e))

private theorem boundary_call (h : s.Law k)
    {A B L R M N : C} {T : PairTest A B}
    (g : T.Good k) (hl : k.good L) (hr : k.good R) (hm : k.good M) (hn : k.good N)
    {a : Mor L M} {b : Mor R N}
    (ma : k.rank L / 2 ≤ (s.law (.leaf L c) (.leaf M c) a).real {0})
    (mb : k.rank R / 2 ≤ (s.law (.leaf R e) (.leaf N e) b).real {0}) (f x) :
    1/4 * (k.rank L * k.rank R) * callPayoff (T.law s c e f) x ≤
      callPayoff (s.law (face T.X T.Y L R c e) (face T.U T.V M N c e)
        (pass T f (a ▷ₐ _) (b ▷ₐ _))) x := by
  rw [← h.square (gather_change h g.good_X g.good_Y hl hr c e)
    (gather_change h g.good_U g.good_V hm hn c e) (boundary T f a b),
    show 1/4 * (k.rank L * k.rank R) = k.rank R / 2 * (k.rank L / 2) by ring,
    mul_assoc]
  have i := g.src c e
  have o := g.tgt c e
  have l := valid_leaf hl c
  have m := valid_leaf hm c
  apply le_trans _ (h.tensor_zero_atom
    (i.pair l) (valid_leaf hr e) (o.pair m) (valid_leaf hn e) ..)
  refine mul_le_mul_of_nonneg_left ?_ (div_nonneg (k.rank_nonneg _) (by norm_num))
    |>.trans (mul_le_mul_of_nonneg_right mb (callPayoff_nonneg ..))
  exact (mul_le_mul_of_nonneg_right ma (callPayoff_nonneg ..)).trans
    (h.tensor_zero_atom i l o m ..)

/-! ## Complete estimate from a plan along observation -/

variable {P : Plan A B} {d : ℝ}

def volume (k : Kit C) (P : Plan A B) (i : I) : ℝ :=
  k.rank (P.src.a.obj i) * k.rank (P.src.b.obj i)

theorem vol_size (h : P.Valid t k o ρ d) : Size t (volume k P) P.src.energy :=
  h.qa.src.sized.mul h.qb.src.sized

variable [Fintype P.bins]

private theorem identity {i} (hp : P.Identity i)
    (T : PairTest (A i) (B i)) (f : Mor (A i) (B i)) :
    pass T f (P.qa i ▷ₐ _) (P.qb i ▷ₐ _) =
      (∑ b, play i T f (P.bin b)) + pass T f (P.err i) (P.qb i ▷ₐ _) := by
  simpa only [play, finsum_eq_sum_of_fintype] using hp (pass T f) pass_add_left pass_add_right

theorem estimate (ho : o.Law t k) (hp : P.Valid t k o ρ d) (hs : ρ < σ) (c e) :
    ∀ᶠ j in o.fl,
      let s := o.read j
      let i := o.proj j
      ∀ {T : PairTest (A i) (B i)} {f : Mor (A i) (B i)} {x z},
        T.Good k → Probe s k c e f x z →
        1/4 * volume k P i * callPayoff (T.law s c e f) x ≤
          (∑ b, ceiling s k c e f T (test (P.bin b) i) (exp (t.N i * σ)) x z)
            + penalty k T (volume k P i) (exp (-d * t.N i)) z := by
  have a := hp.qa
  have b := hp.qb
  have ready := eventually_all.mpr
    (fun q => bills (hp.valid q) (hp.slack.slack hs) a.balance b.balance c e)
  have tnd := ho.tendsto
  filter_upwards [tnd.eventually ready, tnd.eventually hp.identity, tnd.eventually hp.through,
    tnd.eventually (fat a.src), tnd.eventually (fat b.src), tnd.eventually (fat a.tgt),
    tnd.eventually (fat b.tgt), tnd.eventually a.free, tnd.eventually b.free, a.atom c, b.atom e]
    with j ready ident cut hl hr hm hn fa fb ma mb
  intro s i T f x z g p
  have h := ho.reads j
  apply (boundary_call h g hl.good hr.good hm.good hn.good ma mb f x).trans
  have gt := good_joined g hl hr hm hn (fa.wr (A i)) (fb.wr (B i))
  exact restore h (gt.src c e) (gt.tgt c e) (identity ident T f) p.room
    (p.eval h gt) (error_through g cut) (fun b => ready b h g p)

end PairTest.Split
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed
