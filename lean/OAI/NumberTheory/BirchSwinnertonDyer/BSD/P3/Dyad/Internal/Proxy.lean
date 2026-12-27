module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Dyad.Internal.Window
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Dyad.Internal.Stamp
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Dyad.WideIdeal

/-!
# Reading torsion by local proxies

We want an expression for the H-valued torsion as a representative
array of reals, each calculated from single-cell data. This lets us
compare grids. For the W-boxes of the trace formula, we make parts
representing them by an explicit recipe in each cell, robust to
tiny errors in germ representatives.

In particular, shifting the precision index by one just doubles
all radii exponents (and changes the support), so if both sets
of supports work on every grid, a shift argument applies.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Dyad.Internal

open Filter
open scoped ENNReal Topology

open _root_.CategoryTheory CategoryTheory
open Vol Probe
open scoped Pointwise

universe u
variable {G : Grid} {P : Probe.{u}}

/-! ## Proxy for a W-box

Across a differential X → Y, with a window M, N.
W is requested with ball exponents a on N and b on M.
Admit errors on both sides of the differential. Use a cutoff ball
big enough not to matter, except that it ensures boundedness.
-/

section
variable {M N X Y : Obj G P}

variable {a b c e : ℝ}

open Real in
def Profile.shift {Z : Ban ℝ P} (p : Profile Z) (r : ℝ) : Profile Z where
  toFun s := p (r+s)
  mono _ _ h := p.mono (add_le_add le_rfl h)
  symm _ := p.symm _
  plus h := p.plus (by
    rw [exp_add,exp_add,exp_add,← mul_add]; gcongr)
  scale_le s t := by rw [p.scale,add_assoc]

def shifted (X : Obj G P) (a : ℝ) : Region X :=
  ⟨fun i => (X.std i).shift (a*i.T)⟩

def thick (i : Raw M X) (a e : ℝ) : Region X :=
  (shifted M a).push i + shifted X e

def proxy (i : Raw M X) (j : Raw N Y) (D : Raw X Y) (a b c e : ℝ) : Region N :=
  shifted N c ⊓ (thick j a e + (thick i b e).push D).pull j

variable {k : Dial G narrow}

abbrev piece (X : Obj G P) (a : ℝ) (k : Dial G narrow) :=
  k.ball X (slope G a)

private theorem thick_pack {i : Raw M X} :
    (thick i a e).pack k.warp = (piece M a k).image i + piece X e k := rfl

private theorem thick_lift {i : Raw M X} {p : Elt M ⟶ Elt X} (hi : Direct i p)
    {x ξ} (h : Rep x (p ξ)) (m : ξ ∈ disc M a k) (e) :
    x ∈ ((thick i a e).pack k.warp).body := by
  obtain ⟨_,hy,r⟩ := (rate G a).lifts_ball M k m
  rw [thick_pack,Pack.add_body,Pack.image_body]
  exact ⟨_,⟨_,hy,rfl⟩,_, ((rate G e).rad k).mem (h.sub_tiny (hi r) e),by simp⟩

private theorem thick_inner {i : Raw M X} {p : Elt M ⟶ Elt X} (hi : Direct i p)
    {x l} (le : e < l) (h : x ∈ ((thick i a e).pack k.warp).body) :
    ∃ ξ ∈ disc M a k, ∃ ε, Level l ε ∧ Rep x (p ξ + ε) := by
  rw [thick_pack,Pack.add_body,Pack.image_body] at h
  obtain ⟨_,⟨_,m,rfl⟩,_,n,rfl⟩ := h
  obtain ⟨_,d,r⟩ := (rate G a).shows_ball M k m
  obtain ⟨_,l,t⟩ := ((rate G e).rad k).shows X le n
  exact ⟨_,d,_,l,(hi r).add t⟩

theorem proxy_cover {p : Elt M ⟶ Elt X} {q : Elt N ⟶ Elt Y} {d : Elt X ⟶ Elt Y} {f : Elt M ⟶ Elt N}
    {i j D} (hi : Direct i p) (hj : Direct j q)
    (hq : Reflects q) (hd : Graph D d) (sq : p ≫ d = f ≫ q)
    {a b c e} (ac : a < c) (bc : b < c) (le : e < a - 1) :
    ((proxy i j D a b c e).pack k.warp).Shows
      ((disc N a + push f (disc M b)) k.up) ∧
    ((proxy i j D a b c e).pack k.warp).Contains
      ((disc N a + push f (disc M b)) k) := by
  rw [show (proxy i j D a b c e).pack k.warp = piece N c k ⊓
    (((thick j a e).pack k.warp + ((thick i b e).pack k.warp).image D).preimage j) from rfl]
  have w (ξ) : d (p ξ) = q (f ξ) := app_congr sq ξ
  constructor
  · intro x m
    rw [Pack.inf_body,Pack.preimage_body,Pack.add_body,Pack.image_body] at m
    obtain ⟨cut,u,hu,_,⟨v,hv,rfl⟩,r⟩ := m
    obtain ⟨η,t⟩ := (((rate G c).rad k).level (lt_add_one c) cut).bdd.rep
    obtain ⟨α,ha,ε,l,s⟩ := thick_inner hj le hu
    obtain ⟨β,hb,δ,k,g⟩ := thick_inner hi le hv
    have z : Y.std.Bdd (D.run v) := by
      have := (hj t).bdd.sub s.bdd
      simpa [← r] using this
    have g' := s.add (hd.rep g z)
    beta_reduce at r
    rw [r,map_add,w] at g'
    have h : Level (a - 1) (η - f β - α) := by
      apply hq
      rw [map_sub,map_sub,(hj t).unique g',
        show q α + ε + (q (f β) + d δ) - q (f β) - q α = ε + d δ by abel]
      exact l.add (k.map d)
    exact ⟨η,⟨_,(disc_buffer N a).slide ha h,_,⟨β,(disc_buffer M b).step hb,rfl⟩,by beta_reduce; abel⟩,t⟩
  · rintro _ ⟨α,ha,_,⟨β,hb,rfl⟩,rfl⟩ x t
    rw [Pack.inf_body,Pack.preimage_body,Pack.add_body,Pack.image_body]
    have l := (disc_fits N ac ha).add ((disc_fits M bc hb).map f)
    obtain ⟨y,s,g⟩ := hd.lift (p β)
    have r : Rep (j.run x - D.run y) (q α) := by
      simpa [w] using (hj t).sub g
    exact ⟨((rate G c).rad k).mem (t.level.mp l),
      _,thick_lift hj r ha _,_,⟨_,thick_lift hi s hb _,rfl⟩,by
        beta_reduce; simp⟩

end

private theorem calibrated_id [P.Saturated] {X : Obj G P} {c}
    {A : Strip (Elt X) c}
    (hx : SubexpRank X) (R : Region X)
    (h : ∀ j : Dial G c,
      (R.pack j.warp).Shows (A j.up) ∧ (R.pack j.warp).Contains (A j))
    (a : ℝ) {l : ℝ} (lt : a < l) (ha : Buffer A l) :
    vol A - vol (Disc X (slope G a) c) =
      rep (fun i => ((R i).gap (X.std i) (a*i.T)).toReal) := by
  have g : ∀ U, (Raw.id X).germ '' U = U := fun _ => by
    rw [(Direct.id X).germ]; exact Set.image_id _
  refine calibrated hx (p := Raw.id X) (fun _ _ _ => rfl) R
    (fun j => by rw [g]; exact (h j).1) (fun j => ?_) (rate G a) lt ha
  rw [g]
  exact ((h j).2.mono (by simpa using ha.step (j := j.dn))).lifts

/-! ## Cell-local formula -/

namespace Cell

variable {M X : Idx → Ban ℝ P}

abbrev Vec (M X : Idx → Ban ℝ P) := ∀ k, M k ⟶ X k
abbrev Diff (X : Idx → Ban ℝ P) := ∀ k, X k ⟶ X k.bar

def value (i : Vec M X) (D : Diff X) (T a b : ℝ) : ℝ :=
  alt fun k => WBox.price (i k.bar) (i k) (D k.bar) T a b

def score (i : Vec M X) (D : Diff X) (T : ℝ) : ℝ :=
  value i D T 0 8 + value i D T 8 16 - value i D T 0 16

def read (i : Vec M X) (D E : Diff X) (T : ℝ) :=
  score i D T - score i E T

end Cell

abbrev RawEven (M X : Idx → Obj G P) := ∀ k, Raw (M k) (X k)
abbrev RawOdd (X : Idx → Obj G P) := ∀ k, Raw (X k) (X k.bar)

abbrev here (M : Idx → Obj G P) (i : G.I) (k) := M k i

variable {M X : Idx → Obj G P}
abbrev vec (p : RawEven M X) (i : G.I) : Cell.Vec (here M i) (here X i) := fun k => p k i
abbrev diff (D : RawOdd X) (i : G.I) : Cell.Diff (here X i) := fun k => D k i

theorem rep_sub (f g : G.I → ℝ) :
    rep (fun i => f i - g i) = rep f - rep g := map_sub rep f g

theorem rep_add (f g : G.I → ℝ) :
    rep (fun i => f i + g i) = rep f + rep g := map_add rep f g

def noise (M : Idx → Obj G P) (s : ℝ) :=
  alt fun k => vol (disc (M k) ((-2)*s))

section

variable [P.Saturated] {p : RawEven M X} {D : RawOdd X} {d : Odd X} {q : Even M X}
variable {f : Odd M} {s : ℝ}

theorem value_eq (s₁ : 1 ≤ s)
    (hq : ∀ k, Thin (q k)) (hp : ∀ k, Direct (p k) (q k))
    (hd : ∀ k, Graph (D k) (d k)) (hf : Chain f d q)
    {a b : ℝ} (ha : 0 ≤ a) (ab : a ≤ b) (bc : b < 24) :
    V f (a*s) (b*s) - noise M s =
      rep (fun i => Cell.value (vec p i) (diff D i) (s*i.T) a b) := by
  have w (k) : vol (W f (a*s) (b*s) k) - vol (disc (M k) ((-2)*s)) =
      rep (fun i => WBox.price (p k.bar i) (p k i) (D k.bar i) (s*i.T) a b) := by
    let R := proxy (p k.bar) (p k) (D k.bar) (a*s) (b*s) (24*s) ((-4)*s)
    refine (calibrated_id (hq k).subexp R (fun j =>
      proxy_cover (hp k.bar) (hp k) (hq k).reflects (hd k.bar) (hf k.bar)
        (by nlinarith) (by nlinarith) (by nlinarith)) ((-2)*s)
      (by nlinarith) ((disc_buffer (M k) (a*s)).add
        ((disc_buffer (M k.bar) (b*s)).toShape.push (f k.bar)))).trans ?_
    refine congrArg rep (funext fun i => ?_)
    have e : R i 0 = WBox.box (p k.bar i) (p k i) (D k.bar i)
        (a*(s*i.T)) (b*(s*i.T)) (24*(s*i.T)) ((-4)*(s*i.T)) := by
      change WBox.box _ _ _ (_+0) (_+0) (_+0) (_+0) = _
      simp [mul_assoc]
    rw [Profile.gap,e,mul_assoc]
    rfl
  dsimp only [V,noise,alt]
  rw [sub_sub_sub_comm,w,w,← rep_sub]
  rfl

theorem score_eq (s₁ : 1 ≤ s)
    (hq : ∀ k, Thin (q k)) (hp : ∀ k, Direct (p k) (q k))
    (hd : ∀ k, Graph (D k) (d k)) (hf : Chain f d q) (b : Clean f) :
    trace f - noise M s = rep fun i => Cell.score (vec p i) (diff D i) (s*i.T) := by
  simp only [Cell.score,rep_sub,rep_add]
  rw [← value_eq s₁ hq hp hd hf,← value_eq s₁ hq hp hd hf,← value_eq s₁ hq hp hd hf]
  · rw [trace_eq (fun k => (hq k).subexp) b (a := 0*s) (b := 8*s) (c := 16*s)
      (by linarith) (by linarith)]
    abel
  all_goals norm_num

theorem relative_read {E : RawOdd X} {e h : Odd X}
    (s₁ : 1 ≤ s)
    (hp : ∀ k, Direct (p k) (q k))
    (hd : ∀ k, Graph (D k) (d k))
    (he : ∀ k, Graph (E k) (e k))
    (b : Good d e h) (w : Window d e h q) :
    relative d e h = rep fun i => Cell.read (vec p i) (diff D i) (diff E i) (s*i.T) := by
  rw [relative_eq b w, ← sub_sub_sub_cancel_right _ _ (noise M s),
    score_eq s₁ w.thin hp hd w.chain_d (w.good b).clean,
    score_eq s₁ w.thin hp he w.chain_e (w.good b).split.clean,
    ← rep_sub]
  rfl

end

/-! ## Abstract convergence package

The preceding formula will give a row-by-column real proxy v.
If for all repetitions of rows and column shifts, on every grid,
it computes our H-valued invariant of the rows, it must have a real
limit each row, and the H-valued invariant on sparse grids is the
class of those limits. The limits can in fact be defined from the
invariant itself.
-/

def unstd : H Grid.standard → ℝ := Function.invFun std

@[simp] theorem unstd_std (x) : unstd (std x) = x :=
  Function.leftInverse_invFun std_inj x

variable {J : Type*}

def Reads (v : J → ℕ → ℝ) (z : (G : Grid) → (ℕ → J) → H G) : Prop :=
  ∀ (G : Grid) x (k : ℕ), z G x = rep (fun i => v (x i.row) (i.n+k))

namespace Reads

variable {v : J → ℕ → ℝ} {z : (G : Grid) → (ℕ → J) → H G}

private theorem cauchy (h : Reads v z) {ε : ℝ} (he : 0 < ε) :
    ∃ N, ∀ m ≥ N, ∀ n ≥ m, ∀ j, dist (v j m) (v j n) ≤ ε := by
  by_contra! fail
  choose m hm n hn x bad using fail
  obtain ⟨N,hN⟩ := rep_eq.mp ((h Grid.full x 0).symm.trans (h Grid.full x 1))
    (ENNReal.ofReal ε) (by positivity)
  exact (bad N).not_ge (by
    rw [← ENNReal.ofReal_le_ofReal_iff he.le, ← edist_dist]
    refine (edist_le_Ico_sum_edist _ (hn N)).trans ?_
    simpa [edist_dist,Real.dist_eq] using hN N (Finset.Ico (m N) (n N))
      (fun _ hi => ⟨(hm N).trans (Finset.mem_Ico.mp hi).1,trivial⟩))

theorem tendsto (h : Reads v z) (j : J) :
    Tendsto (v j) atTop (𝓝 (unstd (z Grid.standard (fun _ => j)))) := by
  have c : CauchySeq (v j) := by
    rw [Metric.cauchySeq_iff']
    intro ε he
    obtain ⟨N,hN⟩ := h.cauchy (half_pos he)
    exact ⟨N,fun n hn => by rw [dist_comm]; exact (hN _ le_rfl _ hn j).trans_lt (half_lt_self he)⟩
  obtain ⟨x,t⟩ := cauchySeq_tendsto_of_complete c
  have e : z Grid.standard (fun _ => j) = std x := by
    rw [h _ _ 0,rep_sparse]
    exact seq_std.mpr t
  rwa [e,unstd_std]

theorem uniformly (h : Reads v z) : TendstoUniformly (fun n j => v j n)
    (fun j => unstd (z Grid.standard (fun _ => j))) atTop := by
  rw [Metric.tendstoUniformly_iff]
  intro ε he
  obtain ⟨N,hN⟩ := h.cauchy (half_pos he)
  filter_upwards [eventually_ge_atTop N] with m hm j
  rw [dist_comm]
  exact (le_of_tendsto (tendsto_const_nhds.dist (h.tendsto j))
    ((eventually_ge_atTop m).mono fun _ hn => hN m hm _ hn j)).trans_lt (half_lt_self he)

theorem sparse (h : Reads v z) (G : Grid) [G.Sparse] (x : ℕ → J) :
    z G x = G.seq fun r => unstd (z Grid.standard (fun _ => x r)) := by
  rw [h _ _ 0,rep_sparse,seq_eq]
  rw [Metric.tendsto_nhds]
  intro ε he
  filter_upwards [G.go.eventually (Metric.tendstoUniformly_iff.mp h.uniformly ε he)]
    with r hr
  simpa [Real.dist_eq] using (dist_comm _ _).trans_lt (hr (x r))

theorem bounded (h : Reads v z) (m : ∀ x, Moderate (z Grid.standard x)) :
    ∃ C, ∀ j, |unstd (z Grid.standard (fun _ => j))| ≤ C := by
  by_contra! fail
  choose x hx using fun r : ℕ => fail (Real.exp (1*2^r))
  specialize m x
  rw [h.sparse] at m
  obtain ⟨r,hr⟩ := (Grid.standard.eventually_sparse.mp (Moderate.bound m zero_lt_one)).exists
  exact (hx r).not_ge hr

end Reads

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Dyad.Internal
