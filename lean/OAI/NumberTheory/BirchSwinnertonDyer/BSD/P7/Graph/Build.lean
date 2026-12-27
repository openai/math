module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P7.Graph.Density
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P7.Graph.Budget


@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P7.Graph

open P2 Real

open Set Filter

/-! ## Source interval -/

def left (R : ℝ) := -log (1+1/R)
def breadth (R : ℝ) := log (1+1/R) - log (1-1/R)

section

variable {R : ℝ} (hr : 4 ≤ R)
include hr

private lemma plus_minus :
    0 < 1-1/R ∧ 0 < 1+1/R ∧ 1+1/R ≤ 5/4 := by
  have hp : 0 < R := by linarith only [hr]
  have h : 1/R ≤ 1/4 := one_div_le_one_div_of_le (by norm_num) hr
  exact ⟨by linarith, by positivity, by linarith⟩

lemma in_span {t} (ht : t ∈ Icc (left R) (left R + breadth R)) :
    exp (-t) ∈ Icc (1-1/R) (1+1/R) := by
  obtain ⟨ha,hb⟩ := plus_minus hr
  obtain ⟨hl,hu⟩ := ht
  unfold left breadth at *
  constructor
  · rw [← log_le_log_iff ha (exp_pos _), log_exp]
    linarith only [hu]
  · rw [← log_le_log_iff (exp_pos _) hb.1, log_exp]
    linarith only [hl]

lemma breadth_ge : 1/R + (1/2)/R ≤ breadth R := by
  obtain ⟨ha,hb,hc⟩ := plus_minus hr
  have hp : 0 < R := by linarith only [hr]
  have h := log_le_sub_one_of_pos (div_pos ha hb)
  rw [log_div ha.ne' hb.ne'] at h
  calc
    _ = ((3:ℝ)/2 * (1+1/R) / R) / (1+1/R) := by field_simp; ring
    _ ≤ (2/R) / (1+1/R) := by
      gcongr
      linarith only [hc]
    _ = - ((1-1/R) / (1+1/R) - 1) := by field_simp; ring
    _ ≤ _ := by unfold breadth; linarith only [h]

end

variable {p : Plan} {c C : ℝ} {n : ℕ}
variable {w : ℝ}

/-- Numerical setup for cutting the grids. The `loss` bound is the required
smallness of the discarded time bound (constant times X^(1-2K)). -/
structure Recipe (p : Plan) (n : ℕ) (w c C : ℝ) : Prop where
  hc : 1 ≤ c
  half : c < w/2
  space : Grid.Space p.u (p.r + 2) c w C
  bn : Band (p.R n) (nearL p n) (p.X n) C
  bf : Band (p.R n) (p.X n) (p.X n) C
  lip : c * (√(p.R n) * p.R n) ≤ p.X n ^ p.K
  fine : 2 * (p.X n ^ p.K)^3 ≤ p.X n ^ C
  loss :
    ((p.r + 2 : ℝ) * (2*w*p.X n^p.K) * (C*p.X n) * 2) * 2 *
      (1/(p.X n ^ p.K)^3) ≤ (1/2) / p.R n

lemma r_le_x (b : Band (p.R n) (nearL p n) (p.X n) C) : p.R n ≤ p.X n :=
  le_trans (le_mul_of_one_le_right (p.R_pos n).le (one_le_pow₀ (p.one_le_B n))) b.upper

namespace Recipe

lemma eventually (p : Plan) (hc : 1 ≤ c) (D : ℝ) :
    ∃ w C, D ≤ C ∧ ∀ᶠ n in atTop, Recipe p n w c C := by
  let w := 2*c+2
  have hw : 0 < w := by unfold w; positivity
  obtain ⟨C,hC,h⟩ := Grid.exists_space p.u (p.r + 2) c w (max D (3*p.K+1))
  rw [max_le_iff] at hC
  refine ⟨w,C,hC.1,?_⟩
  have hC8 : 8 ≤ C := by linarith only [hC.2,p.K_ge]
  have hC0 : 0 < C := by linarith only [hC8]
  have h1 : ∀ᶠ n in atTop, c * (√(p.X n) * p.X n) ≤ p.X n ^ p.K := by
    monomial_speed p.scale [p.K_ge]
  have h2 : ∀ᶠ n in atTop, 2 * (p.X n ^ p.K)^3 ≤ p.X n ^ C := by
    monomial_speed p.scale [hC.2]
  have h3 : ∀ᶠ n in atTop,
      ((p.r + 2 : ℝ) * (2*w*p.X n^p.K) * (C*p.X n) * 2) * 2 *
        (1/(p.X n ^ p.K)^3) ≤ (1/2) / p.X n := by
    monomial_speed p.scale [p.K_ge]
  filter_upwards [bands p hC8,h1,h2,h3] with n b h1 h2 h3
  have := r_le_x b.1
  have := p.R_pos n
  refine ⟨hc, by unfold w; linarith only, h,b.1,b.2,?_,h2,h3.trans ?_⟩
  · refine le_trans ?_ h1
    gcongr
  · gcongr

lemma pow_hi (p : Plan) (n) : p.X n ^ 6 ≤ p.X n ^ p.K := by
  rw [← rpow_natCast]
  exact rpow_le_rpow_of_exponent_le (p.one_le_X n) (by push_cast; linarith only [p.K_ge])

lemma pow_ge_one' (p : Plan) (n) : 1 ≤ p.X n ^ p.K :=
  le_trans (one_le_pow₀ (p.one_le_X n)) (pow_hi p n)

lemma pow_pos' (p : Plan) (n) : 0 < p.X n ^ p.K :=
  zero_lt_one.trans_le (pow_ge_one' p n)

variable (h : Recipe p n w c C)
include h

lemma c0 : 0 < c := zero_lt_one.trans_le h.hc
lemma width : c ≤ w := by linarith only [h.half,h.c0]
lemma allowed : c ≤ C := h.width.trans h.space.width

def grid : Grid where
  w := w
  F := p.X n ^ p.K
  wpos := h.c0.trans_le h.width
  fpos := pow_pos' p n
  wide := one_le_mul_of_one_le_of_one_le (h.hc.trans h.width) (pow_ge_one' p n)

omit h in
lemma pow_cubed (p : Plan) (n) : p.X n ^ p.K ≤ (p.X n ^ p.K)^3 :=
  le_self_pow₀ (pow_ge_one' p n) (by decide)

def thin : Grid where
  w := breadth (p.R n)
  F := (p.X n ^ p.K)^3
  wpos := lt_of_lt_of_le (by have := p.R_pos n; positivity) (breadth_ge h.bn.rr)
  fpos := (pow_pos' p n).trans_le (pow_cubed p n)
  wide := by
    have hr := p.R_pos n
    rw [← div_le_iff₀ ((pow_pos' p n).trans_le (pow_cubed p n))]
    refine le_trans ?_ (breadth_ge h.bn.rr)
    exact le_trans (one_div_le_one_div_of_le hr
      ((r_le_x h.bn).trans ((le_self_pow₀ (p.one_le_X n) (by decide)).trans
        ((pow_hi p n).trans (pow_cubed p n))))) (le_add_of_nonneg_right (by positivity))

lemma mesh {g : Grid} (hl : p.X n ^ p.K ≤ g.F) (hu : g.F ≤ (p.X n ^ p.K)^3) :
    g.d ∈ Icc (1/(p.X n)^C) (1/(p.X n)^6) :=
  ⟨le_trans (one_div_le_one_div_of_le (mul_pos (by norm_num) g.fpos)
    ((mul_le_mul_of_nonneg_left hu (by norm_num)).trans h.fine)) g.d_lower,
   g.d_upper.trans (one_div_le_one_div_of_le (pow_pos (p.X_pos n) _) ((pow_hi p n).trans hl))⟩

def trash :=
  cuts (h.grid.stop (nearL p n) (m:=p.r)) (C * p.X n) ∪
  cuts (h.grid.stop (p.X n) (m:=2)) (C * p.X n)

lemma trash_card : h.trash.card ≤
    (p.r + 2 : ℝ) * (2*w*p.X n^p.K) * (C*p.X n) * 2 := by
  have hc := (mul_pos h.bn.c0 (p.X_pos n)).le
  rw [trash]
  refine le_trans (Nat.cast_le.mpr (Finset.card_union_le ..)) ?_
  rw [Nat.cast_add]
  refine (add_le_add (cuts_card _ hc) (cuts_card _ hc)).trans ?_
  simp only [Fintype.card_prod, Fintype.card_fin, Nat.cast_mul, Nat.cast_ofNat, ← add_mul]
  gcongr
  exact h.grid.n_upper

def keep := h.thin.keep (left (p.R n)) h.trash

lemma retained :
    1/p.R n ≤ ∑ i : h.keep, (h.thin.slot (left (p.R n)) i).dur := by
  have hl : breadth (p.R n) - h.keep.card * h.thin.d ≤ (1/2) / p.R n := by
    refine (h.thin.loss (left (p.R n)) h.trash).trans (le_trans ?_ h.loss)
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right h.trash_card (by norm_num))
      (div_pos zero_lt_one h.thin.fpos).le
  simp only [Grid.dur, Finset.sum_const, Finset.card_univ, Fintype.card_coe, nsmul_eq_mul]
  linarith only [hl,breadth_ge h.bn.rr]

def sourceRow : Comb (Fin p.N) where
  T := h.keep
  slot x := h.thin.slot (left (p.R n)) x.2
  wide _ := (div_pos zero_lt_one (p.R_pos n)).trans_le h.retained
  apart _ _ _ hn := h.thin.apart _ (fun he => hn (Subtype.ext he))
  d _ := 1
  lower _ := le_rfl

lemma source_ok : h.sourceRow.SourceOk (p.R n) (p.X n) C where
  range _ _ ht := in_span h.bn.rr (h.thin.box _ _ ht)
  fine x := by
    change (h.thin.slot (left (p.R n)) x.2.val).dur ∈ _
    rw [Grid.dur]
    exact h.mesh (pow_cubed p n) le_rfl
  wide _ := h.retained
  trivial _ := rfl

lemma avoid (x) (t) (ht : t ∈ h.trash) : t ∉ (h.sourceRow.slot x).box :=
  h.thin.keeps _ _ x.2 ht

open scoped Classical in
def allColors (F : Level) : Colors F (Fin 2) c where
  idx := F.G
  color _ := id
  inj _ := Function.injective_id
  dense := le_mul_of_one_le_left (by positivity) h.hc

variable (ψ : Fin p.u → ℝ → ℂ)

def nearRow := h.grid.sink (nearL p n) (fun _ : Fin p.r => false) ψ

def farRow := h.grid.sink (p.X n) (fun j : Fin 2 => decide (j = 0)) ψ

variable {ψ} (test : TestBounds c (p.R n) ψ)
include test

lemma near_ok : (h.nearRow ψ).SinkOk c (p.R n) (nearL p n) (p.X n) C :=
  h.grid.sink_ok _ _ h.bn h.c0.le h.width h.space (le_add_of_nonneg_right (by norm_num))
    (h.mesh le_rfl (pow_cubed p n)) h.lip test

lemma far_ok : (h.farRow ψ).SinkOk c (p.R n) (p.X n) (p.X n) C :=
  h.grid.sink_ok _ _ h.bf h.c0.le h.width h.space (by norm_num)
    (h.mesh le_rfl (pow_cubed p n)) h.lip test

def layout (pal : Palette p n c) : Layout pal C where
  Y := h.sourceRow.Vert pal.src
  Zn := (h.nearRow ψ).Vert pal.snk
  Zf := (h.farRow ψ).Vert (h.allColors pal.F)
  s := h.sourceRow.sides pal.src
  nside := (h.nearRow ψ).sides pal.snk
  fside := (h.farRow ψ).sides (h.allColors pal.F)
  gn := Comb.geom _ _ h.bn h.allowed h.source_ok (h.near_ok test)
    (fun x t ht => h.avoid x t (Finset.mem_union_left _ ht))
  gf := Comb.geom _ _ h.bf h.allowed h.source_ok (h.far_ok test)
    (fun x t ht => h.avoid x t (Finset.mem_union_right _ ht))
  src := h.sourceRow.colored _
  snk := (h.nearRow ψ).colored _
  tiled := (h.farRow ψ).tiled _ _

end Recipe

/-- Layout suitable to implement responses from tests. -/
structure Fits (ψ : Fin p.u → ℝ → ℂ) {pal : Palette p n c} (P : Layout pal C) : Prop where
  covers : P.fside.Covers 0 (p.X n) c
  mesh (z : P.Zf) : (P.fside.cell (0,z)).dur ≤ 1/(p.X n)^p.K
  thick (i) (z : P.Zf) :
    ‖ψ i ((P.fside.cell (0,z)).mid - log (p.X n))‖ ≤ P.fside.ρ (0,z) * C

lemma Recipe.fits (h : Recipe p n w c C) {ψ : Fin p.u → ℝ → ℂ}
    (test : TestBounds c (p.R n) ψ) (pal : Palette p n c) :
    Fits ψ (h.layout test pal) where
  covers g t ht := by
    obtain ⟨i,hi⟩ := h.grid.stop_cover (p.X n) (m:=2) h.half ht
    exact ⟨(i,g),rfl,hi⟩
  mesh z := le_trans (h.grid.dur (h.grid.base (p.X n) (0:Fin 2)) z.1).le h.grid.d_upper
  thick i z :=
    (le_thick ψ i _).trans ((h.farRow ψ).recover (h.allColors pal.F) (0,z)
      ((h.far_ok test).moment 0))

theorem layouts (p : Plan) (hc : 1 ≤ c) (D : ℝ) :
    ∃ C, D ≤ C ∧ ∀ᶠ n in atTop, ∀ pal : Palette p n c,
      ∀ ψ, TestBounds c (p.R n) ψ → ∃ P : Layout pal C, Fits ψ P := by
  obtain ⟨_,C,hd,h⟩ := Recipe.eventually p hc D
  refine ⟨C,hd,?_⟩
  filter_upwards [h] with n h using fun pal _ test => ⟨_,h.fits test pal⟩

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P7.Graph
