module

public import OAI.NumberTheory.BSD.C05.Energy.Grad.Comparison
import OAI.NumberTheory.BSD.C05.Energy.Grad.Lorentz
import OAI.NumberTheory.BSD.C05.Energy.Domain

/-!
# Lorentz on refinements

Instantiate the Lorentz argument to deduce the mixed inequality
for two probes with joint charges, perturbed in the second request
by a PD test. The arena states are usable refinements; each has the
corresponding uncharged bound, from the graded comparison.
-/

noncomputable section
set_option autoImplicit false
open OAI.NumberTheory.HeckeWeil.AR OAI.NumberTheory.ShaFiniteness Filter Topology

namespace OAI.NumberTheory.BSD.Paints.MatrixDegree.StairAim
open Request GradingLorentz

variable {P : Paint} {L : Type*} [RankLat L] {D : MatrixDegree P L}

/-! ## Positivity of probe triple -/

def param (P : Paint) (i : P.I) : Parameter :=
  ⟨P.k i, P.k_pos i, P.k_le i⟩

lemma probe_dot {i : P.I} (x y : P.axis i → ℝ)
    {Z : P.Swatch} (hz : P.probe i y ≤ Z)
    {p : Trio ℝ} (hp : InCone p) :
    0 ≤ dot (param P i) p ⟨P.probe i x, Z, P.mix i x y⟩ := by
  apply P.nonneg_iff_probe.mpr
  intro j z
  rw [Paint.dot_comm]
  let m := P.probe j z
  have hm : 0 ≤ m := P.probe_nonneg _ _
  have hx := P.dot_nonneg (P.probe_nonneg i x) hm
  have hc : InCone ⟨P.probe i x ⬝ₘ m, Z ⬝ₘ m, P.mix i x y ⬝ₘ m⟩ :=
    ⟨hx,P.dot_nonneg ((P.probe_nonneg _ _).trans hz) hm,(P.mix_dot_sq_le hm i x y).trans
      (mul_le_mul_of_nonneg_left (P.dot_mono_left hz hm) hx)⟩
  simp only [dot, Paint.dot_sub_left, Paint.dot_add_left, Paint.dot_smul_left]
  exact GradingLorentz.dot_nonneg (param P i) hp hc

def strong (q : Request P L) : Prop :=
  0 ≤ q ∧ P.PD q.1

lemma strong_dot {i : P.I} (x y : P.axis i → ℝ)
    {Z R : P.Swatch} (hz : P.probe i y ≤ Z) (hr : P.PD R)
    (p : Trio ℝ) (hp : Direction p) :
    strong (dot (param P i) p
      (⟨bare (P.probe i x), bare (Z+R), bare (P.mix i x y)⟩ : Trio (Request P L))) := by
  have h := (hr.smul hp.a).nonneg_add (probe_dot x y hz hp.inCone)
  simp only [dot, sub_add_eq_add_sub, add_right_comm (p.a • Z) _ (p.a • R),
    ← smul_add] at h
  exact ⟨⟨h.nonneg, by simp [dot]⟩,h⟩

/-! ## Energy increment -/

lemma atom_gain {q : Request P L} (h : D.OK q) {x : F L} (hx : D.Simple x)
    {t : ℝ} (ht : 0 ≤ t) :
    D.energy q + t * D.eval q x + t^2 * size x ^ 2 / 2 ≤
      D.energy (q + t • atom x 1) := by
  rw [smul_atom, mul_one]
  have hq := add_nonneg h.nonneg (atom_nonneg x ht)
  have eq : D.channel (q + atom x t) = (D.channel q).tilt (dil t x) := by
    refine Degree.ext _ _ (fun _ => Iff.rfl) fun u hu => ?_
    change D.reg u at hu
    rw [D.d_channel hq hu, (D.channel q).d_tilt hu, D.d_channel h.nonneg hu,
      Prod.fst_add, atom_fst, add_zero, add_toll, atom_toll, pair_comm _ (dil t x),
      pair_dil_left ht, add_assoc]
  have hs := (D.simple_channel (q := q)).mpr hx
  have k := Degree.energy_le_tilt _ h.finite (hs.dil t).regular
  rw [Degree.spread_dil _ _ ht, size_dil ht, mul_pow, ← eq,
    D.spread_channel h.nonneg hx.regular] at k
  exact k

lemma energy_right {q z : Request P L} (hq : D.OK q) (hz : D.OK z) :
    Tendsto (fun t : ℝ => D.energy (q+t • z)) (𝓝[>] 0) (𝓝 (D.energy q)) := by
  have ht : Tendsto (fun t : ℝ => t) (𝓝[>] 0) (𝓝 0) := tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
  rw [tendsto_order]
  constructor
  · intro b hb
    obtain ⟨x,hx,hb'⟩ := D.exists_obj_gt hq.nonneg hb
    have h : Tendsto (fun t : ℝ => D.obj (q+t • z) x) (𝓝[>] 0) (𝓝 (D.obj q x)) := by
      simp only [obj_add, eval_smul]
      simpa using (ht.mul_const (D.eval z x)).const_add (D.obj q x)
    filter_upwards [self_mem_nhdsWithin, h.eventually_const_lt hb'] with t (ht : 0 < t) hb
    exact hb.trans_le ((hq.add (hz.smul ht.le)).obj_le hx.regular)
  · intro b hb
    have h : Tendsto (fun t => (1-t) * D.energy q + t * D.energy (q+z))
        (𝓝[>] (0:ℝ)) (𝓝 (D.energy q)) := by
      simpa using ((ht.const_sub 1).mul_const (D.energy q)).add (ht.mul_const (D.energy (q+z)))
    filter_upwards [Ioc_mem_nhdsGT zero_lt_one, h.eventually_lt_const hb] with t ht hb
    exact (hq.energy_segment (hq.add hz) ht.1.le ht.2).trans_lt hb

def payForm (D : MatrixDegree P L) : Form (Request P L) :=
  LinearMap.mk₂ ℝ (D.pay 0)
    (fun _ _ _ => D.pay_add_left ..)
    (fun _ _ _ => D.pay_smul_left ..)
    (fun _ _ _ => D.pay_add_right ..)
    (fun _ _ _ => D.pay_smul_right ..)

/-! ## Refinement states -/

variable {J : Type} [Fintype J] {extra : P.Extra J}
variable {e e' : P.Euler} {g : Grading L} {hg : D.GradingRegular g}
variable (w : D.StairAim hg e extra e')

structure State (w : D.StairAim hg e extra e') where
  h : Grading L
  r : g.Refinement h
  reg : D.GradingRegular h
  usable : (D.graded reg).Usable

def base : State w := ⟨g,.refl g,hg,w.usable⟩

namespace State

variable {w} (s : State w)

def move : Request P g.Gr →ₗ[ℝ] Request P s.h.Gr := Request.map s.r.gradeF

def S (q : Request P g.Gr) : ℝ := (D.graded s.reg).energy (s.move q)

def C : Form (Request P g.Gr) :=
  (piCov (D.cell s.reg)).compl₁₂ s.move s.move

lemma C_apply (q z) :
    s.C q z = piCov (D.cell s.reg) (s.move q) (s.move z) := rfl

lemma base_energy (q) : (base w).S q = (D.graded hg).energy q := by
  change (D.graded hg).energy (Request.map (Grading.Refinement.refl g).gradeF q) = _
  rw [show (Grading.Refinement.refl g).gradeF = id from
    funext (Grading.Refinement.gradeF_refl), map_id_apply]

lemma aim : D.StairAim s.reg e extra e' := w.refine s.r s.usable

lemma ok {q} (hq : 0 ≤ q) : (D.graded s.reg).OK (s.move q) :=
  s.aim.finite.ok (Request.map_nonneg _ hq)

lemma window {y} (hy : strong y) {ε : ℝ} (he : 0 < ε) :
    ∃ v : State w, (∀ x, 0 ≤ (v.C - s.C) x x) ∧
      s.S y = v.S y ∧ centered v.S v.C y ≤ ε ∧
      ∀ x, strong x → ∀ t : ℝ, 0 ≤ t →
        t * (v.C - s.C) x y - t^2 * (v.C - s.C) y y / 2 ≤ centered s.S s.C x := by
  obtain ⟨h,k,r,z,-,-,p⟩ := D.window_refine s.reg s.aim.closed (s.ok hy.1) hy.2 he
  let v : State w := ⟨h,s.r.trans r,k,p.usable⟩
  have comp (x) : v.move x = Request.map r.gradeF (s.move x) := by
    rw [move, move, map_map_apply]
    exact congrArg (fun φ => Request.map φ x) (funext (s.r.gradeF_trans r))
  refine ⟨v,?_⟩
  simp only [LinearMap.sub_apply, centered, C_apply, S, comp]
  exact ⟨fun x => sub_nonneg.mpr (D.piCov_le_refine r _ _ _),
    p.energy.symm, p.residual_lt.le, fun _ hx _ ht => p.residual_test (s.ok hx.1) ht⟩

lemma continuous_ray {q z} (hq : 0 ≤ q) (hz : 0 ≤ z) :
    Tendsto (fun t : ℝ => s.S (q + t • z)) (𝓝[>] 0) (𝓝 (s.S q)) := by
  simp only [S, map_add, map_smul]
  exact energy_right (s.ok hq) (s.ok hz)

lemma increment {q} (hq : 0 ≤ q) {x} (hx : (D.graded hg).Simple x)
    {t : ℝ} (ht : 0 ≤ t) :
    let m : Request P g.Gr := atom x 1
    let B := payForm (D.graded hg)
    s.S q + t * B q m + t^2 * B m m / 2 ≤ s.S (q + t • m) := by
  change s.S q + t * (D.graded hg).pay 0 q (atom x 1) +
    t^2 * (D.graded hg).pay 0 (atom x 1) (atom x 1) / 2 ≤ _
  simp only [pay_atom_right, eval_atom, pair_self, one_mul, S, move,
    map_add, map_smul, map_atom]
  refine le_trans ?_ (atom_gain (s.ok hq) (D.simple_refine s.r s.reg hx) ht)
  rw [s.r.size_gradeF]
  exact add_le_add (add_le_add le_rfl (mul_le_mul_of_nonneg_left
    ((D.gradeMap_refine s.r hg s.reg).eval_le hq hx) ht)) le_rfl

end State

/-! ## Lorentz arena -/

def arena : Arena (Request P g.Gr) (State w) where
  Strong := strong
  C := State.C
  S := State.S
  symm _ _ _ := by simp only [State.C_apply]; exact piCov_comm ..
  psd _ _ := by rw [State.C_apply]; exact piCov_nonneg ..
  window s := s.window
  P := payForm (D.graded hg)
  pay_symm := (D.graded hg).pay_zeroEuler_comm
  Atom m := ∃ x, (D.graded hg).Simple x ∧ m = atom x 1
  add_atom hq hm _ hr := by
    obtain ⟨x,_,rfl⟩ := hm
    refine ⟨add_nonneg hq.1 (Request.smul_nonneg hr (atom_nonneg x zero_le_one)), ?_⟩
    simpa only [Prod.fst_add, Prod.smul_fst, atom_fst, smul_zero, add_zero] using hq.2
  increment s _ _ hq hm _ hr := by
    obtain ⟨x,hx,rfl⟩ := hm
    exact s.increment hq.1 hx hr
  right_atom s _ _ hq hm := by
    obtain ⟨x,_,rfl⟩ := hm
    exact s.continuous_ray hq.1 (atom_nonneg x zero_le_one)

/-- Invariant in this arena, writing the target as a constant plus
a Lorentz contraction of pay. -/
def Inv (i : P.I) (E : ℝ) (c : Trio (Request P g.Gr)) : Prop :=
  (arena w).Bound (param P i) c
    (E + val (param P i) (payForm (D.graded hg)) c)

variable {i : P.I} {E : ℝ} {q r m : Request P g.Gr}

lemma finish (h : Inv w i E ⟨q,r,m⟩) (hq : 0 ≤ q) (hr : 0 ≤ r) :
    (D.graded hg).energy q +
      (E + ((D.graded hg).pay 0 q r - P.k i * (D.graded hg).tax m)) ≤
      (D.graded hg).energy (q+r) := by
  rw [← State.base_energy (w := w), ← State.base_energy (w := w) (q+r)]
  exact Arena.Bound.finish h (base w) ((base w).continuous_ray hq hr)

variable {X Y M : P.Swatch}

lemma charge {ι : Type*} [Fintype ι] {U : ι → g.Gr} (hU : ∀ j, (D.graded hg).reg (U j))
    {a b c : ι → ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : ∀ j, c j ^ 2 ≤ a j * b j)
    (h : Inv w i E ⟨bare X, bare Y, bare M⟩) :
    Inv w i E ⟨bid X U a, bid Y U b, bid M U c⟩ := by
  let d : Trio (Request P g.Gr) := ⟨bare X,bare Y,bare M⟩
  let p j : Trio ℝ := ⟨a j,b j,c j⟩
  let f j : Request P g.Gr := atom (indic (U j)) 1
  have hf j : (arena w).Atom (f j) :=
    ⟨indic (U j), (D.graded hg).simple_indic (hU j), rfl⟩
  have hp j : InCone (p j) := ⟨ha j,hb j,hc j⟩
  have e : plusMany d Finset.univ p f = ⟨bid X U a, bid Y U b, bid M U c⟩ := by
    simp only [d,p,f,plusMany,smul_atom,mul_one,bid,ask_eq]
  rw [← e]
  exact Arena.Bound.addMany (K := param P i) (R := arena w) (c := d) (e := E) h
    (fun j _ => hp j) (fun j _ => hf j)

lemma start (x : P.axis i → ℝ) {y : P.axis i → ℝ} {Z R : P.Swatch}
    (hy : Second P i y Z) (hp : P.PD R) :
    let X := P.probe i x
    let Y := Z+R
    let M := P.mix i x y
    Inv w i (e' X Z + e X R) ⟨bare X, bare Y, bare M⟩ := by
  intro X Y M
  have hv : val (param P i) (payForm (D.graded hg)) ⟨bare X, bare Y, bare M⟩ = 0 := by
    change (D.graded hg).pay 0 _ _ - P.k i * (D.graded hg).pay 0 _ _ = 0
    simp
  rw [Inv,hv,add_zero]
  refine (arena w).bound_of_flat _ _ _ (strong_dot x y hy.le hp) ?_
  intro s
  change _ - (s.C (bare X) (bare Y) - P.k i * s.C (bare M) (bare M)) ≤
    centered s.S s.C (bare X + bare Y)
  simp only [centered,State.S,State.C_apply,State.move,map_add (Request.map _),map_bare]
  exact s.aim.flat x hy hp

/-! ## Perturbed inequality -/

variable {ι : Type*} [Fintype ι] {U : ι → g.Gr}
variable {a b c : ι → ℝ}

include w

lemma petal (hU : ∀ j, (D.graded hg).reg (U j))
    (x : P.axis i → ℝ) {y : P.axis i → ℝ} {Z R : P.Swatch}
    (hy : Second P i y Z)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : ∀ j, c j ^ 2 ≤ a j * b j)
    (hp : P.PD R) :
    let G := D.graded hg
    let q := bid (P.probe i x) U a
    let r := bid Z U b
    let m := bid (P.mix i x y) U c
    G.energy q + ((G.pay e' q r - P.k i * G.tax m) + G.pay e q (bare R))
      ≤ G.energy (q + (r + bare R)) := by
  have h := charge w hU ha hb hc (start w x hy hp)
  rw [← bid_add_bare Z R] at h
  intro G q r m
  apply le_trans _ (finish w h (bid_nonneg U (P.probe_nonneg i x) ha)
    (add_nonneg (bid_nonneg U hy.nonneg hb) (bare_nonneg hp.nonneg)))
  apply add_le_add le_rfl
  change _ ≤ _ + (G.pay 0 q (r + bare R) - P.k i * G.tax m)
  rw [G.pay_euler e', G.pay_euler e, G.pay_add_right]
  simp only [q,r,bid_fst,bare_fst]
  exact le_of_eq (by ring)

/-- Probe-vs-probe mixed inequality, with perturbation and scale. -/
public theorem nudge (hU : ∀ j, (D.graded hg).reg (U j))
    (x : P.axis i → ℝ) {y : P.axis i → ℝ} {Z : P.Swatch} (hy : Second P i y Z)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : ∀ j, c j ^ 2 ≤ a j * b j)
    {δ t : ℝ} (hd : 0 < δ) (ht : 0 < t) :
    let G := D.graded hg
    let q := bid (P.probe i x) U a
    let r := bid Z U b
    let m := bid (P.mix i x y) U c
    G.energy q + t * ((G.pay e' q r - P.k i * G.tax m) + δ * G.pay e q (bare 1))
      ≤ G.energy (q + t • (r + δ • bare 1)) := by
  have hb' : 0 ≤ t • b := fun j => mul_nonneg ht.le (hb j)
  have hc' (j) : (√t • c) j ^ 2 ≤ a j * (t • b) j := by
    simp only [Pi.smul_apply, smul_eq_mul, mul_pow, Real.sq_sqrt ht.le, mul_left_comm (a j) t]
    exact mul_le_mul_of_nonneg_left (hc j) ht.le
  have h := petal w hU x (hy.smul ht.le) ha hb' hc' ((P.pd_one.smul hd).smul ht)
  dsimp only at h ⊢
  rw [Paint.mix_smul_right, bid_smul, bid_smul, bare_smul, bare_smul, ← smul_add,
    pay_smul_right, tax_smul, Real.sq_sqrt ht.le, pay_smul_right, pay_smul_right] at h
  apply le_of_eq_of_le _ h
  ring

/-! ## Removing perturbation -/

lemma paid (hU : ∀ j, (D.graded hg).reg (U j))
    (x : P.axis i → ℝ) {y : P.axis i → ℝ} {Z : P.Swatch} (hy : Second P i y Z)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : ∀ j, c j ^ 2 ≤ a j * b j) :
    let G := D.graded hg
    let q := bid (P.probe i x) U a
    let r := bid Z U b
    let m := bid (P.mix i x y) U c
    G.Paid q r (G.pay e' q r - P.k i * G.tax m) := by
  intro G q r m
  exact paid_of_perturb w.closed w.finite (bid_nonneg U (P.probe_nonneg i x) ha)
    (bid_nonneg U hy.nonneg hb) (G.pay e q (bare 1))
    fun _ hd _ ht => nudge w hU x hy ha hb hc hd ht

public theorem ei : (D.graded hg).EI e' := by
  apply ei_of_paid w.finite w.symm'
  · intro ι _ U hU i x j y ne a ha
    have hy : Second P i 0 (P.probe j y) := .inr ⟨rfl,j,Ne.symm ne,y,rfl⟩
    simpa using paid w hU x hy ha le_rfl (c := 0) (by simp)
  · intro ι _ U hU i x y a b c ha hb hc
    exact paid w hU x (.inl rfl) ha hb hc

omit w in
/-- Chain criterion. -/
public theorem criterion
    (hs : D.Stairs e extra) (hc : D.Closed) (hf : D.Finite) (he : ∀ X Y, e X Y = e Y X) :
    D.EI e ∧ ∀ (g : Grading L) (hg : D.GradingRegular g), (D.graded hg).Usable →
      ∀ e' : P.Euler, D.Covered e extra g e' → (∀ X Y, e' X Y = e' Y X) → (D.graded hg).EI e' := by
  constructor
  · apply D.fullEmbedding_single.ei_iff.mp
    exact ei ⟨hs,hc,hf,D.fullEmbedding_single.usable_iff.mpr hf.usable,
      D.covered_self extra _ e, he,he⟩
  · exact fun _ _ hu _ hcv he' => ei ⟨hs,hc,hf,hu,hcv,he,he'⟩

end OAI.NumberTheory.BSD.Paints.MatrixDegree.StairAim
