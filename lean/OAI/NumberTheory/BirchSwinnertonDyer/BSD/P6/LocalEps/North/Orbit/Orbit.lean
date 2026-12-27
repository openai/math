module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.LocalEps.North.Band
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.LocalEps.Ray
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.LocalEps.Resonance
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.LocalEps.Coord.ToneCompare

/-!
# Tate-shift determinant comparison along a column

`Orbit.bandLaw` compares determinants at the two ends of a weight column.
The same disk unit enters both formulas, evaluated at `0` at the bottom
and at `w` at the top. This retains the unit factors needed for interpolation
in both regular weight ranges.
-/

noncomputable section

/-! Floating tab ratios: specialize one PID comparison at two fibers. -/

namespace OAI.NumberTheory.BirchSwinnertonDyer

namespace BSD.P6.LocalEps.North.Orbit

open Module Pay

variable {R : Type} [CommRing R] {A B C : Trio R}
  {I J : Tracks} {X : Candle I A} {Y : Candle J B}
  {ι : Type} [Fintype ι] {u : ι → A.H1} {v : ι → B.H1}

/-- Comparing fractions from two tabs with the given factor. -/
def Floats (s : X.Tab u) (t : Y.Tab v) (k : R) (w : Rˣ) : Prop :=
  s.num * k * t.den * w = t.num * s.den

private lemma indep (e : C.Pass B) (v : ι → C.H1) (t : Y.Tab (e.h1 ∘ v)) :
    Function.Injective (band R v) := by
  intro x z h
  apply Music.Invoice.indep t
  let f := (e.h1.trans Y.pass.h1.symm).toLinearMap
  change band R (fun i => f (v i)) x = band R (fun i => f (v i)) z
  rw [← map_band v f _ (fun _ => rfl), ← map_band v f _ (fun _ => rfl), h]

lemma floats [IsDomain R] [IsPrincipalIdealRing R] (e : C.Pass B)
    (f : Trio.Hom A C) (r : ι → R) {j k} (ho : Trio.Owes f j)
    (hj : j = (∏ i, r i) * k)
    {v : ι → C.H1} (hd : ∀ i, f.h1 (u i) = r i • v i)
    (s : X.Tab u) (t : Y.Tab (e.h1 ∘ v)) :
    ∃ w, Floats s t k w := by
  have hk : k ≠ 0 := by
    obtain ⟨_,_,_,_,_,hp⟩ := ho
    exact (mul_ne_zero_iff.mp (hj ▸ hp.ne)).2
  have hn := t.num_pays.congr (restEquiv v _ e.h1 (fun _ => rfl)).symm
  have hm := t.den_pays.congr e.h2.symm
  have h := ho.divided u v r hd hj (indep e v t) hn.short s.den_pays.short hm.short
  rw [hn.cost_eq, hm.cost_eq, s.num_pays.cost_eq, s.den_pays.cost_eq] at h
  apply associated_of_bill
    (mul_ne_zero (mul_ne_zero s.num_pays.ne hk) hm.ne)
    (mul_ne_zero hn.ne s.den_pays.ne)
  rw [bill_mul (mul_ne_zero s.num_pays.ne hk) hm.ne, bill_mul s.num_pays.ne hk,
    bill_mul hn.ne s.den_pays.ne]
  linear_combination (norm := abel) -h

namespace Floats

variable {s : X.Tab u} {t : Y.Tab v} {k : R} {w : Rˣ}
  {K : Type} [NormedField K] {σ : R →+* K} {A' B' : Trio K}
  {a : Trio.Map σ A A'} {b : Trio.Map σ B B'}
  {X' : Candle I A'} {Y' : Candle J B'}
  (hw : Floats s t k w)
  (i : X.Map X' a) (j : Y.Map Y' b)
  (ha : A'.Pure) (hb : B'.Pure)
  (x : Basis ι K A'.H1) (y : Basis ι K B'.H1)

include hw i j ha hb

lemma score [DecidableEq ι] :
    Y'.rawCost y * y.det (b.h1 ∘ v) =
      X'.rawCost x * x.det (a.h1 ∘ u) * σ w * σ k := by
  obtain ⟨hs,hs'⟩ := s.ratio i ha x
  obtain ⟨ht,ht'⟩ := t.ratio j hb y
  have h := congrArg σ hw
  simp only [map_mul, hs', ht'] at h
  apply mul_left_cancel₀ (mul_ne_zero hs ht)
  linear_combination -h

lemma land (hx : ∀ i, a.h1 (u i) = x i) (hy : ∀ i, b.h1 (v i) = y i) :
    Y'.rawCost y = X'.rawCost x * σ w * σ k := by
  classical
  have h := hw.score i j ha hb x y
  rw [show a.h1 ∘ u = x from funext hx, show b.h1 ∘ v = y from funext hy,
    x.det_self, y.det_self, mul_one, mul_one] at h
  exact h

lemma fly [DecidableEq ι] (hσ : Function.Injective σ)
    (f : A'.H1 →ₗ[K] B'.H1) (r : ι → R)
    (hd : ∀ i, f (a.h1 (u i)) = σ (r i) • b.h1 (v i)) :
    Y'.rawCost y * y.det (f ∘ x) =
      X'.rawCost x * σ w * σ ((∏ i, r i)*k) := by
  have hx : x.det (a.h1 ∘ u) ≠ 0 := by
    intro hz
    apply s.num_pays.ne
    apply hσ
    rw [(s.ratio i ha x).2, hz, mul_zero, zero_mul, map_zero]
  apply mul_right_cancel₀ hx
  have e : y.det (f ∘ x) * x.det (a.h1 ∘ u) = y.det (f ∘ a.h1 ∘ u) :=
    congrArg (fun g => g (a.h1 ∘ u)) (AlternatingMap.eq_smul_basis_det x
      (y.det.compLinearMap f)).symm
  rw [mul_assoc, e, show f ∘ a.h1 ∘ u = (fun i => σ (r i) • (b.h1 ∘ v) i) from funext hd,
    y.det.map_smul_univ, smul_eq_mul, mul_left_comm, hw.score i j ha hb x y, map_mul, map_prod]
  ring

end Floats

variable {K : Type} [NormedField K] {σ : R →+* K} {A' : Trio K}
  {a : Trio.Map σ A A'} {X' : Candle I A'} (i : X.Map X' a)
  [IsDomain R]

include i

lemma lift [IsPrincipalIdealRing R] (hσ : Function.Surjective σ) (ha : A'.Pure) :
    Function.Surjective a.h1 := by
  intro x
  obtain ⟨y,hy⟩ := i.sp.h1_surjective hσ (X'.pure ha) (X'.pass.h1.symm x)
  exact ⟨X.pass.h1 y, by rw [i.push, hy, LinearEquiv.apply_symm_apply]⟩

lemma divide {r} (hσ : Cut r σ) (x : A.H1) (hx : a.h1 x = 0) :
    ∃ y, x = r • y := by
  obtain ⟨y,hy⟩ := i.sp.h1_divides hσ (X.pass.h1.symm x) (by rw [i.pull,hx,map_zero])
  exact ⟨X.pass.h1 y, by rw [← map_smul, hy, LinearEquiv.apply_symm_apply]⟩

end BSD.P6.LocalEps.North.Orbit

/-! Horizontal: two units along the rows. -/

namespace BSD.P6.LocalEps.North.Orbit

open Common Common.Hodge Module
open scoped BSD.ModuleTop TensorProduct

variable {p : Nat.Primes}

structure Column (D : Lens p) (W : Hue p) (t : ℕ) where
  I : Tracks
  col : Candle I (W.c.cube ((p : D.R)^t) D.X)
  bot : Candle I (W.c.cube ((p : ℚ_[p])^t) 0)
  top : Candle I (W.c.cube ((p : D.F)^t) D.w)
  low : W.c.Burn D.bot (by simp) D.bot_X col bot
  high : W.c.Burn D.top (by simp) D.top_X col top

structure Hits (D : Lens p) (W : Hue p) (e : W.Edge D.w)
    (t : ℕ) (l : ℚ_[p]) (r : D.F) extends Column D W t where
  upper (h : W.Bright D.w) : cost top (W.high h e _) = r
  lower (h : ClearAt W.V ((p : ℚ_[p])^t))
    (x : Basis (Fin 2) ℚ_[p] (W.c.cube ((p : ℚ_[p])^t) 0).H1)
    (hx : ∀ i, W.c.verse W.d _ i = x i) :
    cost bot x * ratio W ((p : ℚ_[p])^t) = l

lemma aim {T : Finset ℕ} (S : Stage p T)
    (W : Hue p) (hp : Positive W.V) (hc : W.c.Integral)
    (hb : W.Bright S.D.w) (e : W.Edge S.D.w) :
    ∃ (l : S.L.Rˣ) (r : S.H.Rˣ), ∀ t ht,
      Nonempty (Hits S.D W e t (S.L.spec t ht l) (S.H.spec t ht r)) := by
  obtain ⟨I,⟨joint⟩,_⟩ := W.c.candle hc S.a.isUnit S.small
  obtain ⟨lo,hlo⟩ := W.c.burn joint S.low S.low_a S.low_x
  obtain ⟨hi,hhi⟩ := W.c.burn joint S.high S.high_a S.high_x
  obtain ⟨l,hl⟩ := Coord.low_unit W.d S.L.punch hc hp S.L.a.isUnit lo
  have : Nontrivial S.H.R := ⟨⟨0,1, by intro h; have := congrArg norm h; simp at this⟩⟩
  obtain ⟨r,hr⟩ := W.c.high_unit hb.inj hb.bij e S.H.const rfl hi
  refine ⟨l,r,fun t ht => ?_⟩
  obtain ⟨col,hcol⟩ := W.c.burn joint (S.col t ht) (S.col_a t ht) (S.col_x t ht)
  obtain ⟨bot,hbot⟩ := W.c.burn joint (S.D.bot.comp (S.col t ht))
    ((congrArg S.D.bot (S.col_a t ht)).trans (show S.D.bot _ = (p : ℚ_[p])^t by simp))
    ((congrArg S.D.bot (S.col_x t ht)).trans S.D.bot_X)
  obtain ⟨top,htop⟩ := W.c.burn joint (S.D.top.comp (S.col t ht))
    ((congrArg S.D.top (S.col_a t ht)).trans (show S.D.top _ = (p : S.D.F)^t by simp))
    ((congrArg S.D.top (S.col_x t ht)).trans S.D.top_X)
  refine ⟨⟨⟨I,col,bot,top,
    W.c.burn_horn _ _ _ (fun _ => rfl) hcol hbot,
    W.c.burn_horn _ _ _ (fun _ => rfl) hcol htop⟩,?_,?_⟩⟩
  · intro h
    exact hr _ (S.H.spec_const t ht) (S.H.spec_a t ht) (S.H.spec_const t ht _) top
      (W.c.burn_horn _ _ _ (S.high_eq t ht) hhi htop) _ (W.proj_high h e _)
  · intro h x hx
    have hr := hl (K := base p) _ (S.L.spec_a t ht) h bot
      (W.c.burn_horn _ _ _ (S.low_eq t ht) hlo hbot) x hx
    rw [ratio, ← mul_div_assoc]
    exact (div_eq_iff h.regular.1).mpr (hr.trans (mul_comm ..))

/-! Vertical: across Tate twists with resonance. -/

variable (D : Lens p) (n : ℤ) (t : ℕ)

/-- Per column (same for both columns): the factor removed in
the resonant step. -/
def note : D.R :=
  if 2 ≤ n then 1 else D.X * algebraMap ℚ_[p] D.R (gammaLog p)⁻¹

def tail : D.R :=
  ∏ i : Fin 2 × Fin t, D.disc.remainder (wt n i.1 + i.2.val)

private lemma tail_one (k : ℤ) :
    D.bot (D.disc.remainder k) = if k = 0 then 1 else (k : ℚ_[p]) := by
  unfold ColumnDisc.remainder
  split
  · refine (map_divLog p D.bot.toAlgHom D.bot.cont D.Xsmall).trans ?_
    change divLog p (D.bot D.X) = _
    rw [D.bot_X, divLog_zero]
  · exact D.disc.bottom_shift _

lemma bot_tail : D.bot (tail D n t) = baseJets p n t := by
  rw [tail, baseJets, map_prod]
  exact Finset.prod_congr rfl fun _ _ => tail_one D _

lemma top_jets : D.top (jets p n t D.X) = jets p n t D.w := by
  have e : D.top (ell p D.X) = ell p (D.top D.X) :=
    map_ell p D.top.toAlgHom D.top.cont D.Xsmall
  simp only [jets, map_prod, map_add, e, D.top_X, map_intCast, map_natCast]

private lemma prod_step (hn : Reg n) (ht : 2 ≤ n+t) (i : Fin 2) :
    ∏ j : Fin t, D.disc.resonator (wt n i + j.val) = note D n := by
  unfold wt note ColumnDisc.resonator
  split_ifs with h
  · exact Finset.prod_eq_one fun j _ => _root_.ite_eq_right (by omega)
  have hn : n ≤ -2 := hn.resolve_left h
  let j : Fin t := ⟨(-(i.val+n)).toNat, by omega⟩
  have hj : (i.val : ℤ) + n + j.val = 0 := by dsimp [j]; omega
  rw [Finset.prod_eq_single_of_mem j (Finset.mem_univ _) (fun k _ h => _root_.ite_eq_right (by omega)), _root_.ite_eq_left hj]

lemma round (hn : Reg n) (ht : 2 ≤ n+t) :
    jets p n t D.X = (∏ _i : Fin 2, note D n) * tail D n t := by
  let k (i : Fin 2 × Fin t) := wt n i.1 + i.2.val
  have e : ∏ _i : Fin 2, note D n = ∏ i, D.disc.resonator (k i) := by
    rw [Fintype.prod_prod_type]
    exact Finset.prod_congr rfl fun i _ => (prod_step D n t hn ht i).symm
  rw [e, tail, jets, ← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun i _ => by
    refine Eq.trans ?_ (D.disc.decomposition (k i))
    simp [k]

variable (V : Hue p)

lemma ratio_shift : ratio (V.atT t) ((p : ℚ_[p])^t) = ratio V 1 := by
  have h := Tone.eval_twist V.V t
  have g := Tone.eval_twist (V.V.tateDual p) (-(t : ℤ))
  rw [zpow_natCast] at h
  rw [← euler_iso (Tone.dualTwist V.V t), zpow_neg,zpow_natCast] at g
  exact congrArg₂ (· / ·) (g.trans (by rw [inv_one])) h

lemma here (x) : V.c.etLift ℚ_[p] x = V.c.etHere x := by
  rw [Coord.etLift_apply]
  obtain ⟨z,hz⟩ := Trio.q1_surjective _ (V.c.etHere x)
  rw [← hz, Trio.Map.h1_q1]
  rfl

section Maps

variable {R : Type} [NormedCommRing R] [NormedAlgebra ℚ_[p] R]
  [IsUltrametricDist R] [CompleteSpace R]

abbrev Src (w : R) := (V.atT t).c.cube ((p : R)^t) w

abbrev tone (w : R) : Trio.Hom (Src t V w) (V.c.cube 1 w) :=
  V.c.tone t w

abbrev pass (w : R) (hw : ‖w‖ < 1) : (V.c.cube 1 w).Pass (V.live w hw) :=
  (V.c.et_map w hw).pass (V.c.et_map_quasi w hw)

variable (σ : D.R →A[ℚ_[p]] R) {w : R} (hw : ‖w‖ < 1) (eq : σ D.X = w)

abbrev lo : Trio.Map σ.toRingHom (Src t V D.X) (Src t V w) :=
  (V.atT t).c.cubeMap σ.toAlgHom σ.cont (by simp) eq

abbrev mid : Trio.Map σ.toRingHom (V.c.cube 1 D.X) (V.c.cube 1 w) :=
  V.c.cubeMap σ.toAlgHom σ.cont (map_one _) eq

abbrev hi := V.c.etMap σ.toAlgHom σ.cont D.Xsmall hw eq

omit [CompleteSpace R] in
lemma mid_tone (x) :
    (mid D V σ eq).h1 ((tone t V D.X).h1 x) =
    (tone t V w).h1 ((lo D t V σ eq).h1 x) := by
  have h := congrArg (fun f => f.h1 x) (V.c.cubeMap_tone t σ.toAlgHom σ.cont eq)
  rw [Trio.Map.comp_h1, Trio.Map.comp_h1] at h
  exact h

lemma hi_pass (x) :
    (hi D V σ hw eq).h1 ((pass V D.X D.Xsmall).h1 x) =
      (pass V w hw).h1 ((mid D V σ eq).h1 x) := by
  have h := congrArg (fun f => f.h1 x) (V.c.et_map_natural σ.toAlgHom σ.cont D.Xsmall hw eq)
  rw [Trio.Map.comp_h1, Trio.Map.comp_h1] at h
  exact h

end Maps

abbrev zero (V : Hue p) : (V.c.cube (1 : ℚ_[p]) 0).Pass (V.live 0 (by simp)) :=
  pass V _ _

abbrev down := lo D t V D.bot D.bot_X
abbrev root := mid D V D.bot D.bot_X
abbrev land := hi D V D.bot (by simp) D.bot_X

structure Play where
  dr : IsDR (base p) V.V
  int : V.c.Integral
  reg : Regular V.V 1
  pos : Positive (V.atT t).V
  x : V.Frame
  bk : V.BK n x
  rule : Reg n
  center : 2 ≤ n+t
  ne : jets p n t D.w ≠ 0

namespace Play

variable {D n t V} (P : Play D n t V)
include P

lemma clear : ClearAt (V.atT t).V ((p : ℚ_[p])^t) :=
  (Tone.twist_regular (K := base p) V.V t P.reg).1

lemma integral : (V.atT t).c.Integral :=
  P.int.twist t

lemma src : (Src t V (0 : ℚ_[p])).Pure :=
  (V.atT t).c.low_pure (K := base p) P.integral P.clear

lemma dst : (V.c.cube (1 : ℚ_[p]) 0).Pure :=
  V.c.low_pure (K := base p) P.int (clear_one P.reg)

lemma dstEt : (V.live (0 : ℚ_[p]) (by simp)).Pure :=
  P.dst.pass (zero V)

def baseFrame : Basis (Fin 2) ℚ_[p] (Src t V (0 : ℚ_[p])).H1 :=
  ((V.atT t).d.baseChange _).map
    (LinearEquiv.ofBijective _ ((V.atT t).c.low_bij (K := base p) P.integral P.pos P.clear))

lemma base_verse (i) :
    (V.atT t).c.verse (V.atT t).d ((p : ℚ_[p])^t) i = P.baseFrame i := by
  rw [baseFrame, Basis.map_apply, Basis.baseChange_apply]
  rfl

lemma base_exp (i) :
    P.baseFrame i = (V.c.twist t).exp _
      (1 ⊗ₜ DR.twist (base p) V.V t (V.d i)) := by
  rw [← P.base_verse, Coord.verse,
    show (V.atT t).d i = DR.twist (base p) V.V t (V.d i) from Basis.map_apply ..]

lemma base_tone (i) :
    (zero V).h1 ((tone t V _).h1 (P.baseFrame i)) =
      V.c.etHere (bkExp (base p) V.V (Tangent.mk (base p) V.V (V.d i))) := by
  rw [P.base_exp, ← here]
  exact (congrArg (zero V).h1 (V.c.tone_exp t 1 _)).trans (V.c.et_exp _ _)

lemma tone_neg (h : n ≤ -2) :
    (tone t V (0 : ℚ_[p])).h1 = 0 := by
  apply P.baseFrame.ext
  intro i
  rw [LinearMap.zero_apply]
  apply (zero V).h1.injective
  rw [P.base_tone, ← P.bk.nonpos i (by unfold wt; omega),
    (Tangent.mk_eq_zero ..).mpr (bkDual (base p) V.V (P.x i)).property, map_zero, map_zero, map_zero]

lemma divided (h : n ≤ -2) (i) (u) (v)
    (hu : (down D t V).h1 u = P.baseFrame i)
    (hd : (tone t V D.X).h1 u = D.X • v) :
    (root D V).h1 v = (gammaLog p)⁻¹ • (zero V).h1.symm (V.c.etHere (P.x i)) := by
  rw [P.base_exp, ← P.bk.nonpos i (by unfold wt; omega)] at hu
  rw [← here]
  obtain ⟨z,hz⟩ := V.c.tone_div t D.disc P.dr P.dst.zero (P.x i) u v hu hd
  apply sub_eq_zero.mp
  refine hz.symm.trans ?_
  change (tone t V (0 : ℚ_[p])).h1 z = 0
  rw [P.tone_neg h, LinearMap.zero_apply]

omit P in
lemma div (Y : Clasp D V) (x) (hx : (root D V).h1 x = 0) :
    ∃ v, x = D.X • v := by
  have hc : Cut D.X D.bot.toRingHom := ⟨D.disc.bot_surjective, D.disc.w_ne_zero, D.ker⟩
  let e := (pass V D.X D.Xsmall).h1
  have he : (land D V).h1 (e x) = 0 := by
    refine (hi_pass ..).trans ?_
    change (zero V).h1 ((root D V).h1 x) = _
    rw [hx, map_zero]
  obtain ⟨i⟩ := Y.low
  obtain ⟨v,hv⟩ := divide i hc _ he
  exact ⟨e.symm v, e.injective (by rw [map_smul, e.apply_symm_apply, hv])⟩

lemma cross (X : Column D (V.atT t) t) (Y : Clasp D V) (i) :
    ∃ u v,
      (down D t V).h1 u = P.baseFrame i ∧
      (land D V).h1 ((pass V D.X D.Xsmall).h1 v) = (P.x.map V.c.etHere) i ∧
      (tone t V D.X).h1 u = note D n • v := by
  obtain ⟨k⟩ := X.low
  obtain ⟨u,hu⟩ := lift k D.disc.bot_surjective P.src (P.baseFrame i)
  change (down D t V).h1 u = _ at hu
  have h : (root D V).h1 ((tone t V D.X).h1 u) =
      (tone t V _).h1 (P.baseFrame i) := by rw [← hu]; exact mid_tone ..
  rw [Basis.map_apply]
  suffices ∃ v,
      (zero V).h1 ((root D V).h1 v) = V.c.etHere (P.x i) ∧
      (tone t V D.X).h1 u = note D n • v by
    obtain ⟨v,hv,hd⟩ := this
    exact ⟨u,v,hu,(hi_pass ..).trans hv,hd⟩
  unfold note
  split
  · refine ⟨(tone t V D.X).h1 u, ?_, (one_smul _ _).symm⟩
    rw [h, P.base_tone, P.bk.pos i (by unfold wt; omega)]
  · have hn : n ≤ -2 := P.rule.resolve_left ‹_›
    rw [P.tone_neg hn, LinearMap.zero_apply] at h
    obtain ⟨v,hd⟩ := div Y _ h
    let a := algebraMap ℚ_[p] D.R
    refine ⟨a (gammaLog p) • v, ?_, ?_⟩
    · have e : D.bot.toRingHom (a (gammaLog p)) = gammaLog p :=
        D.bot.commutes _
      rw [LinearMap.map_smulₛₗ, e, P.divided hn i u v hu hd,
        smul_inv_smul₀ (gammaLog_ne p), LinearEquiv.apply_symm_apply]
    · rw [hd, smul_smul, mul_assoc, ← map_mul, inv_mul_cancel₀ (gammaLog_ne p), map_one, mul_one]

open Pay in
lemma owed : Trio.Owes (tone t V D.X) (jets p n t D.X) := by
  have hj : D.top (jets p n t D.X) ≠ 0 := by rw [top_jets]; exact P.ne
  have hj := ne_zero_of_map hj
  let q := shiftFees (p := p) t (wt n) D.X
  have hn (i) : q i ≠ 0 := Finset.prod_ne_zero_iff.mp hj i (Finset.mem_univ _)
  obtain ⟨C,g,s,h₀,h₂,⟨e⟩⟩ :=
    V.c.tone_arrow t D.X D.Xsmall P.dr P.bk.adapted (fun i j => hn (i,j))
  exact ⟨C,g,s,h₀,h₂,(pays_pi (fun i => Slice (q i)) (fun i => pays_slice (hn i))).congr e.symm⟩

end Play

abbrev beam : (Src t V D.w).H1 →ₗ[D.F] (V.live D.w D.small).H1 :=
  (pass V D.w D.small).h1.toLinearMap.comp (tone t V D.w).h1

lemma beam_spec (u v r) (hd : (tone t V D.X).h1 u = r • v) :
    beam D t V ((lo D t V D.top D.top_X).h1 u) =
      D.top (r : D.R) • (hi D V D.top D.small D.top_X).h1 ((pass V D.X D.Xsmall).h1 v) := by
  rw [beam, LinearMap.comp_apply, ← mid_tone, hd, LinearMap.map_smulₛₗ, map_smul, hi_pass]
  rfl

lemma beam_det (h : (V.atT t).Bright D.w) (e : (V.atT t).Edge D.w)
    (h' : V.Bright D.w) (z : V.Edge D.w) :
    (V.upper h' z D.small).det (beam D t V ∘ (V.atT t).high h e _) =
      z.det (fun i => V.c.toneVert t D.w le_rfl (e i)) := by
  rw [Hue.upper, Basis.det_map, Hue.high, Basis.det_map]
  refine congrArg _ (funext fun i => ?_)
  let x := (V.atT t).high h e ((p : D.F)^t)
  change V.c.proj 1 _ ((pass V D.w D.small).h1.symm
    ((pass V D.w D.small).h1 ((tone t V D.w).h1 (x i)))) = _
  rw [LinearEquiv.symm_apply_apply, tone, V.c.proj_tone]
  exact congrArg _ ((V.atT t).proj_high h e _ i)

variable {D n t V}

lemma concert (hn : Reg n) (ht : 2 ≤ n+t)
    (hp : Positive (V.atT t).V)
    (h : (V.atT t).Bright D.w) {e : (V.atT t).Edge D.w}
    {l r} (X : Hits D (V.atT t) e t l r) :
    Meet D n t V e l r := by
  intro dr int reg ne x bk h' z Y
  let P : Play D n t V := ⟨dr,int,reg,hp,x,bk,hn,ht,ne⟩
  choose u v hu hv hd using P.cross X.toColumn Y
  obtain ⟨i⟩ := X.low
  obtain ⟨j⟩ := Y.low
  obtain ⟨a⟩ := i.tab P.src P.baseFrame hu
  obtain ⟨b⟩ := j.tab (z := (pass V D.X D.Xsmall).h1 ∘ v) P.dstEt _ hv
  obtain ⟨w,hw⟩ := floats (pass V D.X D.Xsmall) _ _ P.owed (round D n t hn ht) hd a b
  refine ⟨w, ?_, ?_⟩
  · have hl := X.lower P.clear P.baseFrame P.base_verse
    have hb : cost Y.bot (x.map V.c.etHere) =
        cost X.bot P.baseFrame * D.bot w * D.bot (tail D n t) :=
      hw.land i j P.src P.dstEt P.baseFrame (x.map V.c.etHere) hu hv
    rw [ratio_shift] at hl
    rw [hb, bot_tail]
    rw [mul_right_comm _ _ (ratio V 1), mul_right_comm _ _ (ratio V 1), hl]
  · obtain ⟨i'⟩ := X.high
    obtain ⟨j'⟩ := Y.high
    have ha := (V.atT t).c.cube_pure' h.inj h.bij ((p : D.F)^t)
    have hb := (V.c.cube_pure' h'.inj h'.bij 1).pass (pass V D.w D.small)
    rw [← X.upper h, ← beam_det, ← top_jets, round D n t hn ht]
    exact hw.fly i' j' ha hb _ _ D.inj _ _ (fun i => beam_spec D t V _ _ _ (hd i))

public theorem bandLaw (p : Nat.Primes) : BandLaw p := by
  intro T S m hm W hp hc _ _ hb e
  obtain ⟨l,r,h⟩ := aim S W hp hc hb e
  refine ⟨l,r,?_⟩
  intro t ht _ n hn hnt V hV
  obtain ⟨X⟩ := h t ht
  subst W
  exact concert hn (hnt ▸ hm) hp hb X

end BSD.P6.LocalEps.North.Orbit

end OAI.NumberTheory.BirchSwinnertonDyer
