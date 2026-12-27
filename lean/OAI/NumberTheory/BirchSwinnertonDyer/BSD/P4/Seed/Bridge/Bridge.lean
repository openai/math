module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Height
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Seed.OnePrime

import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Seed.Engine.Engine
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Realization.Sound
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Realization.Trial
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bill
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Trial.Radius.Radius

import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Realization.Controlled
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Realization.EvalDisc

/-!
# Integral seeds via local interpolation and descent
-/

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Seed.Bridge

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Category Limits P2 P3.Vol SharedCat Log BSD.Bound Engine

variable (R : Realization) [R.World] (P : Primary) {β B : ℝ}

abbrev Y (r : Request β B) := r.arch R P.obj.ι

def reading (r : Request β B) (p : Nat.Primes) (n : ℕ) :
    Reading (j R.W (Y R P r)) ((R.eye p n).obj (Y R P r)) where
  injective := j_inj _ _
  finite := R.eye_finite _ _ _
  see := onEnd _ _
  V := r.V R P p n

theorem formula (r : Request β B) :
    (plastic R.W (Y R P r) R.W_dim).Formula (reading R P r) := by
  intro p n f
  rw [part_j]
  have : NeZero (p.val^n) := ⟨(pow_pos p.prop.pos n).ne'⟩
  exact congrArg ENNReal.toReal (R.erk_eval_denom (p.val^n) f)

omit [R.World] in
lemma rings :
    (fun r : Request β B => com R.W (R.paletteΛ (physical {r.x,r.y}))) =
      Request.live R := by
  funext r
  exact SetLike.ext fun _ => R.toΛ_mem_Λsupport

def stage (β B : ℝ) : Stage R.W R.sat.RAb (Y R P (β := β) (B := B)) Request.key where
  hd := R.W_dim
  controlled := R.W_isControlled
  complete := R.complete_plotΛ
  S r := R.paletteΛ (physical {r.x,r.y})
  closed _ := R.paletteΛ_closed _
  scalars _ _ := (R.Λsupport _).algebraMap_mem _
  clean := by rw [rings]; exact Request.nice_id R P.obj.ι
  flag r := r.flag R P.obj.ι
  Z r p n := (R.eye p n).obj (Y R P r)
  read := reading R P
  formula := formula R P

lemma stage_T :
    (stage R P β B).T = Request.live R :=
  rings R

def empty (hb : 0 ≤ β) : (stage R P β B).Local ∅ where
  x r _ := (r.flag R P.obj.ι).k
  tidy := by
    rw [stage_T]
    exact constSeq ((Request.nice_head R P.obj.ι).comp (Request.nice_inHead ..))
  flag r _ := r.flag_start R P.obj.ι hb
  exact _ _ _ h := h.elim

def one (hb : 0 ≤ β) {p} (k : Patch R P p β B) :
    (stage R P β B).Local {p} where
  x := k.map
  tidy := by rw [stage_T]; exact k.tidy
  flag r n := (r.flag_iff R _ hb _).mpr ⟨k.pre .., k.tail ..⟩
  exact := by
    rintro r n _ rfl m le
    exact k.proj r n m le

def pack (hb : 0 ≤ β) (s : (stage R P β B).Solution) : Pack R P β B where
  map := s.x
  supp r := by
    rw [← stage_T R P]
    exact s.tidy.over r
  idem r := by
    apply R.joint_eye atTwo
    intro n
    rw [Functor.map_comp]
    exact (s.exact r atTwo n).idem
  pre r := ((r.flag_iff R _ hb _).mp (s.flag r)).1
  tail r := ((r.flag_iff R _ hb _).mp (s.flag r)).2
  range r p n := (s.exact r p n).image
  uniform := s.tidy.good

open P5 Trial Real

lemma raw_error {C : Type*} [Category* C] [Preadditive C] (E : Obs C) (N : E.Test)
    {X : C} {V : E.Subobjects X} {f g : X ⟶ X} {ε δ : ℝ}
    (l : E.Error N f ⊤ V ε) (h : E.Error N g V ⊥ ε)
    (s : E.Sensor) (hs : s ∈ E.tests N) (b : E.unit s * ε ≤ δ) :
    (erk ((E.see s).map f ≫ (V s).proj)).toReal ≤ δ ∧
    (erk ((V s).arrow ≫ (E.see s).map g)).toReal ≤ δ := by
  have nn := mul_nonneg (E.unit_pos s).le l.nonneg
  constructor
  · rw [← erk_epi_comp (⊤ : Subobject _).arrow]
    exact (ENNReal.toReal_le_of_le_ofReal nn (l.le s hs)).trans b
  · have : Mono (⊥ : Subobject ((E.see s).obj X)).proj :=
      Subobject.kernel_eq_bot_iff.mp (by rw [← Subobject.pull_bot, Subobject.pull_proj_bot])
    rw [← erk_comp_mono _ (⊥ : Subobject _).proj, assoc]
    exact (ENNReal.toReal_le_of_le_ofReal nn (h.le s hs)).trans b

lemma cost {v : ℝ} (hv : 1 ≤ v) {p m} (a : Ask v p m) :
    Realization.eyeUnit p m * exp (-(2 * (3*v))) ≤ exp (-v) := by
  have hp : (0:ℝ) < p.val := Nat.cast_pos.mpr p.prop.pos
  have hl : log p.val ≤ exp v := (log_le_sub_one_of_pos hp).trans
    (by linarith [a.prime, Real.add_one_le_exp v])
  have hm : (m:ℝ) ≤ exp v + 1 :=
    (Nat.cast_le.mpr a.power).trans (Nat.ceil_lt_add_one (exp_pos _).le).le
  have hm' : ((max m 1 : ℕ) : ℝ) ≤ exp (v+v) := by
    rw [exp_add, Nat.cast_max, Nat.cast_one]
    have ht : 2 ≤ exp v := by linarith [Real.add_one_le_exp v]
    exact max_le (by nlinarith) (by nlinarith)
  have hun : Realization.eyeUnit p m ≤ exp (v+v+v) := by
    rw [exp_add]
    exact (mul_le_mul_of_nonneg_left hl (Nat.cast_nonneg _)).trans
      (mul_le_mul_of_nonneg_right hm' (exp_pos _).le)
  apply (mul_le_mul_of_nonneg_right hun (exp_pos _).le).trans
  rw [← exp_add, exp_le_exp]
  linarith

lemma fits (r : Request β B) {v} (hv : r.key ≤ v) :
    (R.kit P).Fits v r.bg r.a r.lo r.hi := by
  have e : ∀ {x}, ell x ≤ r.key → |x| ≤ exp v := fun {_} h =>
    (le_trans (by rw [exp_ell]; linarith) (exp_le_exp.mpr (h.trans hv)))
  have e' : ∀ {x}, ell x ≤ r.key → x ≤ exp v := fun {_} h =>
    (le_abs_self _).trans (e h)
  exact ⟨e' r.a_key, e' r.inv_key, e' r.size_key, e r.lo_key, e r.hi_key⟩

lemma tail_enlarge (r : Request β B) {β₀ : ℝ}
    (le : β₀ ≤ β)
    (f : Y R P r ⟶ Y R P r)
    (h : R.cropL r.x P.obj.ι (r.mass+β₀*r.a) r.hi r.lo r.hi ≫ f = 0) :
    r.tail R _ ≫ f = 0 := by
  have hc : r.mass + β₀ * r.a ≤ r.cut :=
    add_le_add le_rfl (mul_le_mul_of_nonneg_right le r.pos.le)
  unfold Request.tail
  rw [← R.cropL_comp (Set.inter_subset_left.trans (Set.Ico_subset_Ico hc le_rfl)),
      assoc, h, comp_zero]

lemma sample (rad : Radius .poly) (r : Request β B)
    {v β₀ : ℝ} (hk : r.key ≤ v) (hv : 1 ≤ v) (le : β₀ ≤ β)
    {w : ℕ} (h : (R.kit P).TrialAt (rad.fee (3*v)) (3*v) β₀ B w) :
    ∃ f : Y R P r ⟶ Y R P r, f.over (r.live R) ∧ rad.For (3*v) f ∧
      (r.flag R P.obj.ι).Holds f (w • 1) ∧
      ∀ p m, Ask v p m →
        let s := reading R P r p m
        (erk (s.see f ≫ s.V.proj)).toReal ≤ exp (-v) ∧
        (erk (s.V.arrow ≫ s.see (f - w • 𝟙 (Y R P r)))).toReal ≤ exp (-v) := by
  let r' := r.relax le (le_refl _)
  obtain ⟨f,g,t,l,k,e,u⟩ := h (x := r.x) (y := r.y) r.ne
    (N := v) (show exp v ≤ exp (3*v) from exp_le_exp.mpr (by linarith))
    (fits R P r (by linarith)) r.pos r'.dmin r.dmax r'.detect
  exact ⟨f,g,t, r.flag_make R _ w f l (tail_enlarge R P r le f k),
    fun p m a => raw_error _ _ e u (p,m) ⟨a.prime,a.power⟩ (cost hv a)⟩

lemma samples (rad : Radius .poly) (d : ℕ+) {C : ℝ}
    {β₀ : ℝ} (le : β₀ ≤ β)
    (have_trials : ∀ v, ∃ n : ℕ, n ≤ C * pace v ∧
      (R.kit P).TrialAt (rad.fee v) v β₀ B (d.val ^ n)) :
    Nonempty ((stage R P β B).Try d) := by
  choose a bound trial using have_trials
  let u := ramp (@Request.key β B)
  have hk r n : r.key ≤ u r n := by
    unfold u ramp
    linarith [le_abs_self r.key, Nat.cast_nonneg (α := ℝ) n]
  have hv r n : 1 ≤ u r n :=
    le_add_of_nonneg_right (abs_nonneg _) |>.trans
      (le_add_of_nonneg_right (Nat.cast_nonneg _))
  choose f sup t flag err using (fun r n =>
    sample R P rad r (hk r n) (hv r n) le
      (w := d.val ^ a (3 * u r n))
      (trial (3*u r n)))
  have poly : Poly (rampFn (@Request.key β B)) (fun t => 3 * u t.1 t.2) :=
    (Poly.const _ _).mul (Poly.refl _)
  refine ⟨⟨f, ⟨?_, fun t => by rw [stage_T]; exact sup t.1 t.2⟩, fun r n => a (3*u r n), ?_, flag, err⟩⟩
  · have h : Seq R.W.plotA Request.key (stage R P β B).T
        (fun r _ => (1 : End (Y R P r))) :=
      constSeq (stage R P β B).clean
    let g (i : Request β B × ℕ) : Y R P i.1 ⟶ Y R P i.1 := f i.1 i.2
    have go : Ordinary (fun i => 3 * u i.1 i.2) g :=
      rad.ordinary fun i => t i.1 i.2
    exact R.W.ordinary_plotA
      (X := fun i : Request β B × ℕ => Y R P i.1)
      (Y := fun i => Y R P i.1) (F := g) h.good h.tgt (go.mono poly)
  · apply ((Poly.const _ C).mul ((Poly.const _ 1).add poly.abs)).of_le'
    exact fun i => (Nat.abs_cast _).le.trans (bound (3 * u i.1 i.2))

/-- The local-to-global seed theorem. -/
public theorem has (lo : P.Low) (localInput : Interpolates R P) : Has R P := by
  choose w localSol using localInput
  obtain ⟨β₀,hβ₀,d₀,hd,h⟩ := R.kit_yields_low P lo
  let d : ℕ+ := ⟨d₀,hd⟩
  obtain ⟨M,hM⟩ := ((bad d₀).finite_toSet.image w).bddAbove
  let β := max β₀ M
  have le : β₀ ≤ β := le_max_left ..
  have hb : 0 ≤ β := by linarith
  refine ⟨β,hβ₀.trans le, fun B => ?_⟩
  obtain ⟨rad,C,trials⟩ := h B
  obtain ⟨t⟩ := samples R P rad d le trials
  have recover : ∀ p ∈ bad d₀, Nonempty ((stage R P β B).Local {p}) := by
    intro p hp
    have bound : w p ≤ M := hM ⟨p,hp,rfl⟩
    exact (localSol p β (bound.trans (le_max_right ..)) B).map (one R P hb)
  exact ((stage R P β B).run d t (empty R P hb) recover).map (pack R P hb)

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Seed.Bridge
