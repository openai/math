module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Double.CoverM.Stage.Deal
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.ModelEcho
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Double.CoverM.Stage.Dyadic
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Double.CoverM.Retry

/-!
# Amplification: the two recurrences and passage to the near quotient
-/

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Double.CoverM
open _root_.CategoryTheory CategoryTheory Limits P2 Log SharedCat BSD.Bound

variable {R : Realization} [R.World] {N : Model R}
variable {α β I : Type} {b : Budget α} {B : α → AxBlock ℝ I}

@[expose] public def Query.Mist (q : Query R b B) : Prop :=
  ∃ f, q.X.rig.misty.Lift q.Y.rig.misty f ∧
    (mist R b B).map q.a ≫ f ≫ (mist R b B).map q.b = (mist R b B).map q.d

namespace Stage

open Filter Topology

private lemma exponential {q : ℝ} (pos : 0 ≤ q) (lt : q < 1) (K F : ℝ) :
    ∃ p > (0 : ℝ), ∀ᶠ n : ℕ in atTop,
      K * q ^ n + n * F * δ n ≤ Real.exp (-(n * p)) := by
  have exists_p : ∃ p > (0 : ℝ), Real.exp p * q < 1 ∧ Real.exp p * 2⁻¹ < 1 := by
    have t : Tendsto Real.exp (𝓝[>] 0) (𝓝 1) := by
      simpa using (Real.continuous_exp.tendsto 0).mono_left nhdsWithin_le_nhds
    exact ((show ∀ᶠ p : ℝ in 𝓝[>] 0, 0 < p from self_mem_nhdsWithin).and
      (((t.mul_const q).eventually_lt_const (by simpa)).and
        ((t.mul_const (2⁻¹)).eventually_lt_const (by norm_num)))).exists
  obtain ⟨p, hp, h, k⟩ := exists_p
  refine ⟨p,hp,?_⟩
  have u := ((tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) h).const_mul K).add
    ((tendsto_pow_const_mul_const_pow_of_lt_one 1 (by positivity) k).const_mul F)
  filter_upwards [u.eventually_le_const (show K * 0 + F * 0 < 1 by simp)] with n hn
  rw [Real.exp_neg, Real.exp_nat_mul, ← one_div, le_div_iff₀ (by positivity)]
  refine Eq.trans_le ?_ hn
  rw [mul_pow, mul_pow, δ, inv_pow]
  ring

private lemma choose_n (P : Stage N) (hb : b.Light)
    (f : α → ℝ) (lin : Lin b.u f) (m : ℕ) :
    ∃ d : P.Depth b, ∀ i, m ≤ d.n i ∧ f i ≤ d.n i := by
  let g i := max ((max m P.n₀ : ℕ) : ℝ) (f i)
  let n i := ⌈g i⌉₊
  have l : Lin b.u g := (Lin.const ..).max lin
  have bound i : max m P.n₀ ≤ n i := by
    rw [← Nat.cast_le (α := ℝ)]
    exact (le_max_left ..).trans (Nat.le_ceil (g i))
  refine ⟨⟨n,fun i => (le_max_right ..).trans (bound i), ?_, hb⟩,
    fun i => ⟨(le_max_left ..).trans (bound i),
      (le_max_right ..).trans (Nat.le_ceil (g i))⟩⟩
  refine (l.add (Lin.const _ 1)).of_le' fun i => ?_
  rw [abs_of_nonneg (by positivity)]
  exact (Nat.ceil_lt_add_one (le_max_of_le_left (by positivity)) : (n i : ℝ) < g i + 1).le

private lemma choose_depth (P : Stage N) (hb : b.Light)
    (c : α → ℝ) (lin : Lin b.u c) (K : ℝ) :
    ∃ d : P.Depth b, ∀ i,
      K * Real.exp (c i) * miss P.k ^ d.n i + d.n i * d.price c i ≤ Real.exp (-b.u i) := by
  let F := (100/R.b^2) * (P.d - P.a)
  obtain ⟨p,hp,h⟩ := exponential (miss_nonneg P.k_pos) (miss_lt_one P.k_pos) K F
  obtain ⟨m,hm⟩ := eventually_atTop.mp h
  obtain ⟨d,t⟩ := choose_n P hb _ ((lin.add (.refl _)).const_mul p⁻¹) m
  refine ⟨d,fun i => ?_⟩
  have hi : c i + b.u i ≤ d.n i * p := by
    rw [mul_comm]
    exact (inv_mul_le_iff₀ hp).mp (t i).2
  calc
    _ = Real.exp (c i) * (K * miss P.k ^ d.n i + d.n i * F * δ (d.n i)) := by
      rw [Depth.price]
      dsimp only [F]
      ring
    _ ≤ Real.exp (c i) * Real.exp (-(d.n i * p)) :=
      mul_le_mul_of_nonneg_left (hm _ (t i).1) (Real.exp_nonneg _)
    _ ≤ _ := by rw [← Real.exp_add, Real.exp_le_exp]; linarith

end Stage

namespace Token

private lemma via {x y : Token R b B} (t : x.Twin y) {k} (w : y.Win k) : x.Win k :=
  let ⟨e,iso⟩ := t
  let ⟨_,rep⟩ := w.retract
  ⟨⟨_, iso.lsm.comp rep⟩, fun s =>
    ⟨biproduct.mapIso (fun _ => (Pi.eval _ s).mapIso e) ≪≫ (w.copies s).some⟩⟩

private lemma win_pull {x : Token R b B} {v : Budget β} {k} (w : x.Win k)
    (r : β → α) (le : (b.comp r).Le v) : (x.pull r le).Win k :=
  let ⟨_,f⟩ := w.retract
  ⟨⟨_, (f.pull r le).comp (Rig.lIso_unit_pull r le).lsm⟩, fun s => w.copies (s.over b B r)⟩

end Token

namespace Stage.Deal

variable {P : Stage N} (T : P.Deal)

private lemma gain {Z} (s : Seat N b Z) : (T.coupon s (P.whole _)).Win P.k := by
  let sb := s.reindex Prod.fst s.light.bump
  let r := fun i : α => (i,0)
  have le : (b.bump.comp r).LinLe b := by
    refine s.light.linLe_iff.mpr ((Lin.refl b.u).congr fun i => ?_)
    simpa using (b.bump_u i 0).symm
  exact Token.via (T.pull sb (P.whole _) r le s.light).symm
    (Token.win_pull (T.gain_bump sb) r le.le)

variable (q : Query R b B) {U : α → AxBlock ℝ Unit} {Z : α → ℕ → AxBlock ℝ Unit}
    (h : ∀ i j, Forked (Z i j).s (B i).s (U i).s)
    (c : α → ℝ)

private def Tips : Prop :=
  ∀ {β : Type} {v : Budget β} (r : β → α) (j : β → ℕ)
    (le : (b.comp r).LinLe v)
    (s : Seat N v (fun i => Z (r i) (j i))) (t : P.Tip v),
    ((q.pull r le.le).tensor (U := fun i => U (r i))
      (fun i => h (r i) (j i)) (T.coupon s t.toWindow)).Approx (t.error (c ∘ r))

private lemma tips_pull (tip : T.Tips q h c)
    {v : Budget β} (r : β → α) (le : (b.comp r).LinLe v) :
    T.Tips (U := fun i => U (r i)) (Z := Z ∘ r) (q.pull r le.le) (fun i => h (r i)) (c ∘ r) := by
  intro _ _ p j lp s t
  rw [q.pull_comp r le.le p lp.le (le.then lp).le]
  exact tip (r ∘ p) j (le.then lp) s t

private lemma assemble (tip : T.Tips q h c)
    (sub : ∀ i, (B i).s ⊆ (U i).s)
    (light : b.Light) (lin : Lin b.u c)
    (apart : ∀ i, Pairwise fun j l => Disjoint (Z i j).s (Z i l).s)
    (allow : ∀ i j, N.Allows (Z i j))
    (K : ℝ) (hn : 0 ≤ K)
    (len : ∀ s : Sonde R b B, s.sense.len (q.D.obj s) ≤ ENNReal.ofReal (K * Real.exp (c s.i))) :
    (q.grow sub).Approx (fun i => Real.exp (-b.u i)) := by
  obtain ⟨d,fee⟩ := choose_depth P light c lin K
  have s : Seat N (b.comp start) (fun i => Z i.1 i.2) :=
    ⟨light.comp start,fun _ => allow ..⟩
  have dyad := T.dyadic (U := U ∘ start) (q.re start) (fun i => h i.1 i.2) s
    (d.pull start) (c ∘ start) (fun r t =>
      T.tips_pull q h c tip start .rfl r (fun i => (r i).2) .rfl _ t)
  obtain ⟨f,l,error⟩ := q.retry sub (fun i => h i.1 i.2) apart P.k_pos (T.gain s)
    (d.price_nonneg c) (M := fun i => K * Real.exp (c i)) (fun _ => by positivity)
    len d.n d.cheap dyad
  exact ⟨f,l,fun i => (error i).trans (ENNReal.ofReal_le_ofReal (fee i.i))⟩

end Stage.Deal

private lemma gone {D : α × ℕ → AxBlock ℝ I} {x y : Seen R b.bump D}
    (f : x ⟶ y)
    (cost : ∀ s : Sonde R b.bump D,
      s.sense.len.rk (f s) ≤ ENNReal.ofReal (Real.exp (-b.bump.u s.i))) :
    (haze R b D).map f = 0 := by
  apply (R.eyes.map_zero_iff b.error ((scrub R b.bump D).map f)).mpr
  refine b.near_bump_le_error ⟨1,by norm_num,fun i => ?_⟩
  rw [one_mul]
  apply iSup_le
  intro d
  let s : Sonde R b.bump D := ⟨i,d.1,d.2⟩
  exact ((R.eyeLen d.1 d.2).rk_map_eq_precomp s.sense.apply (f s)).trans_le (cost s)

private lemma pass (q : Query R b B)
    (ok : (q.pull Prod.fst b.linLe_bump.le).Approx (fun i => Real.exp (-b.bump.u i))) :
    q.Mist := by
  obtain ⟨f,l,error⟩ := ok
  have eq := gone _ error
  rw [Functor.map_sub, Functor.map_comp, Functor.map_comp, sub_eq_zero] at eq
  exact ⟨_,l.hazy,eq.symm⟩

public theorem Stage.Deal.solve {P : Stage N} (T : P.Deal)
    (q : Query R b B)
    (U : α → AxBlock ℝ Unit) (sub : ∀ i, (B i).s ⊆ (U i).s)
    (Z : α → ℕ → AxBlock ℝ Unit)
    (c : α → ℝ) (lin : Bound.Lin b.u c)
    (K : ℝ) (hn : 0 ≤ K)
    (len : ∀ s : Sonde R b B, s.sense.len (q.D.obj s) ≤ ENNReal.ofReal (K * Real.exp (c s.i)))
    (light : b.Light)
    (apart : ∀ i, Pairwise fun j l => Disjoint (Z i j).s (Z i l).s)
    (h : ∀ i j, Forked (Z i j).s (B i).s (U i).s)
    (allow : ∀ i j, N.Allows (Z i j))
    (tip : ∀ {β : Type} {v : Budget β} (r : β → α) (j : β → ℕ)
      (le : (b.comp r).LinLe v)
      (s : Seat N v (fun i => Z (r i) (j i))) (t : P.Tip v),
      ((q.pull r le.le).tensor (U := fun i => U (r i))
        (fun i => h (r i) (j i)) (T.coupon s t.toWindow)).Approx (t.error (c ∘ r))) :
    (q.grow sub).Mist :=
  pass (q.grow sub) (q.grow_pull Prod.fst b.linLe_bump.le sub
    (T.assemble (U := fun i => U i.1) (Z := Z ∘ Prod.fst) (q.pull Prod.fst b.linLe_bump.le)
      (fun i => h i.1) (c ∘ Prod.fst) (T.tips_pull q h c tip Prod.fst b.linLe_bump)
      (fun i => sub i.1) light.bump (b.linLe_bump.lin.trans (lin.comp _))
      (fun i => apart i.1) (fun i => allow i.1) K hn (fun s => len (s.over b B Prod.fst))))

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Double.CoverM
