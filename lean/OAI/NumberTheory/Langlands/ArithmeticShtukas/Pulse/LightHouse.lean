module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.GroupingKit
public import OAI.NumberTheory.Langlands.Base.Regular
public import OAI.NumberTheory.Langlands.Light
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Pulse.Console
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Pulse.PieceAPI
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Pulse.Arena.Reels
import OAI.NumberTheory.Langlands.Tits
import OAI.NumberTheory.Langlands.EN.DirDistance
import OAI.NumberTheory.Langlands.EN.Solar
import OAI.NumberTheory.Langlands.SunJ
import OAI.NumberTheory.Langlands.SectorAPI
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Pulse.Relay
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Pulse.Voice
import OAI.NumberTheory.Langlands.FinPlace.PrimeWeight

/-!
# Reading from sector meters
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Pulse

open EN Lab ArithmeticIntersections Meters LatticeModifications Compression

variable {B : Base} {N : Sky finiteKit B.R} {E : GField}

variable [B.Regular] [N.Good] [N.Grouped]

lemma spot_sector (B : Base) [B.Regular] {p : Nat.Primes} (v : AbovePrime E p) :
    (spot B v).SectorOf (B.prime p) :=
  B.subsector_prime v.property

open _root_.Filter

private lemma extend {X Y : Type} [MetricSpace X] [MetricSpace Y]
    {s : Set X} (dense : Dense s) {f : X → Y} (c : Continuous f)
    (m : ∀ x y, x ∈ s → y ∈ s → dist (f x) (f y) = dist x y) (x y : X) :
    dist (f x) (f y) = dist x y :=
  closure_minimal (fun _ hz => m _ _ hz.1 hz.2)
    (isClosed_eq ((c.comp continuous_fst).dist (c.comp continuous_snd)) continuous_dist)
    (dense.prod dense (x,y))

private lemma recognize {K : LabelKit} {V} (W : World K V) [WorldLaw W]
    {A : Lab K} (dense : Dense {x : State W.gen A | W.height x < ⊤})
    (v : V) (hv : 0 < W.wt v) (x y : State W.gen A) (d : ℝ)
    (k : ∀ t : ℝ, 0 < t → dist (W.sun v (dilate t x)) (W.sun v (dilate t y)) ≤ t*d) :
    dist x y ≤ d := by
  let R := (W.sun v).atLab A
  have e : dist (R.dir x) (R.dir y) = dist x y :=
    extend dense R.continuous_dir
      (fun _ _ hx hy => W.sun_dir_dist_eq hv (ne_of_lt hx) (ne_of_lt hy)) x y
  rw [← e]
  apply le_of_tendsto ((R.dir x).tendsto_ratio (R.dir y) 0 0)
  filter_upwards [eventually_gt_atTop 0] with t ht
  rw [SunMap.dir_ray,SunMap.dir_ray]
  exact (div_le_iff₀' ht).mpr (k _ ht)

omit [N.Grouped] in
private lemma good (H : House B N E) (k : ∀ j, Player (H.loc j) H.w) (p : 0 < H.w) :
    H.D.Good := by
  have w : GoodWorld H.D.W := by
    apply N.good_world
    rintro ⟨p,v⟩ ⟨q,u⟩ ne
    apply Base.Regular.coprime
    intro h
    have h : v.val = u.val := Place.finite.inj h
    obtain rfl : p = q := by rw [← v.property,h,u.property]
    exact ne (by rw [Subtype.ext h])
  have wt (j : Post E) : H.D.W.wt j = j.2.val.toPlace.weight := Base.Regular.weight ..
  refine ⟨w,Sky.Good.dense_finite, k, ?_,?_,p,?_⟩
  · intro j
    rw [wt]
    apply eq_inv_of_mul_eq_one_left
    rw [mul_comm, ← nsmul_eq_mul, ← Finset.card_univ, ← Finset.sum_const]
    exact (Finset.sum_congr rfl (fun u _ =>
      FinPlace.weight_eq_of_p_eq (j.2.property.trans u.property.symm))).trans
        (FinPlace.sum_weight_abovePrime E j.1)
  · exact fun j => recognize H.D.W (Sky.Good.dense_finite _)
      j (by rw [wt]; exact Place.weight_pos _)
  · have fp : (0 : ℝ) < Module.finrank ℚ E := Nat.cast_pos.mpr Module.finrank_pos
    refine ⟨_,div_pos zero_lt_one fp,?_⟩
    intro j
    rw [wt,Place.weight]
    apply div_le_div_of_nonneg_right _ fp.le
    exact_mod_cast (absDegree_pos _)

lemma lit_house [Digit.ShellAPI] [LightAPI] (E : GField) (P : PlaceTower)
    {F : Meter B N} {w : ℝ} {M : ∀ p, PhysicalModel p (N.loc (B.prime p))}
    (k : ∀ p i, (F p i).Valid w) (f : ∀ p, Relay (M p) (F p) N.reg N.eval) :
    (house E P F w M).Lit := by
  let H := house E P F w M
  change H.Lit
  have b : Bright N w := by
    let p : Nat.Primes := ⟨2,Nat.prime_two⟩
    obtain ⟨i⟩ := (B.prime p).law.nonempty_of_neZero
    refine ⟨(k p i).pos,fun A => ?_⟩
    exact ((N.fiberSun i).rate_target _).symm.trans ((k p i).hasRate A)
  have r (j : Post E) : Relay (H.loc j)
      (fun i : (spot B j.2).Eval => F _ (i.expand (B.prime j.1))) N.reg
      (N.periscope (B.prime j.1)) := by
    intro D _ U hu
    obtain ⟨g,h⟩ := f j.1 D U hu
    have l := spot_sector B j.2
    exact ⟨(N.restricts l).reg g,fun i => (N.periscope_res l i g).trans (h _)⟩
  refine ⟨fun p i => ⟨k p i,b.fiber _⟩,r,good H (fun j => ⟨?_,b.loc _⟩) b.pos,b.rate⟩
  exact (r j).valid (N.periscopeGood (spot_sector _ _)) (b.loc _).rate
    (fun _ => k _ _)

variable [B.R.Grouping] [B.R.GroupingEval]

lemma from_spot {p : Nat.Primes} {i : (B.prime p).Eval} {v : AbovePrime E p}
    (h : B.sector p i E = v.val) :
    ∃ j : (spot B v).Eval, j.expand (B.prime p) = i :=
  ⟨_,(spot_sector B v).part_expand (B.sector_eq_iff.mp h)⟩

lemma passed [Panel] {H : House B N E} (l : H.Lit)
    {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ]
    {A : Lab finiteKit} {s : Scene ι E κ} {z : Watch s.Λ A} {x : State N.gen A}
    (broad : Broadcast H.P H.meter s z x)
    (j : Post E) (g : s.Good j.2) :
    H.D.Projects s j z x := by
  intro t ht
  obtain ⟨b,hb⟩ := (g.fine H.P t).exists
  refine ⟨b,hb,?_⟩
  obtain ⟨r,e⟩ := (l.relay j).point (s.env b) hb ht.le
  have k := spot_sector B j.2
  refine (eval_heard (N.periscopeGood k) _ _ _ r
    (Sky.Good.reg_sun _ _)).mpr (fun i => ?_)
  rw [e, N.periscope_sun k]
  let ω := i.expand (B.prime j.1)
  let u : Booth s H.P j.2 (H.meter _ ω) H.w := ⟨l.player _ ω,g⟩
  exact u.through_heard ht.le hb (broad j.1 ω j.2
    (B.sector_eq_iff.mpr (k.eval.picks_expand i)) g t ht)

lemma House.reels [Panel] {H : House B N E} (l : H.Lit)
    (k : PieceAPI B N E H.P H.meter H.w) :
    H.D.Reels := by
  intro ι _ _ L K
  obtain ⟨C,g⟩ := k.piece L K
  refine ⟨C,?_⟩
  intro Λ eq A z hz h peak i a b lo short
  obtain ⟨x,n,w,m⟩ := g Λ eq z hz h peak i a b lo short
  exact ⟨x,n,w,passed l m⟩

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Pulse
