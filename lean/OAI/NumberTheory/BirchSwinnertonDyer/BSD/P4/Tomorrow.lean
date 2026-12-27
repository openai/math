module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Ribbon.Valid.Pure
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Ribbon.Speed.Forecast
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Ribbon.Speed.Forecast.Exposure
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Rays.Nesting
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.MorrowComb

/-!
# One date at a time

To construct cheap cuts it suffices to give one approximation,
for a specified family and precision. The cut condition on a
column (rather than the whole action) already gives uniqueness.
Obtain uniformity, then extend. We do this first for the unary
(stripe) cuts, taking limits of nested approximants.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

namespace BSD.P4.Ribbon

open _root_.CategoryTheory CategoryTheory _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound Log Atlantic Wide Rays

variable {C : Context}

namespace Valid

variable {X : Ribbon} (hx : X.Valid C)
  {s : Times} {a b : Pole (Place ℚ)}

lemma act_trim_plant {Y} (hy : Y.Valid C) (g : X.Shrink Y)
    (ha : hx.atl.wide.High a) (hb : hy.atl.wide.High b) (e : a ≤ b)
    {R} (f : R ⟶ hx.atl.wide.E a) :
    G.act (hx.trim hy g) (G.plant hx.atl ha f) =
      G.plant hy.atl hb (f ≫ (res C _ _).onE ha hb ((g.restrict.fits hx hy).le e)) :=
  G.act_plant ..

lemma dist_plant {R} (ha : hx.atl.wide.High a) (f g : R ⟶ hx.atl.wide.E a) :
    dist (G.plant hx.atl ha f) (G.plant hx.atl ha g) = dist f g := by
  rw [dist_eq_norm, ← map_sub,G.norm_plant]
  rfl

/-- Column realizes the cut. -/
structure Reflects (s : Times) (ha : hx.atl.wide.High a)
    (y : hx.atl.G (hx.atl.wide.E a)) : Prop where
  yes {Y} hy (g : X.Shrink Y) (ne : Y.times.Nonempty) (inside : Y.times ⊆ s) :
    G.act (hx.trim hy g) y = (rule (hx.trim hy g)).put ha
  no {Y} hy (g : X.Shrink Y) (ne : Y.times.Nonempty) (outside : Y.times ⊆ sᶜ) :
    G.act (hx.trim hy g) y = 0

variable {hx} {ha : hx.atl.wide.High a} {y z : hx.atl.G (hx.atl.wide.E a)}

lemma Reflects.unique (p : hx.Reflects s ha y) (q : hx.Reflects s ha z)
    (hs : IsSector X.star.face s) : y = z := by
  refine sub_eq_zero.mp (hx.detects hs _ ?_)
  intro _ hy g n e
  rw [map_sub]
  cases e with
  | inl e => rw [p.yes hy g n e, q.yes hy g n e, sub_self]
  | inr e => rw [p.no hy g n e, q.no hy g n e, sub_self]

lemma Reflects.inc (p : hx.Reflects s ha y) (hb : hx.atl.wide.High b)
    (e : b ≤ a) : hx.Reflects s hb (G.pre (hx.atl.wide.inc hb e) y) where
  yes hy g n i := by rw [← G.pre_act, p.yes hy g n i, Rule.inc]
  no hy g n i := by rw [← G.pre_act, p.no hy g n i, map_zero]

lemma pure_of_reflects {f : hx.atl ⟶ hx.atl}
    (h : ∀ {a : _} ha, hx.Reflects s (a:=a) ha ((rule f).put ha)) :
    hx.Pure s f where
  yes hy g n i := by
    apply rule_injective
    ext a ha
    rw [rule_put, G.act_comp, ← rule_put, (h ha).yes hy g n i]
  no hy g n i := by
    apply rule_injective
    ext a ha
    rw [rule_put, G.act_comp, ← rule_put, (h ha).no hy g n i, rule_put, G.act_zero]

end Valid
namespace Speed

variable {I J : Type} {u v m : I → ℝ} {N : I → ℕ}
  {X : I → Ribbon} (hx : Speed C u v X)
  {a b : I → Pole (Place ℚ)}
  {s t : I → Times}

/-- A cheap realization on Laurent systems. -/
def Quick (m : I → ℝ) (s : I → Times) : Prop :=
  ∃ f : hx.Arrows, (∀ i, (hx.valid i).Pure (s i) (f i)) ∧
    (∀ i, (hx.valid i).Guarded (f i)) ∧ hx.OnTime m f

/-- Criterion for one date. -/
def Timely (m : I → ℝ) (s : I → Times) (N : I → ℕ) (ha : hx.High a) : Prop :=
  ∃ y, (∀ i, (hx.valid i).Reflects (s i) (ha i) (y i)) ∧
    (∀ i, y i ∈ (hx.valid i).shield _) ∧ ∃ c b, SmallPole Place.sizeR u b ∧
      (∀ i, b i ≤ a i +
        tariff (.infinite ()) (X i).reefTwo (v i) c (m i) (N i)) ∧
      ∃ H, hx.Day N y (b:=b) H

variable {hx}

private lemma Forecast.quick {c} {F : hx.Rules} (h : hx.Forecast m c F)
    (p : ∀ i {a : _} ha, (hx.valid i).Reflects (s i) (a:=a) ha ((F i).put ha))
    (q : ∀ i, (hx.valid i).Protected (F i)) :
    hx.Quick m s := by
  obtain ⟨f,e⟩ := h.realize
  obtain rfl := funext e
  exact ⟨f, fun i => Valid.pure_of_reflects (p i),
    fun i => ((hx.valid i).guarded_iff _).mpr (q i), c, h⟩

lemma Quick.of_timely
    (hs : ∀ i, IsSector (X i).star.face (s i))
    (k : ∀ {J : Type} (r : J → I) {w} (e : Poly w (fun j => u (r j))),
      ∀ {N : J → ℕ}, Moderate w (fun j => N j) →
        ∀ {a}, SmallPole Place.sizeR w a → ∀ ha,
        (hx.test r e).Timely (fun j => m (r j)) (fun j => s (r j)) N (a:=a) ha) :
    hx.Quick m s := by
  let K := Σ i, {a // (hx.valid i).atl.wide.High a} × ℕ
  let w (x : K) := |u x.1| + Bound.ell x.2.2 + Bound.ell (height Place.sizeR x.2.1.val)
  have eu : Poly w (fun x => u x.1) :=
    (Poly.refl _).of_le' fun x => le_add_of_le_of_nonneg
      (le_add_of_nonneg_right (ell_nonneg _)) (ell_nonneg _)
  have en : Moderate w (fun x => x.2.2) :=
    (Poly.refl _).of_le' fun x => le_add_of_le_of_nonneg
      ((abs_of_nonneg (ell_nonneg _)).le.trans (le_add_of_nonneg_left (abs_nonneg _))) (ell_nonneg _)
  have ea : SmallPole Place.sizeR w (fun x => x.2.1.val) :=
    (Poly.refl _).of_le' fun x => (abs_of_nonneg (ell_nonneg _)).le.trans
      (le_add_of_nonneg_left (by positivity))
  obtain ⟨y,p,q,c,b,mb,bound,_,d⟩ := k Sigma.fst eu en ea (fun x => x.2.1.property)
  let F : hx.Rules := fun i =>
    { put := fun {a} ha => y ⟨i,⟨a,ha⟩,0⟩
      inc := fun {a b} ha e => ((p ⟨i,⟨b,ha.mono e⟩,0⟩).inc ha e).unique
        (p ⟨i,⟨a,ha⟩,0⟩) (hs _) }
  have pf i {a} ha : (hx.valid i).Reflects (s i) (a:=a) ha ((F i).put ha) :=
    p ⟨i,⟨a,ha⟩,0⟩
  refine Forecast.quick (c:=c) ⟨?_⟩ pf (fun i _ ha => q ⟨i,⟨_,ha⟩,0⟩)
  intro J r z e N mn a b' ma mb' ha pays
  let t (j : J) : K := ⟨r j,⟨a j,ha j⟩,N j⟩
  have ew : Poly z (fun j => w (t j)) := (e.abs.add mn.ell).add ma.moderate.ell
  refine ⟨_, ((d.test t ew).post_inc ((mb.comp t).mono ew) mb'
    (fun j => (bound (t j)).trans (pays j))).change (fun j => ?_)⟩
  exact (p (t j)).unique (pf (r j) (ha j)) (hs _)

namespace Quick

lemma congr (h : hx.Quick m s)
    (e : ∀ i, ∀ ⦃x⦄, x ∈ (X i).times → (x ∈ s i ↔ x ∈ t i)) :
    hx.Quick m t :=
  let ⟨f,p,q,k⟩ := h
  ⟨f,fun i => (p i).swap (e i),q,k⟩

lemma displace (h : hx.Quick m s) {m' : I → ℝ} (e : ∀ i, |m i| ≤ |m' i|) :
    hx.Quick m' s :=
  let ⟨f,p,q,k⟩ := h
  ⟨f,p,q,k.displace e⟩

lemma compl (h : hx.Quick m s) : hx.Quick m (fun i => (s i)ᶜ) :=
  let ⟨_,p,q,k⟩ := h
  ⟨_, fun i => (p i).compl, fun i => .sub (.id _) (q i), (OnTime.identity hx).sub k⟩

lemma inter (h : hx.Quick 0 s) (h' : hx.Quick 0 t)
    (ht : ∀ i, IsSector (X i).star.face (t i)) :
    hx.Quick 0 (fun i => s i ∩ t i) :=
  let ⟨_,p,q,k⟩ := h
  let ⟨_,p',q',k'⟩ := h'
  ⟨_, fun i => (p i).inter (p' i) (ht i), fun i => (q i).comp (q' i), k.comp k'⟩

lemma univ (hx : Speed C u v X) : hx.Quick m (fun _ => Set.univ) :=
  ⟨_,fun _ => .univ _,fun _ => .id _,.identity hx⟩

lemma empty (hx : Speed C u v X) : hx.Quick m (fun _ => ∅) := by
  simpa using (univ (m:=m) hx).compl

lemma glue (z : I → Prop)
    (h : (hx.comp (Subtype.val (p := z))).Quick (fun i => m i) (fun i => s i))
    (h' : (hx.comp (Subtype.val (p := fun i => ¬ z i))).Quick (fun i => m i) (fun i => s i)) :
    hx.Quick m s := by
  classical
  obtain ⟨f,p,q,k⟩ := h
  obtain ⟨f',p',q',k'⟩ := h'
  refine ⟨fun i => if e : z i then f ⟨i,e⟩ else f' ⟨i,e⟩, fun i => ?_, fun i => ?_,
    OnTime.glue z (k.congr ?_) (k'.congr ?_)⟩
  · dsimp only; split
    · exact p ⟨i,‹_›⟩
    exact p' ⟨i,‹_›⟩
  · dsimp only; split
    · exact q _
    exact q' _
  all_goals intro i; simp only [i.property, ↓reduceDIte]

lemma trivial (hx : Speed C u v X) (e : ∀ i, s i = Set.univ ∨ s i = ∅) :
    hx.Quick m s :=
  glue (fun i => s i = Set.univ)
    ((univ _).congr fun i x _ => by rw [i.property])
    ((empty _).congr fun i x _ => by rw [(e i).resolve_left i.property])

end Quick
end Speed
end BSD.P4.Ribbon

/-! ## Unary cuts, including digit stripes -/

namespace BSD.P4

open _root_.CategoryTheory CategoryTheory _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound Atlantic Wide Ribbon Time Filter Topology

namespace Rays

variable {C : Context}

lemma Trial.act {x : Ribbon} {hx : x.Valid C} {j : ℝ} {s : Times} {t : Set ℝ} {ε}
    {a b} {ha : (x.wide C).High a} {ab : a ≤ b} {H}
    (d : Trial hx j t ε ha ab H) (hj : j ∈ x.leaves)
    (e : ∀ v ∈ x.times, (v ∈ s ↔ v j - v x.star.root ∈ t))
    {Y} (hy : Y.Valid C) (g : x.Shrink Y) (ne : Y.times.Nonempty) :
    let z := G.act (hx.trim hy g) (G.plant hx.atl (ha.mono ab) H)
    (Y.times ⊆ s → dist z ((rule (hx.trim hy g)).put ha) ≤ ε) ∧
    (Y.times ⊆ sᶜ → dist z 0 ≤ ε) := by
  obtain ⟨c,hc,bc⟩ := (Y.wide C).exists_high_ge b
  have k := d hy g hc bc
  have jy : j ∈ Y.leaves := g.leaves ▸ hj
  dsimp only
  rw [rule_put, hx.act_trim_plant hy g _ hc bc,
    hx.act_trim_plant hy g _ hc (ab.trans bc), Category.id_comp]
  constructor
  · intro p
    rw [Valid.dist_plant]
    exact k.pos (times_replace jy ne (g.root ▸ fun v h => (e v (g.times h)).mp (p h)))
  · intro p
    rw [← map_zero (G.plant hy.atl hc), Valid.dist_plant]
    exact k.neg (times_replace jy ne (g.root ▸ fun v h => (e v (g.times h)).not.mp (p h)))

variable {I : Type} {u : I → ℝ} {ε : I → ℝ → ℝ}

lemma Vanishes.limit (h : Vanishes u ε) (i : I) :
    Tendsto (fun n : ℕ => ε i n) atTop (𝓝 0) := by
  obtain ⟨p,z,_,e⟩ := h
  apply squeeze_zero (fun n : ℕ => p i n) (fun n => e i n)
  simp only [Nat.abs_cast, sub_eq_add_neg]
  exact Real.tendsto_exp_atBot.comp (tendsto_atBot_add_const_left _ _
    (tendsto_neg_atTop_atBot.comp tendsto_natCast_atTop_atTop))

lemma Vanishes.relief (h : Vanishes u ε) (N : I → ℕ) :
    Relief u (fun i => N i) (fun i => ε i (N i)) :=
  let ⟨_,_,p,e⟩ := h
  Relief.pointwise p fun i => by
    rw [add_comm]
    simpa [sub_eq_add_neg] using e i (N i)

namespace Brood

variable {X : I → Ribbon} {hx : ∀ i, (X i).Valid C} {t : I → Set ℝ} {j : I → ℝ}
    {a : I → Pole (Place ℚ)} {ha : ∀ i, ((X i).wide C).High (a i)}
    {b H} (d : Brood u hx j t ha b ε H) (i : I)

private abbrev y (n : ℕ) :=
  G.plant (hx i).atl ((ha i).mono (d.le i n)) (H i n)

private lemma dist_le {n m : ℕ} (h : n ≤ m) :
    dist (d.y i n) (d.y i m) ≤ ε i n := by
  have h' : |(n : ℝ)| ≤ |(m : ℝ)| := by simpa
  unfold y
  rw [← G.plant_inc _ (d.mono i h'), Valid.dist_plant]
  exact d.gap i h'

lemma realizes {s : Times} (hj : j i ∈ (X i).leaves)
    (e : ∀ v ∈ (X i).times, (v ∈ s ↔ v (j i) - v (X i).star.root ∈ t i)) :
    ∃ z, (hx i).Reflects s (ha i) z ∧ z ∈ (hx i).shield _ ∧
      ∀ n : ℕ, dist (G.plant (hx i).atl ((ha i).mono (d.le i n)) (H i n)) z ≤ ε i n := by
  have r := d.vanishes.limit i
  have c : CauchySeq (d.y i) := by
    refine Metric.cauchySeq_iff'.mpr fun δ hd => ?_
    obtain ⟨n,hn⟩ := (r.eventually (gt_mem_nhds hd)).exists
    exact ⟨n,fun m h => by rw [dist_comm]; exact (d.dist_le i h).trans_lt hn⟩
  obtain ⟨z,l⟩ := cauchySeq_tendsto_of_complete c
  refine ⟨z, ⟨?_,?_⟩, ((hx i).shield_closed _).mem_of_tendsto l
    (Eventually.of_forall fun _ => (hx i).shield_plant _ (d.over i _)), fun n => ?_⟩
  · intro Y hy g ne p
    exact dist_le_zero.mp (le_of_tendsto_of_tendsto'
      (((G.continuous_act _).continuousAt.tendsto.comp l).dist tendsto_const_nhds) r
      (fun n => (Trial.act (@d.trial i n) hj e hy g ne).1 p))
  · intro Y hy g ne p
    exact dist_le_zero.mp (le_of_tendsto_of_tendsto'
      (((G.continuous_act _).continuousAt.tendsto.comp l).dist tendsto_const_nhds) r
      (fun n => (Trial.act (@d.trial i n) hj e hy g ne).2 p))
  · exact le_of_tendsto (tendsto_const_nhds.dist l)
      ((eventually_ge_atTop n).mono fun m nm => d.dist_le i nm)

end Brood

end Rays
namespace Ribbon.Speed

open Rays

variable {C : Context} {I J : Type} {u v m : I → ℝ} {N : I → ℕ}
  {X : I → Ribbon} (hx : Speed C u v X)
  {a b : I → Pole (Place ℚ)}
  {j : I → ℝ} {s : I → Times} {g : I → Ticks}

private lemma stripe_date (hj : ∀ i, j i ∈ (X i).leaves)
    (mg : Moderate u (fun i => (g i).loss))
    (e : ∀ i, ∀ t ∈ (X i).times, (t ∈ s i ↔ t (j i) - t (X i).star.root ∈ (g i).stripe))
    (mn : Moderate u (fun i => N i))
    (ma : SmallPole Place.sizeR u a) (ha : hx.High a) :
    hx.Timely (fun i => displacement (X i) (j i) (g i)) s N ha := by
  obtain ⟨c,ε,H,d⟩ := nesting hx hj mg _ ma ha
  choose z p q close using fun i => d.realizes i (hj i) (e i)
  refine ⟨z,p,q,c,_, ma.add (hx.small_fee c (moderate_displacement hx hj mg) mn),
    fun _ => le_rfl, fun i => H i (N i), fun i => (ha i).mono (d.le i _), ?_,
    (d.vanishes.relief N).of_le (fun i => close i _)⟩
  exact (d.tame.reindex (fun i => (i,(N i : ℝ)))).mono
    ((poly_noon u N).abs.add (poly_noon_right u N).abs)

lemma quick_stripe (hs : ∀ i, IsSector (X i).star.face (s i))
    (hj : ∀ i, j i ∈ (X i).leaves)
    (mg : Moderate u (fun i => (g i).loss))
    (e : ∀ i, ∀ t ∈ (X i).times, (t ∈ s i ↔ t (j i) - t (X i).star.root ∈ (g i).stripe)) :
    hx.Quick (fun i => displacement (X i) (j i) (g i)) s := by
  refine .of_timely hs ?_
  intro _ r _ l _ mn _
  exact stripe_date (hx.test r l) (fun _ => hj _) ((mg.comp r).mono l) (fun _ => e _) mn

private lemma quick_lt (hj : ∀ i, j i ∈ (X i).leaves) (x : I → ℝ) :
    hx.Quick 0 (fun i => tilt (j i) (X i).star.root (Set.Iio (x i))) := by
  choose g loss e using fun i => stripe_approx_lt (hx.valid i) (hj i) (x i)
  refine (hx.quick_stripe (fun i => .lt ((X i).mem_leaves.mp (hj i)).1 (X i).star.root_mem _)
    hj ((Moderate.const _ 0).congr (fun i => (loss i).symm)) (fun i t p => (e i t p).symm)).displace ?_
  simp [displacement, loss]

lemma tilt_diag (i : ℝ) (s : Set ℝ) :
    tilt i i s = Set.univ ∨ tilt i i s = ∅ := by
  by_cases h : 0 ∈ s
  · left; ext; simp [tilt,h]
  · right; ext; simp [tilt,h]

lemma quick_root_lt (hj : ∀ i, j i ∈ (X i).star.face) (x : I → ℝ) :
    hx.Quick 0 (fun i => tilt (j i) (X i).star.root (Set.Iio (x i))) := by
  apply Quick.glue (fun i => j i = (X i).star.root)
  · refine Quick.trivial _ (fun i => ?_)
    rw [i.property]
    exact tilt_diag ..
  · refine quick_lt _ ?_ _
    exact fun i => (X i).mem_leaves.mpr ⟨hj i,i.property⟩

lemma quick_root_Ico (hj : ∀ i, j i ∈ (X i).star.face) (x y : I → ℝ) :
    hx.Quick 0 (fun i => tilt (j i) (X i).star.root (Set.Ico (x i) (y i))) :=
  ((hx.quick_root_lt hj x).compl.inter (hx.quick_root_lt hj y)
    (fun i => .lt (hj i) (X i).star.root_mem _)).congr (fun _ _ _ => and_congr_left' (not_lt (α:=ℝ)))

end Ribbon.Speed
end BSD.P4

end OAI.NumberTheory.BirchSwinnertonDyer
