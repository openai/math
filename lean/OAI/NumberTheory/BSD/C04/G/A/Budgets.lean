module

public import OAI.NumberTheory.BSD.C04.ProbeCore
public import OAI.NumberTheory.ShaFiniteness.Spec.Lifts
public import OAI.NumberTheory.BSD.C04.G.A.Pool
public import OAI.NumberTheory.BSD.C04.G.A.Parameters
public import OAI.NumberTheory.BSD.Chebotarev
public import OAI.NumberTheory.BSD.C02.Base
public import OAI.NumberTheory.BSD.C04.Diagonal.HighPlace

/-!
Tint and point action for probe comparisons.
-/
@[expose] public noncomputable section
namespace OAI.NumberTheory.BSD.C04.G.Move

open RankCircuits RankCircuits.EC C02 ShaFiniteness


def white (F : NF) : Selector := .tint ⟨F,1⟩

variable {F K : NF}

lemma white_refine {F₁ F₂ : NF} (h : F₁ ≤ F₂) (h₂ : F₂ ≤ K) :
    (white F₂).colors h₂ ⊆ (white F₁).colors (h.trans h₂) := by
  intro g
  simp only [white, Selector.colors, Tint.mem_colors]
  intro e
  rw [← NF.res_trans h h₂, e, map_one]

lemma act_match {c : Tint} (h : c.F ≤ K)
    (g : K.Gal) (hg : g ∈ (Selector.tint c).colors h) :
    (Selector.tint c).act h g⁻¹ = white c.F := by
  have e := (c.mem_colors h g).mp hg
  simp [Selector.act, white, e]

variable {E : Geo} {P : Pt}

lemma stable (g : F.Gal) (hP : P ∈ Defined E F.field) :
    E.auto (Spec.above g) P ∈ Defined E F.field := by
  rw [mem_defined] at hP ⊢
  rw [E.auto_x, E.auto_y, Spec.covers_above g ⟨_,hP.1⟩, Spec.covers_above g ⟨_,hP.2⟩]
  exact ⟨Subtype.property _,Subtype.property _⟩

lemma point_match {c : Tint} (h : c.F ≤ K)
    (g : K.Gal) (hg : g ∈ (Selector.tint c).colors h)
    (hP : P ∈ Defined E c.F.field) :
    E.auto (Spec.above g⁻¹) P = E.auto (Spec.above c.g⁻¹) P := by
  refine Spec.Covers.auto ?_ (Spec.covers_above _) hP
  intro x
  have e : NF.res h g = c.g := (c.mem_colors h g).mp hg
  rw [← e, ← map_inv, NF.coe_res]
  exact Spec.covers_above g⁻¹ (NF.inclusion h x)

end OAI.NumberTheory.BSD.C04.G.Move

end

@[expose] public noncomputable section
namespace OAI.NumberTheory.BSD.C04.G.Move

open Real RankCircuits C02 Set Filter


open scoped Classical Topology

def bandM (b : GRW) (x : ℝ) := b.W * exp x

variable {K : NF}

def turn (B : Box) (v : K.Pl) := B.h * B.band.lower * logp v.1

lemma turn_pos (B : Box) (v : K.Pl) : 0 < turn B v :=
  mul_pos (mul_pos B.pos B.band.lower_pos) (logp_pos _)

lemma sel_pos (c : Selector) : (0:ℝ) < c.deg := by
  cases c with
  | all => simp [Selector.deg]
  | tint c => exact_mod_cast c.F.deg_pos

lemma sel_card {c : Selector} (hc : c.Ok K) :
    ((c.colors hc).card:ℝ) = K.deg / (c.deg:ℝ) := by
  cases c with
  | all => simp [Selector.colors, Selector.deg, K.card_gal]
  | tint c => exact c.card_colors _

variable [Chebotarev] {b : GRW}

private lemma rot_one {m d l u : ℝ} (B : Box)
    (fee : Fee b d B.h m l u) (g : K.Gal) :
    ∀ᶠ x in atTop, Pool (fun v : K.Pl => K.wt v * turn B v)
      (bandM b x * m * d / K.deg)
      (fun v => frobeniusAt v.2 = g ∧ B.band.lo + logp v.1 - x ∈ Ioc l u) := by
  have deg : (0:ℝ) < K.deg := by exact_mod_cast K.deg_pos
  have theta := (Chebotarev.theta_emb K.field g l u).mul_const B.h
  have goal :
      m * (b.W*d) / K.deg < max (exp u - exp l) 0 / K.deg * B.h := by
    rw [div_mul_eq_mul_div]
    exact (div_lt_div_iff_of_pos_right deg).mpr
      (fee.trans_le (mul_le_mul_of_nonneg_right (le_max_left ..) B.pos.le))
  have shift : Tendsto (fun x => x - B.band.lo) atTop atTop :=
    tendsto_atTop_add_const_right _ _ tendsto_id
  filter_upwards [shift.eventually (theta.eventually (le_mem_nhds goal))] with x hx
  let y := x - B.band.lo
  let primes := primesOC (y+l) (y+u)
  let emb (p) := Finset.univ.filter fun v : FinEmb K p => frobeniusAt v = g
  change _ ≤ (∑ p ∈ primes, ∑ _v ∈ emb p,
    (K.deg : ℝ)⁻¹ * (logp p / exp y)) * B.h at hx
  refine ⟨primes.sigma emb, ?_, ?_⟩
  · rintro ⟨p,v⟩ h
    obtain ⟨hp,hv⟩ := Finset.mem_sigma.mp h
    refine ⟨(Finset.mem_filter.mp hv).2, ?_⟩
    change B.band.lo + logp p - x ∈ _
    obtain ⟨hp,hp'⟩ := mem_primesOC.mp hp
    unfold y at hp hp'
    constructor <;> linarith
  · rw [Finset.sum_sigma]
    rw [show bandM b x * m * d / K.deg = (m*(b.W*d)/K.deg) * exp x by unfold bandM; ring]
    apply (mul_le_mul_of_nonneg_right hx (exp_pos x).le).trans_eq
    simp only [Finset.sum_mul]
    refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun v _ => ?_
    simp only [turn, Band.lower, NF.wt, y, exp_sub]
    field_simp

lemma rotation {m l u : ℝ} (B : Box) {c : Selector} (hc : c.Ok K)
    (fee : Fee b c.deg B.h m l u)
    {ok : K.Pl → Prop} (hok : ∀ᶠ v in cofinite, ok v) :
    ∀ᶠ x in atTop, Pool (fun v => K.wt v * turn B v)
      (bandM b x * m)
      (fun v => frobeniusAt v.2 ∈ c.colors hc ∧
        B.band.lo + logp v.1 - x ∈ Ioc l u ∧ ok v) := by
  filter_upwards [eventually_all.mpr (rot_one (K := K) B fee),
    avoid (fun v => B.band.lo + logp v.1) ok hok l] with x hx av
  have s := Pool.sum (c.colors hc) _ _
    (h := fun g _ => hx g)
    (uniq := fun _ _ _ _ _ h h' => h.1.symm.trans h'.1)
  rw [Finset.sum_const, nsmul_eq_mul, sel_card hc] at s
  have mass : (K.deg:ℝ) / c.deg * (bandM b x * m * c.deg / K.deg)
      = bandM b x * m := by
    have dp := sel_pos c
    have dg : (0:ℝ) < K.deg := by exact_mod_cast K.deg_pos
    field_simp
  rw [mass] at s
  apply s.imp
  rintro v ⟨_,h,rfl,hb⟩
  exact ⟨h,hb,av v (by linarith [hb.1])⟩

lemma bin_rotation (r : Round b) (j : r.J) (B : Box) (hb : B.h = r.ell j)
    {c : Selector} (hc : c.Ok K) (hd : c.deg = r.d)
    {ok : K.Pl → Prop} (hok : ∀ᶠ v in cofinite, ok v) :
    ∀ᶠ x in atTop, Pool (fun v => K.wt v * turn B v)
      (bandM b x * (pay r * r.v j 0))
      (fun v => frobeniusAt v.2 ∈ c.colors hc ∧
        (∃ bin i, |B.band.lo + logp v.1 - (x + r.ell j * r.offset bin i)| ≤
          r.ell j * (r.eps^6/(r.T:ℝ)^2)) ∧ ok v) := by
  have fee (bin) : Fee b c.deg B.h (pay r * r.v j 0 / r.n)
      (binEdge r j bin 0) (binEdge r j bin 1) := by rw [hd,hb]; exact bin_fee ..
  filter_upwards [eventually_all.mpr fun bin => rotation B hc (fee bin) hok] with x hx
  have s := Pool.sum Finset.univ _ _
    (h := fun bin _ => hx bin)
    (uniq := fun _ _ _ _ _ h h' => bin_unique _ _ h.2.1 h'.2.1)
  rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, Fintype.card_fin,
    ← mul_div_assoc, mul_div_cancel₀] at s
  · apply s.imp
    rintro v ⟨bin,_,h,hb,hv⟩
    exact ⟨h,⟨bin,bin_near _ _ _ hb⟩,hv⟩
  · exact_mod_cast r.n_pos.ne'

end OAI.NumberTheory.BSD.C04.G.Move

end

/-!
Point motion with large contacts.

Organize choices using an escape filter: eventually the new point
has large contact pools with each fixed point, outside any fixed exclusions,
and simultaneously height tends to infinity. This allows us to
meet any finite number of requirements.
-/
@[expose] public noncomputable section
namespace OAI.NumberTheory.BSD.C04.G.Move

open RankCircuits RankCircuits.EC C02 Filter ShaFiniteness Real


def depth (E : Geo) (K : NF) (Q P : Pt) (v : K.Pl) :=
  contact E (liftWorld (.fin v)) Q P

structure Escape (E : Geo) (K : NF) (ε : ℝ) (l : Filter Pt) : Prop where
  defined : ∀ᶠ Q in l, Q ∈ Defined E K.field
  high : Tendsto (height E) l atTop
  rich {P : Pt} (hP : P ∈ Defined E K.field)
    {ok : K.Pl → Prop} (hok : ∀ᶠ v in cofinite, ok v) :
    ∀ᶠ Q in l, Q ≠ P ∧
      Pool (fun v => K.wt v * depth E K Q P v) ((1-ε) * height E Q)
        (fun v => ok v ∧ 0 < depth E K Q P v)

variable {E : Geo} {K : NF}

lemma escaping {V : Pt} (hV : V ∈ Defined E K.field) (hv : 0 < height E V)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ l : Filter Pt, l.NeBot ∧ Escape E K ε l := by
  classical
  let I := ℝ × Finset Pt × Finset K.Pl
  have go (i : I) :=
    High.exists_large hV hv
      (i.2.1.filter fun P => P ∈ Defined E K.field)
      (fun _ h => (Finset.mem_filter.mp h).2)
      (fun v => v ∉ i.2.2) (eventually_cofinite.mpr (by simp))
      hε i.1
  choose Q hQ hi rich using go
  refine ⟨map Q atTop, inferInstance, ?_, ?_, ?_⟩
  · exact eventually_map.mpr (.of_forall hQ)
  · refine tendsto_atTop.2 fun x => eventually_map.mpr ?_
    filter_upwards [eventually_ge_atTop ((x,∅,∅):I)] with i hx
    exact hx.1.trans (hi i).le
  · intro P hP ok hok
    have fin := eventually_cofinite.mp hok
    apply eventually_map.mpr
    filter_upwards [eventually_ge_atTop ((0,{P},fin.toFinset):I)] with i hi
    obtain ⟨hne,s,hs,low⟩ := rich i P
      (Finset.mem_filter.mpr ⟨hi.2.1 (Finset.mem_singleton_self _),hP⟩)
    refine ⟨hne,s,fun v hv => ?_,low⟩
    have vok : ok v := by
      by_contra h
      exact (hs v hv).1 (hi.2.2 (fin.mem_toFinset.mpr h))
    exact ⟨vok,(hs v hv).2.1⟩

def pointM (E : Geo) (b : GRW) (x : ℝ) (Q : Pt) :=
  exp x * b.R * height E Q

def pivot (E : Geo) (K : NF) (Q P : Pt) (B : Box) (a : ℝ) (v : K.Pl) :=
  a * B.band.lower * depth E K Q P v

open scoped Round
variable {b : GRW} {r : Round b} (j : r.J) {l : Filter Pt}

def pivotRate (r : Round b) (a : ℝ) :=
  (1 - (r.N:ℝ)^(-0.5:ℝ)) * a / b.R

lemma pivot_pay {a : ℝ} (ha : 0 ≤ a) :
    pay r * (a / b.R) ≤ pivotRate r a := by
  rw [pivotRate, mul_div_assoc]
  apply mul_le_mul_of_nonneg_right _ (by money)
  money

lemma pivot_aux (i : Fin b.g) :
    1 - auxErr r ≤ pivotRate r (b.R - r.ap j i) := by
  rw [pivotRate, mul_div_assoc]
  rw [← mul_one ((1 - _) * (_ / _))]
  rw [sub_div, div_self (by money)]
  exact (near3 (by money) (by money) (by money) (by money) (by money)).le

lemma Escape.pivot (esc : Escape E K (r.N:ℝ)⁻¹ l)
    {P : Pt} (hP : P ∈ Defined E K.field)
    (x : ℝ) (B : Box) (hB : x - r.ell j ≤ B.band.lo)
    {a m : ℝ} (ha : 0 < a) (hm : m ≤ pivotRate r a)
    {ok : K.Pl → Prop} (hok : ∀ᶠ v in cofinite, ok v) :
    ∀ᶠ Q in l,
      Pool (fun v => K.wt v * pivot E K Q P B a v)
        (pointM E b x Q * m)
        (fun v => ok v ∧ 0 < depth E K Q P v) := by
  filter_upwards [esc.rich hP hok, esc.high.eventually (eventually_ge_atTop 0)] with Q rich hQ
  obtain ⟨_,s,good,sum⟩ := rich
  refine ⟨s,good,?_⟩
  have near : 1-(r.N:ℝ)^(-0.5:ℝ) ≤
      exp (B.band.lo - x) * (1-(r.N:ℝ)⁻¹) := by
    rw [← mul_one (_ * _)]
    apply le_of_lt (near3 (by money) (by money) _ (by money) (by money))
    exact le_trans (by money only [hB]) (add_one_le_exp _)
  calc
    _ ≤ pointM E b x Q * pivotRate r a :=
      mul_le_mul_of_nonneg_left hm (by unfold pointM; positivity)
    _ = (a * exp x * height E Q) * (1-(r.N:ℝ)^(-0.5:ℝ)) := by
      have nz : (b.R:ℝ) ≠ 0 := by money
      unfold pivotRate pointM
      field_simp
    _ ≤ (a * exp x * height E Q) * _ :=
      mul_le_mul_of_nonneg_left near (by positivity)
    _ = (a*B.band.lower) * ((1-(r.N:ℝ)⁻¹) * height E Q) := by
      rw [exp_sub]
      unfold Band.lower
      field_simp
    _ ≤ _ := by
      apply (mul_le_mul_of_nonneg_left sum (mul_nonneg ha.le B.band.lower_pos.le)).trans_eq
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl (fun v _ => by unfold Move.pivot; ring)

end OAI.NumberTheory.BSD.C04.G.Move

end
