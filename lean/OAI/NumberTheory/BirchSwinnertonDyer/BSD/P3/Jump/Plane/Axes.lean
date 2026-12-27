module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Jump.Plane

/-! # Coordinate inequalities and orders on planes

We use the following face rules in any lens:

* X frequency upper bounds are ordinary degree bounds (`degX`).
* X lower bounds are order in the bow (`order`).
* Y lower bounds are rod order (`orderY`).

For independent forms we also have:

* X order is the unary rod order (`orderX`).
* Y upper bounds are degree bounds (`degY`).

-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open Filter Set _root_.CategoryTheory CategoryTheory

namespace BSD.P3.Jump
open SharedCat Common.Hodge Marker

variable {p : Nat.Primes}

namespace Plane

variable {C : Type*} [Category* C] [Abelian C] [Length C] [Length.Complete C]
    {W : Window p C} (P : Plane W) (B : Bow p) (S R : Rod p)

def orderZone : Region p := fun n x y =>
  Bound (P.x.σ p n * B.d n) (B.apply n x y) ∧ Bound 0 y

/-- Order bound for the bow, in frequency units (not factor counts). -/
def order := P.test (P.orderZone B)

lemma order_anti : Antitone (P.order B) := P.test_anti _

lemma order_rod (d) : P.order (.rod S) d = W.order P.x S d := by
  rw [W.order_cloud _ _ zero_lt_one,one_mul]
  simpa only [one_mul] using! (P.test_x (fun n x =>
    Bound (P.x.σ p n * S.d n) (S.apply n x)) d).symm

lemma order_stable {t : Track} (hx : t.key ≠ P.x.key) (hy : t.key ≠ P.y.key) (d) :
    (W.pad t).Stable (P.order B d) := P.test_stable hx hy _ _


namespace Lens

variable {P B S R} (c : P.Lens B R)

lemma order (d) : c.chart.Face (P.order B d) (fun x => d ≤ x false) :=
  (c.test_as _ 1 0 d (by simp [region,orderZone])).congr (by simp)

lemma degX (d) : c.chart.Face (P.padX.deg d) (fun x => x false ≤ d) := by
  rw [W.deg_cloud]
  rw [P.test_x (fun n x => Bound (- P.x.σ p n) x)]
  refine (c.test_as _ (-1) 0 (-d) (Eventually.of_forall fun n x y => ?_)).congr (by simp)
  simp only [region,neg_one_mul,zero_mul,Rod.unit]
  have h := (P.x.σ_pos p n).le
  exact and_congr_left fun hy => (B.big n (neg_nonpos.mpr h)
    (by rw [zero_mul]; exact mul_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity))
    x hy).symm

lemma orderY (d) : c.chart.Face (W.order P.y R d) (fun x => d ≤ x true) := by
  rw [W.order_cloud _ _ zero_lt_one]
  simp only [one_mul]
  rw [P.test_y (fun n y => Bound (P.y.σ p n * R.d n) (R.apply n y))]
  refine (c.test_as _ 0 1 d (Eventually.of_forall fun n x y => ?_)).congr (by simp)
  simp only [region,zero_mul,one_mul]
  refine and_congr_left fun hy => (B.unit _ _ ((R.unit ..).mp (hy.mono ?_))).symm
  exact mul_nonneg (P.y.σ_pos p n).le (by positivity)


lemma blade (d) : c.chart.Blade (P.padX.deg d) (P.order B d) :=
  Chart.Face.blade_axis false d (c.degX d) (c.order d)

lemma orderX (c : P.Lens (.rod S) R) (d) :
    c.chart.Face (W.order P.x S d) (fun x => d ≤ x false) := by
  rw [← P.order_rod]
  exact c.order d

lemma degY (c : P.Lens (.rod S) R) (d) :
    c.chart.Face (P.padY.deg d) (fun x => x true ≤ d) := by
  rw [W.deg_cloud]
  rw [P.test_y (fun n y => Bound (- P.y.σ p n) y)]
  refine (c.test_as _ 0 (-1) (-d) (Eventually.of_forall fun n x y => ?_)).congr (by simp)
  simp only [region,neg_one_mul,zero_mul,Bow.apply,Rod.unit]
  exact and_congr_right fun _ => (R.big n (neg_nonpos.mpr (P.y.σ_pos p n).le) y).symm

lemma vanX {a} (c : P.Lens (.rod (.root a)) R) (d) :
    c.chart.Face (P.padX.van a.val d) (fun x => d ≤ x false) := by
  rw [← W.order_root]
  exact c.orderX d

lemma vanY {a} (c : P.Lens B (.root a)) (d) :
    c.chart.Face (P.padY.van a.val d) (fun x => d ≤ x true) := by
  rw [← W.order_root]
  exact c.orderY d


lemma bandX (c : P.Lens (.rod (.root 0)) R) (I) :
    c.chart.Face (P.padX.band I) (fun x => I.fst ≤ x false ∧ x false ≤ I.snd) := by
  rw [Console.band_eq, inf_comm]
  exact (c.vanX _).inf (c.degX _)

lemma bandY (c : P.Lens (.rod S) (.root 0)) (I) :
    c.chart.Face (P.padY.band I) (fun x => I.fst ≤ x true ∧ x true ≤ I.snd) := by
  rw [Console.band_eq, inf_comm]
  exact (c.vanY _).inf (c.degY _)

lemma tayX {a} (c : P.Lens (.rod (.root a)) R) {f H} (hf : f ∈ c.frame)
    (hp : c.chart.Forces f H) (d) :
    c.chart.Forces (P.padX.tay a.val d ❯ f) H :=
  (Chart.Face.blade_axis false d (c.degX _) (c.vanX _)).preserves hf
    (P.padX.apply_tay ..) (P.padX.sub_tay ..) hp

lemma tayY {a} (c : P.Lens (.rod S) (.root a)) {f H} (hf : f ∈ c.frame)
    (hp : c.chart.Forces f H) (d) :
    c.chart.Forces (P.padY.tay a.val d ❯ f) H :=
  (Chart.Face.blade_axis true d (c.degY _) (c.vanY _)).preserves hf
    (P.padY.apply_tay ..) (P.padY.sub_tay ..) hp

lemma total_rod (c : P.Lens (.rod S) R) {m} (hm : 0 ≤ m) (d) :
    c.chart.Face (P.total m d) (fun x => m * x false + x true ≤ d) :=
  c.total (P.valid_rod _ hm) d

end Lens


/-- Total order at a point. -/
def point (a b : Center p) :=
  P.test (fun n x y => Bound (P.x.σ p n) (x - a.val n) ∧ Bound (P.y.σ p n) (y - b.val n))

lemma point_swap (a b d) : P.swap.point a b d = P.point b a d :=
  (P.test_swap _ _).trans (P.test_congr (Eventually.of_forall fun _ _ _ => and_comm) _)

lemma Lens.point {P : Plane W} {a b} (c : P.Lens (.rod (.root a)) (.root b)) (d) :
    c.chart.Face (P.point a b d) (fun x => d ≤ x false + x true) :=
  (c.test_as _ 1 1 d (by simp [region,Bow.d,Bow.apply])).congr (by simp)

/-- Homogeneity for m-weighted total degree. -/
structure Homog (m : ℝ) : Prop extends P.Valid B m where
  region_iff (n x y) :
    P.region B (.root 0) m 1 n x y ↔ P.raw m 1 n x y

lemma homog_zero {m} (hm : 0 ≤ m) : P.Homog (.rod (.root 0)) m :=
  ⟨P.valid_rod _ hm, by simp [region,Bow.d,Bow.apply,raw]⟩


lemma homog_graph (d : Expo) (e : ℕ) (a) {m} (hm : 0 ≤ m)
    (h : ∀ n, P.y.σ p n * e = m * P.x.σ p n * (d n).val) :
    P.Homog (.graph d e a 0) m := by
  refine ⟨⟨hm,fun n => (h n).le⟩,fun n x y => ?_⟩
  simp [region,Bow.d,Bow.apply,raw]
  intro hy
  rw [Bound.sub_iff]
  · exact Bound.pow_iff (d n).prop
  · simpa [mul_comm (e : ℝ),h] using (a.bound n).mul (hy.pow e)

namespace Lens

variable {P B} (c : P.Lens B (.root 0)) {m : ℝ}

lemma initial (h : P.Homog B m) (d) :
    c.chart.Face (P.initial m d) (fun x => d ≤ m * x false + x true) :=
  (c.test_as _ m 1 _ (Eventually.of_forall fun _ _ _ =>
    (h.region_iff ..).symm)).congr (by simp)

lemma blade_total (h : P.Homog B m) (d) :
    c.chart.Blade (P.total m d) (P.initial m d) :=
  Chart.Face.blade (xy m 1) (fun e => one_ne_zero (congrFun e true)) d
    ((c.total h.toValid d).congr (by simp [dot_xy]))
    ((c.initial h d).congr (by simp [dot_xy]))

end Lens

abbrev mono := P.rect (.root 0) (.root 0)


/-- Length per unit area. -/
def density := len W.room / (P.x.A * P.y.A)

lemma swap_density : P.swap.density = P.density := by
  rw [density,density,mul_comm]; rfl

lemma density_nonneg : 0 ≤ P.density :=
  div_nonneg (len_nonneg _) (mul_nonneg (P.tracks.pos false).le (P.tracks.pos true).le)

lemma density_area : P.x.A * P.y.A * P.density = len W.room :=
  mul_div_cancel₀ _ (mul_pos (P.tracks.pos false) (P.tracks.pos true)).ne'

lemma Lens.size_box {P : Plane W} {B R} (c : P.Lens B R) {d e U}
    (hf : c.chart.Face U (fun x => x false ≤ d ∧ x true ≤ e))
    (hd : 0 ≤ d) (he : 0 ≤ e)
    (h : ∀ x, (0 ≤ x false ∧ 0 ≤ x true) → (x false ≤ d ∧ x true ≤ e) →
      x ∈ c.chart.domain) :
    size (U ⊓ c.frame) = d * e * P.density := by
  have eq : {x ∈ c.chart.domain | x false ≤ d ∧ x true ≤ e} = Icc 0 (xy d e) := by
    refine Set.ext fun x => ?_
    refine ⟨fun ⟨hx,hx',hx''⟩ => ⟨hx.1.1,(fun | false => hx' | true => hx'')⟩,fun ⟨hx,hy⟩ => ?_⟩
    exact ⟨h x ⟨hx false,hx true⟩ ⟨hy false,hy true⟩,hy false,hy true⟩
  refine hf.size_eq.trans ?_
  rw [eq,frac.box le_rfl (fun | false => hd | true => he) ((h (xy d e) ⟨hd,he⟩ ⟨le_rfl,le_rfl⟩).1.2)]
  rw [Fintype.prod_bool,density]
  simp only [xy_false,xy_true,Pi.zero_apply,sub_zero]
  change e / P.y.A * (d / P.x.A) * _ = _
  ring

def box (d e) := P.padX.deg d ⊓ P.padY.deg e

lemma size_box {d e} (hd : 0 ≤ d) (he : 0 ≤ e) (hd' : d ≤ P.x.A) (he' : e ≤ P.y.A) :
    size (P.box d e) = d * e * P.density := by
  rw [← inf_top_eq (P.box d e)]
  exact P.mono.size_box ((P.mono.degX d).inf (P.mono.degY e)) hd he
    (fun x hx h => (rect_domain x).mpr ⟨hx,h.1.trans hd',h.2.trans he'⟩)

open FM

variable {m d e M : ℝ} {f : El W.room}

lemma mem_total (hm : 0 ≤ m) (hx : f ∈ P.padX.deg d) (hy : f ∈ P.padY.deg e)
    (h : m*d + e ≤ M) : f ∈ P.total m M :=
  (P.mono.total_rod hm _).get (mem_top _)
    (((P.mono.degX d).gives hx).and ((P.mono.degY e).gives hy))
    fun _ _ hxy => (add_le_add (mul_le_mul_of_nonneg_left hxy.1 hm) hxy.2).trans h

lemma total_le_degY (hm : 0 ≤ m) (d) : P.total m d ≤ P.padY.deg d :=
  FM.le_iff.mpr fun {_} hf => (P.mono.degY _).get (mem_top _)
    ((P.mono.total_rod hm _).gives hf)
    fun _ hx hxy => (le_add_of_nonneg_left (mul_nonneg hm (hx.1.1 false))).trans hxy


lemma tayX_total (hm : 0 ≤ m) (a : Center p) (d) (hf : f ∈ P.total m M) :
    P.padX.tay a.val d ❯ f ∈ P.total m M := by
  let c := P.rect (.root a) (.root 0)
  exact (c.total_rod hm _).take (mem_top _)
    (c.tayX (mem_top _) ((c.total_rod hm _).gives hf) d)

lemma tayY_total (hm : 0 ≤ m) (a : Center p) (d) (hf : f ∈ P.total m M) :
    P.padY.tay a.val d ❯ f ∈ P.total m M := by
  let c := P.rect (.root 0) (.root a)
  exact (c.total_rod hm _).take (mem_top _)
    (c.tayY (mem_top _) ((c.total_rod hm _).gives hf) d)

lemma total_top (hm : 0 ≤ m) (h : m * P.x.A + P.y.A ≤ M) : P.total m M = ⊤ :=
  top_unique (FM.le_iff.mpr fun {_} _ => P.mem_total hm
    (by rw [Console.deg_top]; exact mem_top _; exact le_rfl)
    (by rw [Console.deg_top]; exact mem_top _; exact le_rfl) h)

lemma total_zero (hm : 0 ≤ m) : P.total m 0 = ⊥ :=
  bot_unique ((P.total_le_degY hm _).trans_eq (P.padY.deg_bot le_rfl))

end Plane
end BSD.P3.Jump

end OAI.NumberTheory.BirchSwinnertonDyer
