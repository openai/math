module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Long.Scene.TierWork
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Long.Scene.Yield
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Harvest
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Product
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# Moving boundary tests

On the path sector we already fixed narrow slots for every root.
When testing a leaf against one of the roots, use the unary test
against that slot's *upper* endpoint (strict inequality).
On disagreement the leaf is itself in that closed slot.
This charges a rank factor of order 1/T³ per leaf, so we
can afford the simultaneous root tests.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Long.Scene

open CategoryTheory P3.Stars P4
open Depth Depth.RankCat _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound Rack Real

section
variable (s : Scene) (v : Strip)

open MeasureTheory Set in
private lemma mass_upper {w : Window} {a b c : ℝ} (hab : a ≤ b)
    (supp : ∀ x, 0 < w x → x ∈ Icc a b)
    (bound : ∀ x, w x ≤ c) : w.mass ≤ c * (b-a) := by
  have hs : ∀ x ∉ Icc a b, w x = 0 := fun x hx =>
    (w.nonneg x).eq_or_lt.resolve_right (fun h' => hx (supp x h')) |>.symm
  rw [Window.mass, ← setIntegral_eq_integral_of_forall_compl_eq_zero hs]
  calc
    _ ≤ ∫ _x in Icc a b, c :=
      setIntegral_mono_on w.integrable.integrableOn
        (integrableOn_const measure_Icc_lt_top.ne) measurableSet_Icc (fun x _ => bound x)
    _ = _ := by rw [setIntegral_const, Real.volume_real_Icc_of_le hab, smul_eq_mul, mul_comm]

def factor := 4000 * s.g.T⁻¹ ^ 3

def fee : Gate := .intervalCut v.lo v.hi (s.g.T⁻¹ ^ 2) (pow_pos s.g.inv_T_pos _)
def thin : Window := (s.fee v).wind s.g.shape.V

lemma thin_mass (wm : v.width ≤ s.g.T⁻¹ ^ 2) :
    (s.thin v).mass / b₀ ≤ s.factor := by
  let d := s.g.T⁻¹ ^ 2
  have dp : 0 < d := pow_pos s.g.inv_T_pos _
  rw [div_le_iff₀ b₀_pos]
  apply le_trans (mass_upper (show v.lo - d ≤ v.hi + d by linarith [v.le]) ?_
    (fun x => ((s.fee v).wind_le _ x).trans (s.g.shape.V_bound x)))
  · have p := s.g.pos
    have b := b₀_pos
    change v.hi - v.lo ≤ d at wm
    calc
      _ ≤ unitHeight s.g.T * 1000 * (3*d) :=
        mul_le_mul_of_nonneg_left (by linarith) (by unfold unitHeight; positivity)
      _ = _ := by unfold unitHeight d factor; rw [div_eq_mul_inv,mul_inv_rev]; ring
  · intro x h
    exact Set.Ioo_subset_Icc_self ((Window.plateau_pos dp).mp
      (pos_of_mul_pos_right h (s.g.shape.V.nonneg x)))

lemma power {k : ℕ} {L : ℝ} (h : L * spiral s.g.T ≤ k) :
    s.factor ^ k ≤ exp (-L * pace s.g.T) := by
  have p := s.g.pos
  have x : pace s.g.T ≤ 2 * s.g.T := by
    rw [pace,abs_of_pos p]; linarith [s.g.one_le]
  have one : s.factor ≤ exp (- logpace s.g.T) := by
    rw [Real.exp_neg, ← one_div, factor, inv_pow, ← div_eq_mul_inv,
      div_le_div_iff₀ (by positivity) (exp_pos _),one_mul,
      logpace,exp_add, exp_log (pace_pos _)]
    calc
      _ ≤ 4000 * (4 * (2 * s.g.T)) := by
        gcongr
        have z := Real.add_one_le_exp (-(1/2))
        rw [Real.exp_neg, ← one_div, le_div_iff₀ (exp_pos _)] at z
        have e := exp_add (1/2) (1/2)
        rw [add_halves] at e
        nlinarith [exp_pos (1/2)]
      _ ≤ _ := by
        rw [pow_succ]
        nlinarith [show 32000 ≤ s.g.T ^ 2 by nlinarith [s.g.large]]
  have a := mul_le_mul_of_nonneg_right h (logpace_pos s.g.T).le
  rw [mul_assoc,spiral_mul_logpace] at a
  refine (pow_le_pow_left₀ (by unfold factor; positivity) one k).trans ?_
  rw [← exp_nat_mul,exp_le_exp]; linarith

end

open Finset

variable {C : Type*} [Category* C] [Preadditive C]
  {s : Scene} {J : Type} {p : Page}

lemma rim_bound [Fintype J] [RankCat C] (b : s.Booth C) (q : CubeRack b₀ b.Y)
    (leaf : J → s.Node) (inj : Function.Injective leaf)
    (v : J → Strip) (wm : ∀ j, (v j).width ≤ s.g.T⁻¹ ^ 2)
    (A : s.Region)
    (near : ∀ z ∈ A, ∀ j, s.time (leaf j) z ∈ Set.Icc (v j).lo (v j).hi) :
    rk (b.cut A) ≤ rk (𝟙 b.X) * s.factor ^ Fintype.card J := by
  classical
  let a j := s.axis (leaf j)
  have H : Harvest s.base a :=
    ⟨fun j => s.g.market_leaf (leaf j).property,
     s.g.ordinary.injective.comp (Subtype.val_injective.comp inj)⟩
  have le (j) : s.thin (v j) ≤ s.base.wind (a j) := (s.fee (v j)).wind_le _
  have clip : s.base.Clip (H.pick le) A.set := by
    refine ⟨H.shrink le,A.sec,fun z h i _ => ?_⟩
    by_cases sel : i ∈ Set.range a
    · obtain ⟨j,rfl⟩ := sel
      rw [H.pick_wind]
      exact (congrArg (_ * ·) ((s.fee (v j)).one _ (near z h j))).trans (mul_one _)
    · rw [H.pick_wind_eq,_root_.dite_eq_right sel]
  have low : H.base.Broad s.base b₀ :=
    ⟨H.sprout,fun _ _ _ => le_trans (by linarith [b₀_pos]) s.g.v_mass⟩
  have cut : rk (b.cut A) ≤ rk (𝟙 (b.Y.obj (H.pick le))) := by
    refine le_trans ?_ ((rk_comp_le_right (b.Y.arr clip.le) _).trans (rk_comp_le_left _ (b.Y.inv clip)))
    rw [Category.id_comp,q.laws.arr_inv]
    exact le_rfl
  have mid : rk (𝟙 (b.Y.obj H.base)) ≤ rk (𝟙 b.X) := by
    refine le_trans ?_ ((rk_comp_le_right (b.Y.arr low.le) _).trans (rk_comp_le_left _ (q.back low)))
    rw [Category.id_comp,q.arr_back]
  have set : (H.pick le).face \ H.base.face = univ.image a := by
    ext i
    rw [mem_sdiff,mem_image]
    exact ⟨fun h => (H.cover _ h.1 h.2).imp fun j e => ⟨mem_univ j,e⟩, by
      rintro ⟨j,_,rfl⟩; exact ⟨(H.leaf j).1,H.outside j⟩⟩
  have size := q.sprout_rank (H.sprout_pick le) .univ
  rw [q.laws.cut_univ,q.laws.cut_univ,set,prod_image H.inj.injOn] at size
  simp_rw [H.pick_wind] at size
  rw [size] at cut
  rw [← card_univ, ← prod_const]
  have pos (j) : 0 ≤ (s.thin (v j)).mass / b₀ := div_nonneg (Window.mass_nonneg _) b₀_pos.le
  exact cut.trans (mul_le_mul mid (prod_le_prod₀ (fun _ _ => pos _) fun _ _ => s.thin_mass _ (wm _))
    (prod_nonneg fun _ _ => pos _) (rk_nonneg _))

namespace Draft

variable (d : s.Draft p J) (b : s.Booth C)
  (l : J → ℕ)

def band (n) := s.bin p (d.w.a n)

lemma pos {z} (h : z ∈ d.A) (n) :
    s.time (d.w.r n) z ∈ Set.Icc (d.band n).lo (d.band n).hi :=
  (d.band n).bound (Path.on_trace h n)

def coast (j : J) : s.Region where
  set := s.time (d.leaf j) ⁻¹' Set.Ioi (d.band (l j)).hi
  sec := (BoxSector.gt (s.here _) s.probe _).isSector

lemma coast_box (j) : BoxSector s.sheet s.g.probe (d.coast l j).set :=
  .gt (s.here _) s.probe _

lemma back {z j} (h : z ∈ d.A) (c : z ∈ d.coast l j) :
    z ∈ d.fence j (l j) :=
  first_of_lt ((d.pos h _).2.trans_lt c)

def core (j) := b.cut (d.coast l j)
def rim (j) := d.keep b j (l j) - d.core b l j

lemma rim_rank [RankCat C] (q : CubeRack b₀ b.Y) (L : Finset J) :
    rk (nprod L (d.rim b l) * d.cut b) ≤ rk (𝟙 b.X) * s.factor ^ L.card := by
  erw [b.cut_mix L d.A (fun j => d.fence j (l j)) (d.coast l) (fun _ _ _ h => d.back l h)]
  rw [← Fintype.card_coe]
  refine rim_bound b q _ (d.inj.comp Subtype.val_injective) (fun j : L => d.band (l j))
    (fun _ => s.slot_width ..) _ fun z h j => ?_
  have n := mem_meet.mp h.2 j j.property
  exact ⟨(d.pos h.1 _).1.trans (first_le n.1),le_of_not_gt n.2⟩

end Draft

variable [RankCat C] [Price C] {I : Type} {K : I → Type}

structure Run (g : Studio I C) (p : Page) (K : I → Type) where
  d : ∀ i, (g.s i).Draft p (K i)
  short : Sublin g.T (fun i => (d i).k)

namespace Run
variable {g : Studio I C} (w : Run g p K)

def via (v : J → I) : Run (g.via v) p (fun i => K (v i)) :=
  ⟨_,w.short.comp v⟩

lemma mask : g.Top (fun i => (w.d i).cut (g.b i)) :=
  g.trace p w.short _ g.m.market (fun _ => Subset.rfl)

include w in
lemma card (L : ∀ i, Finset (K i)) : Lin g.T (fun i => (L i).card) :=
  g.m.nat.of_le' fun i => by
    rw [Nat.abs_cast,← (g.s i).card_node,← card_univ]
    exact Nat.cast_le.mpr (card_le_card_of_injOn _
      (fun _ _ => mem_univ _) (w.d i).inj.injOn)

lemma keep (j : ∀ i, K i) (l : I → ℕ) :
    Hip g.q (fun i => (w.d i).keep (g.b i) (j i) (l i)) :=
  g.first g.m.market (fun _ => Subset.rfl) _ _

variable (l : ∀ i, K i → ℕ) (L : ∀ i, Finset (K i))

lemma rim_one (j : ∀ i, K i) :
    Hip g.q (fun i => (w.d i).rim (g.b i) (l i) (j i)) :=
  (w.keep j _).sub (g.q.hip_interval g.m.market
    (fun i => (g.s i).here _) (fun i => (g.s i).probe) (fun _ => Set.ordConnected_Ioi))

def edge (i : I) :=
  nprod (L i) ((w.d i).rim (g.b i) (l i)) * (w.d i).cut (g.b i)

lemma edge_mild : Mild g.T (w.edge l L) :=
  w.mask.mild.comp ((Affordable.nprod_paid
    (F:=fun i => (w.d i).rim (g.b i) (l i))
    ((w.via Sigma.fst).rim_one _ (fun i => i.2)).mild L).mild (w.card L).poly)

lemma edge_short (c : Sublin g.T (fun i => (L i).card)) : g.Top (w.edge l L) :=
  ((Deluxe.short_nprod (q:=g.q) (F:=fun i => (w.d i).rim (g.b i) (l i)) c
    ((w.via Sigma.fst).rim_one _ (fun i => i.2))).classy g.cap).mul w.mask

lemma edge_ok : g.Top (w.edge l L) := by
  refine Classy.of_approx (w.edge_mild l L) fun M => ?_
  let H i := (L i).card ≤ M * spiral (g.T i)
  refine ⟨fun i => if (L i).card ≤ M * spiral (g.T i) then w.edge l L i else 0,
    Classy.cases H ?_ (Classy.zero.congr fun i => (_root_.ite_eq_right i.2).symm),fun i => ?_⟩
  · refine ((w.via (fun i : Subtype H => i.val)).edge_short _ _ ?_).congr fun i => (_root_.ite_eq_left i.2).symm
    exact ((sublin_spiral _).const_mul M).of_le fun i => by
      rw [Nat.abs_cast]
      exact le_trans i.2 (le_abs_self _)
  · beta_reduce
    split
    · rw [sub_self,rk_zero]; positivity
    · next hi =>
      erw [sub_zero]
      rw [abs_of_nonneg (show 0 ≤ g.cap i from rk_nonneg _)]
      exact ((w.d i).rim_rank _ _ (g.q.here.cube i) _).trans
        (mul_le_mul_of_nonneg_left ((g.s i).power (le_of_not_ge hi)) (rk_nonneg _))

lemma core :
    g.Top (fun i => nprod (L i) ((w.d i).core (g.b i) (l i))) :=
  (g.q.classy_box _ g.m.market (fun i => BoxSector.biInter (g.s i).probe
    (fun j (_ : j ∈ L i) => (w.d i).coast_box (l i) j))).congr fun i =>
      (g.b i).cut_meet (L i) _

lemma keeps :
    g.Top (fun i =>
      nprod (L i) (fun j => (w.d i).keep (g.b i) j (l i j)) * (w.d i).cut (g.b i)) := by
  classical
  let v : Subsets L → I := Sigma.fst
  refine (classy_expand (q:=g.q) (base:=g.cap)
    (f:=fun i => (w.d i).core (g.b i) (l i))
    (g:=fun i => (w.d i).rim (g.b i) (l i))
    (w.card L) (fun i => (w.d i).cut (g.b i))
    (fun i _ _ _ _ _ => (g.b i).cut_comm ..)
    (fun i _ _ _ _ _ => .sub_left
      (.sub_right ((g.b i).cut_comm ..) ((g.b i).cut_comm ..))
      (.sub_right ((g.b i).cut_comm ..) ((g.b i).cut_comm ..)))
    (fun i _ _ _ _ _ => .sub_right ((g.b i).cut_comm ..) ((g.b i).cut_comm ..))
    ((w.via v).core _ _)
    ((w.via v).edge_ok _ _)).congr fun i => ?_
  simp only [Draft.rim,add_sub_cancel]

end Run
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Long.Scene
