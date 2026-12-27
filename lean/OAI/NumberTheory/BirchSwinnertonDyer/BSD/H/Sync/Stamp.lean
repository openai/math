module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Sync.Etching
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Sync.Stock.Sky
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H2.Trap

/-!
# Realizing matrix markings

We widen a ternary graph to include the dyadic scalar, so that
the four-column constructor applies and gives a synchronized
priced ray. We peel by grading; inside the full cone the narrower
graph ray is exactly the projection. Thus the price descends,
with the appropriate dimension renormalization.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Sync


open H2 Approx Row CAT
open _root_.Filter Filter Topology CategoryTheory MonoidalCategory
open BSD.P2 (Level)
open scoped NumberField
open Raw
set_option maxHeartbeats 40000

private lemma complementary {G : Rig} {X : Raw G} [X.AllTight]
    {A : G} {a b x y : X.pt A} (lx : a ≤ x) (ly : a ≤ y)
    (ux : x ≤ b) (uy : y ≤ b)
    (e : dist x y = dist a b) : x ⊓ y = a ∧ x ⊔ y = b := by
  have h := dist_sq_add_of_le (le_inf lx ly) (inf_le_left.trans ux)
  have k := dist_sq_add_of_le (x := x ⊓ y) (inf_le_left.trans le_sup_left) (sup_le ux uy)
  rw [dist_comm (_ ⊓ _) (_ ⊔ _), (near _ _).dist_sup_inf, e] at k
  constructor
  · rw [← dist_eq_zero, dist_comm]
    apply sq_eq_zero_iff.mp
    linarith only [h,k,
      sq_nonneg (dist a (x ⊓ y)), sq_nonneg (dist (x ⊔ y) b)]
  · rw [← dist_eq_zero]
    apply sq_eq_zero_iff.mp
    linarith only [h,k,
      sq_nonneg (dist a (x ⊓ y)), sq_nonneg (dist (x ⊔ y) b)]

variable {F : Level} {D : Stock F}

namespace Stock
variable {A B C X Y T : G F} {b : ℝ}

namespace Flies

variable {s : SumFrame A B X} {g : InkMat A B} {x : D.sky.pt X}
  (h : D.Flies x (Line.path D s g b)) (hb : 0 < b)
include h

lemma volume_line : vol x = share A B * b :=
  h.volume (.of_forall fun _ _ _ => by simp [Line.path, Line.vol])

include hb

lemma over : Over s.swap b x := by
  have lx := flies_zero.le h (fun _ ht => .of_forall fun _ _ _ =>
    Line.nonneg _ _ _ _ (mul_nonneg hb.le ht))
  have ux := h.le (flies_zero.shift b) (fun t ht => .of_forall fun _ _ _ => by
    rw [mul_comm t b]
    exact Line.bound _ _ _ _ (mul_nonneg hb.le ht))
  let y : D.sky.pt X := s⟬0,H2.shift b 0⟭
  have ly : 0 ≤ y := by
    simpa [y] using blk_mono (X := D.sky) s (x := 0) le_rfl (le_shift_self hb.le 0)
  have uy : y ≤ H2.shift b 0 := by
    rw [← blk_zero _ s, ← blk_shift]
    exact blk_mono _ (le_shift_self hb.le 0) le_rfl
  have e : Dist.dist x y = b :=
    h.dist (flies_zero.blk (flies_zero.shift b) s) (fun t ht => .of_forall fun _ _ _ => by
      rw [mul_comm t b]
      exact Line.apart _ _ _ _ (mul_nonneg hb.le ht))
  obtain ⟨i,u⟩ := complementary lx ly ux uy (by
    rw [e,dist_comm]
    simp [dist_shift_self,abs_of_pos hb])
  constructor
  · rw [blk_swap]; exact i
  · rw [blk_swap]; exact u
  · rw [h.volume_line, mul_left_comm, ← sq]
    have d : Dist.dist (ev 1 x) 0 = √(share A B * b^2) :=
      (h _ zero_le_one).dist_eq has_zero (.of_forall fun _ _ _ => by
        simp only [stop, Line.path, mul_one]
        rw [← Real.sqrt_sq dist_nonneg, Line.norm])
    rw [dist_comm, norm_ev zero_le_one, one_mul] at d
    rw [d,Real.sq_sqrt (mul_nonneg (share_pos ..).le (sq_nonneg _))]

end Flies

lemma Hovers.over {s : SumFrame A B X} {g : InkMat A B}
    {x : D.hall.gen.pt X} (h : D.Hovers x (Line.path D s g b)) (hb : 0 < b) :
    Over s.swap b x := by
  have o := h.flies.over hb
  exact ⟨Subtype.ext o.inter, Subtype.ext o.union,o.moment⟩

section Peel

open Reg (mat)
variable {s : SumFrame A B X} {t : SumFrame X C Y} {r : SumFrame B C T}
  {g : InkMat A B} {j : InkMat A T}

private lemma peel_line {y : D.sky.pt Y}
    (wide : D.Flies y (Line.path D (t.assoc s r) j b))
    (e : mat r.fst ◆ j = g) (hb : 0 < b) :
    D.Flies (prj t y) (Line.path D s g b) := by
  obtain ⟨x,hx⟩ := (Line.stem D s g hb).flies
  have car : Carry y t.fst x := wide.carry hx (fun _ hu => .of_forall fun _ _ _ =>
    Line.carry _ _ _ _ (mul_nonneg hb.le hu) _ _ _ (.of_forall fun _ => by
      rw [Line.peel _ _ _ _ _ e,Line.test_col];rfl))
  have le : prj t y ≤ x := by
    refine carry_id.mp ?_
    refine (Raw.grade t y).push.mpr ?_
    simpa only [Category.comp_id] using car

  have rst_y : rst t y = 0 := by
    have o := wide.over hb
    have h := congrArg (rst t) o.inter
    have axis : (shift b 0 : D.sky.pt T) = r⟬shift b 0,shift b 0⟭ := by
      rw [blk_shift,blk_zero]
    rw [blk_swap,restr_inf,axis,blk_assoc,restr_blk,restr_zero] at h
    have upper := D.sky.restr_mono t o.le
    rw [restr_shift,restr_zero] at upper
    rwa [inf_eq_left.mpr upper] at h
  have volume_eq : vol (prj t y) = vol x := by
    apply mul_left_cancel₀ (wt_pos X).ne'
    have m := wt_vol_grade t y
    rw [rst_y,vol_zero,mul_zero,add_zero,wide.volume_line,
      ← mul_assoc,(t.assoc s r).wt_share] at m
    rw [m,hx.volume_line,← mul_assoc,s.wt_share]
  rwa [(near _ _).eq_of_vol le volume_eq]

lemma Hovers.peel {y : D.hall.gen.pt Y}
    (wide : D.Hovers y (Line.path D (t.assoc s r) j b))
    (e : mat r.fst ◆ j = g) (hb : 0 < b) :
    D.Hovers (prj t y) (Line.path D s g b) :=
  peel_line wide.flies e hb

end Peel

def Voucher (D : Stock F) (w : D.Path X) (k : ℝ) :=
  ∃ x, D.Hovers x w ∧ D.hall.h x ≤ ↑(k / wt X : ℝ)

lemma voucher_gen (D : Stock F) {w : D.Path X} {k} (h : Gen w (k / wt X)) :
    D.Voucher w k :=
  (D.hovers_gen h).imp fun _ e => ⟨e,e.price h⟩

lemma Voucher.peel {s : SumFrame A B X} {t : SumFrame X C Y} {r : SumFrame B C T}
    {g : InkMat A B} {j : InkMat A T} {k}
    (wide : D.Voucher (Line.path D (t.assoc s r) j b) k)
    (e : Reg.mat r.fst ◆ j = g) (hb : 0 < b) :
    D.Voucher (Line.path D s g b) k := by
  obtain ⟨y,h,p⟩ := wide
  refine ⟨_,h.peel e hb,(Cost.smul_le_iff (shareN_ne X C)).mp ?_⟩
  apply (le_add_of_nonneg_right ?_).trans ((D.hall.h_grade t y).trans (p.trans ?_))
  · simpa using Cost.smul_le (D.hall.h_nonneg (rst t y)) (shareN C X)
  rw [Cost.smul_coe,coe_shareN,WithTop.coe_le_coe,
    ← t.wt_share,mul_div_assoc']
  rw [mul_comm (wt Y),mul_div_mul_left _ _ (share_pos ..).ne']

open Classical in
def request (D : Stock F) (w : D.Path X) : D.hall.gen.pt X :=
  if h : ∃ x, D.Hovers x w then h.choose else 0

lemma Voucher.honored {w : D.Path X} {k} (h : D.Voucher w k) :
    D.Hovers (D.request w) w := by
  have e : ∃ x, D.Hovers x w := h.imp fun _ => And.left
  rw [request,_root_.dite_eq_left e]
  exact e.choose_spec

lemma Voucher.price {w : D.Path X} {k} (h : D.Voucher w k) :
    D.hall.h (D.request w) ≤ ↑(k / wt X : ℝ) := by
  obtain ⟨x,e,m⟩ := id h
  rw [h.honored.unique e]
  exact m

end Stock

namespace Etching

open Mat

variable (p : Etching D) {r : Rate} {M N : Family F r} {a : ℕ → F} {w : ℝ}

lemma pair_voucher (hM : Eligible p.speed M) (hN : Eligible p.speed N)
    (hw : 0 < w) (mx : Mat.Lead p.speed a M w) (ny : Mat.Lead p.speed a N w) :
    D.Voucher (p.pair M N) (p.b^2*w) := by
  have wtQ : wt (p.Q r) = 4 := by
    unfold wt
    change ((4:ℕ) : ℝ) = _
    norm_num
  have h : D.Voucher (p.extra M N a) (p.b^2*w) := by
    apply D.voucher_gen
    rw [wtQ]
    exact p.generated hM hN hw mx ny
  unfold extra wide at h
  exact h.peel (p.drop_three ..) p.pos

lemma graph_voucher (hM : Eligible p.speed M)
    (hw : 0 < w) (mx : Mat.Lead p.speed a M w) :
    D.Voucher (p.graph M) (p.b^2*w) := by
  have h := p.pair_voucher hM hM hw mx mx
  unfold pair long at h
  exact h.peel (p.drop_two ..) p.pos

lemma pair_point (hM : Eligible p.speed M) (hN : Eligible p.speed N) :
    D.Hovers (D.request (p.pair M N)) (p.pair M N) := by
  obtain ⟨_,_,hw,mx,ny⟩ := common_lead hM hN
  exact (p.pair_voucher hM hN hw mx ny).honored

lemma graph_point (hM : Eligible p.speed M) :
    D.Hovers (D.request (p.graph M)) (p.graph M) := by
  obtain ⟨_,_,_,hw,mx⟩ := hM.exists_lead
  exact (p.graph_voucher hM hw mx).honored

lemma calibrate (s : D.Spot) {t}
    (ha : Tag p.speed a) (d : Deep p.speed a s.val w) (ht : 0 < t) (lt : t < w) :
    D.hall.R s.val (CAT.scale t (D.request (p.graph (times 1 a)))) =
      (p.double 1)⟬0,shift (p.b*t) 0⟭ := by
  refine ((p.graph_point ha).hears_scale s ht.le).eq
    ((D.heard_zero s).blk ((D.heard_zero s).shift _) (p.double 1)) ?_
  filter_upwards [eventually_tick.mp (p.sharp ha d ht lt)] with n hi r
  unfold Stock.stop graph Line.path
  rw [Line.flat (p.short 1) (p.castM (times 1 a)) D.σ (v := s.val) ⟨n,r⟩
    (mul_nonneg p.pos.le ht.le) hi, short, blk_swap]

lemma apply : Nonempty (Mark (D.s : Set (FPlace F)) D.hall.toSystem D.hall.h p.b) := by
  exact ⟨{
    toSpine := p.spine
    speed := p.speed
    graph M := D.request (p.graph M)
    pair M N := D.request (p.pair M N)
    over_graph hM := (p.graph_point hM).over p.pos
    over_pair hM hN := (p.pair_point hM hN).over p.pos
    carry hM hN hL h :=
      (p.pair_point hM hN).carry (p.graph_point hL) (fun t ht =>
        (eventually_tick.mp (p.push hM hN hL h)).mono fun _ k _ _ =>
          Line.carry _ _ _ _ (mul_nonneg p.pos.le ht) _ _ _ k)
    scalar r a h :=
      (p.graph_point (h.times r)).eq
        ((Stock.hovers_zero.ten (p.graph_point h)).act _) (fun t ht =>
        .of_forall fun _ _ _ => p.scalar _ _ _ _ ht)
    calibration hv _ _ _ := p.calibrate ⟨_,hv⟩
    price_graph := by
      intro r M a w hM hw mx
      have wtB : wt (p.B r) = 2 := by
        unfold wt
        change ((2:ℕ):ℝ) = _
        norm_num
      rw [← wtB]
      exact (p.graph_voucher hM hw mx).price
    price_pair := by
      intro r M N a w hM hN hw mx ny
      have wtC : wt (p.C r) = 3 := by
        unfold wt
        change ((3:ℕ):ℝ) = _
        norm_num
      rw [← wtC]
      exact (p.pair_voucher hM hN hw mx ny).price
  }⟩

end Etching

lemma Stock.markable (D : Stock F) :
    Markable (D.s : Set (FPlace F)) D.hall.toSystem D.hall.h :=
  fun b hb => Etching.apply (D := D) ⟨b,hb⟩

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Sync
