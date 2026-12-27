module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Grid.Entropy.Features
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Grid.Entropy.Conic
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Grid.Upgrade

/-!
Expression scaling; cone scores. In the interface of Conic, our sectors
are expressions admitting a normalized loss and lower bound.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Subobject
open scoped ENNReal
namespace BSD.P2.Grid.Entropy
open Probe RAb SharedCat

open Radiant
open scoped Rate
open Filter Topology

variable {Q : Probe.{0}} {s : Radiant Q} {S : Type*}

namespace Trays

variable (b : Trays s) [Length.Complete (LengthInf.Fin Q.RAb)]

def cut (a : Rate) (I : Span) (e : Term b.Leaf) (t : ℝ) := ((b.flag e a I).level t).cut

lemma bridge (a I e t) : b.cut a I e t = b.level (b.flag e) a (t*a.r) I := by
  simp [cut,level,a.pos.ne']

lemma combine (a r I J e t) :
    s.Product (b.cut a I e t) (b.cut r J e t) (b.cut (a+r) (I+J) e t) := by
  rw [b.bridge,b.bridge,b.bridge,Rate.add,mul_add]
  obtain ⟨_,h⟩ := b.valid e
  exact h.convex ..

lemma dominate {n : ℕ} (hn : 1 ≤ n) (a I e t) :
    rsize (b.cut a I e t) ≤ rsize (b.cut (steps n*a) (steps n • I) e t) := by
  refine s.power_size hn ?_ (UnderRoof.finite _)
  intro U x hx
  induction n, hn using Nat.le_induction with
  | base => simpa [steps_one] using hx
  | succ n hn ih =>
    rw [power_succ _ hn,steps_succ hn,add_mul,one_mul,← Span.smul_add,one_smul]
    exact b.combine _ _ _ _ _ _ hx ih

lemma int_scale {n : ℕ} (hn : 1 ≤ n) (a I e t) :
    rsize (b.cut a I e t) = rsize (b.cut (steps n*a) (steps n • I) e t) := by
  rw [← one_mul (rsize (b.cut a I e t))]
  refine upgrade (v := b.read a I) (w := b.read _ _) zero_le_one ?_
    (fun i ↦ i.bounded _ _) (fun i ↦ i.bounded _ _) ?_ ?_ e t
  · rw [one_mul]; exact (b.scale ..).symm
  · intro e t
    rw [one_mul]; exact b.dominate hn a I e t
  · intro i t
    refine ((upgrade_one zero_le_one ?_ (i.bounded _ _) (i.bounded _ _) ?_).mp ?_ t).ge
    · rw [one_mul]; exact (b.scale ..).symm
    · intro t
      rw [one_mul]; exact b.dominate hn a I (.atom i) t
    · rw [one_mul]; exact (i.mean _ n (steps_r hn) _ _).symm

lemma cut_scale (q : Rate) (a I e t) :
    rsize (b.cut (q*a) (q • I) e t) = rsize (b.cut a I e t) := by
  obtain ⟨n,m,hn,hm,w⟩ := ratio q
  rw [b.int_scale hn,b.int_scale hm a I,← mul_assoc,← mul_smul (steps n) q I,w]

lemma level_dilate (q : Rate) (a I e t) :
    rsize (b.level (b.flag e) (q*a) (q.r*t) (q • I)) =
    rsize (b.level (b.flag e) a t I) := by
  rw [level,Rate.mul,mul_div_mul_left _ _ q.pos.ne']
  exact b.cut_scale ..

variable (e : S → Term b.Leaf)

lemma collapse (D : Finset S) (h : D.Nonempty) :
    ∃ g, ∀ a I t,
      joint (b.roof a I).cut (fun i ↦ b.level (b.flag (e i)) a t I) D =
      b.level (b.flag g) a t I := by
  classical
  induction h using Finset.Nonempty.cons_induction with
  | singleton i =>
    refine ⟨e i,fun a I t ↦ ?_⟩
    rw [joint_single,inf_eq_right.mpr level_le]
  | cons i D _ _ ih =>
    obtain ⟨g,hg⟩ := ih
    refine ⟨g.inf (e i),fun a I t ↦ ?_⟩
    rw [Finset.cons_eq_insert,joint_insert,hg]
    exact (level_inf a).symm

lemma jointly (q : Rate) (a I t) (D : Finset S) :
    rsize (joint (b.roof (q*a) (q • I)).cut
      (fun i ↦ b.level (b.flag (e i)) (q*a) (q.r*t) (q • I)) D) =
    rsize (joint (b.roof a I).cut (fun i ↦ b.level (b.flag (e i)) a t I) D) := by
  rcases D.eq_empty_or_nonempty with rfl|h
  · rw [joint_empty,joint_empty,b.scale]
  · obtain ⟨g,hg⟩ := b.collapse e D h
    rw [hg,hg,b.level_dilate]

/-- Sector family for the protocol: we choose common nesting loss 1.
Any expression can be scaled by a positive constant to qualify. -/
structure Beam where
  expr : Term b.Leaf
  rule : b.Rule (b.flag expr) (-1)

variable {b}

namespace Beam

variable (e : b.Beam)

def box : Rate → ℝ → Span → Subobject s.X := b.level (b.flag e.expr)

lemma flows (a t) : s.Flows (e.box a t) := e.rule.flows a t

lemma weaken {a t u} (h : t ≤ u) (I) : e.box a u I ≤ e.box a t I :=
  b.level_anti _ _ h I

lemma nest {a c : Rate} {t u : ℝ} (h : a.r ≤ c.r) (l : u ≤ t+a.r-c.r) (I) :
    e.box a t I ≤ e.box c u I := by
  have v := e.rule.push (.incl (le_refl I)) (Rate.le.mp h) t
  rw [push_id] at v
  exact v.trans (e.weaken (by linarith) I)

lemma floor {a : Rate} {t : ℝ} (h : t ≤ -a.r) (I) :
    (b.roof a I).cut ≤ e.box a t I :=
  (e.rule.floor _ _).trans (e.weaken (by simpa using h) I)

def shift (d : Rate) : b.Beam :=
  ⟨e.expr.add (.const d.r), (rule_add e.rule (b.rule_const _)).demote (by linarith [d.pos])⟩

lemma shift_box (d a t) : (e.shift d).box a t = e.box a (t-d.r*a.r) := by
  funext I
  simp [box, level, shift, flag, Score.add_const, sub_div, a.pos.ne']

def tail (b : Trays s) : b.Beam := ⟨.const (-1),b.rule_const _⟩

lemma tail_vanish {a : Rate} {t : ℝ} (h : -a.r < t) (I) :
    (tail b).box a t I = ⊥ := by
  change b.level (fun _ _ ↦ Score.const (-1)) _ _ _ = _
  rw [level_const,_root_.ite_eq_right (by linarith)]

end Beam

lemma as_beam (x : Term b.Leaf) :
    ∃ (p : ℝ) (e : b.Beam), 0 < p ∧ ∀ a t I,
      e.box a (p*t) I = b.level (b.flag x) a t I := by
  obtain ⟨m,h⟩ := b.valid x
  obtain ⟨p,hp,hmp⟩ : ∃ p : ℝ, 0 < p ∧ -1 ≤ m*p := by
    refine ⟨(|m|+1)⁻¹, by positivity, ?_⟩
    rw [← div_eq_mul_inv, le_div_iff₀ (by positivity)]
    linarith [neg_le_abs m]
  refine ⟨p, ⟨x.scale p,(rule_scale h hp).demote hmp⟩, hp, fun a t I ↦ ?_⟩
  change b.level (fun a I ↦ (b.flag x a I).scale p) a _ I = _
  rw [level_scale a hp,mul_div_cancel_left₀ _ hp.ne']

end Trays

/-! ## Tag bisection -/

structure Tag (g : Slope) where
  I : Span
  a : Rate
  over : g.val * I.hi < a.r

namespace Tag

variable {g : Slope}

def loss (z : Tag g) := z.a.r - g.val*z.I.lo

instance : Add (Tag g) := ⟨fun z w ↦ ⟨z.I+w.I,z.a+w.a,by
  rw [Span.hi_add,mul_add,Rate.add]
  exact add_lt_add z.over w.over⟩⟩

lemma loss_add (z w : Tag g) : (z+w).loss = z.loss + w.loss := by
  simp only [loss]
  change (z.a+w.a).r - g.val*(z.I.lo+w.I.lo) = _
  rw [Rate.add]; ring

instance : SMul Rate (Tag g) := ⟨fun q z ↦ ⟨q • z.I, q*z.a, by
  rw [Span.hi_smul, mul_left_comm, Rate.mul]
  exact mul_lt_mul_of_pos_left z.over q.pos⟩⟩

lemma loss_smul (z : Tag g) (q : Rate) : (q • z).loss = q.r*z.loss := by
  simp only [loss]
  change (q*z.a).r - g.val*(q.r*z.I.lo) = _
  rw [Rate.mul]; ring

lemma narrow (g : Slope) (I : Span) {r : ℝ} (hr : 0 < r) :
    ∃ z : Tag g, z.I = I ∧ z.a.r < g.val*I.hi + r := by
  obtain ⟨p,hp,k⟩ := exists_rat_btwn (lt_add_of_pos_right (g.val*I.hi) hr)
  have hp' : 0 < (p:ℝ) := (mul_pos g.prop I.hip).trans hp
  exact ⟨⟨I,⟨p,by exact_mod_cast hp'⟩,hp⟩,rfl,k⟩

lemma root (g : Slope) (I : Span) : ∃ z : Tag g, z.I = I :=
  (narrow g I zero_lt_one).imp (fun _ ↦ And.left)

structure Fork (z : Tag g) where
  L : Tag g
  R : Tag g
  split : z.I.Split L.I R.I
  left : L.a.r ≤ z.a.r
  right : R.a.r ≤ z.a.r
  cheapL : L.loss ≤ z.loss/2
  cheapR : R.loss ≤ z.loss/2

def fork (z : Tag g) : Fork z := Classical.choice (by
  let m := (z.I.lo+z.I.hi)/2
  have h : z.I.lo ≤ m := by unfold m; linarith [z.I.valid]
  have h' : m ≤ z.I.hi := by unfold m; linarith [z.I.valid]
  have u := half_pos (sub_pos.mpr z.over)
  obtain ⟨L,l,gl⟩ := narrow g ⟨z.I.lo,m,z.I.pos,h⟩ u
  obtain ⟨R,r,gr⟩ := narrow g ⟨m,z.I.hi,z.I.pos.trans_le h,h'⟩ u
  dsimp at gl gr
  refine ⟨⟨L,R,by rw [l,r]; exact ⟨rfl,rfl,rfl⟩,?_,?_,?_,?_⟩⟩
  · linarith [mul_le_mul_of_nonneg_left h' g.prop.le,z.over]
  · linarith [z.over]
  · rw [loss,loss,l]; dsimp; unfold m at gl; linarith
  · rw [loss,loss,r]; dsimp; unfold m; linarith)

lemma depth (z : Tag g) {d : ℝ} (hd : 0 < d) :
    ∃ n : ℕ, z.loss / 2^n ≤ d :=
  (tendsto_const_nhds.div_atTop (tendsto_pow_atTop_atTop_of_one_lt one_lt_two)).eventually
    (ge_mem_nhds hd) |>.exists

lemma down {z w : Tag g} (h : w.loss ≤ z.loss/2)
    {n : ℕ} {d : ℝ} (b : z.loss / 2^(n+1) ≤ d) :
    w.loss / 2^n ≤ d := by
  rw [pow_succ', ← div_div] at b
  exact (div_le_div_of_nonneg_right h (by positivity)).trans b

lemma micro (g : Slope) (I : Span) (P : Span → Prop)
    (step : ∀ {K L R : Span}, K.Split L R → P L → P R → P K)
    {d : ℝ} (hd : 0 < d)
    (tiny : ∀ z : Tag g, z.loss ≤ d → z.I ≤ I → P z.I) : P I := by
  suffices h : ∀ (n : ℕ) (z : Tag g), z.loss / 2^n ≤ d → z.I ≤ I → P z.I by
    obtain ⟨z,hz⟩ := root g I
    obtain ⟨n,b⟩ := depth z hd
    exact hz ▸ h n z b hz.le
  intro n
  induction n with
  | zero => simpa only [pow_zero,div_one] using tiny
  | succ n ih =>
    intro z b l
    exact step z.fork.split
      (ih _ (down z.fork.cheapL b) (z.fork.split.inl.trans l))
      (ih _ (down z.fork.cheapR b) (z.fork.split.inr.trans l))

end Tag

/-!
# Cone score

On the truncated cones of any given slope, test by the box levels from
outside. For scaling we prove agreement with decreasing intersections
along bisection. The proof that the intersection already lies in the cone
uses the actual truncated-cone volumes at slopes tending to this one.
-/

namespace Radiant

variable {A B : Subobject s.X}

lemma Radial.on_cut (h : s.Radial A) (I : Span) :
    s.Radial (pull (s.cut I) A) := by
  intro a
  rw [push_mem_iff,part_pull]
  intro U x hx
  change A.part (s.cut I (s.low a x))
  have hm := h.low a (show A.part (s.cut I x) from hx)
  rw [cut_apply,(s.low _).app_sub,s.commute a I.hi,s.commute a I.lo] at hm
  exact hm

/-- In testing a projection one can restrict to overlapping bands. -/
lemma overlap {I J : Span} (h : A ≤ s.region I)
    (meet : I.lo ≤ J.hi → J.lo ≤ I.hi → push (s.cut J) A ≤ B) :
    A ≤ pull (s.cut J) B := by
  rw [← push_le_iff_le_pull]
  by_cases p : I.lo ≤ J.hi ∧ J.lo ≤ I.hi
  · exact meet p.1 p.2
  apply push_mem_iff.mpr
  intro U x hx
  have l := region_mem.mp ((s.radial_region I).cut J (part_mono h hx))
  have r := s.here_cut J x
  rcases not_and_or.mp p with a|a
  · simp [r.zero l (not_le.mp a).le]
  · simp [l.zero r (not_le.mp a).le]

lemma product_iInf {ι : Sort*} {C : ι → Subobject s.X}
    (p : ∀ i, s.Product A B (C i)) :
    s.Product A B (⨅ i, C i) := by
  intro U x y hx hy
  rw [part_iInf,Part.iInf_apply]
  exact fun i ↦ p i hx hy
end Radiant

namespace Trays

variable (b : Trays s)

def V (g : Slope) := ⨆ I, b.cone g I

lemma radial_V (g) : s.Radial (b.V g) :=
  Radial.iSup (b.cone_flows g).radial

lemma cone_le (g I) : b.cone g I ≤ b.V g :=
  le_iSup _ I

lemma piece_V (g I) : s.piece I (b.V g) = b.cone g I :=
  (b.cone_flows g).patch I

lemma product_V (g) : s.Product (b.V g) (b.V g) (b.V g) := by
  apply Product.iSup
  intro I
  apply Product.symm
  exact Product.iSup fun J ↦ (b.cone_product g _ _).up (b.cone_le g _)

lemma envelope {g : Slope} {A : Subobject s.X} (r : s.Radial A)
    (roofed : ∀ z : Tag g, s.piece z.I A ≤ (b.roof z.a z.I).cut) (I : Span) :
    s.piece I A ≤ b.cone g I := by
  let C := b.cone g I ⊔ s.piece I A
  have upper (h : Slope) (gh : g.val < h.val) : C ≤ b.cone h I := by
    change _ ⊔ _ ≤ _
    rw [← b.piece_V g, ← b.piece_V h]
    refine Tag.micro g I (fun J ↦ s.piece J (b.V g) ⊔ s.piece J A ≤ s.piece J (b.V h)) ?_
      (mul_pos (sub_pos.mpr gh) I.pos) ?_
    · intro K L R split l u
      rw [(b.radial_V g).split split, r.split split, sup_sup_sup_comm,
        (b.radial_V h).split split]
      exact sup_le_sup l u
    · intro z tiny incl
      rw [piece_V,piece_V]
      refine (sup_le (b.cone_outer z.over.le) (roofed z)).trans (b.cone_inner ?_)
      unfold Tag.loss at tiny
      linarith [mul_le_mul_of_nonneg_left incl.1 (sub_nonneg.mpr gh.le)]
  let h : Slope := ⟨g.val+1, add_pos g.prop zero_lt_one⟩
  have fin := roof_down (upper h (lt_add_one g.val)) ((b.cone_flows h).finite I)
  suffices b.cone g I = C by rw [this]; exact le_sup_right
  apply eq_of_rsize le_sup_left fin
  obtain ⟨f,ct,v⟩ := b.cone_volume
  rw [v]
  apply ge_of_tendsto ((ct.continuousAt (x := g.val)).continuousWithinAt (s := Set.Ioi g.val)
    |>.tendsto |>.mul_const _)
  filter_upwards [self_mem_nhdsWithin] with x gx
  let k : Slope := ⟨x,g.prop.trans gx⟩
  exact (rsize_mono (upper k gx) ((b.cone_flows k).finite I)).trans (v k I).le

variable {b} [Length.Complete (LengthInf.Fin Q.RAb)]

namespace Beam

variable (e : b.Beam) {g : Slope}

def frame (z : Tag g) (t : ℝ) := e.box z.a (t-z.loss) z.I

def test (z : Tag g) (t : ℝ) := pull (s.cut z.I) (e.frame z t)

lemma support (z : Tag g) (t) : e.frame z t ≤ s.region z.I := (e.flows ..).support _

lemma test_anti (z : Tag g) : Antitone (e.test z) :=
  fun _ _ h ↦ pull_mono _ (e.weaken (by gcongr) _)

lemma test_left (z : Tag g) (t) : e.test z t = ⨅ u : Set.Iio t, e.test z u := by
  apply le_antisymm (le_iInf fun u ↦ e.test_anti z (le_of_lt u.prop))
  unfold test frame box
  rw [b.level_left _ _ (t-z.loss),pull_iInf]
  refine le_iInf fun v ↦ iInf_le_of_le
    (⟨v.val+z.loss, show _ < t from add_lt_of_lt_sub_right (show v.val < _ from v.prop)⟩ : Set.Iio t) ?_
  simp

def tested (g : Slope) (t : ℝ) := ⨅ z : Tag g, e.test z t

lemma radial_tested (g t) : s.Radial (e.tested g t) :=
  Radial.iInf fun _ ↦ ((e.flows ..).radial _).on_cut _

lemma framed (z : Tag g) (t) : s.piece z.I (e.tested g t) ≤ e.frame z t := by
  rw [(e.radial_tested g t).piece_eq,push_le_iff_le_pull]
  exact iInf_le _ z

/-- Cone score, specified by its levels. -/
def ice (g : Slope) (t : ℝ) := b.V g ⊓ e.tested g t

lemma anti (g) : Antitone (e.ice g) := fun _ _ h ↦
  inf_le_inf le_rfl (iInf_mono fun z ↦ e.test_anti z h)

lemma left (g t) : e.ice g t = ⨅ u : Set.Iio t, e.ice g u := by
  refine le_antisymm (le_iInf fun u ↦ e.anti g (le_of_lt u.prop)) (le_inf ?_ ?_)
  · exact iInf_le_of_le (⟨t-1,sub_lt_self t zero_lt_one⟩ : Set.Iio t) inf_le_left
  · refine le_iInf fun z ↦ ?_
    rw [e.test_left z]
    exact iInf_mono fun _ ↦ inf_le_right.trans (iInf_le _ z)

lemma radial (g t) : s.Radial (e.ice g t) :=
  (b.radial_V g).inf (e.radial_tested _ _)

lemma piece_eq (g t I) : s.piece I (e.ice g t) = s.piece I (e.tested g t) := by
  refine le_antisymm (s.piece_mono I inf_le_right) (le_inf inf_le_left (le_inf ?_ piece_below))
  exact (b.envelope (e.radial_tested g t)
    (fun z ↦ (e.framed z t).trans level_le) I).trans (b.cone_le _ _)

lemma ice_frame (z : Tag g) (t) : s.piece z.I (e.ice g t) ≤ e.frame z t :=
  (e.piece_eq ..).trans_le (e.framed z t)

lemma floor_ice (g I) : s.piece I (b.V g) ≤ e.ice g (-g.val * I.hi) := by
  refine le_inf piece_below (le_iInf fun z ↦ overlap inf_le_left (fun _ h ↦ ?_))
  rw [piece_V]
  apply ((b.cone_flows g).play _ _).trans
  refine (b.cone_outer z.over.le).trans (e.floor ?_ _)
  unfold Tag.loss
  linarith [mul_le_mul_of_nonneg_left h g.prop.le]

lemma tail_ice {I : Span} {t : ℝ} (h : -g.val * I.lo < t) :
    s.piece I ((tail b).ice g t) = ⊥ := by
  obtain ⟨z,rfl⟩ := Tag.root g I
  apply le_bot_iff.mp
  apply ((tail b).ice_frame z t).trans
  unfold frame Tag.loss
  rw [tail_vanish (by linarith)]

/-- For a fixed output test just below the desired threshold,
a sufficiently cheap frame (small width and excess) already passes. -/
lemma penetrates (w : Tag g) {t u : ℝ} (h : u < t) :
    ∃ d > 0, ∀ z : Tag g, z.loss ≤ d → e.frame z t ≤ e.test w u := by
  refine ⟨_, lt_min (sub_pos.mpr h) (sub_pos.mpr w.over), fun z cheap ↦
    overlap (e.support z t) (fun p q ↦ ?_)⟩
  obtain ⟨a,c⟩ := le_min_iff.mp cheap
  have r := mul_le_mul_of_nonneg_left p g.prop.le
  have l := mul_le_mul_of_nonneg_left q g.prop.le
  apply ((e.flows ..).play _ _).trans
  refine e.nest ?_ ?_ _
  · unfold Tag.loss at c
    linarith
  · unfold Tag.loss at *
    linarith [z.over]

lemma mesh {d : ℝ} (hd : 0 < d) (g t) :
    e.ice g t ≤ ⨆ z : {z : Tag g // z.loss ≤ d}, e.frame z.val t := by
  let C := ⨆ z : {z : Tag g // z.loss ≤ d}, e.frame z.val t
  have step (I) : s.piece I (e.ice g t) ≤ C := by
    refine Tag.micro g I (fun J ↦ s.piece J (e.ice g t) ≤ C) ?_ hd ?_
    · intro _ _ _ split l r
      rw [(e.radial g t).split split]; exact sup_le l r
    · exact fun z cheap _ ↦ (e.ice_frame z t).trans (le_iSup_of_le ⟨z,cheap⟩ le_rfl)
  apply le_trans (le_inf le_rfl (show e.ice g t ≤ b.V g from inf_le_left))
  rw [V, inf_iSup_of_directed _ _ (b.cone_flows g).mono.directed_le]
  exact iSup_le fun I ↦ le_trans
    (le_inf (inf_le_right.trans ((b.cone_flows g).support _)) inf_le_left) (step I)

lemma frame_product (y z : Tag g) (t u) :
    s.Product (e.frame y t) (e.frame z u) (e.frame (y+z) (t+u)) := by
  unfold frame
  rw [Tag.loss_add]
  rw [show t+u - (y.loss+z.loss) = t-y.loss + (u-z.loss) by ring]
  exact e.rule.convex ..

lemma product_tested (g t u) : s.Product (e.ice g t) (e.ice g u) (e.tested g (t+u)) := by
  refine product_iInf fun w ↦ ?_
  rw [e.test_left w]
  refine product_iInf fun v ↦ ?_
  obtain ⟨d,hd,p⟩ := e.penetrates w (show v.val < t+u from v.prop)
  refine Product.mono ?_ (e.mesh (half_pos hd) _ _) (e.mesh (half_pos hd) _ _) le_rfl
  refine Product.iSup fun y ↦ Product.symm (Product.iSup fun z ↦ ?_)
  refine (e.frame_product y.val z.val t u).symm.up (p _ ?_)
  rw [Tag.loss_add]; linarith [y.prop,z.prop]

lemma product (g t u) : s.Product (e.ice g t) (e.ice g u) (e.ice g (t+u)) := by
  intro U x y hx hy
  rw [ice,part_inf]
  exact ⟨b.product_V g (part_mono inf_le_left hx) (part_mono inf_le_left hy),
    e.product_tested g t u hx hy⟩

/-! ## Scaling -/

/-- The sum of frame levels at a given depth. We also run the same
bisection at rescaled tags, using the same choices of rates rescaled. -/
def stage (q : Rate) (t : ℝ) (z : Tag g) : ℕ → Subobject s.X
  | 0 => e.frame (q • z) t
  | n+1 => stage q t z.fork.L n ⊔ stage q t z.fork.R n

lemma frame_step {z w : Tag g} (inc : z.I ≤ w.I) (size : z.a.r ≤ w.a.r)
    (q : Rate) (t) : e.frame (q • z) t ≤ e.frame (q • w) t := by
  let u := q • z
  let v := q • w
  have small : u.I ≤ v.I :=
    ⟨mul_le_mul_of_nonneg_left inc.1 q.pos.le, mul_le_mul_of_nonneg_left inc.2 q.pos.le⟩
  have r : u.a.r ≤ v.a.r := by
    change (q*z.a).r ≤ (q*w.a).r
    rw [Rate.mul,Rate.mul]
    exact mul_le_mul_of_nonneg_left size q.pos.le
  change e.frame u t ≤ e.frame v t
  refine ((e.flows ..).mono small).trans (e.nest r ?_ _)
  unfold Tag.loss
  linarith [mul_le_mul_of_nonneg_left small.1 g.prop.le]

lemma decreasing (q t) (z : Tag g) : Antitone (e.stage q t z) := by
  refine antitone_nat_of_succ_le (fun n ↦ ?_)
  induction n generalizing z with
  | zero =>
    rw [stage]
    exact sup_le (e.frame_step z.fork.split.inl z.fork.left q t)
      (e.frame_step z.fork.split.inr z.fork.right q t)
  | succ n ih =>
    rw [stage]
    conv_rhs => rw [stage]
    exact sup_le_sup (ih _) (ih _)

lemma stage_support (q t) (z : Tag g) (n) :
    e.stage q t z n ≤ s.region (q • z.I) :=
  (e.decreasing q t z (Nat.zero_le n)).trans (e.support (q • z) t)

lemma stage_finite (q t) (z : Tag g) (n) :
    esize (e.stage q t z n) ≠ ∞ :=
  roof_down (e.decreasing q t z (Nat.zero_le n))
    ((e.flows ..).finite _)

lemma stage_add (q t) (z : Tag g) (n) :
    rsize (e.stage q t z (n+1)) =
      rsize (e.stage q t z.fork.L n) + rsize (e.stage q t z.fork.R n) := by
  rw [stage, ← rsize_modular (e.stage_finite _ _ _ _) (e.stage_finite _ _ _ _),
    separate (e.stage_support ..) (e.stage_support ..) (z.fork.split.scale q).mid.le,
    rsize_bot,zero_add]

lemma stage_scale (q : Rate) (t) (z : Tag g) (n) :
    rsize (e.stage q (q.r*t) z n) = rsize (e.stage 1 t z n) := by
  induction n generalizing z with
  | zero =>
    rw [stage,stage,frame,frame,Tag.loss_smul,Tag.loss_smul,Rate.one,one_mul,← mul_sub]
    change _ = rsize (e.box (1*z.a) _ ((1:Rate) • z.I))
    rw [one_mul,one_smul]
    exact b.level_dilate q _ _ _ _
  | succ n ih => rw [stage_add, stage_add, ih, ih]

lemma limit (q t) (z : Tag g) :
    s.piece (q • z.I) (e.ice g t) = ⨅ n, e.stage q t z n := by
  apply le_antisymm
  · refine le_iInf fun n ↦ ?_
    induction n generalizing z with
    | zero => exact e.ice_frame (q • z) t
    | succ n ih =>
      rw [(e.radial g t).split (z.fork.split.scale q), stage]
      exact sup_le_sup (ih _) (ih _)
  rw [piece_eq]
  refine le_inf (iInf_le_of_le 0 (e.stage_support ..)) (le_iInf fun w ↦ ?_)
  rw [e.test_left w]
  refine le_iInf fun u ↦ ?_
  obtain ⟨d,hd,go⟩ := e.penetrates w (show u.val < t from u.prop)
  obtain ⟨n,hn⟩ := z.depth (div_pos hd q.pos)
  refine iInf_le_of_le n ?_
  induction n generalizing z with
  | zero =>
    rw [stage]
    apply go
    rw [Tag.loss_smul]
    simpa [le_div_iff₀' q.pos] using hn
  | succ n ih =>
    rw [stage]
    exact sup_le (ih _ (Tag.down z.fork.cheapL hn)) (ih _ (Tag.down z.fork.cheapR hn))

lemma length (q t) (z : Tag g) :
    rsize (s.piece (q • z.I) (e.ice g t)) = ⨅ n, rsize (e.stage q t z n) := by
  rw [limit]
  have h := e.decreasing q t z
  exact rsize_iInf h.directed_ge (fun n ↦ h (Nat.zero_le n)) (e.stage_finite _ _ _ _)

lemma scale (g : Slope) (q : Rate) (t I) :
    rsize (s.piece (q • I) (e.ice g (q.r*t))) = rsize (s.piece I (e.ice g t)) := by
  obtain ⟨z,rfl⟩ := Tag.root g I
  rw [e.length q _ z]
  simp_rw [stage_scale]
  rw [← e.length, one_smul]

end Beam

variable (b)

/-- Feed the actual cones and their scores to the protocol argument. -/
def glacier (g : Slope) : Conic s b.Beam where
  V := b.V g
  level e := e.ice g
  finite I := by rw [piece_V]; exact (b.cone_flows g).finite I
  radial := b.radial_V g
  radial_level e := e.radial g
  product := b.product_V g
  product_level e := e.product g
  anti e := e.anti g
  left e := e.left g
  le_V _ _ := inf_le_left
  floor := ⟨g.val, g.prop, fun e ↦ e.floor_ice g⟩
  tail := by
    have h := g.prop
    refine ⟨Beam.tail b, -g.val/2, by linarith, Beam.tail_ice ?_⟩
    rw [octave_lo]
    linarith
  scale q e := e.scale g q
  volume := by
    obtain ⟨f,_,v⟩ := b.cone_volume
    exact ⟨_,fun I ↦ by rw [piece_V]; exact v g I⟩

end Trays
end BSD.P2.Grid.Entropy

end OAI.NumberTheory.BirchSwinnertonDyer
