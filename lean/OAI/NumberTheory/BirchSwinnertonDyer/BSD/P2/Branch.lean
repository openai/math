module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Diagonal.Lists
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Diagonal.Duet
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.PanelBasic
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Portrait
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Spectator


namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

public noncomputable section

namespace BSD.P2.Diagonal
open _root_.CategoryTheory CategoryTheory Limits SharedCat SharedCat.FM

variable {C : Type*} [Category* C] [Abelian C] [Length C] [Length.Complete C]
variable {ι : Type*} {W : Wire C} {P : ι → Pencil}

namespace Rulers
variable {a : ι → ℚ} (X : Rulers P a W) {p : Pole}
variable (s : Slot W p) {b : ι → ℚ}
variable {k : ∀ i, Card (P i) (a i)}

lemma pw_read (k : ∀ i, Card (P i) (a i)) : Pairwise fun i j =>
    Commute ((X i).read s (k i)) ((X j).read s (k j)) :=
  fun _ _ h => (X.comm h).read ..

variable [Fintype ι]

@[expose] def read (k : ∀ i, Card (P i) (a i)) : Op (W.obj p) :=
  cross Finset.univ fun i => (X i).read s (k i)

lemma acts_read (k) : s.Acts (X.op k) (X.read s k) :=
  Slot.Acts.cross fun i _ => (X i).acts_read s _

lemma read_idem (k) : X.read s k * X.read s k = X.read s k :=
  (X.acts_read s k).absorb (X.acts_read s k) (X.idem k)

lemma fill (pos : ∀ i, 0 < b i) (le : b ≤ a)
    (eq : ∀ i, (k i).t = b i) (off : ∀ i, (P i).y0 (k i).x = 1) (z) :
    ∃ y, (∀ i, y ∈ (X i).slice (b i) p) ∧ X.read s k y = X.read s k z := by
  classical
  suffices ∀ I : Finset ι, ∃ y, (∀ i ∈ I, y ∈ (X i).slice (b i) p) ∧
      X.read s k y = X.read s k z from by simpa using this Finset.univ
  intro I
  induction I using Finset.induction_on with
  | empty => exact ⟨z,by simp,rfl⟩
  | @insert i I hi ih =>
    obtain ⟨y,h,hy⟩ := ih
    obtain ⟨w,hw,e,keep⟩ := (X i).narrow_read s (pos i) (le i) (eq i) (off i) y
    refine ⟨w,?_,?_⟩
    · intro j hj
      rcases Finset.mem_insert.mp hj with rfl | hj
      · exact hw
      have c := X.comm (ne_of_mem_of_not_mem hj hi).symm
      exact (X j).keep_slice s (pos j) (le j) (h j hj) (fun _ => keep _ (fun _ => c.read ..))
    · rw [← hy,read,cross.erase_right (Finset.mem_univ i) (X.pw_read s k),
        Module.End.mul_apply,Module.End.mul_apply,e]

lemma read_detects_grid {n : ι → ℕ}
    (hn : ∀ i, 0 < n i)
    {l : ∀ i, Fin (n i) → Card (P i) (a i)} (hl : ∀ i, CardList (l i))
    {z} (hv : ∀ j : ∀ i, Fin (n i), X.read s (fun i => l i (j i)) z = 0) : z = 0 := by
  have ne (i) : Nonempty (Fin (n i)) := ⟨⟨0,hn i⟩⟩
  have : cross.Killed (fun i j => (X i).read s (l i j)) Finset.univ z := hv
  exact this.zero (fun _ _ => True) (fun _ _ h _ _ => (X.comm h).read ..)
    (fun _ _ _ _ _ => id) (fun i _ _ _ => (X i).read_detects_list s (hl i)) (fun _ _ => trivial)

lemma rank_fraction
    (hb : 0 ≤ b) (le : b ≤ a)
    (hk : ∀ i, (k i).t = b i)
    {α : Op (W.obj p)} (comm : ∀ i j, Commute ((X i).read s j) α) :
    rk (ofEl (X.read s k * α)) = rk (ofEl α) * ∏ i, ((b i : ℝ)/a i) := by
  classical
  unfold read
  generalize (Finset.univ : Finset ι) = I
  induction I using Finset.induction_on with
  | empty => simp
  | @insert i I hi ih =>
    rw [cross.insert_left hi (X.pw_read s k), mul_assoc,
      (X i).rank_fraction s (by rw [hk];exact hb i) (by rw [hk];exact le i) _
        (fun j => (cross.commute fun u hu =>
          (X.comm (ne_of_mem_of_not_mem hu hi).symm).read ..).mul_right (comm i j)),
      ih,hk,Finset.prod_insert hi]
    ring

lemma read_rank
    (hb : 0 ≤ b) (le : b ≤ a)
    (hk : ∀ i, (k i).t = b i) :
    rk (ofEl (X.read s k)) = len (W.obj p) * ∏ i, ((b i : ℝ)/a i) := by
  rw [← mul_one (X.read s k),X.rank_fraction s hb le hk (fun _ _ => Commute.one_right _),
    show ofEl (1 : Op (W.obj p)) = 𝟙 _ from ap_ext (by simp)]
  simp

lemma normalized
    (hl : W.HasLengths (∏ i, (a i : ℝ)))
    (hb : 0 ≤ b) (le : b ≤ a)
    (hk : ∀ i, (k i).t = b i) :
    rk (ofEl (X.read s k)) = p.width⁺ * ∏ i, (b i : ℝ) := by
  have hp : (∏ i, (a i : ℝ)) ≠ 0 :=
    (Finset.prod_pos (fun i _ => by exact_mod_cast (X i).pos)).ne'
  rw [X.read_rank s hb le hk,hl,Finset.prod_div_distrib]
  field_simp

end Rulers

variable [Fintype ι]

omit [Length.Complete C] in
private lemma bound {p : Pole} {r c : ℝ}
    (hl : W.HasLengths r) (E : W.Operator)
    (h : ∀ s : Slot W p, ∃ α, s.Acts E α ∧ rk (ofEl α) = p.width⁺ * c)
    (U : Subobject (W.obj p)) (hu : ∀ f ∈ U, E (W.emb p f) = W.emb p f) :
    size U ≤ p.width⁺ * c := by
  rcases le_total p.width 0 with hp|hp
  · refine le_trans (size_mono (le_top (a := U))) ?_
    rw [size_top,hl,posPart_eq_zero.mpr hp,mul_zero,zero_mul]
  obtain ⟨s⟩ := Slot.exists_slot hl hp
  obtain ⟨α,hα,e⟩ := h s
  rw [← e]
  refine size_mono (show U ≤ imageSubobject (ofEl α) from ?_)
  rw [FM.le_iff]; intro x hx
  rw [mem_imageSubobject]
  exact ⟨x, by simpa using hα.fixed (hu x hx)⟩

variable {a : ℚ} {η : ℝ} {s : Window a η}
namespace Duet.Board

variable {D : Duet P a W} {Z : ι → ℚ} (B : Board D s Z)

private lemma op_idem (j) : B.op j * B.op j = B.op j := by
  refine cross.idem (fun _ _ h => D.test_comm h ..) (fun i _ => ?_)
  exact LinearMap.ext fun _ => (D.duo i).factor ⟨rfl,le_rfl,le_rfl⟩ _

variable (ha : 0 < a)
variable (hl : W.HasLengths (((a:ℝ)^Fintype.card ι)^2))

include ha hl in
lemma fixed_bound (j) {p} (U : Subobject (W.obj p)) (hu : ∀ f ∈ U,
    B.op j (W.emb p f) = W.emb p f) :
    size U ≤ p.width⁺ * ((s.α:ℝ)*s.b)^Fintype.card ι := by
  refine bound hl _ (fun t => ?_) _ hu
  let k i := (B.tests j i).fst
  let l i := (B.tests j i).snd
  rw [op,D.op_mul]
  refine ⟨_, (D.y.acts_read t l).mul (D.x.acts_read t k), ?_⟩
  have hk i : (k i).t = s.α := (B.deck i).fst _
  have hl' i : (l i).t = s.b := (B.deck i).snd _
  have le : s.b ≤ a :=
    (Rat.cast_le.mp (s.b_lt.trans s.lt_α).le).trans s.α_le_A
  rw [D.y.rank_fraction t (α:=D.x.read t k) (fun _ => Rat.cast_nonneg.mp s.b_pos.le)
      (fun _ => le) hl' (fun i _ => cross.commute (fun j _ => (D.comm j i).symm.read ..)),
    D.x.read_rank t (fun _ => Rat.cast_nonneg.mp s.α_pos.le) (fun _ => s.α_le_A) hk,hl]
  simp only [Finset.prod_const,Finset.card_univ,mul_pow,div_pow]
  have : (a:ℝ) ≠ 0 := by exact_mod_cast ha.ne'
  field_simp

private def eval (p : Pole) (j) :=
  ((B.cost j).choose_spec.1 p).restrict

include ha hl in
private lemma rk_eval (p) (hp : 0 ≤ Pole.width p) (j) :
    rk (B.eval p j) ≤
      (p.width + Fintype.card ι * (2*η)) * ((s.α:ℝ)*s.b)^Fintype.card ι := by
  refine (B.fixed_bound ha hl j (imageSubobject (B.eval p j)) ?_).trans ?_
  · intro f hf
    obtain ⟨f,rfl⟩ := (mem_imageSubobject ..).mp hf
    rw [eval, Sheet.emb_ap_restrict, ← Module.End.mul_apply, B.op_idem]
  · have := s.eta_pos
    have := s.α_pos
    have := s.b_pos
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    rw [Pole.width_add]
    exact max_le (add_le_add le_rfl (B.cost j).choose_spec.2) (by positivity)

/-- Intersection of kernels of board tests. -/
def null (p) : Subobject (W.obj p) := by
  classical
  exact Row.null (B.eval p)

lemma mem_null (p) (f) :
    f ∈ B.null p ↔ ∀ j, B.op j (W.emb p f) = 0 := by
  classical
  rw [null,Row.mem_null]
  refine forall_congr' fun j => ?_
  rw [← W.emb_inj,eval, Sheet.emb_ap_restrict,map_zero]

include ha hl in
/-- Cost of all tests together, normalized against the sample. -/
lemma quotient_bound (hη : η < 1) (hz : ∀ i, 0 ≤ Z i) (p : Pole) (hp : 0 ≤ p.width)
    {c : ℝ} (hc : (1-η)*(s.a:ℝ)^Fintype.card ι ≤ c) :
    dirDist ⊤ (B.null p) ≤ c * rankBound (fun i => Z i) p.width η := by
  classical
  refine (Row.sum_bound _ _).trans (le_trans ?_ (s.le_rankBound hη
    (fun i => by exact_mod_cast hz i) hp hc))
  have hc' : (Fintype.card (Index s Z) : ℝ) = ∏ i, (s.tests (Z i) : ℝ) := by
    simp [Index,Fintype.card_pi]
  simpa only [Row.push_top_rank, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,hc'] using
    Finset.sum_le_sum (s:=Finset.univ) (fun j _ => B.rk_eval ha hl p hp j)

end Duet.Board
end BSD.P2.Diagonal

end

/-!
# Using probes on a panel

Positive-width wires in a panel get rulers. Here is where we need the
joint laws (for commutation); subsequently only individual laws are
needed on a join.
-/

public noncomputable section

namespace BSD.P2
open Diagonal _root_.CategoryTheory CategoryTheory Limits SharedCat SharedCat.FM

variable {ι : Type} {P : ι → Pencil} {a : ι → ℚ}
variable {C : Type*} [Category* C] [Abelian C] [Length C] [Length.Complete C]

namespace Diagonal.Ruler
variable {Q : Pencil} {b : ℚ} {W : Wire C} (X : Ruler Q b W)

open Filter Topology

lemma total_real (p : Pole) (s : Finset Q.Point) (d : Q.Point → ℝ)
    (hd : (b:ℝ) ≤ ∑ x ∈ s, d x) :
    (⨅ x ∈ s, (X.jet p x).level (d x)) = ⊥ := by
  choose q lo hi using fun x (n : ℕ) => exists_rat_btwn
    (show d x < d x + 1/((n:ℝ)+1) from lt_add_of_pos_right _ (by positivity))
  have hq x : Tendsto (fun n => (q x n : ℝ)) atTop (𝓝 (d x)) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (by simpa using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜:=ℝ)).const_add (d x))
      (fun n => (lo x n).le) (fun n => (hi x n).le)
  classical
  have hl (u : Finset Q.Point) :
      Tendsto (fun n => u.inf (fun x => (X.jet p x).level (q x n))) atTop
        (𝓝 (u.inf (fun x => (X.jet p x).level (d x)))) := by
    induction u using Finset.induction_on with
    | empty => simp
    | @insert x u _ ih =>
      simp only [Finset.inf_insert]
      exact (((X.continuous_level p x).tendsto _).comp (hq x)).inf_nhds ih
  rw [← Finset.inf_eq_iInf]
  refine tendsto_nhds_unique (hl s) (tendsto_const_nhds.congr' (Eventually.of_forall fun n => ?_))
  symm
  let D := ∑ x ∈ s, Finsupp.single x (q x n)
  have hm : b ≤ Pattern.mass D := by
    simp only [D,map_sum,Pattern.mass_single]
    exact_mod_cast hd.trans (Finset.sum_le_sum fun x _ => (lo x n).le)
  rw [← le_bot_iff, FM.le_iff]
  intro f hf
  rw [FM.mem_bot, ← W.emb_inj,map_zero, ← Submodule.mem_bot (R := R C),← X.total hm,X.mem_van]
  intro x
  rw [X.emb_mem_deep]
  simp only [D,Finsupp.finsetSum_apply,Finsupp.single_apply,Finset.sum_ite_eq']
  split
  · exact (mem_finset_inf ..).mp hf x (by assumption)
  · simp [X.full]

end Diagonal.Ruler

attribute [local instance 2000] Preorder.smallCategory

variable [Fintype ι]

/-- Equipped at one choice of positive widths. -/
structure Panel.Branch (T : Panel P C) (a : ι → ℚ) where
  laws : T.Laws
  X : Rulers P a (T.wire a)
  jet i p : (X i).jet p = T.jets a p i

namespace Panel.Branch
variable {T : Panel P C} (B : T.Branch a)

include B in lemma pos (i) : 0 < a i := (B.X i).pos

include B in
lemma lengths : (T.wire a).HasLengths (∏ i, (a i : ℝ)) := by
  rw [← Rectangle.factor_of_nonneg (fun i => (B.pos i).le)]
  exact B.laws.wire_lengths a

variable {r : Rectangle ι} {p : Pole}

lemma pull (e : r ≤ (p,a)) (i x t) :
    (((B.X i).jet p x).level (t + (P i).baseline (a i - r.2 i) x)).pull (T.W.incl e) =
      (T.jet r i x).level t := by
  rw [B.jet]
  exact B.laws.pull_jet e i x t

lemma deep (e : r ≤ (p,a)) (i x t f) :
    (T.wire a).emb p (ap (T.W.incl e) f) ∈
      (B.X i).deep x (t + (P i).baseline (a i - r.2 i) x) ↔
      f ∈ (T.jet r i x).level t := by
  rw [← B.pull e, mem_pull,Ruler.emb_mem_deep]

lemma slice (e : r ≤ (p,a)) (i f) :
    ap (T.W.incl e) f ∈ (B.X i).slice (r.2 i) p := by
  rw [← Ruler.emb_mem_thin,Ruler.thin,Ruler.mem_van]
  intro x
  have hf : f ∈ (T.jet r i x).level 0 := by simp [B.laws.jet_zero]
  simpa only [infy_apply,Pencil.baseline,zero_add,Rat.cast_mul,Rat.cast_div,
    Rat.cast_natCast] using (B.deep e i x 0 f).mpr hf

lemma unslice {b : ι → ℚ} (e : b ≤ a) {y : El ((T.wire a).obj p)}
    (hy : ∀ i, y ∈ (B.X i).slice (b i) p) :
    ∃ z, ap (T.W.incl (show (p,b) ≤ (p,a) from ⟨le_rfl,e⟩)) z = y := by
  rw [← mem_imageSubobject, ← Sheet.cut,B.laws.narrow _ e]
  rw [← Finset.inf_univ_eq_iInf,mem_finset_inf]
  intro i _
  specialize hy i
  simp_rw [Ruler.slice,band,B.jet,infy_real] at hy
  exact hy

include B

lemma total : Wire.Total (T.jets a) a := by
  intro p i s d h
  simp_rw [← B.jet]
  exact (B.X i).total_real p s d h

end Panel.Branch

namespace Panel.Prints
variable {T : Panel P C} {u : Factorial} (h : T.Prints u)
variable (arith : ∀ i, (P i).IsArith) (land : ∀ i, (P i).IsGeom)

include h arith land

private def ruler (ha : ∀ i, 0 < a i) (i) : Ruler (P i) (a i) (T.wire a) where
  arith := arith i
  land := land i
  pos := ha i
  jet p := T.jet (p,a) i
  full p := h.toLaws.jet_zero _ i
  pull e := h.toLaws.restricts a e i
  u := u
  factor := Rectangle.factor a
  factor_pos := Rectangle.factor_pos.mpr ha
  len := h.toLaws.wire_lengths a
  displays p := by
    intro e t
    rw [← reference_rename (fun _ => i) (fun _ _ _ => Subsingleton.elim ..) (fun _ => rfl)
      (fun _ => rfl) arith ha, ← h.displays a ha p, Term.eval_rename]
    simp_rw [Wire.mark_map]

lemma branch (ha : ∀ i, 0 < a i) : Nonempty (T.Branch a) := by
  let X := h.ruler arith land ha
  refine ⟨⟨h.toLaws,⟨X,?_⟩,fun _ _ => rfl⟩⟩
  intro i j ne k l
  have hp : (X i).Preserves ((X j).probe l) :=
    fun _ _ _ hf =>
      Ruler.Splittable.probe_mem l (splittable_other X (h.displays a ha) ne.symm _ _) hf
  exact hp.comm k

lemma total (a) : Wire.Total (T.jets a) a := by
  by_cases ha : ∀ i, 0 < a i
  · obtain ⟨B⟩ := h.branch arith land ha
    exact B.total
  intro p i s d hd
  have hz := h.toLaws.zero (X := (p,a)) (fun hx => ha hx.2)
  rw [← le_bot_iff,FM.le_iff]
  intro x _
  exact (mem_bot _).mpr ((FM.isZero_iff _).mp hz x)

end Panel.Prints
end BSD.P2

end
end OAI.NumberTheory.BirchSwinnertonDyer
