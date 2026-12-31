module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy.Kaleid.Tube

/-!
# Axial micros

Signs against finitely many thresholds. As in `measurements:K:micro`,
use nonzero j/n between -n and n. Cuts may include empty cells.

-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy

namespace Kaleid

open Zoom Film Filter
open scoped Topology RealInnerProductSpace

set_option autoImplicit false

open Air

namespace Mesh

/-- The finite thresholds. -/
def thresholds (n : ℕ) : Finset Bar := by
  classical
  let s : Finset ℤ := Finset.Icc (-((n:ℤ)^2)) ((n:ℤ)^2)

  exact s.biUnion fun j => if h : (j:ℝ)/n ≠ 0 then {⟨_,h⟩} else ∅

lemma dense {l r : ℝ} (h : l < r) :
    ∀ᶠ n in atTop, ∃ c ∈ thresholds n, l < (c:ℝ) ∧ (c:ℝ) < r := by
  obtain ⟨a,la,ar⟩ := Bar.between h
  let j (n : ℕ) := ⌊(a:ℝ)*n⌋
  have hj : Tendsto (fun n => (j n : ℝ)/n) atTop (𝓝 a.r) := by
    have hlo : Tendsto (fun n : ℕ => a.r - 1/(n:ℝ)) atTop (𝓝 a.r) := by
      simpa using tendsto_const_nhds (x := a.r) |>.sub tendsto_one_div_atTop_nhds_zero_nat

    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo tendsto_const_nhds ?_ ?_
    · filter_upwards [eventually_gt_atTop 0] with n hn
      rw [sub_le_iff_le_add, ← add_div, le_div_iff₀ (by positivity)]
      exact (Int.lt_floor_add_one _).le
    · filter_upwards [eventually_gt_atTop 0] with n hn
      exact (div_le_iff₀ (by positivity)).mpr (Int.floor_le _)
  filter_upwards [hj.eventually (Ioo_mem_nhds la ar), hj.eventually_ne a.ne,
    tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (-l)),
    tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop r), eventually_gt_atTop 0]
    with n ⟨l',r'⟩ ne lo hi pos
  refine ⟨⟨_,ne⟩,?_,l',r'⟩
  have b := (le_div_iff₀ (by positivity)).mp ((neg_le.mpr lo).trans l'.le)
  have t := (div_le_iff₀ (by positivity)).mp (r'.le.trans hi)
  simp only [thresholds,Finset.mem_biUnion,Finset.mem_Icc,pow_two]
  rw [neg_mul] at b
  exact ⟨j n,⟨by exact_mod_cast b,by exact_mod_cast t⟩,by rw [dite_eq_left ne]; simp⟩

def Code : List Bar → Type
  | [] => Unit
  | _ :: l => Bool × Code l

instance (l) : Finite (Code l) := by
  induction l <;> rw [Code] <;> infer_instance

instance (l) : Fintype (Code l) := Fintype.ofFinite _

instance (l) : Nonempty (Code l) := by
  induction l <;> rw [Code] <;> infer_instance

variable (D : Tube)

def cell : (l : List Bar) → Code l → Cell Plane
  | [], _ => ⊤
  | a :: l, (b,s) =>
    (if b then high D.v a else low D.v a) ⊓ cell l s

lemma side {l} (s : Code l) {a : Bar} (h : a ∈ l) :
    cell D l s ≤ high D.v a ∨ cell D l s ≤ low D.v a := by
  induction l with
  | nil => simp at h
  | cons c l ih =>
    rcases s with ⟨b,s⟩
    rw [cell]
    rcases List.mem_cons.mp h with rfl|h
    · split <;> simp
    · exact (ih s h).imp (le_trans inf_le_right) (le_trans inf_le_right)

lemma disjoint {l} {s t : Code l} (ne : s ≠ t) :
    cell D l s ⊓ cell D l t = ⊥ := by
  induction l with
  | nil => cases s; cases t; contradiction
  | cons a l ih =>
    rcases s with ⟨b,s⟩
    rcases t with ⟨c,t⟩
    rw [cell,cell,inf_inf_inf_comm]
    by_cases h : s = t
    · subst t
      cases b <;> cases c <;> try contradiction
      all_goals ext q; simp; grind
    · rw [ih h,inf_bot_eq]


lemma shared {l} (s : Code l) (i : Chart) :
    (D.cuts i).proj (cell D l s) = D.ax.proj (cell D l s) := by
  induction l with
  | nil => ext; simp [cell]
  | cons a l ih =>
    rcases s with ⟨b,s⟩
    ext
    rw [cell,← CellCuts.proj_proj,← CellCuts.proj_proj,ih]
    split <;> [rw [D.shared_high]; rw [D.shared]]

lemma total (l) (x) : ∑ s, D.ax.proj (cell D l s) x = x := by
  induction l with
  | nil =>
    let e : Unit ≃ Code [] := Equiv.refl _
    rw [← e.sum_comp]
    simp [cell]
  | cons a l ih =>
    let e : Bool × Code l ≃ Code (a::l) := Equiv.refl _
    rw [← e.sum_comp, Fintype.sum_prod_type_right]
    convert ih using 1
    refine Finset.sum_congr rfl fun s _ => ?_
    change ∑ b : Bool, D.ax.proj (cell D (a::l) (b,s)) x = _
    rw [Fintype.sum_bool,add_comm]
    simpa [cell, CellCuts.proj_proj] using split D.ax D.v a (D.ax.proj (cell D l s) x)


abbrev Partn (n) := Code (thresholds n).toList

def repr (n) (s : Partn n) : Plane :=
  Classical.epsilon fun q => q ∈ cell D _ s

def mid (n) (s : Partn n) : ℝ := ⟪D.v, repr D n s⟫

lemma repr_in {n} {s : Partn n} {q} (h : q ∈ cell D _ s) :
    repr D n s ∈ cell D _ s := Classical.epsilon_spec ⟨q,h⟩

end Mesh

abbrev Shard := ∀ n, Mesh.Partn n

open Mesh

namespace Air

variable (D : Tube) (s : Shard)

def samp (n) := mid D n (s n)

/-- Mark. Its value on empty shards doesn't matter. -/
def stamp := (D.ul.map fun n => (samp D s n : EReal)).lim

lemma tendsto_samp : Tendsto (fun n => (samp D s n : EReal)) D.f (𝓝 (stamp D s)) :=
  Ultrafilter.le_nhds_lim (D.ul.map _)

def strip (n) := cell D _ (s n)

def pick := cut D .ab (strip D s)

lemma pick_eq (i) : pick D s = cut D i (strip D s) := by
  ext x
  induction x using hence
  exact same (.of_forall fun _ => by dsimp [strip]; rw [shared _ _ i])

lemma commute (i c x) : pick D s (cut D i c x) = cut D i c (pick D s x) := by
  rw [pick_eq D s i,cuts]


lemma pick_le {a : ℝ} (h : stamp D s ≤ a) (x) : Bound .ab D.v a (pick D s x) := by
  intro b ab
  obtain ⟨t,at',tb⟩ := exists_between ab
  induction x using hence
  refine Under.iff.mpr ?_
  have h₁ := (tendsto_samp D s).eventually (gt_mem_nhds (lt_of_le_of_lt h (EReal.coe_lt_coe_iff.mpr at')))
  filter_upwards [h₁, (dense tb).filter_mono D.free] with n lt ⟨c,hc,l,r⟩
  refine Margin.of_on (CellCuts.on_proj ..) fun q hq => ?_
  rcases side D (s n) (Finset.mem_toList.mpr hc) with k|k
  · have := mem_high.mp (k (repr_in D hq))
    exact (not_lt_of_ge (l.trans this).le (EReal.coe_lt_coe_iff.mp lt)).elim
  · exact ((mem_low.mp (k hq)).trans r).le

lemma pick_ge {a : ℝ} (h : a ≤ stamp D s) (x) : Bound .ab (-D.v) (-a) (pick D s x) := by
  intro b ab
  obtain ⟨t,lt,ta⟩ := exists_between (neg_lt.mp ab)
  induction x using hence
  refine Under.iff.mpr ?_
  have h₁ := (tendsto_samp D s).eventually (lt_mem_nhds (lt_of_lt_of_le (EReal.coe_lt_coe_iff.mpr ta) h))
  filter_upwards [h₁, (dense lt).filter_mono D.free] with n gt ⟨c,hc,l,r⟩

  refine Margin.of_on (CellCuts.on_proj ..) fun q hq => ?_
  rw [inner_neg_left]
  rcases side D (s n) (Finset.mem_toList.mpr hc) with k|k
  · exact neg_le.mpr (l.trans (mem_high.mp (k hq))).le
  · have := mem_low.mp (k (repr_in D hq))
    exact (not_lt_of_ge (this.trans r).le (EReal.coe_lt_coe_iff.mp gt)).elim

lemma pick_pure {a : ℝ} (h : stamp D s = a) (x) : Pure a (pick D s x) :=
  ⟨pick_le D s h.le x,pick_ge D s h.ge x⟩


variable {D s}

lemma stamp_ge {a : ℝ} {x : Air D}
    (hx : Bound .ab (-D.v) (-a) x) (ne : pick D s x ≠ 0) :
    a ≤ stamp D s := by
  by_contra! h
  obtain ⟨b,l,r⟩ := EReal.exists_between_coe_real h
  exact ne ((pick_le D s l.le x).eq_zero (hx.axial_cut (.inr rfl) .ab (strip D s))
    (by linarith [EReal.coe_lt_coe_iff.mp r]))

lemma stamp_le {a : ℝ} {x : Air D}
    (hx : Bound .ab D.v a x) (ne : pick D s x ≠ 0) :
    stamp D s ≤ a := by
  by_contra! h
  obtain ⟨b,l,r⟩ := EReal.exists_between_coe_real h
  exact ne ((hx.axial_cut (.inl rfl) .ab (strip D s)).eq_zero (pick_ge D s r.le x)
    (by linarith [EReal.coe_lt_coe_iff.mp l]))

lemma Pure.stamp_eq {a : ℝ} {x : Air D} (hx : Pure a x)
    (ne : pick D s x ≠ 0) : stamp D s = a :=
  le_antisymm (stamp_le hx.up ne) (stamp_ge hx.lo ne)

/-! ## Detection and assembly -/

variable (D)

/-- Internal additive map. -/
def Reg (f : Air D → Air D) :=
  ∃ g : ℕ → (D.R →+ D.R), ∀ a, f (feed a) = feed (fun n => g n (a n))

lemma saw {p : ∀ n, Partn n → Prop} (h : ∀ s : Shard, ∀ᶠ n in D.ul, p n (s n)) :
    ∀ᶠ n in D.ul, ∀ i, p n i := by

  filter_upwards [h fun n => Classical.epsilon fun i => ¬ p n i] with n hn i
  by_contra hi
  exact Classical.epsilon_spec (⟨i,hi⟩ : ∃ j, ¬ p n j) hn

section
variable {D}

def layer (D : Tube) (A : AddSubgroup D.R) : AddSubgroup (Air D) where
  carrier := {x | Germ.LiftPred (· ∈ A) x}
  zero_mem' := Germ.liftPred_coe.mpr (Eventually.of_forall fun _ => zero_mem _)
  add_mem' := by
    intro x y; induction x using hence; induction y using hence
    exact fun h k => Germ.liftPred_coe.mpr
      (((Germ.liftPred_coe.mp h).and (Germ.liftPred_coe.mp k)).mono fun _ p => add_mem p.1 p.2)
  neg_mem' := by
    intro x; induction x using hence
    exact fun h => Germ.liftPred_coe.mpr ((Germ.liftPred_coe.mp h).mono fun _ => neg_mem)

variable {A : AddSubgroup D.R}

lemma mem_layer {f} : feed f ∈ layer D A ↔ ∀ᶠ n in D.ul, f n ∈ A :=
  Germ.liftPred_coe

lemma layer_bot {x : Air D} : x ∈ layer D ⊥ ↔ x = 0 := by
  induction x using hence
  exact mem_layer.trans Germ.coe_eq.symm

lemma scan {f} (hf : Reg D f) (x) (h : ∀ s, f (pick D s x) ∈ layer D A) :
    f x ∈ layer D A := by
  induction x using hence with | _ a =>
  obtain ⟨g,r⟩ := hf
  have h' : ∀ᶠ n in D.ul, ∀ i : Mesh.Partn n, g n (D.ax.proj (Mesh.cell D _ i) (a n)) ∈ A :=
    saw D fun s => mem_layer.mp ((r _) ▸ h s)
  rw [r,mem_layer]
  filter_upwards [h'] with n hn
  rw [← Mesh.total D (Mesh.thresholds n).toList (a n),map_sum]
  exact sum_mem (fun i _ => hn i)

end

lemma detect {f} (hf : Reg D f) (x) (hx : ∀ s, f (pick D s x) = 0) :
    f x = 0 := by
  exact layer_bot.mp (scan hf x fun s => layer_bot.mpr (hx s))

lemma separate {x y : Air D} (h : ∀ s, pick D s x = pick D s y) : x = y := by
  exact sub_eq_zero.mp (detect D (f := id) ⟨fun _ => .id _, fun _ => rfl⟩ (x-y)
    (fun s => by simp [h]))


/-- Pure iff mark readout sees only that stamp. -/
lemma homogeneous (a : ℝ) (x : Air D) :
    Pure a x ↔ ∀ s, pick D s x ≠ 0 → stamp D s = a := by
  refine ⟨fun hx _ => hx.stamp_eq,fun hx => ?_⟩
  have h (s) : Pure a (pick D s x) := by
    by_cases ne : pick D s x = 0
    · rw [ne]
      exact ⟨Under.zero.bound,Under.zero.bound⟩
    exact pick_pure D _ (hx _ ne) _
  have lift {v b} (p : ∀ s, Under .ab v b (pick D s x)) :
      Under .ab v b x := by
    clear h hx
    induction x using hence with | _ f =>
    have k : ∀ᶠ n in D.ul, ∀ i : Partn n,
        Margin D.ax v b (D.ax.proj (cell D _ i) (f n)) := saw D fun _ => Under.iff.mp (p _)
    apply Under.iff.mpr
    filter_upwards [k] with n hn c hc
    rw [← total D (thresholds n).toList (f n)]
    exact CellCuts.on_sum fun i _ => hn i c hc
  exact ⟨fun _ q => lift (fun s => (h s).up _ q),fun _ q => lift (fun s => (h s).lo _ q)⟩

/-- Picking an internally specified piece per shard, sum of projections. -/
def mosaic (f : ∀ n, Partn n → D.R) : Air D :=
  feed fun n => ∑ i : Partn n, D.ax.proj (cell D _ i) (f n i)


lemma mosaic_pick (s : Shard) (f : ∀ n, Partn n → D.R) :
    pick D s (mosaic D f) = pick D s (feed fun n => f n (s n)) := by
  refine same (.of_forall fun n => ?_)
  show D.ax.proj (cell D _ (s n)) (∑ i, D.ax.proj (cell D _ i) (f n i)) =
    D.ax.proj _ (f n (s n))
  rw [map_sum,Finset.sum_eq_single_of_mem (s n) (Finset.mem_univ _)]
  · rw [CellCuts.proj_proj,inf_idem]; rfl
  intro i _ ne
  rw [CellCuts.proj_proj,disjoint D ne.symm,CellCuts.proj_bot]

end Air


end Kaleid

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy
