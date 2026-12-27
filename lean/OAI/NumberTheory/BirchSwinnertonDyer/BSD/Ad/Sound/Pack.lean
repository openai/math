module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Sound.Label
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Cloud.Geometry
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H2.Trap

/-!
# Packing different data across labels
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Sound
open _root_.Filter Filter H.Row Mat
open scoped Topology

open Cloud H2
open scoped Classical

variable {e : Env} {A B P Q : Slot} [Live A] [Live B] [Live P] [Live Q]
variable {ι : Type} [Fintype ι] [Nonempty ι]

section
variable {L : Type*} [Lattice L]

def joint (x : ι → L) := Finset.univ.sup' Finset.univ_nonempty x
def base (x : ι → L) := Finset.univ.inf' Finset.univ_nonempty x

theorem joint_le {x : ι → L} {y} : joint x ≤ y ↔ ∀ i, x i ≤ y := by
  simp [joint]

theorem le_joint (x : ι → L) (i) : x i ≤ joint x :=
  joint_le.mp le_rfl i

theorem base_le (x : ι → L) (i) : base x ≤ x i :=
  le_joint (L:=OrderDual L) x i

theorem joint_induction {r : L → Prop} (h : ∀ a b, r a → r b → r (a ⊔ b))
    {x : ι → L} (hx : ∀ i, r (x i)) : r (joint x) := by
  unfold joint
  exact Finset.sup'_induction _ _ (fun _ a _ b => h _ _ a b) fun i _ => hx i

theorem joint_mono {x y : ι → L} (h : ∀ i, x i ≤ y i) : joint x ≤ joint y :=
  joint_le.mpr fun i => (h i).trans (le_joint ..)
end


theorem carry_joint {x : ι → Cloud e A} {f} {y : Cloud e B} :
    (joint x).Carry f y ↔ ∀ i, (x i).Carry f y :=
  ⟨fun h i => h.mono (le_joint _ i) le_rfl,
    joint_induction (r:=fun z => Carry z f y) (fun _ _ a b => carry_sup.mpr ⟨a,b⟩)⟩

variable [Span e P] [Span e Q]

/-- Pack a batch per label. -/
def pack (P : Slot) [Live P] [Span e P] (x : ι → Cloud e A) : Cell e A (tag ι * P) :=
  joint fun i => (batch P (x i)).extend (air (plant i)) (batch _ (base x))

variable {x y : ι → Cloud e A}

structure Packed (x : ι → Cloud e A) (V : Cell e A (tag ι * P)) : Prop where
  has (i) : Send (batch P (x i)) (plant i) V
  gives (i) : Send V (take i) (batch P (x i))

theorem packed_of_lower {o} (h : ∀ i, o ≤ x i) :
    Packed x (joint fun i => (batch P (x i)).extend (air (plant i)) (batch _ o)) := by
  constructor
  · intro i
    exact (Send.extend (cost_plant i).tame ..).weaken
      (le_joint (fun i => (batch P (x i)).extend (air (plant i)) (batch _ o)) i)
  · intro i
    refine carry_joint.mpr fun j => (send_extend (cost_plant j).tame).mpr
      ⟨?_,(Send.batchFree (cost_take i) o).weaken (batch_mono (h i))⟩
    rw [take_plant]
    split
    · subst j; exact .one
    exact .zero

theorem packed : Packed x (pack P x) :=
  packed_of_lower (base_le _)


variable {V : Cell e A (tag ι * P)} {Y : Cell e A Q}

theorem send_out {f} :
    Send (pack P x) f Y ↔ ∀ i, Send (batch P (x i)) (f ◆ plant i) Y := by
  refine ⟨fun h i => (packed.has i).mm h, fun h => ?_⟩
  rw [← panel_plant f]
  exact Send.sum (fun i => (packed.gives i).mm (h i)) _

theorem send_into {f} :
    Send Y f (pack P x) ↔ ∀ i, Send Y (take i ◆ f) (batch P (x i)) := by
  refine ⟨fun h i => h.mm (packed.gives i), fun h => ?_⟩
  rw [← stack_take f]
  exact Send.sum (fun i => (h i).mm (packed.has i)) _

theorem pack_le :
    pack P x ≤ V ↔ ∀ i, Send (batch P (x i)) (plant i) V := by
  rw [← send_one, send_out]; simp

theorem le_pack :
    V ≤ pack P x ↔ ∀ i, Send V (take i) (batch P (x i)) := by
  rw [← send_one, send_into]; simp

theorem Packed.eq (h : Packed x V) : V = pack P x :=
  le_antisymm (le_pack.mpr h.gives) (pack_le.mpr h.has)

theorem pack_mono (h : ∀ i, x i ≤ y i) : pack P x ≤ pack P y :=
  pack_le.mpr fun i => (packed.has i).narrow (batch_mono (h i))


@[simp] theorem pack_const (o : Cloud e A) :
    pack P (fun _ : ι => o) = batch _ o :=
  (Packed.eq ⟨fun i => .batchFree (cost_plant i) _,fun i => .batchFree (cost_take i) _⟩).symm

theorem carry_out {W : Cloud e B} {f : Op B ((tag ι * P) * A)} (hf : e.Admits f) :
    (pack P x).Carry f W ↔ ∀ i, (batch P (x i)).Carry (f ◆ air (plant i)) W := by
  refine ⟨fun h i => (packed.has i).carry.mm h, fun h => ?_⟩
  exact ((le_cut hf).mp (pack_le.mpr fun i =>
    (carry_cut hf _).mpr ⟨(packed.has i).carry,h i⟩)).2

theorem carry_into {W : Cloud e B} {f : Op ((tag ι * P) * A) B} (hf : e.Admits f) :
    W.Carry f (pack P x) ↔ ∀ i, W.Carry (air (take i) ◆ f) (batch P (x i)) := by
  refine ⟨fun h i => h.mm (packed.gives i).carry, fun h => ?_⟩
  exact ((extend_le hf).mp (le_pack.mpr fun i =>
    (carry_extend hf _).mpr ⟨h i,(packed.gives i).carry⟩)).1

theorem pack_sup :
    pack P (fun i => x i ⊔ y i) = pack P x ⊔ pack P y := by
  apply eq_of_forall_ge_iff; intro; simp [pack_le,batch_sup,forall_and]

theorem pack_inf :
    pack P (fun i => x i ⊓ y i) = pack P x ⊓ pack P y := by
  apply eq_of_forall_le_iff; intro; simp [le_pack,batch_inf,forall_and]


theorem pack_shift (s) :
    pack P (fun i => shift s (x i)) = shift s (pack P x) := by
  symm; apply Packed.eq
  constructor
  · intro i; rw [batch_shift]; exact (packed.has i).shifted _
  · intro i; rw [batch_shift]; exact (packed.gives i).shifted _

theorem send_blocks (f : ι → Op Q P) :
    Send (pack P x) (blocks f) (pack Q y) ↔
      ∀ i, Send (batch P (x i)) (f i) (batch Q (y i)) := by
  rw [send_out]
  refine forall_congr' fun i => ?_
  rw [blocks_plant]
  refine ⟨fun h => ?_, fun h => h.mm (packed.has i)⟩
  have k := h.mm (packed.gives i)
  rw [← mm_assoc,take_plant, _root_.ite_eq_left rfl, one_mm] at k
  exact k

theorem send_stack_pack (f : ι → Op P Q) :
    Send Y (stack f) (pack P x) ↔ ∀ i, Send Y (f i) (batch P (x i)) := by
  rw [send_into]; simp

theorem send_panel_pack (f : ι → Op Q P) :
    Send (pack P x) (panel f) Y ↔ ∀ i, Send (batch P (x i)) (f i) Y := by
  rw [send_out]; simp


theorem bill_into {f : Op ((tag ι * P)*A) (Q*A)} (hf : e.Admits f) :
    bill Y f (pack P x) ≤ ∑ i, bill Y (air (take i) ◆ f) (batch P (x i)) := by
  obtain ⟨_, hx, hc, hb⟩ := shrink_many Y
    (fun i => (admits (cost_take i).tame).mm hf) (fun i => batch P (x i))
  exact (bill_shrink hx ((carry_into hf).mpr hc)).trans hb

theorem bill_pack {f : Op (tag ι * P) Q} (hf : e.Tame f) :
    bill Y (air f) (pack P x) ≤ ∑ i, bill Y (air (take i ◆ f)) (batch P (x i)) := by
  simp_rw [air_mm]
  exact bill_into (admits hf)

theorem bill_stack {f : ι → Op P Q} (hf : ∀ i, e.Tame (f i)) :
    bill Y (air (stack f)) (pack P x) ≤ ∑ i, bill Y (air (f i)) (batch P (x i)) := by
  simpa using bill_pack (x:=x) (Y:=Y) (tame_stack hf)

theorem bill_blocks {f : ι → Op Q P} (hf : ∀ i, e.Tame (f i)) :
    bill (pack P x) (air (blocks f)) (pack Q y) =
      ∑ i, bill (batch P (x i)) (air (f i)) (batch Q (y i)) := by
  apply le_antisymm
  · apply (bill_pack (tame_blocks hf)).trans
    refine Finset.sum_le_sum fun i _ => ?_
    rw [take_blocks]
    exact bill_before (hf i) (packed.gives i)

  · refine le_trans ?_ (bill_independent (admits (tame_blocks hf))
      (fun i => (packed.has i).carry) (fun i => (packed.gives i).carry) ?_)
    · apply Finset.sum_le_sum
      intro i _
      rw [← air_mm, ← air_mm, take_blocks, mm_assoc,take_plant, _root_.ite_eq_left rfl,mm_one]
    · intro i j hij
      rw [← air_mm, ← air_mm, take_blocks, mm_assoc,take_plant, _root_.ite_eq_right hij.symm, mm_zero, air_zero]
      exact .zero cell_peers

theorem width_gap_pack :
    width e (tag ι * P) * gap (pack P x) (pack P y) = ∑ i, width e P * gap (x i) (y i) := by
  have h : blocks (fun _ : ι => (1 : Op P P)) = 1 := by
    apply play_ext'; intro n v; funext a; simp
  simpa only [h,bill,air_one,leak_one,gap_batch] using
    bill_blocks (x:=x) (y:=y) (P:=P) (fun _ => .one)

theorem cash_pack : cash (pack P x) = ∑ i, width e P * vol (x i) := by
  have gap0 {D : Slot} [Live D] (z : Cloud e D) :
      vol z = gap z 0 - gap 0 z := by
    simp [gap,sup_comm]
  simp_rw [cash, gap0, mul_sub]
  rw [← batch_zero (P:=tag ι*P), ← pack_const,width_gap_pack,width_gap_pack,Finset.sum_sub_distrib]


open MeasureTheory in
private theorem width_area_pack :
    width e (tag ι * P) * area (pack P x) (pack P y) = ∑ i, width e P * area (x i) (y i) := by
  rw [area, mul_left_comm, ← integral_const_mul]
  simp_rw [← pack_shift,width_gap_pack]
  rw [integral_finsetSum, Finset.mul_sum]
  · apply Finset.sum_congr rfl
    intro i _
    rw [integral_const_mul,area,mul_left_comm]
  · exact fun _ _ => (integrableOn_gap ..).const_mul _

theorem dist_pack :
    Fintype.card ι * dist (pack P x) (pack P y) ^ 2 = ∑ i, dist (x i) (y i) ^ 2 := by
  rw [← mul_right_inj' (width_pos e P).ne', ← mul_assoc,
    mul_comm (width e P), ← width_tag_mul, ← (near _ _).area_sum, mul_add,
    width_area_pack,width_area_pack, ← Finset.sum_add_distrib, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by rw [← mul_add,(near _ _).area_sum]

theorem lipschitz_pack : LipschitzWith 1 (pack P : (ι → Cloud e A) → _) := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  rw [NNReal.coe_one, one_mul, ← sq_le_sq₀ dist_nonneg dist_nonneg,
    ← mul_le_mul_iff_right₀ (show 0 < (Fintype.card ι : ℝ) by positivity),dist_pack,
    ← nsmul_eq_mul]
  exact Finset.sum_le_card_nsmul _ _ _ (fun i _ =>
    pow_le_pow_left₀ dist_nonneg (dist_le_pi_dist _ _ _) _)


variable {α : Type*} {l : Filter α}

theorem tendsto_pack {f : α → ι → Cloud e A}
    (hf : ∀ i, Tendsto (fun t => f t i) l (𝓝 (x i))) :
    Tendsto (fun t => pack P (f t)) l (𝓝 (pack P x)) :=
  (lipschitz_pack.continuous.tendsto _).comp (tendsto_pi_nhds.mpr hf)

theorem tendsto_bill {X : Cell e A P}
    {f : Op (Q*A) (P*A)} (hf : e.Admits f)
    {a b} (ha : Tendsto a l (𝓝 X)) (hb : Tendsto b l (𝓝 Y)) :
    Tendsto (fun t => bill (a t) f (b t)) l (𝓝 (bill X f Y)) :=
  (tendsto_leak hf ha hb).const_mul _

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Sound
