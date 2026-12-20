module
public import OAI.NumberTheory.BSD.C02.Contact.Hub
public import OAI.NumberTheory.BSD.C02.Fixed.Ops
import OAI.NumberTheory.ExtendedRiemannHypothesis.Price.Soft
import OAI.NumberTheory.RankCircuits.Cash

/-!
# Soft summation upper bound for binary partitions

In the form: if sale prices of each part are covered by r plus W times
log masses (W bounding width), then combined sale at most r.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.C02.Contact

open HeckeWeil Prism T
open scoped Classical

open Real

open ExtendedRiemannHypothesis in
private lemma soft_le {I : Type} [Fintype I] {w W : ℝ} (hw : 0 ≤ w) (hW : w ≤ W)
    {p : I → ℝ} (pos : ∀ i, 0 < p i) (sum : ∑ i, p i = 1)
    {f : I → WithBot ℝ} {r : ℝ}
    (le : ∀ i, f i ≤ (r + W * log (p i) : ℝ)) :
    soft w f ≤ r := by
  calc
    _ ≤ soft w (fun i => ((w * log (p i) : ℝ) : WithBot ℝ) + r) := by
      refine soft_mono hw fun i => (le i).trans ?_
      rw [← WithBot.coe_add, WithBot.coe_le_coe, add_comm _ r]
      apply add_le_add le_rfl
      apply mul_le_mul_of_nonpos_right hW
      exact log_nonpos (pos _).le ((Finset.single_le_sum (f := p)
        (fun _ _ => (pos _).le) (Finset.mem_univ i)).trans_eq sum)
    _ ≤ _ := by
      rw [soft_add_const]
      apply add_le_of_nonpos_left
      rcases hw.eq_or_lt with e | e
      · rw [← e, soft_zero]
        exact Finset.sup_le fun i _ => by simp
      · unfold soft
        rw [ite_eq_right e.ne']
        simp only [scaleBot_coe, inv_mul_cancel_left₀ e.ne', expBot_coe, exp_log (pos _),
          sum, logBot_one, scaleBot_zero, le_rfl]

variable {P : Price Site cold}

@[reducible] def part (F : Feat ℚ) (tag : F.X → Bool) (b : Bool) : Feat ℚ :=
  F.set (fun i => if tag i = b then F.val i else 0)

lemma sale_le {F : Feat ℚ} [Finite F.X] {u : Finset Site} (hu : u.Nonempty)
    (supp : F.v.supp ⊆ ↑u) {W : ℝ} (hW : width u ≤ W)
    {p q : ℝ} (hp : 0 < p) (hq : 0 < q) (sum : p + q = 1)
    (tag : F.X → Bool) {r : ℝ}
    (left : sale P (part F tag false) ≤ (r + W * log p : ℝ))
    (right : sale P (part F tag true) ≤ (r + W * log q : ℝ)) :
    sale P F ≤ r := by
  rw [sale_finite, ← costEmb_coe, costEmb_le, Feature.score]
  have := Quiet.full cold
  let v : Bool → F.X → ℚ := fun b => (part F tag b).val
  have h := P.score_sum_le F.sep F.hs hu supp v
  have eqn : ∑ b, v b = F.val := by
    ext i
    rw [Finset.sum_apply, Fintype.sum_bool]
    change (if tag i = true then F.val i else 0) + (if tag i = false then F.val i else 0) = _
    cases tag i <;> simp
  rw [eqn, show cold.c = 0 from ite_eq_right id, add_zero, mul_zero, zero_mul,
    WithBot.coe_zero, add_zero] at h
  apply h.trans
  refine soft_le (width_nonneg _) hW (p := fun b => if b then q else p)
    (by rintro (_|_); exact hp; exact hq) (by simpa using (add_comm q p).trans sum) ?_
  intro b
  have : Finite (part F tag b).X := inferInstanceAs (Finite F.X)
  change (part F tag b).score P ≤ _
  rw [← costEmb_le, costEmb_coe, ← sale_finite]
  cases b
  · exact left
  · exact right

lemma post_le {A : Slot} {F : Packet ℚ A} [Finite F.X]
    {h : ℝ} (nn : 0 ≤ h) (short : F.Short h)
    {x : Site} {w : A → ℝ} {W : ℝ} (hW : ‖x‖ + 10 * h ≤ W)
    {p q : ℝ} (hp : 0 < p) (hq : 0 < q) (sum : p + q = 1)
    (tag : (post F x w).X → Bool) {r : ℝ}
    (left : sale P (part (post F x w) tag false) ≤ (r + W * log p : ℝ))
    (right : sale P (part (post F x w) tag true) ≤ (r + W * log q : ℝ)) :
    sale P (post F x w) ≤ r := by
  have : Finite (post F x w).X := inferInstanceAs (Finite (A × F.X))
  refine sale_le (u := insert x F.v.finite_supp.toFinset)
    (Finset.insert_nonempty ..) ?_ ?_ hp hq sum tag left right
  · rintro a ⟨i,j,h⟩
    rw [Finset.mem_coe, Finset.mem_insert, Set.Finite.mem_toFinset]
    exact or_iff_not_imp_left.mpr fun ne =>
      ⟨i.2, j.2, fun e => h ⟨fun he => False.elim (ne he), e⟩⟩
  · exact (width_insert_ball nn (fun a ha => short a ((Set.Finite.mem_toFinset _).mp ha)) x).trans hW

lemma sale_part_eq {F G : Feat ℚ} {tag : F.X → Bool} {b : Bool} (f : G.X → F.X)
    (hand : ∀ i, tag (f i) = b)
    (cover : ∀ j, tag j = b → F.val j ≠ 0 → j ∈ Set.range f)
    (rel : ∀ a i j, F.v.rel a (f i) (f j) ↔ G.v.rel a i j)
    (s : ∀ i, F.s (f i) = G.s i)
    (val : ∀ i, F.val (f i) = G.val i) :
    sale P (part F tag b) = sale P G := by
  refine sale_match f id ⟨rel, ?_, fun _ _ => ⟨_,rfl⟩, fun i => ?_, fun i _ => s i⟩
  · intro j h
    change (if tag j = b then F.val j else 0) ≠ 0 at h
    split at h
    · exact cover _ ‹_› h
    · exact (h rfl).elim
  · exact (ite_eq_left (hand i)).trans (val i)

variable {A : Slot} {F G : Packet ℚ A}

lemma blend_le [Finite F.X] [Finite G.X]
    {h : ℝ} (nn : 0 ≤ h) (f : F.Lot cold h) (g : G.Lot cold h)
    (J : ℝ) (a : Spot) {W : ℝ} (hW : ‖hub J + cloud 1 a‖ + 10 * h ≤ W)
    {p q : ℝ} (hp : 0 < p) (hq : 0 < q) (sum : p + q = 1) {r : ℝ}
    (left : sale P (post F (hub J + cloud 1 a)) ≤ (r + J * log (size A) + W * log p : ℝ))
    (right : sale P (post G (hub J + cloud 1 a)) ≤ (r + J * log (size A) + W * log q : ℝ)) :
    F.blend G P (fair A) h ≤ r := by
  have : Nonempty {t : Finset Site // ∀ x ∈ t, ‖x‖ ≤ h} := ⟨∅, by simp⟩
  apply ciSup_le
  rintro ⟨t,ht⟩
  have H := f.mux g nn ht
  apply book_le H.toStock J a
  have : Finite (F.mux G t).X := inferInstanceAs (Finite (F.X ⊕ G.X))
  refine post_le nn H.short hW hp hq sum (fun i => Sum.isRight i.2) ?_ ?_
  · refine Eq.trans_le ?_ left
    refine sale_part_eq (fun i => (i.1, Sum.inl i.2)) (fun _ => rfl) ?_
      (fun _ _ _ => and_congr Iff.rfl Feature.left_panel) (fun _ => rfl) (fun _ => rfl)
    rintro ⟨i,j|j⟩ _ _
    · exact ⟨⟨i,j⟩,rfl⟩
    · contradiction
  · refine Eq.trans_le ?_ right
    refine sale_part_eq (fun i => (i.1, Sum.inr i.2)) (fun _ => rfl) ?_
      (fun _ _ _ => and_congr Iff.rfl Feature.right_panel) (fun _ => rfl) (fun _ => rfl)
    rintro ⟨i,j|j⟩ _ _
    · contradiction
    · exact ⟨⟨i,j⟩,rfl⟩

/-- If left normalized sale ≤0 and right ≤d (signed). -/
lemma blend_le_exp [Finite F.X] [Finite G.X]
    {h : ℝ} (nn : 0 ≤ h) (f : F.Lot cold h) (g : G.Lot cold h)
    (J : ℝ) (a : Spot) {W : ℝ} (pos : 0 < W) (hW : ‖hub J + cloud 1 a‖ + 10 * h ≤ W)
    {d : ℝ}
    (left : sale P (post F (hub J + cloud 1 a)) ≤ (J * log (size A) : ℝ))
    (right : sale P (post G (hub J + cloud 1 a)) ≤ (d + J * log (size A) : ℝ)) :
    F.blend G P (fair A) h ≤ W * exp (d / W) := by
  let x := exp (d / W)
  have hx : 0 < x := exp_pos _
  calc
    _ ≤ W * log (1 + x) := by
      refine blend_le nn f g J a hW (p := 1 / (1+x)) (q := x / (1+x))
        (by positivity) (by positivity) (by field_simp) ?_ ?_
      · refine left.trans_eq (congrArg _ ?_)
        rw [one_div, log_inv]
        ring
      · refine right.trans_eq (congrArg _ ?_)
        rw [log_div hx.ne' (by positivity), show log x = _ from log_exp _, mul_sub,
          mul_div_cancel₀ _ pos.ne']
        ring
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left _ pos.le
      change _ ≤ x
      linarith only [log_le_sub_one_of_pos (by positivity : 0 < 1 + x)]

end OAI.NumberTheory.BSD.C02.Contact

end
end

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.C02.Contact

open HeckeWeil Prism T
open scoped Classical

open Real

lemma stock_of_span {A : Slot} {F : Packet ℚ A} [Finite F.X] (h : F.Spans) :
    F.Stock cold :=
  ⟨fun _ _ => by let := Fintype.ofFinite F.X; exact (hasSum_fintype _).summable,
    h, 1, fun _ _ => abv_le _⟩

def bit (A : Slot) (i j : A) : ℚ := if i = j then 1 else 0

lemma bit_self (A : Slot) (i : A) : bit A i i = 1 := ite_eq_left rfl

lemma bit_ne {A : Slot} {i j : A} (h : i ≠ j) : bit A i j = 0 := ite_eq_right h

lemma bit_prod (A B : Slot) (i j : A × B) :
    bit (A * B) i j = bit A i.1 j.1 * bit B i.2 j.2 := by
  by_cases h : i.1 = j.1
  · by_cases k : i.2 = j.2
    · rw [Prod.ext h k, bit_self, bit_self, bit_self, mul_one]
    · rw [bit_ne k, mul_zero]
      exact bit_ne fun e => k (congrArg Prod.snd e)
  · rw [bit_ne h, zero_mul]
    exact bit_ne fun e => h (congrArg Prod.fst e)

def strand (A : Slot) (a : Spot) : Packet ℚ A :=
  .atom (cloud 1 a) (fun _ : A => 0) (fun i j => bit A j i)

instance (A : Slot) (a : Spot) : Finite (strand A a).X :=
  inferInstanceAs (Finite A)

lemma stock_strand (A : Slot) (a : Spot) : (strand A a).Stock cold := by
  refine stock_of_span (top_unique fun v _ => ?_)
  change v ∈ Submodule.span ℚ (Set.range fun i j => bit A j i)
  refine (Submodule.mem_span_range_iff_exists_fun ℚ).mpr ⟨v, ?_⟩
  ext j
  simp [bit]

lemma lot_strand (A : Slot) {a : Spot} {h : ℝ} (ha : ‖a‖ ≤ h) :
    (strand A a).Lot cold h := by
  refine ⟨stock_strand .., ?_⟩
  rintro x ⟨i,j,hx⟩
  have : x = cloud 1 a := by_contra fun e => hx (fun he => False.elim (e he))
  rwa [this, cloud_norm]

variable {P : Price Site cold}

lemma sale_strand (A : Slot) (a : Spot) (x : Site) :
    sale P (post (strand A a) x) = (dist x (cloud 1 a) * log (size A) : ℝ) := by
  rw [size, ← ghz_pair _ _ (P := P) (by simp)]
  refine sale_match (fun i : A => (i,i)) id
    ⟨?_, ?_, fun _ _ => ⟨_,rfl⟩, fun i => bit_self A i, fun _ _ => zero_add 0⟩
  · intro b i j
    change ((b = x → i = j) ∧ (b = cloud 1 a → i = j)) ↔
      (b ∈ ({x, cloud 1 a} : Finset Site) → i = j)
    simp [or_imp]
  · rintro ⟨i,j⟩ (h : bit A i j ≠ 0)
    have : i = j := by_contra fun e => h (bit_ne e)
    subst j
    exact ⟨_,rfl⟩

lemma sale_post_shift {A : Slot} (F : Packet ℚ A) (x : Site) (s : ℝ) :
    sale P (post (F.shift s) x) = sale P (post F x) + s := by
  rw [← sale_shift]
  exact sale_match id id ⟨fun _ _ _ => Iff.rfl, fun _ _ => ⟨_,rfl⟩, fun _ _ => ⟨_,rfl⟩,
    fun _ => rfl, fun i _ => (add_assoc 0 (F.s i.2) s).symm⟩

def Point (R : Room) := {a : Spot // ‖a‖ ≤ R.h}

def Point.loc {R : Room} (a : Point R) : Spot := a.1

lemma Point.bound {R : Room} (a : Point R) : ‖a.loc‖ ≤ R.h := a.2

def Room.center (R : Room) : Point R := ⟨0, by rw [norm_zero]; exact R.nn⟩

def Room.edge (R : Room) : Point R := ⟨R.t, le_rfl⟩

namespace Ticket

variable {R : Room} {A B : Slot}

def wire (A : Slot) (a : Point R) : Ticket R A :=
  of R A _ (lot_strand A a.bound)

open Filter Topology in
lemma vol_wire (A : Slot) (a : Point R) : (wire A a).vol = 0 := by
  rw [wire, vol_of]
  refine tendsto_nhds_unique (raw_limit (stock_strand ..)) ?_
  have h := (hub_dist_lim a.loc).mul_const (log (size A))
  rw [zero_mul] at h
  refine h.congr fun J => ?_
  have e := sale_post (stock_strand A a.loc) (P := R.p) J 0
  rw [sale_strand, EReal.coe_eq_coe_iff] at e
  rw [sub_mul, e]

lemma tensor_wire (A B : Slot) (a : Point R) :
    (wire A a).tensor (wire B a) = wire (A * B) a := by
  apply Ticket.ext
  rw [wire, wire, tensor_of, wire, of_tone, of_tone]
  refine Bell.eq_congr id Function.surjective_id ?_ (fun _ => zero_add 0)
    (fun _ => funext fun _ => (bit_prod ..).symm)
  exact fun _ _ _ => ⟨fun h e => Prod.ext (h.1 e) (h.2 e), fun h =>
    ⟨fun e => congrArg Prod.fst (h e), fun e => congrArg Prod.snd (h e)⟩⟩

lemma eq_wire {F : Packet ℚ A} [Finite F.X] (f : F.Lot cold R.h) (a : Point R)
    (rel : ∀ b i j, F.v.rel b i j ↔ (b = cloud 1 a.loc → i = j))
    (s : ∀ i, F.s i = 0) :
    of R A F f = wire A a := by
  apply Ticket.ext
  rw [wire, of_tone, of_tone]
  apply le_antisymm
  · exact atom_le _ (stock_strand ..).spans (fun _ _ h => h rfl)
      (fun _ _ _ => (rel ..).mpr) (fun _ _ => (s _).le)
  · exact atom_le _ f.spans (fun _ _ h => (rel ..).mp h rfl)
      (fun _ _ _ => id) (fun _ _ => (s _).ge)

lemma reix_wire (e : A ≃ B) (a : Point R) :
    (wire A a).reix e = wire B a := by
  rw [wire, reix_of]
  let : Finite ((strand A a.loc).rows e.symm).X := inferInstanceAs (Finite A)
  exact eq_wire _ _ (fun _ _ _ => Iff.rfl) (fun _ => rfl)

lemma left_wire (a : Point R) (m : Matrix A A ℚ) (h : Function.Surjective m.mulVec) :
    (wire A a).left m h = wire A a := by
  rw [wire, left_of]
  let : Finite ((strand A a.loc).left m).X := inferInstanceAs (Finite A)
  exact eq_wire _ _ (fun _ _ _ => Iff.rfl) (fun _ => rfl)

lemma blend_self_shift (x : Ticket R A) (y : Ticket R B) (s : ℝ) :
    x.blend (x.shift s) - x.vol = y.blend (y.shift s) - y.vol := by
  have h := blend_tensor x (x.shift s) y
  rw [tensor_shift_left, ← tensor_shift_right, blend_tensor_left] at h
  linarith only [h]

lemma blend_wire_exp (A : Slot) (a b : Point R) {J : ℝ} (pos : 0 < J)
    (hj : R.h ≤ J) (hd : dist a.loc b.loc ^ 2 * log (size A) ≤ J^2) (s : ℝ) :
    (wire A a).blend ((wire A b).shift (-s)) ≤ 36 * J * exp (-s / (12 * J)) := by
  rw [wire, wire, shift_of, blend_of]
  have : Finite ((strand A b.loc).shift (-s)).X := inferInstanceAs (Finite A)
  calc
    _ ≤ 12 * J * exp ((J - s) / (12 * J)) := by
      refine blend_le_exp R.nn (lot_strand A a.bound)
        ((lot_strand A b.bound).shift _) J a.loc (by positivity) ?_ ?_ ?_
      · have h := norm_add_le (hub J) (cloud 1 a.loc)
        rw [cloud_norm, show ‖hub J‖ = J by simp [hub, abs_of_pos pos]] at h
        linarith only [h, a.bound, hj]
      · rw [sale_strand, above_dist, dist_self, zero_pow (by decide), add_zero,
          sqrt_sq pos.le]
      · rw [sale_post_shift, sale_strand, above_dist, ← EReal.coe_add, EReal.coe_le_coe_iff]
        cash only [pos, hd, log_nonneg_size A]
    _ ≤ _ := by
      have h : exp (1 / 12) ≤ 3 := by
        have h := add_one_le_exp (-(1/12))
        rw [exp_neg] at h
        cash only [h]
      rw [show (J-s) / (12 * J) = 1 / 12 + -s / (12 * J) by field_simp; ring, exp_add]
      calc
        _ ≤ 12 * J * (3 * exp (-s / (12 * J))) := by gcongr
        _ = _ := by ring

lemma blend_pad (x : Ticket R A) (pos : 0 < R.h) (s : ℝ) :
    x.blend (x.shift (-s)) ≤ x.vol + 36 * R.h * exp (-s / (12 * R.h)) := by
  rw [← sub_le_iff_le_add', blend_self_shift x (wire 1 R.center), vol_wire, sub_zero]
  exact blend_wire_exp _ _ _ pos le_rfl
    (by rw [dist_self, zero_pow (by decide), zero_mul]; positivity) _

/-- Switch between a two-wire packet and a row-transformed copy.
The size of the transverse wire does not enter. -/
lemma blend_bare (A D : Slot) (m : Matrix (A * D) (A * D) ℚ)
    (hm : Function.Surjective m.mulVec)
    {J : ℝ} (pos : 0 < J) (hj : R.h ≤ J)
    (hd : R.h ^ 2 * log (size A) ≤ J ^ 2) (s : ℝ) :
    let x := (wire A R.center).tensor (wire D R.edge)
    x.blend ((x.left m hm).shift (-s)) ≤ 72 * J * exp (-s / (24 * J)) := by
  intro x
  let y := wire (A * D) R.edge
  have h := blend_triangle x (y.shift (-(s/2))) ((x.left m hm).shift (-s))
  rw [vol_shift, vol_wire] at h
  have h2 : (y.shift (-(s/2))).blend ((x.left m hm).shift (-s)) =
      y.blend (x.shift (-(s/2))) + -(s/2) := by
    rw [← blend_left m hm y, left_wire, left_shift, ← blend_shift, shift_shift,
      show -(s/2)+-(s/2) = -s by ring]
  rw [h2] at h
  dsimp only [x, y] at h
  rw [← tensor_wire, ← tensor_shift_left _ _ (-(s/2)), blend_tensor,
    ← tensor_shift_left (wire A R.center), blend_tensor, vol_wire] at h
  have d : dist R.edge.loc R.center.loc = R.h := dist_zero_right R.t
  rw [show -s / (24 * J) = -(s/2) / (12 * J) by ring]
  dsimp only [x]
  linarith only [h,
    blend_wire_exp A R.center R.edge pos hj (by rwa [dist_comm, d]) (s/2),
    blend_wire_exp A R.edge R.center pos hj (by rwa [d]) (s/2)]

end Ticket
end OAI.NumberTheory.BSD.C02.Contact

end
end

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.C02.Contact

open HeckeWeil Prism T
open scoped Classical

open Real Filter Topology
open ProbabilityTheory MeasureTheory

section Bridge
variable {A : Slot}

lemma Shows.support {F : Packet ℚ A} {g : Gen ℚ A} (s : Shows F g) :
    F.v.supp = cloud 1 '' g.supp := by
  ext a
  constructor
  · rintro ⟨x,y,h⟩
    rw [s.rel] at h
    change ¬∀ b, _ → _ at h
    push Not at h
    obtain ⟨b,hb,k⟩ := h
    exact ⟨b, ⟨_,_,k⟩,hb⟩
  · rintro ⟨b,⟨x,y,h⟩,rfl⟩
    obtain ⟨i,rfl⟩ := s.e.surjective x
    obtain ⟨j,rfl⟩ := s.e.surjective y
    exact ⟨i,j, fun e => h ((s.rel ..).mp e _ rfl)⟩

lemma lamps_eq {F G : Packet ℚ A} {g : Bool → Gen ℚ A}
    (s : Shows F (g false)) (t : Shows G (g true)) [DecidableEq Site] :
    F.lamps G (insert 0 ∅) = cloud 1 '' (Gen.tags ∅ g) := by
  have : (⋃ i, (g i).supp) = (g false).supp ∪ (g true).supp := by ext; simp
  rw [Feature.lamps, s.support, t.support, Gen.tags, this]
  simp [cloud_zero, Set.image_union, Set.image_insert_eq]

private def sigmaBool (x : Bool → Type) : x false ⊕ x true ≃ Sigma x where
  toFun := Sum.elim (Sigma.mk false) (Sigma.mk true)
  invFun
    | ⟨false,u⟩ => Sum.inl u
    | ⟨true,u⟩ => Sum.inr u
  left_inv := by rintro (u|u) <;> rfl
  right_inv := by rintro ⟨_|_,_⟩ <;> rfl

private def showsMux {F G : Packet ℚ A} (g : Bool → Gen ℚ A)
    (s : Shows F (g false)) (t : Shows G (g true)) :
    Shows (F.mux G ∅) (Gen.concat ∅ g) where
  e := (Equiv.sumCongr s.e t.e).trans (sigmaBool fun i => (g i).X)
  rel := by
    let : DecidableEq Site := fun _ _ => Classical.propDecidable _
    rintro a (i|i) (j|j)
    · exact Feature.left_panel.trans ((s.rel ..).trans (forall_congr' fun b =>
        imp_congr_right fun _ => (Gen.rel_sumView ∅ g b false ..).symm))
    · constructor
      · intro h b e k
        exfalso
        apply h
        rw [lamps_eq s t]
        exact ⟨_,k,e⟩
      · intro h k
        rw [lamps_eq s t] at k
        obtain ⟨b,k,rfl⟩ := k
        exact Bool.false_ne_true.symm (h b rfl k).choose
    · constructor
      · intro h b e k
        exfalso
        apply h
        rw [lamps_eq s t]
        exact ⟨_,k,e⟩
      · intro h k
        rw [lamps_eq s t] at k
        obtain ⟨b,k,rfl⟩ := k
        exact Bool.false_ne_true (h b rfl k).choose
    · exact Feature.right_panel.trans ((t.rel ..).trans (forall_congr' fun b =>
        imp_congr_right fun _ => (Gen.rel_sumView ∅ g b true ..).symm))
  s := by rintro (i|i); exact s.s i; exact t.s i
  val := by rintro (i|i); exact s.val i; exact t.val i

private def showsWire (A : Slot) (a : Spot) : Shows (strand A a) (Gen.wire ℚ A a) where
  e := Equiv.refl A
  rel _ _ _ := ⟨fun h _ e e' => h (e.symm.trans (congrArg _ e')), fun h e => h a e.symm rfl⟩
  s _ := rfl
  val _ _ := rfl

private lemma shift_zero (g : Gen ℚ A) : g.shift 0 = g := by
  cases g
  simp [Gen.shift]

end Bridge

def pulse : ℝ := ∫ z : ℝ, z⁺ ∂gaussianReal 0 1

lemma pulse_pos : 0 < pulse := by
  apply (integral_pos_iff_support_of_nonneg (fun _ => posPart_nonneg _)
    ((memLp_id_gaussianReal 1).integrable (by simp)).pos_part).mpr
  refine lt_of_lt_of_le ?_ (measure_mono (s := Set.Ioi 0)
    (fun z hz => (lt_max_of_lt_left hz).ne'))
  refine pos_iff_ne_zero.mpr fun h => ?_
  have := gaussianReal_absolutelyContinuous' 0 one_ne_zero h
  simp at this

lemma pulse_scale {x : ℝ} (hx : 0 ≤ x) :
    ∫ z : ℝ, (x * z)⁺ ∂gaussianReal 0 1 = x * pulse := by
  simp_rw [show ∀ z : ℝ, (x * z)⁺ = x * z⁺ by intro z; simp [posPart, mul_max_of_nonneg _ _ hx]]
  exact integral_const_mul x _

namespace Room

def straight (R : Room) (A : Slot) : ℝ :=
  (Ticket.wire A R.center).blend (Ticket.wire A R.edge)

lemma straight_est (R : Room) :
    ∃ C : ℝ, ∀ A : Slot,
      |R.straight A - R.h * √(log (size A)) * pulse| ≤ C * log (2 + log (size A)) + 10 * R.h := by
  obtain ⟨C, -, hC⟩ := WireAPI.vol_sub_call
  refine ⟨C * R.h, fun A => ?_⟩
  have h := hC A (t := cold) id R.p one_pos 0 R.t 0
  dsimp only at h
  simp only [neg_zero, shift_zero, Nat.card_eq_fintype_card, dist_zero_left, one_mul, sub_zero,
    norm_zero, zero_add, mul_one] at h
  have f := lot_strand A R.center.bound
  have g := lot_strand A R.edge.bound
  have he : ∀ x ∈ (∅ : Finset Site), ‖x‖ ≤ R.h := by simp
  rw [(showsMux _ (showsWire A 0) (showsWire A R.t)).vol_eq ((f.mux g R.nn he).toStock),
    pulse_scale (by positivity)] at h
  obtain ⟨l,r⟩ := Feature.blend_mux (P := R.p) R.nn f g .fair he
  rw [straight, Ticket.wire, Ticket.wire, Ticket.blend_of]
  rw [abs_le] at h ⊢
  rw [← show R.h = ‖R.t‖ from rfl, ← show size A = (Fintype.card A : ℝ) from rfl] at h
  constructor
  · linarith only [l, h.1, R.nn]
  · linarith only [r, h.2]

lemma straight_limit (R : Room) (A : ℕ → Slot) {L : ℝ} (hL : 0 < L)
    (sz : ∀ n, log (size (A n)) = 2^n * L) :
    Tendsto (fun n => R.straight (A n) / √((2:ℝ)^n)) atTop (𝓝 (R.h * √L * pulse)) := by
  obtain ⟨C,hC⟩ := R.straight_est
  have g : Tendsto (fun x => log (2 + x * L) / √x) atTop (𝓝 0) := by
    have hx : Tendsto (fun x => log x / √x) atTop (𝓝 0) := by
      simp_rw [sqrt_eq_rpow]
      exact (isLittleO_log_rpow_atTop (by norm_num)).tendsto_div_nhds_zero
    have hl : Tendsto (fun x => log (2/x + L)) atTop (𝓝 (log (0 + L))) :=
      ((tendsto_const_nhds.div_atTop tendsto_id).add_const L).log (by positivity)
    rw [← zero_add (0:ℝ)]
    refine (hx.add (hl.div_atTop tendsto_sqrt_atTop)).congr' ?_
    filter_upwards [eventually_gt_atTop 0] with x hx
    rw [← add_div, ← log_mul hx.ne' (by positivity), mul_add, mul_div_cancel₀ _ hx.ne']
  have u : Tendsto (fun x => (C * log (2 + x * L) + 10 * R.h) / √x) atTop (𝓝 0) := by
    simp_rw [add_div, mul_div_assoc C]
    simpa using (g.const_mul C).add
      ((tendsto_const_nhds (x := 10 * R.h)).div_atTop tendsto_sqrt_atTop)
  refine tendsto_iff_norm_sub_tendsto_zero.mpr (squeeze_zero (fun _ => norm_nonneg _) ?_
    (u.comp (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℝ) < 2))))
  intro n
  rw [Real.norm_eq_abs, div_sub' (by positivity), abs_div, abs_of_pos (by positivity : 0 < √((2:ℝ)^n))]
  apply div_le_div_of_nonneg_right _ (by positivity)
  have h := hC (A n)
  rw [sz, sqrt_mul (by positivity)] at h
  rwa [show √((2:ℝ)^n) * (R.h * √L * pulse) = R.h * (√((2:ℝ)^n) * √L) * pulse by ring]

end Room

namespace Ticket
variable {R : Room} {A : Slot}

private def line (a b : Point R) (t : ℝ) : Spot :=
  (1-t) • a.loc + t • b.loc

private lemma movesLine (F : Packet ℚ A) (B : Slot) (a b : Point R) :
    Moves (fun t => F.tensor (strand B (line a b t))) := by
  refine (Moves.const F).both ?_ _
  exact Moves.atom (cloud 1 a.loc, cloud 1 b.loc)
    (by intro t; apply WithLp.ofLp_injective; apply Prod.ext <;> simp [cloud, Stops.run, line])
    (fun _ _ _ _ => by ring) _

private lemma chord (x y : Ticket R A) (B : Slot) (a b : Point R) :
    2 * x.blend y ≤
      (x.tensor (wire B a)).blend (y.tensor (wire B b)) +
      (x.tensor (wire B b)).blend (y.tensor (wire B a)) := by
  let c : Point R := ⟨line a b (1/2), by
    unfold line
    apply (norm_add_le ..).trans
    rw [norm_smul, norm_smul]
    norm_num
    linarith only [a.bound, b.bound]⟩
  suffices 2 * (x.tensor (wire B c)).blend (y.tensor (wire B c)) ≤
      (x.tensor (wire B a)).blend (y.tensor (wire B b)) +
      (x.tensor (wire B b)).blend (y.tensor (wire B a)) by
    rwa [blend_tensor, vol_wire, add_zero] at this
  cases x using Ticket.cases with | of F f =>
  cases y using Ticket.cases with | of G g =>
  simp only [wire, tensor_of, blend_of]
  have H := Feature.blend_chord (P := R.p) (movesLine F B a b) (movesLine G B b a)
    (t := 1/2) (by constructor <;> norm_num) R.nn
  have e0 (a b : Point R) : line a b 0 = a.loc := by simp [line]
  have e1 (a b : Point R) : line a b 1 = b.loc := by simp [line]
  rw [e0,e1,e0,e1, show line a b (1/2) = c.loc from rfl,
    show line b a (1/2) = c.loc by
      change _ = line a b _
      rw [line,line, add_comm]
      norm_num] at H
  specialize H (f.tensor (lot_strand _ a.bound)) (f.tensor (lot_strand _ b.bound))
    (f.tensor (lot_strand _ c.bound)) (g.tensor (lot_strand _ b.bound))
    (g.tensor (lot_strand _ a.bound)) (g.tensor (lot_strand _ c.bound)) (m := fair (A * B)) .fair
  linarith only [H]

/-- One wire ending at center and one at transverse. -/
def cross (R : Room) (D : Slot) : Ticket R (D * D) :=
  (wire D R.center).tensor (wire D R.edge)

lemma vol_cross (R : Room) (D : Slot) : (cross R D).vol = 0 := by
  rw [cross, vol_tensor, vol_wire, vol_wire, add_zero]

lemma swap_cross (R : Room) (D : Slot) :
    (cross R D).reix (B := D * D) (Equiv.prodComm D D) =
      (wire D R.edge).tensor (wire D R.center) :=
  tensor_comm ..

lemma cross_bound (R : Room) (D : Slot) :
    2 * R.straight D - R.straight (D * D) ≤
      (cross R D).blend ((cross R D).reix (Equiv.prodComm D D)) := by
  rw [swap_cross, sub_le_iff_le_add, Room.straight, Room.straight, ← tensor_wire,
    ← tensor_wire D D R.edge]
  exact chord _ _ _ _ _

variable {B : Slot}

def cube (x : Ticket R A) : (n : ℕ) → Ticket R (A.cube n)
  | 0 => x
  | n+1 => (x.cube n).tensor (x.cube n)

lemma cube_mono {x y : Ticket R A} (h : x ≤ y) (n : ℕ) :
    x.cube n ≤ y.cube n := by
  induction n with
  | zero => exact h
  | succ n ih => exact tensor_mono ih ih

lemma vol_cube (x : Ticket R A) (n : ℕ) :
    (x.cube n).vol = 2^n * x.vol := by
  induction n with
  | zero => rw [pow_zero, one_mul]; rfl
  | succ n ih =>
    change ((x.cube n).tensor (x.cube n)).vol = _
    rw [vol_tensor, ih, pow_succ]; ring

lemma cube_wire (A : Slot) (a : Point R) (n : ℕ) :
    (wire A a).cube n = wire (A.cube n) a := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change ((wire A a).cube n).tensor ((wire A a).cube n) = _
    rw [ih]
    exact tensor_wire ..

lemma reix_cube_exists (R : Room) (e : A ≃ B) (n : ℕ) :
    ∃ f : A.cube n ≃ B.cube n, ∀ x : Ticket R A,
      (x.reix e).cube n = (x.cube n).reix f := by
  induction n with
  | zero => exact ⟨e, fun x => rfl⟩
  | succ n ih =>
    obtain ⟨f,hf⟩ := ih
    refine ⟨Equiv.prodCongr f f, fun x => ?_⟩
    change ((x.reix e).cube n).tensor ((x.reix e).cube n) = _
    rw [hf, ← reix_tensor]
    rfl

lemma cube_tensor_exists (R : Room) (A B : Slot) (n : ℕ) :
    ∃ e : (A * B).cube n ≃ ↥(A.cube n * B.cube n),
      ∀ (x : Ticket R A) (y : Ticket R B),
        ((x.tensor y).cube n).reix e = (x.cube n).tensor (y.cube n) := by
  induction n with
  | zero => exact ⟨Equiv.refl _, fun x y => (x.tensor y).reix_refl⟩
  | succ n ih =>
    obtain ⟨e, he⟩ := ih
    refine ⟨(Equiv.prodCongr e e).trans (Equiv.prodProdProdComm ..), fun x y => ?_⟩
    have h := exchange (x.cube n) (y.cube n) (x.cube n) (y.cube n)
    rw [← he x y, ← reix_tensor, reix_reix] at h
    exact h

def turn (x : Ticket R A) (e : A ≃ A) (n : ℕ) : ℝ :=
  (x.cube n).blend ((x.reix e).cube n) - (x.cube n).vol

lemma turn_congr (x : Ticket R A) (e : A ≃ A) (e' : B ≃ B) (f : A ≃ B)
    (h : f.trans e' = e.trans f) (n : ℕ) :
    x.turn e n = (x.reix f).turn e' n := by
  obtain ⟨_,hw⟩ := reix_cube_exists R f n
  unfold turn
  rw [reix_reix, h, ← reix_reix, hw, hw, blend_reix, vol_reix]

lemma turn_tensor (x : Ticket R A) (y : Ticket R B) (e : B ≃ B) (n : ℕ) :
    (x.tensor y).turn (Equiv.prodCongr (Equiv.refl A) e) n = y.turn e n := by
  obtain ⟨w,hw⟩ := cube_tensor_exists R A B n
  unfold turn
  rw [reix_tensor, reix_refl, ← blend_reix _ _ w, ← vol_reix _ w,
    hw, hw, blend_tensor_left, vol_tensor, add_comm,
    add_sub_add_left_eq_sub]

lemma turn_of_le {x y : Ticket R A} (h : x ≤ y) (e : A ≃ A) (n : ℕ) :
    x.turn e n + 2 ^ n * x.vol ≤ y.turn e n + 2 ^ n * y.vol := by
  rw [turn, turn, vol_cube, vol_cube, sub_add_cancel, sub_add_cancel]
  exact blend_mono (cube_mono h n) (cube_mono (reix_mono e h) n)

lemma turn_bound {x y : Ticket R A} (e : A ≃ A) (n : ℕ)
    {z : Ticket R (A.cube n * A.cube n)}
    (hx : z ≤ (x.cube n).tensor (y.cube n))
    (hy : z ≤ (y.cube n).tensor (x.cube n)) :
    |x.turn e n - y.turn e n| ≤
      2 * (2^n * (x.vol + y.vol) - z.vol) + 40 * R.h := by
  obtain ⟨f,hf⟩ := reix_cube_exists R e n
  have h := swing_bound (Equiv.prodCongr f (Equiv.refl _)) hx hy
  rw [swing_tensor, swing_tensor, vol_tensor, vol_tensor, vol_cube, vol_cube] at h
  rw [turn, turn, hf, hf]
  exact h.trans_eq (by ring)

lemma turn_cross (R : Room) (D : Slot) (n : ℕ) :
    2 * R.straight (D.cube n) - R.straight (D.cube n * D.cube n) ≤
      (cross R D).turn (Equiv.prodComm D D) n := by
  obtain ⟨w,hw⟩ := cube_tensor_exists R D D n
  rw [turn, vol_cube, vol_cross, mul_zero, sub_zero, swap_cross, cross,
    ← blend_reix _ _ w, hw, hw, cube_wire, cube_wire, ← swap_cross]
  exact cross_bound ..

end Ticket

lemma log_size_cube (D : Slot) (n : ℕ) :
    log (size (D.cube n)) = 2 ^ n * log (size D) := by
  induction n with
  | zero => rw [pow_zero, one_mul]; rfl
  | succ n ih =>
    rw [Slot.cube, size_mul, log_mul (size_pos _).ne' (size_pos _).ne', ih, pow_succ]
    ring

def spark : ℝ := ((2 - √2) * pulse) / 2

lemma spark_pos : 0 < spark :=
  div_pos (mul_pos (sub_pos.mpr (by rw [sqrt_lt' (by norm_num)]; norm_num)) pulse_pos)
    (by norm_num)

lemma spark_le (R : Room) (D : Slot) (pos : 0 < log (size D))
    (h : R.h * √(log (size D)) = 1) :
    ∀ᶠ n : ℕ in atTop, spark * √((2:ℝ)^n) ≤
      (Ticket.cross R D).turn (Equiv.prodComm D D) n := by
  have u := ((R.straight_limit _ pos (log_size_cube D)).const_mul 2).sub
    (R.straight_limit (fun n => D.cube n * D.cube n)
      (mul_pos (by norm_num : (0:ℝ) < 2) pos) (by
        intro n
        rw [size_mul, log_mul (size_pos _).ne' (size_pos _).ne', log_size_cube]
        ring))
  rw [h, sqrt_mul (by norm_num), mul_left_comm R.h, h] at u
  have k : spark < 2 * (1 * pulse) - √2 * 1 * pulse := by
    have := spark_pos
    unfold spark at *
    linarith only [this]
  filter_upwards [u.eventually (le_mem_nhds k)] with n hn
  change spark ≤ 2 * (_ / _) - _ / _ at hn
  rw [← mul_div_assoc, ← sub_div, le_div_iff₀ (by positivity)] at hn
  exact hn.trans (Ticket.turn_cross ..)

end OAI.NumberTheory.BSD.C02.Contact

end
end
