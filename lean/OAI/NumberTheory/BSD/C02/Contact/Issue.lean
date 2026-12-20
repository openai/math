module
public import OAI.NumberTheory.BSD.C02.Contact.Wire
public import OAI.NumberTheory.BSD.C02.Contact.Monotone

/-!
# Tickets for Cards

Two-legged column packets. Any free center conversion provides
Bell domination. Volume limit and basic rules.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.C02.Contact

open HeckeWeil Prism T
open scoped Classical

open Real

variable {A D : Slot}

/-- Column accessor; transverse index second. -/
def col (x : Card A D) (i : x.C × D) (k : A) : ℚ := x.coef (k,i.2) i.1

/-- The packet with sites fixed. -/
def roll (t : Spot) (x : Card A D) : Packet ℚ A where
  X := x.C × D
  v := (ExtendedRiemannHypothesis.View.atom (cloud 1 0) x.C).prod (ExtendedRiemannHypothesis.View.atom (cloud 1 t) D)
  sep := fun _ _ h => Prod.ext ((h _).1 rfl) ((h _).2 rfl)
  s i := x.score i.1
  hs := .site (cloud 1 0) fun _ _ h => congrArg _ (h.1 rfl)
  val := col x

instance (t : Spot) (x : Card A D) : Finite (roll t x).X :=
  inferInstanceAs (Finite (x.C × D))

def Regular (x : Card A D) : Prop :=
  Submodule.span ℚ (Set.range (col x)) = ⊤

variable {x y : Card A D}

lemma col_eq_sum {M : Matrix y.C x.C ℚ} (h : y.coef * M = x.coef)
    (j : x.C) (d : D) :
    col x (j,d) = ∑ i, M i j • col y (i,d) := by
  ext k
  rw [col, ← h, Matrix.mul_apply, Finset.sum_apply]
  exact Finset.sum_congr rfl fun _ _ => mul_comm _ _

lemma Regular.mono (h : Regular x) (e : x ≤ y) : Regular y := by
  obtain ⟨M,m,-⟩ := e
  refine top_unique (h.ge.trans (Submodule.span_le.mpr ?_))
  rintro _ ⟨⟨j,d⟩,rfl⟩
  rw [col_eq_sum m]
  exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _
    (Submodule.subset_span ⟨_,rfl⟩)

lemma Regular.of_full (h : x.Full) : Regular x := by
  refine top_unique fun v _ => ?_
  obtain ⟨M,m⟩ := h Unit (Matrix.of fun k _ => v k.1)
  let d : D := Classical.ofNonempty
  have e : v = ∑ i, M i () • col x (i,d) := by
    ext k
    rw [show v k = (x.coef * M) (k,d) () by rw [m]; rfl,
      Matrix.mul_apply, Finset.sum_apply]
    exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
  rw [e]
  exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _
    (Submodule.subset_span ⟨_,rfl⟩)

lemma roll_support {t : Spot} {a : Site} (h : a ∈ (roll t x).v.supp) :
    a = cloud 1 0 ∨ a = cloud 1 t := by
  obtain ⟨i,j,h⟩ := h
  by_contra! e
  exact h ⟨fun k => False.elim (e.1 k),fun k => False.elim (e.2 k)⟩

lemma stock_roll (h : Regular x) (t : Spot) : (roll t x).Stock cold :=
  stock_of_span h

lemma lot (R : Room) (h : Regular x) : (roll R.t x).Lot cold R.h := by
  refine ⟨stock_roll h _, fun _ ha => ?_⟩
  rcases roll_support ha with rfl | rfl
  · rw [cloud_norm, norm_zero]; exact R.nn
  · rw [cloud_norm]; exact le_rfl

lemma bell_roll {P : Price Site cold} (t : Spot) (h : x ≤ y) :
    bell P (roll t x) ≤ bell P (roll t y) := by
  obtain ⟨M,m,s⟩ := h
  refine Bell.gate_zero (cloud 1 0) (Equiv.prodComm D y.C) (Equiv.prodComm D x.C) M
    (fun _ _ _ _ _ _ _ h k => ⟨k,h.2⟩) (fun _ _ _ _ h => h.1 rfl)
    (fun _ _ => Set.toFinite _) ?_ ?_
  · intro d j
    rw [finsum_eq_sum_of_fintype]
    exact col_eq_sum m j d
  · exact fun _ i j h _ => (s i j h).trans (le_add_of_nonneg_right (shade_nonneg (abv_le _)))

def showsGen (t : Spot) (x : Card A D) : Shows (roll t x) (x.gen t) where
  e := Equiv.refl (x.C × D)
  rel _ _ _ := ⟨fun h _ k =>
      ⟨fun e => h.1 (k.symm.trans (congrArg _ e)),
       fun e => h.2 (k.symm.trans (congrArg _ e))⟩,
    fun h => ⟨fun e => (h 0 e.symm).1 rfl, fun e => (h t e.symm).2 rfl⟩⟩
  s _ := rfl
  val _ _ := rfl

theorem volumeLimit : VolumeLimitAPI where
  hubPrice_ne_bot x hx t _ _ := by
    rw [(showsGen t x).hub_eq (stock_roll (.of_full hx) t)]
    exact WithBot.coe_ne_bot
  hubPrice_limit x hx t _ := by
    have h := stock_roll (.of_full hx) t
    simp_rw [(showsGen t x).hub_eq h]
    rw [Card.volume, (showsGen t x).vol_eq h]
    exact raw_limit h

def issue (R : Room) (x : Card A D) (hx : Regular x) : Ticket R A :=
  Ticket.of R A _ (lot R hx)

def pass (R : Room) (x : CT A D) : Ticket R A :=
  issue R x.toCard (.of_full x.full)

abbrev vol (R : Room) (x : Card A D) : ℝ := x.volume R.t R.p

lemma issue_vol (R : Room) (hx : Regular x) :
    (issue R x hx).vol = vol R x := by
  rw [issue, Ticket.vol_of]
  exact ((showsGen _ _).vol_eq (lot R hx).toStock).symm

lemma hubCost (p : Price Site cold) (x : Card A D) (t : Spot) (J : ℝ) :
    costEmb (p.hubPrice 1 (x.gen t) J) = sale p (post (roll t x) (hub J)) := by
  let F := post (roll t x) (hub J)
  have : Finite F.X := inferInstanceAs (Finite (A × x.C × D))
  rw [sale_finite F, Feature.score, Price.hubPrice]
  have v : F.v = (x.gen t).place 1 (hub J) :=
    ExtendedRiemannHypothesis.View.ext fun _ _ _ => and_congr Iff.rfl ((showsGen ..).rel ..)
  have s : F.s = (x.gen t).s ∘ Prod.snd := funext fun i => zero_add (x.score i.2.1)
  rw [v,s]
  rfl

lemma hub_mono (h : x ≤ y) (t : Spot) (p : Price Site cold) (J : ℝ) :
    p.hubPrice 1 (x.gen t) J ≤ p.hubPrice 1 (y.gen t) J := by
  rw [← costEmb_le, hubCost, hubCost]
  exact Bell.le_def.mp (bell_roll t (P := p) h) (podium ℚ J 0)

theorem hubAPI : HubAPI where
  mono := hub_mono

variable (R : Room) {B E : Slot}

lemma issue_mono {hx : Regular x} {hy : Regular y} (h : x ≤ y) :
    issue R x hx ≤ issue R y hy := bell_roll _ h

lemma vol_mono (hx : Regular x) (h : x ≤ y) : vol R x ≤ vol R y := by
  rw [← issue_vol R hx, ← issue_vol R (hx.mono h)]
  exact Ticket.vol_mono (issue_mono R h)

lemma pass_vol (x : CT A D) : (pass R x).vol = vol R x.toCard := issue_vol ..

lemma pass_mono {x y : CT A D} (h : x ≤ y) : pass R x ≤ pass R y := issue_mono R h

lemma issue_shift (hx : Regular x) (s : ℝ) :
    issue R (x.shift s) hx = (issue R x hx).shift s :=
  (Ticket.shift_of s _ (lot R hx)).symm

lemma pass_shift (x : CT A D) (s : ℝ) :
    pass R (x.shift s) = (pass R x).shift s := issue_shift ..

lemma pass_reix (x : CT A D) (a : A ≃ B) (d : D ≃ E) :
    pass R (x.reix a d) = (pass R x).reix a := by
  rw [pass, issue, pass, issue, Ticket.reix_of]
  apply Ticket.ext
  rw [Ticket.of_tone, Ticket.of_tone]
  exact Bell.eq_congr _ (Equiv.prodCongr (Equiv.refl x.C) d.symm).surjective
    (fun _ _ _ => and_congr Iff.rfl (imp_congr_right (fun _ => d.symm.injective.eq_iff.symm)))
    (fun _ => rfl) (fun _ => rfl)

lemma pass_prod (x : CT A D) (y : CT B E) :
    pass R (x.prod y) = (pass R x).tensor (pass R y) := by
  rw [pass, pass, pass, issue, issue, issue, Ticket.tensor_of]
  apply Ticket.ext
  rw [Ticket.of_tone, Ticket.of_tone]
  refine Bell.eq_congr _ (Equiv.prodProdProdComm x.C y.C D E).surjective ?_
    (fun _ => rfl) (fun _ => rfl)
  intro a i j
  exact ⟨fun h =>
    ⟨⟨fun e => show i.1.1 = j.1.1 from congrArg Prod.fst (h.1 e), fun e => congrArg Prod.fst (h.2 e)⟩,
     ⟨fun e => congrArg Prod.snd (h.1 e), fun e => show i.2.2 = j.2.2 from congrArg Prod.snd (h.2 e)⟩⟩,
    fun h => ⟨fun e => Prod.ext (h.1.1 e) (h.2.1 e), fun e => Prod.ext (h.1.2 e) (h.2.2 e)⟩⟩

lemma pass_cube (x : CT A D) (n : ℕ) :
    pass R (x.cube n) = (pass R x).cube n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have h := pass_prod R (x.cube n) (x.cube n)
    rw [ih] at h
    exact h

lemma reps_col (x : CT A D) (B : Slot) (i : B × x.C) (d : D) (k : B × A) :
    col (x.reps B).toCard (i,d) k = bit B k.1 i.1 * col x.toCard (i.2,d) k.2 := rfl

lemma pass_reps (x : CT A D) (B : Slot) :
    pass R (x.reps B) = (Ticket.wire B R.center).tensor (pass R x) := by
  rw [pass, pass, issue, issue, Ticket.wire, Ticket.tensor_of]
  apply Ticket.ext
  rw [Ticket.of_tone, Ticket.of_tone]
  refine Bell.eq_congr _ (Equiv.prodAssoc B x.C D).surjective ?_
    (fun i => (zero_add (x.score i.1.2)).symm) (fun _ => rfl)
  intro a i j
  exact ⟨fun h => ⟨fun e => show i.1.1 = j.1.1 from congrArg Prod.fst (h.1 e),
    fun e => congrArg Prod.snd (h.1 e), h.2⟩,
    fun h => ⟨fun e => Prod.ext (h.1 e) (h.2.1 e),h.2.2⟩⟩

lemma vol_reix (x : CT A D) (a : A ≃ B) (d : D ≃ E) :
    vol R (x.reix a d).toCard = vol R x.toCard := by
  rw [← pass_vol, pass_reix, Ticket.vol_reix, pass_vol]

lemma vol_reps (x : CT A D) (B : Slot) :
    vol R (x.reps B).toCard = vol R x.toCard := by
  rw [← pass_vol, pass_reps, Ticket.vol_tensor, Ticket.vol_wire, zero_add, pass_vol]

lemma vol_prod (x : CT A D) (y : CT B E) :
    vol R (x.prod y).toCard = vol R x.toCard + vol R y.toCard := by
  rw [← pass_vol, pass_prod, Ticket.vol_tensor, pass_vol, pass_vol]

lemma vol_mono_ct {x y : CT A D} (h : x ≤ y) : vol R x.toCard ≤ vol R y.toCard :=
  vol_mono R (.of_full x.full) h

open scoped Kronecker in
lemma col_act (x : Card A D) (m : Matrix A A ℚ) (i : x.C × D) :
    col (x.act m) i = m.mulVec (col x i) := by
  ext k
  change ((m ⊗ₖ (1 : Matrix D D ℚ)) * x.coef) (k, i.2) i.1 = _
  rw [Matrix.mul_apply, Fintype.sum_prod_type]
  simp [Matrix.one_apply, Matrix.mulVec, dotProduct, col]

lemma roll_act (x : Card A D) (m : Matrix A A ℚ) (t : Spot) :
    roll t (x.act m) = (roll t x).left m := by
  unfold roll
  rw [funext (col_act x m)]
  rfl

lemma Regular.act (h : Regular x) {m : Matrix A A ℚ} (hm : Function.Surjective m.mulVec) :
    Regular (x.act m) := by
  change (roll 0 (x.act m)).Spans
  rw [roll_act]
  exact (stock_roll h 0).spans.left hm

lemma issue_act (h : Regular x) {m : Matrix A A ℚ} (hm : Function.Surjective m.mulVec) :
    issue R _ (h.act hm) = (issue R x h).left m hm := by
  rw [issue, issue, Ticket.left_of]
  apply Ticket.ext
  rw [Ticket.of_tone, Ticket.of_tone, roll_act]

end OAI.NumberTheory.BSD.C02.Contact
