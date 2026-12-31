module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.Calibration
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.Price.Law.Size
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.BookLemmas
import OAI.Probability.Langlands.CappedBasic
import OAI.NumberTheory.Langlands.Tensor.Format.Map

/-!
# D:envelope: when price is finite; movement
-/

public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed

open Tensor _root_.MeasureTheory
open scoped Ac NNReal

namespace Price

open Probability.Langlands

variable {N : Type} {C : Ac.{0}} [Tensor C] {p : Price C (RayStar N)} {good : C → Prop}
variable {A B : Ports C} {L : Type} [Finite L]
  {F : Format (Book N) L} {s : L → ℝ} {f : L → Mor A.obj B.obj}

theorem Law.singleton_cost (h : p.Law good) (h₀ : Allowed good A B F s f) (l : L) :
    p.cost A B (f l) ≤ p.val A B F s f + ↑(-s l) := by
  classical
  let e (i : L) : Option Unit := if i = l then some () else none
  have he : eraseSum e f = fun _ => f l := by
    funext k
    exact eraseSum_eq_single l (by cases k; simp [e]) fun i hi hn => by simp [e, hn] at hi
  unfold Price.cost
  rw [← he]
  refine h.erase h₀ _ ⟨?_,?_⟩ (.const 0) _ ?_
  · intro i _ hi
    have : ¬∀ x, F.eqAt x i l := fun he => by simp [e, F.sep he] at hi
    obtain ⟨x,hx⟩ := not_forall.mp this
    exact ⟨x,fun j _ hj => ite_eq_right fun (h : j = l) => hx (h ▸ hj)⟩
  · rintro i j _ _ ⟨⟩ ⟨⟩ _ _ x _
    exact (Format.triv.equiv x).refl _
  · intro i _ k h
    have : i = l := by by_contra hi; simp [e,hi] at h
    subst i
    simp

variable {c d : ℝ≥0}

private theorem collapse (h : p.Law good)
    (a : A.Good good) (b : B.Good good)
    (ha : ∀ i, A.color i = c) (hb : ∀ i, B.color i = d)
    (hz : ∀ i, p.size c d (f i) = ⊥)
    (t : Book N → Apt N) :
    p.placed A B F t f 0 = ⊥ := by
  let fmt : Format (Book N) L := .single (0,0)
  have : (Config.format (I := A.pos) (J := B.pos) 0 F t) = fmt := by
    unfold Config.format
    change F.map (fun i => (t i).site 0) = _
    have : (fun i => (t i).site 0) = fun _ => (0,0) := by funext i; simp; rfl
    rw [this, Format.map_const]
  unfold Price.placed
  rw [this]
  refine (h.instant (A := A.retime 0) (B := B.retime 0) (t := 0) 0 f a b
    (fun i => ⟨rfl,ha i⟩) (fun i => ⟨rfl,hb i⟩)).trans ?_
  simp [hz]

private theorem all_bot (h : p.BookLaw good) (a : A.Good good) (b : B.Good good)
    (t : Book N → Apt N) (hz : p.placed A B F t f 0 = ⊥)
    (x : Config A.pos B.pos (Book N) L) (hs : F.LocalSum x.score) (hx : x.Runs A B f) :
    p.placed A B F t f x = ⊥ := by
  let y (i : Bool) := if i then x+x else 0
  have hy : ∀ i, (y i).Runs A B f := by
    rintro (_|_) l
    · exact .forward fun _ _ => le_rfl
    · have ht := (hx l).mapTime (r := fun t => t+t) (fun _ _ h => add_le_add h h)
      unfold Ports.mapTime at ht
      rw [Ports.vectors_eq, Ports.vectors_eq] at ht
      exact ht
  have hy' : ∀ i, F.LocalSum (y i).score := by
    rintro (_|_)
    · exact .const 0
    · exact .add hs hs
  have hb := h.joint a b F t f (fun _ => 1/2) y x (fun _ => by norm_num)
    (by simp [finsum_eq_sum_of_fintype])
    (by simp [finsum_eq_sum_of_fintype, y]; module) hy' hy hx
  simpa [finsum_eq_sum_of_fintype, y, hz] using hb

theorem BookLaw.bot_of_size [Nontrivial N] (h : p.BookLaw good)
    (h₀ : Allowed good A B F s f)
    (ha : ∀ i, A.color i = c) (hb : ∀ i, B.color i = d)
    (hz : ∀ i, p.size c d (f i) = ⊥) :
    p.val A B F s f = ⊥ := by
  have : ∀ i : Book N, ∃ (a : Apt N) (z : Plane), a.site z = i := by
    intro i
    obtain ⟨a,r,_⟩ := Book.exists_apt i i
    exact ⟨a,r⟩
  choose t coord hs using this
  let x : Config A.pos B.pos (Book N) L := (A.time, B.time, coord, s)
  have hp := all_bot h h₀.source h₀.target t
    (collapse h.toLaw h₀.source h₀.target ha hb hz t) x h₀.scores h₀.runs
  have hf : x.format F t = F := by
    have : (fun i => (t i).site (x.coord i)) = id := funext hs
    rw [Config.format, this, Format.map_id]
  unfold Price.placed at hp
  rw [hf] at hp
  exact hp

private theorem thermal_of_bot {μ : Measure ℝ} (h : Capped μ) {r t : ℝ} (ht : 0 < t)
    (hz : ↑r * thermal μ t = ⊥) : μ = 0 := by
  have he : thermalZ μ t = 0 := by
    by_contra ne
    rw [thermal, ite_eq_right ht.ne', ite_eq_right ne, ← WithBot.coe_mul] at hz
    exact WithBot.coe_ne_bot hz
  apply ae_eq_bot.mp
  apply Filter.eventually_false_iff_eq_bot.mp
  have he' := (integral_eq_zero_iff_of_nonneg (fun _ => (Real.exp_pos _).le)
    (h.thermalIntegrable ht)).mp he
  exact he'.mono fun _ h => (Real.exp_pos _).ne' h

variable {r : ℝ} {μ : L → Measure ℝ}

private theorem to_pair (h : p.Law good)
    (h₀ : Allowed good A B F s f) (hz : p.val A B F s f = ⊥)
    {u v : ℝ} (hu : ∀ i, u ≤ A.time i) (hv : ∀ i, B.time i ≤ v)
    (l : L) : p.cost (.leaf A.obj u c) (.leaf B.obj v d) (f l) = ⊥ := by
  have hx := h.singleton_cost h₀ l
  rw [hz, WithBot.bot_add, le_bot_iff] at hx
  let X := Ports.leaf A.obj u c
  let Y := Ports.leaf B.obj v d
  have gx : X.Good good := fun _ => h.good_obj h₀.source
  have gy : Y.Good good := fun _ => h.good_obj h₀.target
  have rx : Runs X A (aid _) := .forward fun _ i => hu i
  have ry : Runs B Y (aid _) := .forward fun i _ => hv i
  have rf := h₀.runs l
  have h₁ := h.cost_seq gx h₀.source h₀.target rx rf
  have h₂ := h.cost_seq gx h₀.target gy (rx.seq rf) ry
  rw [hx, WithBot.add_bot, le_bot_iff] at h₁
  rw [h₁, WithBot.bot_add, le_bot_iff, Mor.seq_aid, Mor.aid_seq] at h₂
  exact h₂

/-- Price is ⊥ exactly when every flat entry has empty law. -/
theorem BookLaw.bot_iff_empty [Nontrivial N] (h : p.BookLaw good) (hr : 0 < r)
    (h₀ : Allowed good A B F s f)
    (ha : ∀ i, A.color i = c) (hb : ∀ i, B.color i = d)
    (ht : ∀ i, p.Heated r c d (f i) (μ i)) :
    p.val A B F s f = ⊥ ↔ ∀ i, μ i = 0 := by
  constructor
  · intro hz l
    obtain ⟨u,hu⟩ := (Set.finite_range A.time).bddBelow
    obtain ⟨v,hv⟩ := (Set.finite_range B.time).bddAbove
    obtain ⟨t,ht'⟩ := exists_gt (max u v)
    have ⟨hu',hv'⟩ := max_lt_iff.mp ht'
    refine thermal_of_bot (ht l).capped (r := r) (div_pos (sub_pos.mpr hu') hr) ?_
    rw [← (ht l).cost hu'.le]
    exact to_pair h.toLaw h₀ hz (fun i => hu ⟨i,rfl⟩) (fun i => (hv ⟨i,rfl⟩).trans hv'.le) l
  · intro he
    apply h.bot_of_size h₀ ha hb
    intro l
    rw [Price.size, (ht l).cost le_rfl, he]
    simp [thermal,callPayoff]
    exact WithBot.mul_bot (by exact_mod_cast hr.ne')

variable {K : Type} [Finite K] [Nonempty K] {G : Format (Book N) L}

/-- Move a small leg by adding a two-site diagonal, then erasing.
Version allowing copying: read a record at x, target readings local in old readings
together with that record at y. -/
theorem BookLaw.repeat_read (h : p.BookLaw good) (h₀ : Allowed good A B F s f)
    (hs : G.LocalSum s) (x y : Book N) (k : L → K)
    (hx : ∀ i j, F.eqAt x i j → k i = k j)
    (hy : ∀ z i j, F.eqAt z i j → (z = y → k i = k j) → G.eqAt z i j) :
    p.val A B G s f ≤ p.val A B F s f + ↑(Book.distE x y * Real.log (Nat.card K)) := by
  classical
  let w : Finset (Book N) := {x,y}
  have ne : w.Nonempty := by simp [w]
  have hd : Allowed good .one .one (.diag w ne) 0 (fun _ : K => aid _) :=
    ⟨fun i => Empty.elim i, fun i => Empty.elim i, .const 0, fun _ => .id _⟩
  rw [← h.width_pair, ← h.diag w ne, ← h.tensor h₀ hd]
  have ha := h₀.tensor hd
  rw [← h.rewire ha (.symm (.runit A)) (.runit B)]
  replace ha := ha.rewire (.symm (.runit A)) (.runit B)
  simp only [IsoA.symm_hom, Pi.zero_apply, add_zero] at ha ⊢
  have reduce :
      (fun i : L × K => (tRUnit A.obj).inv ≫ₐ (f i.1 ▷ₐ (tUnit C)) ≫ₐ (tRUnit B.obj).hom) =
        (fun i => f i.1) := by
    funext i
    rw [tRUnit_nat, IsoA.inv_hom_seq]
  rw [reduce] at ha ⊢
  let e (i : L × K) : Option L := if k i.1 = i.2 then some i.1 else none
  have ok (i : L × K) (j : L) (h : e i = some j) : i = (j,k j) := by
    unfold e at h
    split at h <;> cases h
    exact Prod.ext rfl (by symm; assumption)
  have he : eraseSum e (fun i => f i.1) = f := by
    funext l
    exact eraseSum_eq_single (l,k l) (by simp [e]) fun _ h n => (n (ok _ _ h)).elim
  nth_rw 1 [← he]
  refine h.erase_le ha e ⟨?_,?_⟩ hs ?_
  · intro i _ hi
    refine ⟨x, fun j _ hj => ?_⟩
    unfold e at hi ⊢
    rw [← hx _ _ hj.1, ← hj.2 (by simp [w])]
    split
    · rename_i eq
      simp [eq] at hi
    · rfl
  · intro i j _ _ u v hu hv z
    rw [ok i u hu, ok j v hv]
    exact fun h => hy z _ _ h.1 (fun hz => h.2 (by simp [w,hz]))
  · intro i _ j h
    rw [ok i j h]

theorem BookLaw.leg_move (h : p.BookLaw good)
    (x y : Book N) {s : K × L → ℝ} {f : K × L → Mor A.obj B.obj}
    (h₀ : Allowed good A B ((Format.single x).prod F) s f)
    (hs : ((Format.single y).prod F).LocalSum s) :
    p.val A B ((Format.single y).prod F) s f ≤
      p.val A B ((Format.single x).prod F) s f + ↑(Book.distE x y * Real.log (Nat.card K)) := by
  refine h.repeat_read h₀ hs x y Prod.fst ?_ ?_
  · exact fun _ _ h => h.1 (by simp)
  · intro z i j h hy
    exact ⟨(Format.single_eqAt ..).mpr hy, h.2⟩

end Price

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed
