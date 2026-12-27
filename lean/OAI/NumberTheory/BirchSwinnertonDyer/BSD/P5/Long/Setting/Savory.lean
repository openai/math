module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Long.Setting.Spice
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Relay.Packet.Latch

/-!
# Market expression for the pivot

Implement the explicit relay latch at the probe, and construct
the requested universal tags.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Long.Setting

open CategoryTheory P3.Stars P4

open SharedCat Form Relay

variable (g : Setting)

namespace Message


/-- Zip. -/
def zip (I) : ℕ → g.Message I I
  | 0 => unit g I
  | k+1 =>
    if h : k ∈ I then
      let e := Adds.of_mem h
      (zip I k).comp (sub (unit g I) ((rm g e).comp (leaf g e)))
    else 0

/-- Fault. -/
def error (I) (k : ℕ) : g.Message I I :=
  (∑ j ∈ Finset.range k,
    if h : j ∈ I then
      let e := Adds.of_mem h
      (zip g I j).comp ((rm g e).comp (swap g e))
    else 0).neg

def approx (m : ℤ) : ℕ → g.Message (initial m) (initial m)
  | 0 => 0
  | l+1 =>
    zip g _ (m.toNat-1) + (error g _ (m.toNat-1)).comp (approx m l)

def latch (m : ℤ) : g.Message (initial m) (initial m) :=
  approx g m (Recipe.fuel g.clock m)


variable {n : ℤ} {I : Plaza}

lemma size_zip (s : Small n I) (k) :
    g.Size n (2+k*(n.toNat+14)) (zip g I k) := by
  induction k with
  | zero =>
    rw [zip,zero_mul,add_zero]
    exact size_unit g s
  | succ k ih =>
    rw [zip,Nat.succ_mul,← add_assoc]
    split
    · refine ih.comp (Size.mono (Size.sub ?_ ((size_rm g _ s).comp (size_leaf g _ s))) ?_)
      · exact (size_unit g s).mono (by omega)
      · omega
    · exact Size.zero s.stock s.stock

lemma size_error (s : Small n I) (k) :
    g.Size n ((2+k*(n.toNat+14))+k) (error g I k) := by
  refine Size.neg (Size.sum _ _ s.stock s.stock ?_ ?_)
  · simpa using Nat.lt_two_pow_self (n := k) |>.le
  intro j hj
  split
  · refine ((size_zip g s j).comp ((size_rm g _ s).comp (size_swap g _ s))).mono ?_
    have h := Nat.mul_le_mul_right (n.toNat+14) (Finset.mem_range.mp hj)
    rw [Nat.succ_mul] at h
    omega
  · exact Size.zero s.stock s.stock


lemma size_approx {m} (s : Small n (initial m)) (l) :
    g.Size n (l*(3+(m.toNat-1)*(n.toNat+15))) (approx g m l) := by
  induction l with
  | zero =>
    rw [approx]
    exact Size.zero s.stock s.stock
  | succ l ih =>
    rw [approx,Nat.succ_mul]
    refine (Size.add ?_ ((size_error g s _).comp ih)).mono ?_
    · exact (size_zip g s _).mono (by omega)
    · apply le_of_eq
      ring

lemma fuel_le (m) :
    Recipe.fuel g.clock m ≤ 51 * (m.toNat+1) := by
  have h : g.clock.horizon / g.clock.lo < 51 := by
    rw [div_lt_iff₀ g.clock.pos]
    change 4*g.T < 51*(0.08*g.T)
    linarith [g.large]
  have h₁ := (Nat.floor_le
    (div_nonneg g.clock.horizon_pos.le g.clock.pos.le)).trans_lt h
  norm_cast at h₁
  exact Nat.mul_le_mul_right _ h₁

lemma fuel_ms (n : ℤ) : Recipe.fuel g.clock (n+1) ≤ 126 * (n.toNat+1) :=
  (fuel_le g (n+1)).trans (by omega)

def bulk (n : ℤ) := 51 * (n.toNat+2) * (3+n.toNat*(n.toNat+15))

lemma size_latch (n) :
    g.Size n (bulk n) (latch g (n+1)) := by
  have s : Small n (initial (n+1)) := Finset.Subset.rfl
  refine (size_approx g s _).mono ((Nat.mul_le_mul_right _ (fuel_le g (n+1))).trans ?_)
  unfold bulk
  gcongr 51 * ?_ * (3 + ?_ * _) <;> omega
end Message


variable {C : Type*} [Category* C] [Preadditive C]

namespace Venue
variable {g} {Y : g.Venue C} (l : Y.Laws)
include l

lemma see_zip (I k) :
    see Y (Message.zip g I k) = (packet l).split.zip k I := by
  induction k with
  | zero =>
    rw [Message.zip,see_unit l,SplitCube.zip_zero]
    rfl
  | succ k ih =>
    rw [Message.zip,SplitCube.zip_succ]
    split
    · rename_i h
      dsimp only
      rw [see_comp,ih,see_sub,see_unit l,see_comp,see_rm l,
        see_leaf l, (packet l).button_eq (Adds.of_mem h)]
    · rw [(packet l).split.button_zero ‹_›, Limits.comp_zero, see_zero]

lemma see_error (I k) :
    see Y (Message.error g I k) = (packet l).fault k I := by
  rw [Message.error,see_neg,see_sum,Packet.fault]
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  split
  · dsimp only
    rw [see_comp,see_zip l,see_comp,see_rm l,see_swap l]
  · exact see_zero Y

lemma see_approx (n k) :
    see Y (Message.approx g n k) = (packet l).approx n k := by
  induction k with
  | zero =>
    rw [Message.approx,see_zero,Packet.approx_zero]
  | succ k ih =>
    rw [Packet.approx_succ,Message.approx,see_add,see_zip l,see_comp,see_error l,ih]
    rfl

lemma see_latch (n) :
    see Y (Message.latch g n) = (packet l).latch g.clock n :=
  see_approx l n _
end Venue


variable {n : ℤ}

lemma live_n (i : Rope.Center n) : 0 ≤ n := by
  have := mem_initial.mp i.property
  omega

lemma last (i : Rope.Center n) : Adds n.toNat (initial n) (initial (n+1)) :=
  Recipe.adds n (live_n i)

/-- Exit cut. -/
def mouth (j : Rope.Center n) : Sector :=
  g.zone (initial n) j ∩ g.dock j

lemma rect_mouth (j : Rope.Center n) :
    RectSector (g.sheet (initial n)) (g.mouth j) :=
  (g.rect_zone j.property).inter (g.rect_dock j)

lemma mouth_floor (j : Rope.Center n) :
    g.mouth j ⊆ g.floor (initial n) j :=
  fun _ h => ⟨h.1.1,g.dock_wet j h.2⟩

variable (i j : Rope.Center n) (t : g.Tags)

def middleForm : g.Form (g.arrival i t) (g.depart n) :=
  (inv (g.arrival_clip i t)).comp <|
    (cut _ (g.rect_net i t)).comp <|
      (Message.swap g (last i)).comp <|
        (Message.latch g (n+1)).comp <|
          (g.bill (last i) j.property).comp <|
            cut _ (g.rect_mouth j)

/-- One tag. -/
def savory : g.Taste n i j where
  arrival := g.arrival i t
  depart := g.depart n
  landing := g.landing j
  entrance := (g.entrance i t).le
  exit := (g.leave j).le
  pre := g.foilPre i
  middle := g.middleForm i j t
  post := rel (g.landing_cover j)


private lemma bulk_budget (n) :
    5*n.toNat + 13 + Message.bulk n ≤ budget n := by
  unfold budget Message.bulk
  ring_nf
  omega

lemma size_middle : g.Size n (budget n) (g.middleForm i j t) := by
  have s : Small n (initial (n+1)) := Finset.Subset.rfl
  have sx := g.depart_stock n
  refine Size.mono
    ((Size.inv sx (g.arrival_stock i t) (g.rect_net i t) (g.arrival_collar i t)).comp
      ((Size.cut sx).comp
        ((Message.size_swap g (last i) s).comp
          ((Message.size_latch g n).comp
            ((g.size_bill (last i) j.property s).comp (Size.cut sx)))))) ?_
  exact le_trans (by omega) (bulk_budget n)

lemma savory_quality : (g.savory i j t).Quality :=
  let h := g.entrance_report i t (g.savory i j t).enter
  let k := g.leave_report j (g.savory i j t).leave
  ⟨(g.size_foilPre i).mono (le_trans (by omega) (bulk_budget n)),
    g.size_middle i j t,
    (Size.rel (g.pinned_stock n j) (g.landing_stock j)).mono (le_trans (by omega) (bulk_budget n)),
    h.1,k.1,h.2.1,h.2.2,k.2.1,k.2.2⟩


namespace Venue
variable {g} {Y : g.Venue C} (l : Y.Laws)

/-- Operator at the probe between the two cuts. -/
def liftBlock : Y.spot (initial n) ⟶ Y.spot (initial n) :=
  (packet l).swap (last i) ≫
    (packet l).latch g.clock (n+1) ≫
    Y.pay (last i) j.property ≫
    Y.pr (initial n) (g.mouth j)

lemma see_middle :
    see Y (g.savory i j t).middle =
      Y.inv (g.arrival_clip i t) ≫ Y.pr (initial n) (g.net i t) ≫ liftBlock i j l := by
  change see Y (g.middleForm ..) = _
  rw [middleForm, see_comp, see_inv, see_comp, see_cut,
      see_comp, see_swap l, see_comp, see_latch l, see_comp, see_bill l, see_cut]
  rfl

end Venue

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Long.Setting
