module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Depth.Lv.Union
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Paired.Tag
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Paired.Sandwich


@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Depth.Lv

open CategoryTheory Limits BSD.P3.Vol BSD.P3.Paired

variable {C : Type*} [Category* C] [Preadditive C] [CostCat C] {r : ℝ}
    {I : Type*} [AddCommGroup I] [One I] {Q : Pair (LCat C r) I}
    {ρ : Power} {β γ : Slow} {s t : I → Speed}

/-- A strict schedule: perturbation *blocks* have slack. -/
def Scheduled (Q : Pair (LCat C r) I) (ρ : Power) (s : I → Speed) : Prop :=
  ∀ τ i, Slack ((Q.blocks - Blocks.basic Q.R).get τ i) ρ (s i) (s (τ.dst i))

namespace Scheduled

lemma pivot (h : Scheduled Q ρ s) (i : I) :
    Slack (Q.blocks.p i - 𝟙 _) ρ (s i) (s i) :=
  h .p i

lemma nonneg (h : Scheduled Q ρ s) (i : I) : (Q.R i).toShape.Nonneg :=
  (h.pivot i).source

lemma temper (h : Scheduled Q linear s) (β : Slow) :
    Scheduled Q β (fun i => temper β (s i)) :=
  fun τ i => (h τ i).temper β

lemma of_pos (hq : ∀ i, (Q.R i).toShape.Nonneg)
    (h : ∀ τ i, ∃ a > 0, Delayed a ((Q.blocks - Blocks.basic Q.R).get τ i))
    (β : Slow) (t : Speed) :
    Scheduled Q β (fun _ => t) :=
  fun τ i => .of_pos (hq _) (hq _) (h τ i) β t

end Scheduled

variable [HasTower C] [Linear ℝ C]

/-- Fixed realization in operators: for each block of the differential,
an operator at the given levels. -/
@[ext] structure Fixed (Q : Pair (LCat C r) I) (ρ : Power) (s : I → Speed) where
  blocks : Blocks (fun i => stand (Q.R i))
  operates (τ : Tag) (i : I) :
    Operates (Q.blocks.get τ i) (geo ρ (s i)) (geo ρ (s (τ.dst i))) (blocks.get τ i)

instance : Subsingleton (Fixed Q ρ s) :=
  ⟨fun x y => Fixed.ext (Blocks.get_ext fun τ i => (x.operates τ i).unique (y.operates τ i))⟩

variable [TowerCost C]

namespace Fixed

variable (x : Fixed Q ρ s)

lemma isDiff : IsDiff x.blocks where
  aa i :=
    (((x.operates .a i).comp (x.operates .a (i+1))).add
      ((x.operates .b i).comp (x.operates .p (i+1+1)))).unique_of_eq .zero (Q.isDiff.aa i)
  ab i :=
    (((x.operates .a i).comp (x.operates .b (i+1))).add
      ((x.operates .b i).comp (x.operates .c (i+1+1)))).unique_of_eq .zero (Q.isDiff.ab i)
  pa i :=
    (((x.operates .p i).comp (x.operates .a i)).add
      ((x.operates .c i).comp (x.operates .p (i+1)))).unique_of_eq .zero (Q.isDiff.pa i)
  pb i :=
    (((x.operates .p i).comp (x.operates .b i)).add
      ((x.operates .c i).comp (x.operates .c (i+1)))).unique_of_eq .zero (Q.isDiff.pb i)

@[instance_reducible] def pair : Pair (LSeries C r) I where
  R i := stand (Q.R i)
  blocks := x.blocks
  isDiff := x.isDiff

@[simp] lemma pair_R (i : I) : x.pair.R i = stand (Q.R i) := rfl
lemma pair_blocks : x.pair.blocks = x.blocks := rfl

lemma pivot (i : I) :
    Operates (Q.blocks.p i) (geo ρ (s i)) (geo ρ (s i)) (x.pair.blocks.p i) :=
  x.operates .p i

end Fixed

variable [CostLinear ℝ C]

namespace Scheduled

/-- Realization at this schedule. -/
def fixed (h : Scheduled Q ρ s) : Fixed Q ρ s where
  blocks := Blocks.of (fun τ i => (h τ i).operator) + Blocks.basic _
  operates τ i := by
    let R (j : I) := stand (Q.R j)
    have h0 : Operates ((Blocks.basic Q.R).get τ i) (geo ρ (s i)) (geo ρ (s (τ.dst i)))
        ((Blocks.basic R).get τ i) := by
      cases τ
      · exact .zero
      · exact .zero
      · exact .zero
      · exact .id
    have hop := (h τ i).operates.add h0
    rw [← Blocks.add_get, sub_add_cancel] at hop
    rw [Blocks.add_get, Blocks.of_apply]
    exact hop

lemma fixed_sub (h : Scheduled Q ρ s) (τ : Tag) (i : I) :
    (h.fixed.pair.blocks - Blocks.basic _).get τ i = (h τ i).operator := by
  let p := Blocks.basic (fun i => stand (Q.R i))
  change Blocks.get (Blocks.of (fun τ i => (h τ i).operator) + p - p) τ i = _
  rw [add_sub_cancel_right, Blocks.of_apply]

end Scheduled

variable {D : Type*} [Category* D] {F : LSeries C r ⥤ D}
    {n : ∀ i, Nursery β F (Q.R i)} {m : ∀ i, Nursery γ F (Q.R i)}

/-- Union realization, relative to any choice of nurseries for its lanes. -/
@[ext] structure Taken (Q : Pair (LCat C r) I) (n : ∀ i, Nursery β F (Q.R i)) where
  blocks : Blocks (fun i => (n i).pool)
  pools (τ : Tag) (i : I) :
    Pools (n i) (n (τ.dst i)) (Q.blocks.get τ i) (blocks.get τ i)

instance : Subsingleton (Taken Q n) :=
  ⟨fun x y => Taken.ext (Blocks.get_ext fun τ i => (x.pools τ i).unique (y.pools τ i))⟩

def Taken.of (Q : Pair (LCat C r) I) (n : ∀ i, Nursery β F (Q.R i)) : Taken Q n where
  blocks := Blocks.of fun τ i => (n i).map (n (τ.dst i)) (Q.blocks.get τ i)
  pools _ _ := by rw [Blocks.of_apply]; exact Nursery.pools ..

variable [Preadditive D] [F.Additive]

namespace Taken

section
variable (x : Taken Q n)

lemma isDiff : IsDiff x.blocks where
  aa i :=
    (((x.pools .a i).comp (x.pools .a (i+1))).add
      ((x.pools .b i).comp (x.pools .p (i+1+1)))).unique_of_eq .zero (Q.isDiff.aa i)
  ab i :=
    (((x.pools .a i).comp (x.pools .b (i+1))).add
      ((x.pools .b i).comp (x.pools .c (i+1+1)))).unique_of_eq .zero (Q.isDiff.ab i)
  pa i :=
    (((x.pools .p i).comp (x.pools .a i)).add
      ((x.pools .c i).comp (x.pools .p (i+1)))).unique_of_eq .zero (Q.isDiff.pa i)
  pb i :=
    (((x.pools .p i).comp (x.pools .b i)).add
      ((x.pools .c i).comp (x.pools .c (i+1)))).unique_of_eq .zero (Q.isDiff.pb i)

@[instance_reducible] def pair : Pair D I where
  R i := (n i).pool
  blocks := x.blocks
  isDiff := x.isDiff

@[simp] lemma pair_R (i : I) : x.pair.R i = (n i).pool := rfl
lemma pair_blocks : x.pair.blocks = x.blocks := rfl

lemma pivot (i : I) : Pools (n i) (n i) (Q.blocks.p i) (x.pair.blocks.p i) :=
  x.pools .p i

end

section
variable [HasColimitsOfShape Speed D]

@[instance_reducible]
def standard (Q : Pair (LCat C r) I) (β : Slow) (F : LSeries C r ⥤ D) :
    Taken Q (fun i => .standard β F (Q.R i)) :=
  of ..

lemma pair_standard : (standard Q β F).pair = Q.map (harvest β F) := rfl

end
end Taken

/-! ### Comparison maps -/

namespace Fixed

variable (x : Fixed Q β t) (y : Fixed Q linear s) (hq : ∀ i, (Q.R i).toShape.Nonneg)

/-- Comparison from slower to exponential levels. -/
def fast : x.pair ⟶ y.pair :=
  ⟨fun i => (Room.exp (hq i) β (t i) (s i)).jump, .of_get fun τ i =>
    (x.operates τ i).square (y.operates τ i) ..⟩

@[simp] lemma fast_f (i : I) :
    (x.fast y hq).f i = (Room.exp (hq i) β (t i) (s i)).jump := rfl

/-- Comparison into the union. -/
def leg (u : Taken Q n) : x.pair.map F ⟶ u.pair :=
  ⟨fun i => (n i).leg (t i), .of_get fun τ i => by
    rw [Pair.map_blocks, Blocks.map_get]
    exact (u.pools τ i).square (x.operates τ i)⟩

@[simp] lemma leg_f (u : Taken Q n) (i : I) : (x.leg u).f i = (n i).leg (t i) := rfl

end Fixed

variable (x : Fixed Q β t) (u : Taken Q n) (v : Taken Q m) (y : Fixed Q linear s)
    (hq : ∀ i, (Q.R i).toShape.Nonneg) (e : β.val.val < γ.val.val)

namespace Taken

/-- Comparison from the union to exponential levels. -/
def send : u.pair ⟶ y.pair.map F :=
  ⟨fun i => (n i).send (hq i) (s i), .of_get fun τ i => by
    rw [Pair.map_blocks, Blocks.map_get]
    exact (u.pools τ i).comm_send (y.operates τ i) ..⟩

@[simp] lemma send_f (i : I) : (u.send y hq).f i = (n i).send (hq i) (s i) := rfl

/-- Comparison between unions. -/
def relay : u.pair ⟶ v.pair :=
  ⟨fun i => (n i).relay (m i) (hq i) e, .of_get fun τ i =>
    (u.pools τ i).comm_relay (v.pools τ i) ..⟩

@[simp] lemma relay_f (i : I) :
    (u.relay v hq e).f i = (n i).relay (m i) (hq i) e := rfl

@[reassoc] lemma relay_send : u.relay v hq e ≫ v.send y hq = u.send y hq :=
  Pair.hom_ext fun i => (n i).relay_send (m i) (hq i) e (s i)

end Taken

@[reassoc] lemma Fixed.leg_send :
    x.leg u ≫ u.send y hq = Pair.mapHom F (x.fast y hq) :=
  Pair.hom_ext fun i => (n i).leg_send (hq i) (t i) (s i)

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Depth.Lv
