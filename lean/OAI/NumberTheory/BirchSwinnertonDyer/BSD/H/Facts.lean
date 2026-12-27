module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Basic
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.ImplSensor

public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.H
open Filter
open scoped Topology NNReal

variable {F : Type} [Field F] [NumberField F] [Places F]
variable {Λ Λ' Λ'' A : Type}

variable [Finite Λ] [Nonempty Λ]


lemma Config.bdd_geo (W : Config F Λ) (t : Temp) : (W.factor t).Bdd (supply F).geo := by
  exact Config.bdd_geo_impl W t

lemma Config.bdd_loc (W : Config F Λ) (v : FPlace F) (t : Temp) (i : (supply F).Ω v t) :
    (W.loc v t).Bdd ((supply F).loc v t i) := by
  exact Config.bdd_loc_impl W v t i

lemma Config.dom_localCost (W : Config F Λ) (v : FPlace F) (t : Temp) :
    Dom (W.localCost v t) := by
  exact Config.dom_localCost_impl W v t

lemma Config.localCost_le (W : Config F Λ) (v : FPlace F) (t : Temp)
    (i : (supply F).Ω v t) : W.localCost v t i ≤ W.global t := by
  exact Config.localCost_le_impl W v t i

lemma tendsto_price (c : Channel F) (W : Config F Λ) :
    Tendsto (prePrice c W) uTemp (𝓝 (price c W)) := by
  exact tendsto_price_impl c W

variable (c : Channel F)

@[simp] lemma price_zero : price c (0 : Config F Λ) = 0 := by
  exact price_zero_impl c

lemma price_equiv [Finite Λ'] (W : Config F Λ) (e : Λ' ≃ Λ) :
    price c (W.pull e) = price c W := by
  exact price_equiv_impl c W e

lemma price_prod [Finite Λ'] [Nonempty Λ'] (W : Config F Λ) (V : Config F Λ') :
    price c (W.pull Prod.fst + V.pull Prod.snd) = price c W + price c V := by
  exact price_prod_impl c W V

lemma price_pi {ι : Type} [Fintype ι] {A : ι → Type} [∀ i, Finite (A i)]
    [∀ i, Nonempty (A i)] (W : ∀ i, Config F (A i)) :
    price c (∑ i, (W i).pull (fun l : ∀ i, A i => l i)) = ∑ i, price c (W i) := by
  exact price_pi_impl c W

lemma price_interp {t : ℝ} (ht : t ∈ Set.Icc (0:ℝ) 1)
    {ι : Type*} (s : Multiset ι) {x y z : ι → Obs F Λ}
    (h : ∀ i ∈ s, Obs.Interp t (x i) (y i) (z i)) :
    price c (s.map z) ≤ (1-t)*price c (s.map x) + t*price c (s.map y) := by
  exact price_interp_impl c ht s h

lemma price_moves {ι : Type*} (s : Multiset ι) {x y : ι → Obs F Λ}
    (h : ∀ i ∈ s, (x i).1 = (y i).1) :
    |price c (s.map x) - price c (s.map y)| ≤
      (s.map (fun i => (x i).1.moveFee (x i).2 (y i).2)).sum := by
  exact price_moves_impl c s h

lemma price_move (W : Config F Λ) (k : Look F Λ) (p q : Pose) :
    |price c ((k,p) ::ₘ W) - price c ((k,q) ::ₘ W)| ≤ k.moveFee p q := by
  exact price_move_impl c W k p q

@[simp] lemma price_shift (W : Config F Λ) (x : Base) :
    price c (W.shift x) = price c W := by
  exact price_shift_impl c W x

@[simp] lemma price_dilate (W : Config F Λ) (a : ℝ≥0) :
    price none (W.dilate a) = a * price none W := by
  exact price_dilate_impl W a

lemma price_collapse (W : Config F Λ) (o : Obs F Λ) (h : o.2.size = 0) :
    price c (o ::ₘ W) = price c (.record o.2.center o.1.sym ::ₘ W) := by
  exact price_collapse_impl c W o h

lemma price_bare (W : Config F Λ) (f : Λ → A) (p : Pose) :
    price c ((.record f,p) ::ₘ W) = price c (.record p.center f ::ₘ W) := by
  exact price_bare_impl c W f p

lemma price_le_ink (W : Config F Λ) (f : Λ → A) (s : Sensor F A) (p : Pose) :
    price c (.record p.center f ::ₘ W) ≤ price c ((⟨_, f, .ink s⟩, p) ::ₘ W) := by
  exact price_le_ink_impl c W f s p

lemma price_le_record (W : Config F Λ) (x : Point) (f : Λ → A) :
    price c W ≤ price c (.record x f ::ₘ W) := by
  exact price_le_record_impl c W x f

lemma Config.Holds.price_record {W : Config F Λ} {x : Point} {f : Λ → A}
    (h : W.Holds x f) : price c (.record x f ::ₘ W) = price c W := by
  exact Config.Holds.price_record_impl c h

lemma Config.Holds.price_copy {W : Config F Λ} {x : Point} {f : Λ → A}
    (h : W.Holds x f) (y : Point) :
    price c (.record y f ::ₘ W) - price c W ≤
      dist x y * Real.log (Nat.card (Set.range f)) := by
  exact Config.Holds.price_copy_impl c h y

lemma price_triangle {W : Config F Λ} {f : Λ → A} {P : Page} {x y : Plane}
    (hx : W.Holds (P.place x) f) (hy : W.Holds (P.place y) f) (z : Plane) :
    price c (.record (P.place z) f ::ₘ W) - price c W ≤
      (dist x z + dist y z - dist x y) / 2 * Real.log (Nat.card (Set.range f)) := by
  exact price_triangle_impl c hx hy z

lemma price_wire (x y : Point) :
    price c (.record x id ::ₘ {Obs.record y (id : Λ → Λ)}) =
      dist x y * Real.log (Nat.card Λ) := by
  exact price_wire_impl c x y

lemma price_le_global (W : Config F Λ) : price c W ≤ price none W := by
  exact price_le_global_impl c W

lemma deficit_le (u : Submean F) (W : Config F Λ) :
    deficit u W ≤ u.bound * deficit (.full u.place) W := by
  exact deficit_le_impl u W

lemma Obs.isTariff (o : Obs F Λ) (W : Config F Λ) :
    IsTariff (o.tariff W) := by
  exact Obs.isTariff_impl o W

theorem Config.cap (W : Config F Λ) (s : Finset (FPlace F)) :
    ∑ v ∈ s, wf v * deficit (.full v) W ≤ W.charge := by
  exact Config.cap_impl W s

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.H
