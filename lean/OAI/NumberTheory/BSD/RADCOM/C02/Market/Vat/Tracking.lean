module
public import OAI.NumberTheory.BSD.RADCOM.C02.Market.Vat.Interpolation
public import OAI.NumberTheory.BSD.RADCOM.C02.Market.Vat.Net
public import OAI.NumberTheory.BSD.RADCOM.C02.Market.Vat.Cask

/-!
# Menu coverage with controlled loss

Like RC Aero.Return, extend Returns to XCfg; shows cost nothing to
cover (option "take"), just track their finite site footprint.

-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.Rostrum.Winery

open OAI.NumberTheory.RankCircuits Aero XCfg
open Filter Topology

open scoped Pointwise
variable {K L α β : Type} [Field K] [Field L] {D : Deck}

section
variable {S I : Type} {P : Market S L} {s : Finset S} [Fintype I]

lemma here_sum {f : I → Ledger P α} (h : ∀ i, Here s (f i)) : Here s (∑ i, f i) :=
  Finset.sum_induction _ _ (fun _ _ => Here.add) here_zero (fun i _ => h i)

lemma here_pre {x : Ledger P α} (h : Here s x) (f : β → α) : Here s (pre f x) := by
  obtain ⟨a,rfl,ha⟩ := h
  exact ⟨_, (pre_mint ..).symm, ha⟩

lemma here_rep {x : Ledger P α} (h : Here s x) : Here s (repeatBy I x) :=
  here_sum (fun _ => here_pre h _)

lemma here_hide [Finite β] {x : Ledger P (α × β)} (h : Here s x) : Here s (hide x) := by
  obtain ⟨a,rfl,ha⟩ := h
  exact ⟨_, (hide_mint ..).symm, ha⟩

end

variable (d : Aero.Inner K L) (M : Mesh)

lemma here_token (q : XCfg.Script K) (f : α → q.A) (c s) :
    ∀ᶠ l in atTop, ∀ i : d.State D.S, Here l ((castNA d i).token q f c s) := by
  classical
  let p := put D c s
  filter_upwards [eventually_all.mpr (fun j => eventually_finset_mem_atTop (p (q.q.hit j).col)),
    eventually_all.mpr (fun j => eventually_finset_mem_atTop (p (q.q.hit j).row)),
    eventually_all.mpr (fun j => eventually_finset_mem_atTop (p (q.q.note j).p))] with l hc hr hn i
  apply here_pre
  apply here_hide
  refine Here.add (here_sum (fun j => ?_)) (here_sum (fun j => here_stamp (hn j) _))
  exact Here.add ⟨_,rfl,Aero.Inner.pair_supp (hc j) (hr j)⟩ (here_coin _)

variable [Finite α]

def Tracking (x : XCfg D.S K α) : Prop :=
  ∀ᶠ s in atTop, ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop, ∀ r : d.Rep D.S, ∀ᶠ i in r.f,
    Hunt s (repeatBy (Fin n) (rawX d i x)) ((naJar d M n i).menu x) (n*ε)

variable {x y : XCfg D.S K α}

namespace Tracking

lemma zero : Tracking d M (0 : XCfg D.S K α) := by
  refine .of_forall fun _ ε h => .of_forall fun n _ => .of_forall fun i => ?_
  rw [map_zero,map_zero,map_zero]
  exact hunt_refl here_zero rfl (by positivity)

lemma add {d : Aero.Inner K L} {M}
    (h : Tracking d M x) (g : Tracking d M y) : Tracking d M (x+y) := by
  filter_upwards [h,g] with s a b ε hε
  filter_upwards [a _ (half_pos hε), b _ (half_pos hε)] with n a b p
  filter_upwards [a p,b p] with i a b
  rw [map_add,map_add,map_add]
  exact (a.add b).mono (by linarith)

lemma play (q : XCfg.Script K) (f : α → q.A) (c s) :
    Tracking d M (play (S:=D.S) q f c s) := by
  filter_upwards [here_token d q f c s] with l h ε hε
  refine .of_forall fun n _ => .of_forall fun i => ?_
  rw [rawX_play, Jar.menu_play]
  exact hunt_refl (here_rep (h i)) (Set.mem_insert_of_mem _ rfl) (by positivity)

variable [Nonempty α]

lemma record (p : D.S.Site) (f : α → β) :
    Tracking d M (record p f) := by
  filter_upwards [eventually_finset_mem_atTop p] with s h ε hε
  refine .of_forall fun n _ => .of_forall fun i => ?_
  rw [rawX_record,Jar.menu_record]
  exact hunt_refl (here_rep (here_stamp h _)) rfl (by positivity)

lemma sensor {z : Sensor K α} (hz : 0 ≤ z.size) (hr : 0 < z.size → 0 < d.reserve M z) :
    Tracking d M (sensor (S:=D.S) z) := by
  have h : d.Returns M (Config.sensor (S:=D.S) z) := by
    rcases hz.eq_or_lt with e | e
    · exact returns_zero_sensor d M e.symm
    · exact d.returns_sensor M hz (hr e)
  simp only [Aero.Inner.Returns, Aero.Inner.raw_sensor, boxes_sensor] at h
  simp only [Tracking, rawX_sensor, Jar.menu_sensor]
  exact h

lemma cold (hk : d.k = 0) (hx : x.Good) :
    Tracking d standard x := by
  induction x using XCfg.induction_on with
  | zero => exact zero ..
  | record => exact record ..
  | play => exact play ..
  | add _ _ a b => exact (a (good_add.mp hx).1).add (b (good_add.mp hx).2)
  | mask => exact sensor d _ (good_mask.mp hx) (d.reserve_standard hk)

lemma large (hx : x.Good) :
    ∀ᶠ r in atTop, Tracking d (Aero.Inner.flat r) x := by
  induction x using XCfg.induction_on with
  | zero => exact .of_forall fun _ => zero ..
  | record => exact .of_forall fun _ => record ..
  | play => exact .of_forall fun _ => play ..
  | add _ _ a b =>
      filter_upwards [a (good_add.mp hx).1, b (good_add.mp hx).2] with _ a b using a.add b
  | mask =>
      rw [XCfg.mask,good_sensor] at hx
      filter_upwards [eventually_imp_distrib_left.mpr (d.reserve_eventually (α:=α))]
        with _ hr using sensor d _ hx hr

end Tracking

end OAI.NumberTheory.BSD.RADCOM.Rostrum.Winery
