module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.UV.Radian.Recipe
public import OAI.NumberTheory.Langlands.LatticeModifications.XP.Boiler
public import OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Renew
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Bear.Raft
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Bear.Slipstream
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Bear.Vouch
import OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Digest

/-! Renewal tests from wet launch approval. -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Bear

open LatticeModifications PIT Cube Filter Cuisine Supply Emission Tide UV
open scoped Ac Topology

variable {I : Type} {K : Ac.{0}} [Tensor K] [Serre.Available.{0}]
variable {T : Theme I} {x : Years K T} {m : T.Records} {U : UFrame I} {p : x.Buttons} {s : ℕ → ℕ}
variable {F : Face} {σ : Tide.Bay F} {d : Deck U} {vol : Qty → ℝ}
variable {r : Radian x} {n : ℕ} {φ : Flight (x.machine m) n}

abbrev Alight (r : Radian x) (U : UFrame I) (F : Face) (y : Qty) (φ : Flight (x.machine m) n) : Prop :=
  φ.Valid (m.station U F) y ∧
  (φ.launch y (0:ℚ)).all =ᶠ[U.f] φ.all ∧
  ∃ a b, (φ.launch y (0:ℚ)).OK (r.t.decree U F r.a m) a b

structure Soaked (r : Radian x) (U : UFrame I) (m : T.Records) (F : Face)
    (vol : Qty → ℝ) : Prop where
  law : (r.t.office F r.a m).Checks (r.t.decree U F r.a m)
  salad : Salad (m.station U F) (x.lamp m) vol
  cal : Calories (m.station U F) (x.lamp m) vol
  rain : Abundance U (dry (m.station U F) (x.viewer m)) (fun y _ _ φ => Alight r U F y φ)

variable {y : Qty}

private theorem bills
    (h : Soaked r U m F vol) (g : r.t.Funds U F r.a m p s d)
    (on : Alight r U F y φ)
    {l : Context (x.machine m) ℚ}
    (ok : l.OK (m.station U F)) (use : l.Use (m.station U F) (φ.launch y (0:ℚ)).all)
    (sw : ∀ t, Swarm (m.station U F) (l.sheet.tag.width + level t • y)
      (l.sheet.box.mul (φ.load t)))
    (b : ℚ) (live : ∀ t : Vtx n, XP.Live F r.a (l.sheet.tag.width + level t • y) b) :
    Tests U (x.lamp m) (φ.box (x.viewer m) l.sheet.box)
      (fun t => ((r.duo F m).hi b).salad U 0 (l.sheet.box.mul (φ.load t))) := by
  have lo : (r.t.office F r.a m).duo.lo b = ⊥ := by
    change (r.t.duo F r.a m).lo b = _
    rw [g.lit.pledge.flat.low b]
    funext i A
    change (((x i).lamp.τ).app _).push ⊤ = ⊥
    rw [(g.age.lamp i).dark, Mor.zero_push]
  refine vouches h.law (fun i => (g.age.lamp i).dark) (fun i => (g.age.lamp i).factor)
    ok use on.2.2 b live (fun t => h.cal.hasRoom (sw t)) (fun t => ?_)
  rw [lo]
  have e := h.salad.bot (sw t)
  exact e

private theorem shot
    (h : Soaked r U m F vol) (g : r.t.Funds U F r.a m p s d)
    (live : ∀ q, σ.Wide q → XP.Live F r.a q r.b)
    {fee} (good : Recipe.Good (m.station U F) (r.recipe U m) σ.Wide fee)
    {t : Stamp (x.machine m)} (last : Stamp.Final t (m.station U F))
    (hy : F.Sunray y) (on : Alight r U F y φ) :
    Wage.Test (m.station U F) (x.viewer m) ((r.recipe U m).wage σ.Wide) y 0 φ t.mark := by
  have : U.CI := g.ci
  rintro w _ ⟨high,_⟩ c pos
  obtain ⟨l,placed,ok,use,eq,swell⟩ :=
    raft g.basic.stock on.1 on.2.1 last high.1 pos.le
  subst w
  let w (t : Vtx n) := l.sheet.tag.width + level t • y
  have wide t : σ.Wide (w t) :=
    ⟨(swell t).white,
      lt_of_lt_of_le high.2 <| Rat.cast_le.mpr <|
        le_add_of_nonneg_right (nsmul_nonneg (hy.nonneg _) _)⟩
  have swarm t := (swell t).swarm le_rfl
  refine ⟨_,placed,marks _ (fun v => r.recipe_empty ..) ?_
    (streamlined _ _ on.1 (fun t => h.cal.hasRoom (swarm t))) ?_ ?_⟩
  · intro v t e
    have le : w v ≤ w t :=
      fun j => add_le_add_right (nsmul_le_nsmul_left (hy.nonneg j) (by rw [e.level]; exact Nat.le_succ _)) _
    exact good.sends (wide v) (swell v) (wide t) (swell t) le (.of_forall (fun _ => le)) _
  · have z : (r.duo F m).hi 0 = ⊤ := g.lit.pledge.flat.zero
    have u := bills h g on ok use swarm 0 (fun t => XP.live_zero g.lit.pos (wide t).1)
    rw [z] at u
    erw [funext (fun t => h.salad.top (swarm t))] at u
    exact u
  · simp only [Radian.recipe_univ]
    exact bills h g on ok use swarm r.b (fun t => live _ (wide t))

theorem Soaked.bids
    (h : Soaked r U m F vol) (g : r.t.Funds U F r.a m p s d)
    (live : ∀ q, σ.Wide q → XP.Live F r.a q r.b)
    {fee} (good : Recipe.Good (m.station U F) (r.recipe U m) σ.Wide fee)
    {t : Stamp (x.machine m)} (last : Stamp.Final t (m.station U F)) :
    Wage.Bids (m.station U F) (x.viewer m) ((r.recipe U m).wage σ.Wide)
      (dry (m.station U F) (x.viewer m)) := by
  rintro y _ ⟨hy,rfl⟩ _ k _ l
  obtain ⟨n,φ,a,b,on⟩ := h.rain _ _ ⟨hy,rfl⟩ _ k _ l
  exact ⟨n,φ,a,b,_,shot h g live good last hy on⟩

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Bear
