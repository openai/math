module

public import OAI.NumberTheory.Langlands.AG.Wing.Stage
public import OAI.NumberTheory.Langlands.AG.Wing.Stream
public import OAI.NumberTheory.Langlands.AG.QIdeal.CartierTest

/-! # Passage of coordinates -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.AG.Wing

open _root_.CategoryTheory Space QC

open GD QIdeal
variable {k : Type} [Field k] [CartierAPI] [ChartedAPI k] [StampAPI]
variable {p : ℕ} [Fact p.Prime] [CharP k p] [PerfectRing k p]
variable {X T : Space k} {ι : Type} [Fintype ι] {u : Stem X ι} {F : Fire p u T}
variable {G : GD T} (L : F.Torch G)

lemma Fire.Torch.transform (h : F.Ramp G) :
    ∃ m : Option ι → Option ι → (unit G.arr).Sec,
    ∀ {A} {x y : F.Y A} {a} (e : L.act.gd.Edge a x y)
      (z : X.perfection p A), F.sp.app z = F.π.app x →
      ∀ i, L.stamp.L.sheaf.act e
          (∑ j, ((m i j).eval (L.act.map.arr.app a) : A) • (F.v.v j).eval x) =
        (F.v.v i).eval y := by
  obtain ⟨τ, w, h⟩ := h
  choose m hm using fun i => h i
  let H := L.act.gd
  let s := F.stamp.pull H.tgt
  have si : s.ideal = F.w.ideal.pull (H.src ≫ F.π) := by
    change (F.stamp.ideal.pull H.tgt) = _
    rw [← L.air.invariant, F.ideal_stamp]; rfl
  obtain ⟨c, o⟩ := L.air.airy.arr L.air.charted
  have d : Dense s.ideal.good := by
    change Dense (F.stamp.ideal.pull H.tgt).good
    rw [← L.air.invariant, good_pull]; exact L.air.dense.preimage o

  refine ⟨m, ?_⟩
  rintro A _ _ a ⟨rfl, rfl⟩ z hz i
  let r j : (unit H.arr).Sec := (m i j).pull L.act.map.arr
  let v := combine r (fun j => (F.v.v j).pull H.src)
  let v' : s.L.sheaf.Sec := v.map (ahead L.stamp.L.sheaf)
  let t₀ : s.L.sheaf.Sec := (F.v.v i).pull H.tgt
  let Δ := t₀ - v'
  suffices Δ.eval a = 0 by
    have e := (sub_eq_zero.mp (show t₀.eval a - v'.eval a = 0 from this)).symm
    rw [show v'.eval a = (ahead L.stamp.L.sheaf).app a (v.eval a) from rfl,
      show v.eval a = _ from combining ..] at e
    exact e
  apply s.zero_bound p c d Δ (τ.pull (H.src ≫ F.π))
  swap
  · rw [Sec.eval_pull, Space.comp_app, ← hz]
    exact congrArg (·.eval z) w
  intro B _ b t eb
  have fac (y : F.Y B) j : F.e.app y ((F.v.v j).eval y) = (F.w.x j).eval (F.π.app y) :=
    congrArg (·.eval y) (F.fac j)
  let x := H.src.app b
  have cost :
      (s.e.app b (v'.eval b) : B) =
      ∑ j, (show B from (r j).eval b) * ((F.w.x j).eval (F.π.app x) : B) := by
    refine (L.air.act_e (a := b) ⟨rfl, rfl⟩ (v.eval b)).trans ?_
    change F.e.appL x (v.eval b) = _
    rw [show v.eval b = _ from combining ..]
    change F.e.appL x (∑ j, ((r j).eval b : B) • (F.v.v j).eval x) = _
    rw [map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_smul, ← fac]
    rfl
  have hh := hm i (L.act.map.arr.app b) t
  rw [L.act.map.src, L.act.map.tgt] at hh
  dsimp only [Δ]
  rw [Sec.eval_sub, QC.Hom.app_sub, cost]
  erw [fac]
  rw [si] at eb
  exact hh eb

end OAI.NumberTheory.Langlands.AG.Wing
