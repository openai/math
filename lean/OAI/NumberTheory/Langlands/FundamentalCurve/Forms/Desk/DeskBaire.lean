module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Forms.Desk.DeskWindow
public import OAI.NumberTheory.Langlands.FundamentalCurve.Forms.MaskBaire

/-!
# Baire in a window
Rank-lsc of the height; relative rank-closedness of the strict chart subring.
Uniform clearing for lists packable with trusted masks.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Forms.Desk

open Shadow Filter Topology

variable {k : Type} [Field k] (X : Desk k) [X.Geared]

lemma lsc {x : X.D.R} (hx : X.s.rat x) (y : ℕ → X.D.R) {r : ℝ}
    (hy : ∀ n, X.s.rat (y n) ∧ X.s.height (y n) ≤ r)
    (hlim : Tendsto (fun n => X.s.rank (y n - x)) atTop (𝓝 0)) :
    X.s.height x ≤ r := by
  obtain ⟨I,hI⟩ := X.D.cover x
  have h : ∀ᶠ c in X.fuse I, ∀ n, c.f.atModel X.a (y n) ∈ X.D.onWord c.J :=
    eventually_countable_forall.mpr fun _ => Stage.model_coalesce ..
  obtain ⟨c,hc⟩ := h.exists
  refine X.gear.background.lsc _ (X.D.mono c.subset hI) hx (fun n =>
    ⟨hc n, c.good.rat (hy n).1, by rw [c.good.height (hy n).1, mul_one]; exact (hy n).2⟩)
    (hlim.congr fun n => ?_)
  simpa only [mul_one, map_sub, c.fixes.fixed le_rfl hI] using (c.good.rank (y n - x)).symm

lemma closed {x : X.D.R} (hx : X.s.rat x) (y : ℕ → X.R) (hy : ∀ n, X.strict (y n))
    (hlim : Tendsto (fun n => X.s.rank (X.act (y n) - x)) atTop (𝓝 0)) :
    ∃ z, X.act z = x ∧ X.strict z := by
  obtain ⟨I,hI⟩ := X.D.cover x
  have h : ∀ᶠ c in X.fuse I, ∀ n, c.f.map (y n) ∈ X.B.word c.J :=
    eventually_countable_forall.mpr fun _ => Stage.map_coalesce ..
  obtain ⟨c,hc⟩ := h.exists
  refine X.gear.background.closed _ (X.D.mono c.subset hI) hx (fun n =>
    ⟨hc n, c.good.strict (hy n)⟩) (hlim.congr fun n => ?_)
  simpa only [mul_one, map_sub, c.fixes.fixed le_rfl hI] using!
    (c.good.rank (X.act (y n) - x)).symm

def base : Subalgebra k X.R where
  carrier := {x | X.strict x}
  algebraMap_mem' x := show X.s.Strict _ by
    rw [X.act.commutes]; exact (X.s.clear_algebraMap x).strict
  add_mem' := fun hx hy => show X.s.Strict _ by
    rw [map_add]; exact Scores.Strict.add hx hy
  mul_mem' := fun hx hy => show X.s.Strict _ by
    rw [map_mul]; exact Scores.Strict.mul hx hy

namespace Window

variable [Points k] {X} (V : X.Window)

abbrev base := X.base.map V.map.hom

structure Key (x : V.S) : Prop where
  mem : x ∈ V.base
  unit : IsUnit x

variable {V}

lemma Key.mul {x y} (hx : V.Key x) (hy : V.Key y) : V.Key (x*y) :=
  ⟨mul_mem hx.mem hy.mem, hx.unit.mul hy.unit⟩

lemma Key.pow {x} (hx : V.Key x) (n : ℕ) : V.Key (x^n) :=
  ⟨pow_mem hx.mem n, hx.unit.pow n⟩

variable (V)

lemma key_one : V.Key 1 := ⟨one_mem _, isUnit_one⟩

lemma keys : ∃ a : ℕ → V.S, (∀ n, V.Key (a n)) ∧ ∀ x, ∃ n, a n * x ∈ V.base := by
  obtain ⟨g,hg,h⟩ := X.gear.background.clear
  obtain ⟨i,hi⟩ := h V.u
  have h₁ : V.Key (V.map (g i * V.u)) := by
    refine ⟨⟨_,hi,rfl⟩, ?_⟩
    rw [map_mul]
    exact ((hg i).1.map V.map.hom).mul V.prin.map_unit
  have h₂ n : V.Key (V.map (g n)) := ⟨⟨_,(hg n).2,rfl⟩, (hg n).1.map V.map.hom⟩
  refine ⟨fun n => V.map (g i * V.u) ^ n.unpair.1 * V.map (g n.unpair.2),
    fun _ => (h₁.pow _).mul (h₂ _), fun x => ?_⟩
  obtain ⟨a,d,hx⟩ := principal_surj V.prin x
  obtain ⟨n,hn⟩ := h a
  refine ⟨Nat.pair d n,?_⟩
  simp only [Nat.unpair_pair]
  convert mul_mem ((h₂ i).pow d).mem (show V.map (g n * a) ∈ V.base from ⟨_,hn,rfl⟩) using 1
  rw [map_mul, map_mul, ← hx, map_pow, mul_pow]
  ring

lemma key (x : V.S) : ∃ a, V.Key a ∧ a*x ∈ V.base := by
  obtain ⟨_,h,h'⟩ := V.keys
  obtain ⟨i,hi⟩ := h' x
  exact ⟨_,h i,hi⟩

variable [HaveComponent k] [ClockRead k] {m : Mask V.S}

lemma mask_closed (hm : V.dec.Trusted m) (W : Set V.S)
    (hW : ∀ a (y : ℕ → V.S), (∀ n, y n ∈ W) →
      Tendsto (fun n => X.s.rank (V.act (y n) - V.act a)) atTop (𝓝 0) →
      a ∈ W) : m.Closed W := by
  intro a ha
  by_contra! h
  rw [← V.push] at hm
  obtain ⟨ε,_,hp,hε⟩ := exists_seq_strictAnti_tendsto (0 : ℝ)
  choose δ hp' hd using fun n => X.gear.continuous V.prin V.act V.act_map hm (hp n)
  choose s hs y he hy using fun n => h _ (hp' n)
  refine ha (hW _ y hy (squeeze_zero (fun _ => X.s.rank_nonneg _) (fun n => ?_) hε))
  have e : m (s n) * (y n - a) = y n - a := by
    apply Eq.symm
    rw [← sub_eq_zero, ← one_sub_mul, ← m.compl, mul_sub, he n, sub_self]
  rw [← map_sub, ← e, map_mul]
  exact (X.s.mul.rank_left ..).trans (hd n _ (hs n))

lemma height_closed (hm : V.dec.Trusted m) (r : ℝ) :
    m.Closed {x | X.s.height (V.act x) ≤ r} := by
  apply V.mask_closed hm
  intro a y hy
  exact X.lsc (V.rat a) _ (fun n => ⟨V.rat (y n),hy n⟩)

lemma base_closed (hm : V.dec.Trusted m) (b : V.S) :
    m.Closed {x | b*x ∈ V.base} := by
  apply V.mask_closed hm
  intro a y hy hl
  have hh n : ∃ x, X.strict x ∧ V.map x = b*y n := hy n
  choose x hx he using hh
  have h n : X.s.rank (X.act (x n) - V.act (b*a)) ≤ X.s.rank (V.act (y n) - V.act a) := by
    rw [← V.act_map, he, map_mul, map_mul, ← mul_sub]
    exact X.s.mul.rank_right ..
  obtain ⟨z,hz,hz'⟩ := X.closed (V.rat (b*a)) x hx
    (squeeze_zero (fun _ => X.s.rank_nonneg _) h hl)
  exact ⟨_,hz',V.injective ((V.act_map z).trans hz)⟩

lemma packable_key (hm : V.dec.Trusted m) {ι : Type} {x : ι → V.S}
    (hx : m.Packable x) :
    ∃ b, V.Key b ∧ ∀ i, b*x i ∈ V.base := by
  obtain ⟨g,hg,h⟩ := V.keys
  obtain ⟨_,hp⟩ := hx
  obtain ⟨n,_,_,hn⟩ := hp.baire (fun i => {y | g i * y ∈ V.base}) h
    (fun _ => V.base_closed hm _)
  refine ⟨_,hg n,fun i => ?_⟩
  obtain ⟨_,_,_,_,hw,e⟩ := hn i
  rw [e, Finset.mul_sum]
  refine sum_mem fun j _ => ?_
  rw [mul_sub]
  exact sub_mem (hw j).1 (hw j).2
