module
public import OAI.NumberTheory.BSD.RADCOM.C03.Loc.Spec.Basic
public import OAI.NumberTheory.BSD.RADCOM.C03.Coh.TorConv
public import OAI.NumberTheory.BSD.RADCOM.C03.Loc.Places
import OAI.NumberTheory.BSD.RADCOM.C03.Coh.Visible
import OAI.NumberTheory.BSD.RADCOM.Cat.Length.ProductTopology

/-!
# Extending specialization from a dense domain

* `Dom.torConv_spec` continuity wrt charge-distance.
* If visible cuts are all cuts and charge-distance is complete on torsion objects:
  `v.extend` with unchanged lines is a place with extended specialization.
* For any two places with extended specialization related by a category morphism
  preserving lines, specialization too is preserved on visible cuts.
-/

public section
namespace OAI.NumberTheory.BSD.RADCOM.Coh
open Sheet Ob Arr Cut Filter Topology

variable {W : Coh} [W.Strict] {v : W.Place} {h : ℝ}
  {A : W.C.Ob} {X : W.G.Cut} {ι : Type*} {l : Filter ι}

namespace Place

theorem Dom.torConv_spec (a : v.Dom A X) (p : 0 ≤ h)
    {x : ι → W.G.Cut} (r : ∀ᶠ i in l, v.Dom A (x i)) (t : Tendsto x l (𝓝 X)) :
    W.TorConv (v.red h A) l (fun i => v.spec h A (x i)) (v.spec h A X) := by
  have b := (tendsto_iff_dist_tendsto_zero.mp t).const_mul (v.weight * h)
  rw [mul_zero] at b
  exact TorConv.of_bound (v.tor_red p A) (a.spec_le p) b
    (r.mono fun _ d => ⟨d.spec_le p, d.d1_spec_le p a⟩)

variable (v)

/-- Putative value of specialization at visible cuts (limit of values on rational cuts). -/
noncomputable def limSpec (h : ℝ) (A : W.C.Ob) (X : W.G.Cut) : W.C.Cut :=
  Classical.epsilon fun U => ∀ x : ℕ → W.G.Cut, (∀ i, W.Reg A (x i)) →
    Tendsto x atTop (𝓝 X) → W.TorConv (v.red h A) atTop (fun i => v.spec h A (x i)) U

variable [W.TorComplete]

private theorem convLim (p : 0 ≤ h)
    {x : ℕ → W.G.Cut} (r : ∀ i, W.Reg A (x i)) (t : Tendsto x atTop (𝓝 X)) :
    W.TorConv (v.red h A) atTop (fun i => v.spec h A (x i)) (v.limSpec h A X) := by
  let c := v.weight * h
  have t₀ := v.tor_red p A
  have r₀ (i) := (r i).dom v
  obtain ⟨U, u, b⟩ := (TorComplete.completeOn t₀).complete
    (fun i => v.spec h A (x i)) (fun i => (r₀ i).spec_le p) (by
      intro ε e
      obtain ⟨δ, d, k⟩ : ∃ δ > 0, c * δ < ε := by
        have l : Tendsto (fun δ : ℝ => δ) (𝓝[>] 0) (𝓝 0) :=
          tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
        have s := l.const_mul c
        rw [mul_zero] at s
        have p : ∀ᶠ δ : ℝ in 𝓝[>] 0, 0 < δ := self_mem_nhdsWithin
        exact (p.and (s.eventually (gt_mem_nhds e))).exists
      obtain ⟨n, g⟩ := Metric.cauchySeq_iff.mp t.cauchySeq δ d
      exact ⟨n, fun i hi j hj => ((r₀ i).d1_spec_le p (r₀ j)).trans_lt
        ((mul_le_mul_of_nonneg_left (g i hi j hj).le (mul_nonneg v.pos.le p)).trans_lt k)⟩)
  have a : W.TorConv (v.red h A) atTop (fun i => v.spec h A (x i)) U :=
    ⟨t₀, u, .of_forall (fun i => (r₀ i).spec_le p), b⟩
  have ay (y : ℕ → W.G.Cut) (r' : ∀ i, W.Reg A (y i)) (t' : Tendsto y atTop (𝓝 X)) :
      W.TorConv (v.red h A) atTop (fun i => v.spec h A (y i)) U := by
    have r₁ (i) := (r' i).dom v
    have s := (t'.dist t).const_mul c
    rw [dist_self, mul_zero] at s
    exact a.transfer (.of_forall fun i => (r₁ i).spec_le p)
      (squeeze_zero' (.of_forall fun i => t₀.strict.d1_nonneg ((r₁ i).spec_le p) ((r₀ i).spec_le p))
        (.of_forall fun i => (r₁ i).d1_spec_le p (r₀ i)) s)
  have e : ∃ U, ∀ y : ℕ → W.G.Cut, (∀ i, W.Reg A (y i)) →
      Tendsto y atTop (𝓝 X) → W.TorConv (v.red h A) atTop (fun i => v.spec h A (y i)) U :=
    ⟨U, ay⟩
  exact Classical.epsilon_spec e x r t

theorem lim_spec_reg (p : 0 ≤ h) (r : W.Reg A X) :
    v.limSpec h A X = v.spec h A X :=
  (v.convLim p (x := fun _ => X) (fun _ => r) tendsto_const_nhds).unique
    (TorConv.const (v.tor_red p A) ((r.dom v).spec_le p))

/-- Place with specialization defined by limits on visible cuts. Same lines and weight. -/
@[expose] noncomputable def extend : W.Place :=
  { v with
    spec := v.limSpec
    spec_reg := fun p r => (v.lim_spec_reg p r).trans (v.spec_reg p r) }

theorem line_extend : v.extend.line = v.line := rfl
theorem weight_extend : v.extend.weight = v.weight := rfl

theorem extended_extend [W.Dense] : v.extend.Extended where
  spec_le p a := by
    obtain ⟨_, r, t⟩ := a.visible.approx
    exact (v.convLim p r t).le
  charge_spec p a := by
    obtain ⟨_, r, t⟩ := a.visible.approx
    exact tendsto_nhds_unique_of_eventuallyEq (v.convLim p r t).charge
      (t.len.const_mul _) (.of_forall fun i => ((r i).dom v).charge_spec p)
  map_spec {h A B X Y f} p a b hf le := by
    obtain ⟨x, r, t⟩ := a.visible.approx
    obtain ⟨y, s, g⟩ := b.visible.approx
    let z (i) := (W.η.arr f).map (x i) ⊔ y i
    have rz (i) : W.Reg B (z i) := ((r i).map b.bundle hf).sup (s i)
    have tz : Tendsto z atTop (𝓝 Y) := by
      have m := (((W.η.arr f).continuous_map.tendsto X).comp t).sup_nhds g
      rwa [sup_of_le_right le] at m
    exact ((v.convLim p r t).map (v.redArr_on h hf).tgt (v.tor_red p B)).le_of_le
      (v.convLim p rz tz) (.of_forall fun i =>
        ((r i).dom v).map_spec p ((rz i).dom v) hf le_sup_left)
  down_spec p le a := by
    obtain ⟨_, r, t⟩ := a.visible.approx
    exact ((v.convLim (p.trans le) r t).map (v.tgt_down p le _) (v.tor_red p _)).eq
      (v.convLim p r t) (.of_forall fun i => ((r i).dom v).down_spec p le)
  spec_mul p a b := by
    obtain ⟨_, r, t⟩ := a.visible.approx
    obtain ⟨_, s, g⟩ := b.visible.approx
    have e := (v.convLim p r t).mul (v.convLim p s g)
    rw [red_mul_red] at e
    exact (v.convLim p (fun i => (r i).mul (s i)) (t.mul g)).eq e
      (.of_forall fun i => ((r i).dom v).spec_mul p ((s i).dom v))
  exchange {h A X B U} p a b u := by
    change U ≤ (v.red h B).full at u
    obtain ⟨_, r, t⟩ := a.visible.approx
    have c := v.convLim p r t
    exact ((c.mul_const le_rfl).inf
      (.const ((v.tor_red p A).mul_right _) (Cut.mul_le_full le_rfl u))).eq
      (c.mul_const u) (.of_forall fun i => ((r i).dom v).exchange p b u)
  charge_mul p a b u := by
    obtain ⟨_, r, t⟩ := a.visible.approx
    exact tendsto_nhds_unique_of_eventuallyEq ((v.convLim p r t).mul_const u).charge
      (t.len.mul_const _) (.of_forall fun i => ((r i).dom v).charge_mul p b u)

end Place

/-! ## Transport -/

namespace Map

variable {V : Coh} [V.Strict] {w : V.Place} {F : W.Map V}

theorem torConv (F : W.Map V) {U : W.C.Cut} {x : ι → W.C.Cut}
    (t : W.TorConv A l x U) :
    V.TorConv (F.c.ob A) l (fun i => F.c.cut (x i)) (F.c.cut U) :=
  .of_bound (F.tor t.tor) (F.c.cut_le_fullT t.le) t.tends
    (t.eventually_le.mono fun _ u => ⟨F.c.cut_le_fullT u, (F.charge_d1 u t.le).le⟩)

theorem Places.spec_visible (c : F.Places v w) (e : v.Extended) (f : w.Extended)
    (p : 0 ≤ h) (a : W.Visible A X) :
    F.c.cut (v.spec h A X) = w.spec h (F.c.ob A) (F.g.cut X) := by
  obtain ⟨x, r, t⟩ := a.approx
  have t' : Tendsto (fun i => F.g.cut (x i)) atTop (𝓝 (F.g.cut X)) :=
    tendsto_iff_dist_tendsto_zero.mpr <|
      (tendsto_iff_dist_tendsto_zero.mp t).congr fun i => (F.dist_cut (r i).le a.le).symm
  have g := F.torConv ((e.dom a.toHost).torConv_spec p (.of_forall fun i => (r i).dom v) t)
  rw [c.red] at g
  exact g.eq ((f.dom (F.host a.toHost)).torConv_spec p
    (.of_forall fun i => (F.reg (r i)).dom w) t') (.of_forall fun i => c.spec_reg p (r i))

theorem Places.specPlaces [W.Dense] (c : F.Places v w) (e : v.Extended) (f : w.Extended) :
    F.SpecPlaces v w :=
  ⟨c, e, f, fun p a => c.spec_visible e f p a.visible⟩

end Map

theorem Place.Extended.spec_unique {w : W.Place} (e : v.Extended) (f : w.Extended)
    (l : v.line = w.line) (p : 0 ≤ h) (a : W.Visible A X) :
    v.spec h A X = w.spec h A X :=
  Map.Places.spec_visible (F := Map.id W) ⟨fun t => congrFun l t⟩ e f p a

end OAI.NumberTheory.BSD.RADCOM.Coh
