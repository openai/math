module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Mask.Refine
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Mask.Compose

/-!
# Passing classes for digit recovery

A class passes if every good, high-enough slope return map sends it
into an accepting condition on classes; this is tested after all
pullbacks. Inserting a good map multiplies the minimum slope
threshold.

We use this bookkeeping rather than carrying the words along.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Mask

open _root_.OAI.NumberTheory.BirchSwinnertonDyer
open _root_.CategoryTheory CategoryTheory BSD.P2 Probe

variable {R : Realization} {U V : R.sat.C}

/-- Acceptance subgroup on returns, over a probe. -/
structure Target (R : Realization) (U : R.sat.C) where
  raw {V : _} : (V ⟶ U) → AddSubgroup (G R V)

def Target.res (N : Target R U) (a : V ⟶ U) : Target R V := ⟨fun b => N.raw (b ≫ a)⟩

def Target.localize (N : Target R U) (a : V ⟶ U) : AddSubgroup (G R V) where
  carrier := { x | Loc fun b => (G R).res b x ∈ N.raw (b ≫ a) }
  zero_mem' := Loc.pure fun _ => by simp
  add_mem' h k := (Loc.and h k).mono fun _ p => by
    rw [PreAb.res_add]; exact AddSubgroup.add_mem _ p.1 p.2
  neg_mem' h := Loc.mono h fun _ p => by simpa using p

theorem Target.of_loc {N : Target R U} {a : V ⟶ U} {x}
    (h : Loc fun b => (G R).res b x ∈ N.localize (b ≫ a)) :
    x ∈ N.localize a :=
  h.bind (fun _ p => Loc.mono p fun _ q => by simpa using q)

@[simp] theorem Target.res_localize {W} (N : Target R U) (a : V ⟶ U) (b : W ⟶ V) :
    (N.res a).localize b = N.localize (b ≫ a) := by
  simp [localize,res]

structure Pass (A : Finset ℝ) (N : Target R U) (t : ℝ)
    (x : G R U) : Prop where
  fit : through .base x
  returns {V : _} (a : V ⟶ U) {B} {f : Op R A V .base .base} :
    Good B f → t < B.slope.lo →
      run f (𝟙 V) ((G R).res a x) ∈ N.localize a

variable {A : Finset ℝ} {N : Target R U} {t : ℝ}
  {α : ℝ} {x y : G R U} {z w : L R U}

namespace Pass

theorem area (p : Pass A N t x) : (Area R A .base).part x :=
  p.fit.area (.refl _ _)

theorem res (p : Pass A N t x) (a : V ⟶ U) :
    Pass A (N.res a) t ((G R).res a x) :=
  ⟨p.fit.res a,fun b _ _ g k => by rw [← Pre.res_comp, Target.res_localize]; exact p.returns _ g k⟩

theorem run_now (p : Pass A N t x) {B} {f : Op R A U .base .base}
    (g : Good B f) (k : t < B.slope.lo) :
    run f (𝟙 U) x ∈ N.localize (𝟙 U) := by simpa using p.returns (𝟙 U) g k

theorem of_loc (h : Loc fun a => Pass A (N.res a) t ((G R).res a x)) :
    Pass A N t x := by
  have fit := (Z R .base).part.of_loc (h.mono fun _ p => p.fit)
  refine ⟨fit,fun a B f g k => Target.of_loc ((h.res a).mono fun b p => ?_)⟩
  rw [run_res _ _ _ ((through.res fit a).area (.refl _ _)),← Pre.res_comp]
  simpa using p.run_now (g.res b) k

theorem zero : Pass A N t (0 : G R U) :=
  ⟨(Z ..).part.zero,fun _ _ _ _ _ => by rw [PreAb.res_zero,run_map_zero]; exact AddSubgroup.zero_mem _⟩

theorem add (p : Pass A N t x) (q : Pass A N t y) :
    Pass A N t (x+y) := by
  refine ⟨p.fit.add q.fit,fun a _ _ g k => ?_⟩
  rw [PreAb.res_add,run_map_add _ _ (p.res a).area (q.res a).area]
  exact AddSubgroup.add_mem _ (p.returns a g k) (q.returns a g k)

theorem sum {ι : Type*} (s : Finset ι) {f : ι → G R U} (h : ∀ i, Pass A N t (f i)) :
    Pass A N t (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty]; exact .zero
  | @insert _ _ hi ih => rw [Finset.sum_insert hi]; exact (h _).add ih

theorem closed (p : ∀ t, α < t → Pass A N t x) : Pass A N α x := by
  obtain ⟨t,h⟩ := exists_gt α
  refine ⟨(p t h).fit, fun a B f g k => ?_⟩
  obtain ⟨_,l,r⟩ := exists_between k
  exact (p _ l).returns a g r

theorem stop (p : Pass A N t x) (h : t < 1) : x ∈ N.localize (𝟙 U) := by
  have g : Good 1 (𝟙 _ : Op R A U .base .base) :=
    good_one fun _ _ m => sends_id (R.labels_mono m.one_le)
  exact run_id (𝟙 U) p.area ▸ p.run_now g h

theorem advance {B} {f : Op R A U .base .base}
    (p : Pass A N α x) (g : Good B f) (b : α ≤ B.slope.lo * t) :
    Pass A N t (run f (𝟙 U) x) := by
  refine ⟨g.carries (B.match_base A R.b_pos.le) _ p.fit, fun a C f' g' k => ?_⟩
  have k' : α < B.slope.lo * C.slope.lo :=
    b.trans_lt (mul_lt_mul_of_pos_left k B.slope.pos)
  rw [run_res _ _ _ p.area]
  simpa using p.returns a ((g.res a).comp g') k'

variable [R.World] {d : Desk}

theorem contact (p : Pass A N α x) (s : Scene R d A .base)
    {c : Contact} (hz : through (d.arc .base c.mult) (cls z)) (gap : α ≤ c.slope.lo * t) :
    Pass A N t (run (s.H c z) (𝟙 U) x) := by
  refine of_loc ((s.loc_good (c:=c) (g:=⊤) (x:=z) (by rwa [s.stage_top])).mono fun a g => ?_)
  rw [run_res _ _ _ p.area,show a ≫ 𝟙 U = 𝟙 _ ≫ a by simp,← run_overMap,s.res_H hz]
  exact (p.res a).advance g gap

theorem strict (p : Pass A N α (cls w)) (s : Scene R d A .base)
    {u v : ℝ} (hp : 0 < v) (hs : v < u) (hq : u < 1)
    (hz : through (d.high .base u) (cls z)) (gap : α ≤ (1-v/u) * t) :
    Pass A N t (pr d (.low hp (hs.trans hq).le) (cls (z*w))) := by
  let c := Contact.strictPair hp hs hq
  have h : through (d.arc .base c.mult) (cls z) := by simpa [c,Contact.strictPair] using hz
  have lo : c.slope.lo = 1-v/u := by
    change min ((u-v)/(u-0)) _ = _
    have hu := hp.trans hs
    rw [sub_zero,sub_div,div_self hu.ne',min_eq_left (sub_le_self _ (div_pos hp hu).le)]
  have r := p.contact s h (t:=t) (by rwa [lo])
  rw [s.H_strict hp hs hq hz,s.run_S (I:=.low hp (hs.trans hq).le)
    (hz.mono (d.high_mono le_rfl hs.le)) _ (.refl _ _) p.fit,pull_id] at r
  exact r

end Pass
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Mask
