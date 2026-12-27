module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Depth.Lv.Union
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Depth.Lv.LowerPowers
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Depth.Pivot
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.ExactColimits


@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits BSD.P3.Vol Filter Topology

namespace BSD.Depth.Lv

variable {C : Type*} [Category* C] [Preadditive C] [CostCat C]
  {r : ℝ} {X Y : LCat C r} {β : Slow} {s t u : Speed}

private theorem Slack.climb {f : X ⟶ Y} (h : Slack f β s t) (c : Speed) (n : ℕ) :
    Slack f β (s.climb c n) (t.climb c n) := by
  obtain ⟨_, b, a, _⟩ := h.bound
  refine ⟨h.source, h.target, _, b, ?_, fun e => (β.property.ne e).elim⟩
  rw [Speed.val_climb, Speed.val_climb, mul_right_comm]
  exact mul_lt_mul_of_pos_right a (pow_pos c.pos _)

private theorem Slack.lower {f : X ⟶ Y} (h : Slack f β s t) :
    ∀ᶠ c in 𝓝[>] (1 : Speed), ∀ n, Slack f β (s.climb c (n+1)) (t.climb c n) := by
  obtain ⟨l, b, a, _⟩ := h.bound
  have : ∀ᶠ c : Speed in 𝓝 (1 : Speed), s * Real.exp (-l.a * β.val.val) * (c:ℝ) < (t:ℝ) :=
    (continuous_const.mul continuous_subtype_val).continuousAt.eventually
      (gt_mem_nhds (by simpa using a))
  filter_upwards [this.filter_mono nhdsWithin_le_nhds] with c hc n
  refine ⟨h.source, h.target, _, b, ?_, fun e => (β.property.ne e).elim⟩
  rw [Speed.val_climb, Speed.val_climb, mul_right_comm, pow_succ', ← mul_assoc]
  exact mul_lt_mul_of_pos_right hc (pow_pos c.pos _)

namespace Detection

variable {S : ShortComplex (LCat C r)} {P : S ⟶ S}

/-- Detection hypotheses on the five blocks. -/
structure Setup (P : S ⟶ S) (β : Slow) (s t u : Speed) : Prop where
  f : Slack S.f β s t
  g : Slack S.g β t u
  τ₁ : Slack P.τ₁ β s s
  τ₂ : Slack P.τ₂ β t t
  τ₃ : Slack P.τ₃ β u u

private theorem Setup.climb (h : Setup P β s t u) (c : Speed) (n : ℕ) :
    Setup P β (s.climb c n) (t.climb c n) (u.climb c n) :=
  ⟨h.f.climb c n, h.g.climb c n, h.τ₁.climb c n, h.τ₂.climb c n, h.τ₃.climb c n⟩

variable [HasTower C] [Linear ℝ C]

/-- Realization at chosen speeds. -/
structure Stage (P : S ⟶ S) (β : Slow) (s t u : Speed) where
  f : {a // Operates S.f (geo β s) (geo β t) a}
  g : {a // Operates S.g (geo β t) (geo β u) a}
  τ₁ : {a // Operates P.τ₁ (geo β s) (geo β s) a}
  τ₂ : {a // Operates P.τ₂ (geo β t) (geo β t) a}
  τ₃ : {a // Operates P.τ₃ (geo β u) (geo β u) a}

variable [CostLinear ℝ C] [TowerCost C]

def Setup.stage (h : Setup P β s t u) : Stage P β s t u :=
  ⟨⟨_, h.f.operates⟩, ⟨_, h.g.operates⟩, ⟨_, h.τ₁.operates⟩,
    ⟨_, h.τ₂.operates⟩, ⟨_, h.τ₃.operates⟩⟩

namespace Stage

variable (x : Stage P β s t u) {v w z : Speed} (y : Stage P β v w z)

@[instance_reducible] def row : ShortComplex (LSeries C r) :=
  .mk _ _ ((x.f.2.comp x.g.2).unique_of_eq .zero S.zero)

def action : x.row ⟶ x.row :=
  ShortComplex.homMk _ _ _
    ((x.τ₁.2.comp x.f.2).unique_of_eq (x.f.2.comp x.τ₂.2) P.comm₁₂)
    ((x.τ₂.2.comp x.g.2).unique_of_eq (x.g.2.comp x.τ₃.2) P.comm₂₃)

variable (i : s ≤ v) (j : t ≤ w) (k : u ≤ z)

private def step : x.row ⟶ y.row :=
  ShortComplex.homMk _ _ _
    (x.f.2.square y.f.2 (.rise _ _ i) (.rise _ _ j))
    (x.g.2.square y.g.2 (.rise _ _ j) (.rise _ _ k))

private theorem lower (l₁ : Slack P.τ₁ β v s)
    (l₂ : Slack P.τ₂ β w t) (l₃ : Slack P.τ₃ β z u) :
    ∃ a, x.step y i j k ≫ a = x.action ∧ a ≫ x.step y i j k = y.action :=
  ⟨ShortComplex.homMk _ _ _
    ((l₁.operates.comp x.f.2).unique_of_eq (y.f.2.comp l₂.operates) P.comm₁₂)
    ((l₂.operates.comp x.g.2).unique_of_eq (y.g.2.comp l₃.operates) P.comm₂₃),
   ShortComplex.hom_ext _ _
    ((l₁.operates.pre (.rise _ _ i)).unique x.τ₁.2)
    ((l₂.operates.pre (.rise _ _ j)).unique x.τ₂.2)
    ((l₃.operates.pre (.rise _ _ k)).unique x.τ₃.2),
   ShortComplex.hom_ext _ _
    ((l₁.operates.post (.rise _ _ i)).unique y.τ₁.2)
    ((l₂.operates.post (.rise _ _ j)).unique y.τ₂.2)
    ((l₃.operates.post (.rise _ _ k)).unique y.τ₃.2)⟩

end Stage

variable {D : Type*} [Category* D] {F : LSeries C r ⥤ D}

/-- Realization on the union. -/
structure Fields (P : S ⟶ S) (β : Slow) (F : LSeries C r ⥤ D) where
  one : Nursery β F S.X₁
  two : Nursery β F S.X₂
  three : Nursery β F S.X₃
  f : {a // Pools one two S.f a}
  g : {a // Pools two three S.g a}
  τ₁ : {a // Pools one one P.τ₁ a}
  τ₂ : {a // Pools two two P.τ₂ a}
  τ₃ : {a // Pools three three P.τ₃ a}

variable (P β F) in
/-- Use `harvest`. -/
@[instance_reducible] def fields [HasColimitsOfShape Speed D] : Fields P β F :=
  ⟨.standard .., .standard .., .standard .., ⟨_, harvest_pools ..⟩, ⟨_, harvest_pools ..⟩,
    ⟨_, harvest_pools ..⟩, ⟨_, harvest_pools ..⟩, ⟨_, harvest_pools ..⟩⟩

variable (x : Stage P β s t u) (Y : Fields P β F) [Abelian D] [F.Additive]

@[instance_reducible] def Fields.row : ShortComplex D :=
  .mk _ _ ((Y.f.2.comp Y.g.2).unique_of_eq .zero S.zero)

def Fields.action : Y.row ⟶ Y.row :=
  ShortComplex.homMk _ _ _
    ((Y.τ₁.2.comp Y.f.2).unique_of_eq (Y.f.2.comp Y.τ₂.2) P.comm₁₂)
    ((Y.τ₂.2.comp Y.g.2).unique_of_eq (Y.g.2.comp Y.τ₃.2) P.comm₂₃)

open ShortComplex

def leg : F.mapShortComplex.obj x.row ⟶ Y.row :=
  homMk _ _ _ (Y.f.2.square x.f.2) (Y.g.2.square x.g.2)

theorem leg_comm :
    leg x Y ≫ Y.action = F.mapShortComplex.map x.action ≫ leg x Y :=
  hom_ext _ _
    (Y.τ₁.2.square x.τ₁.2)
    (Y.τ₂.2.square x.τ₂.2)
    (Y.τ₃.2.square x.τ₃.2)

def Stage.onH (F : LSeries C r ⥤ D) [F.Additive] :=
  homologyMap (F.mapShortComplex.map x.action)

def Fields.onH := homologyMap Y.action

theorem square : homologyMap (leg x Y) ≫ Y.onH = x.onH F ≫ homologyMap (leg x Y) := by
  rw [Fields.onH, Stage.onH, ← homologyMap_comp, leg_comm, homologyMap_comp]

/-- Map of images. -/
def compare : image (x.onH F) ⟶ image Y.onH :=
  image.map (Arrow.homMk' _ _ (square x Y))

theorem compare_ι : compare x Y ≫ image.ι _ = image.ι _ ≫ homologyMap (leg x Y) :=
  image.map_ι (Arrow.homMk' _ _ (square x Y))

/-! ### Geometric sequence of stages -/

section
variable {c : Speed}
  (a : ∀ n, Stage P β (s.climb c n) (t.climb c n) (u.climb c n))
  (hc : 1 < c)

@[instance_reducible] private def diagram : ℕ ⥤ ShortComplex (LSeries C r) where
  obj n := (a n).row
  map {m n} e := (a m).step (a n)
    (s.climb_mono hc (leOfHom e))
    (t.climb_mono hc (leOfHom e))
    (u.climb_mono hc (leOfHom e))
  map_id m := hom_ext _ _
    (Room.refl S.X₁ (geo β (s.climb c m))).jump_self
    (Room.refl S.X₂ (geo β (t.climb c m))).jump_self
    (Room.refl S.X₃ (geo β (u.climb c m))).jump_self
  map_comp e d := hom_ext _ _
    (Room.jump_comp (.rise S.X₁ β (s.climb_mono hc (leOfHom e)))
      (.rise _ _ (s.climb_mono hc (leOfHom d)))).symm
    (Room.jump_comp (.rise S.X₂ β (t.climb_mono hc (leOfHom e)))
      (.rise _ _ (t.climb_mono hc (leOfHom d)))).symm
    (Room.jump_comp (.rise S.X₃ β (u.climb_mono hc (leOfHom e)))
      (.rise _ _ (u.climb_mono hc (leOfHom d)))).symm

private def cocone : Cocone (diagram a hc ⋙ F.mapShortComplex) where
  pt := Y.row
  ι := {
    app n := leg (a n) Y
    naturality m _ e := Eq.trans (hom_ext _ (leg (a m) Y)
      (Y.one.rise (s.climb_mono hc (leOfHom e)))
      (Y.two.rise (t.climb_mono hc (leOfHom e)))
      (Y.three.rise (u.climb_mono hc (leOfHom e))))
      (Category.comp_id (leg (a m) Y)).symm
  }

omit [Abelian D] [F.Additive] in
private def total (N : Nursery β F X) : Cocone (Nursery.system β X ⋙ F) :=
  ⟨N.pool, ⟨N.leg, fun _ _ e => (N.rise (leOfHom e)).trans (Category.comp_id _).symm⟩⟩

omit [Abelian D] [F.Additive] in
private def colimitSchedule (N : Nursery β F X) (v : Speed) :
    IsColimit ((total N).whisker (v.schedule hc)) :=
  (CategoryTheory.Functor.Final.isColimitWhiskerEquiv (v.schedule hc) _).symm
    { desc := fun k => N.desc k.ι.app (fun e => k.w (homOfLE e))
      fac := fun _ _ => N.leg_desc ..
      uniq := fun _ _ hm => N.hom_ext (fun i => (hm i).trans (N.leg_desc ..).symm) }

private def isColimit : IsColimit (cocone Y a hc) :=
  ShortComplex.isColimitOfIsColimitπ _
    (colimitSchedule hc Y.one s)
    (colimitSchedule hc Y.two t)
    (colimitSchedule hc Y.three u)

end

private theorem map_lower {A : Type*} [Category* A] {B : Type*} [Category* B]
    (G : A ⥤ B) {M N : A} {i : M ⟶ N} {p q}
    (h : ∃ σ, i ≫ σ = p ∧ σ ≫ i = q) :
    ∃ τ, G.map i ≫ τ = G.map p ∧ τ ≫ G.map i = G.map q :=
  let ⟨σ, h, h'⟩ := h
  ⟨G.map σ, by rw [← G.map_comp, h], by rw [← G.map_comp, h']⟩

variable [HasColimitsOfShape ℕ D] [HasExactColimitsOfShape ℕ D]

theorem detect (h : Setup P β s t u) (hq : Y.onH ≫ Y.onH = Y.onH) :
    Detected (compare x Y) := by
  obtain ⟨c, hc, l₁, l₂, l₃⟩ := (eventually_mem_nhdsWithin.and
    (h.τ₁.lower.and (h.τ₂.lower.and h.τ₃.lower))).exists
  change 1 < c at hc
  let a (n : ℕ) : Stage P β (s.climb c n) (t.climb c n) (u.climb c n) :=
    match n with
    | 0 => x
    | n+1 => (h.climb c (n+1)).stage
  refine Detected.of_steps (A := (diagram a hc ⋙ F.mapShortComplex) ⋙ homologyFunctor D)
    (fun n => (a n).onH F)
    (isColimitOfPreserves (homologyFunctor D) (isColimit Y a hc))
    (fun n => (square (a n) Y).symm)
    (fun n => ?_) hq (compare_ι x Y)
  exact map_lower (F.mapShortComplex ⋙ homologyFunctor D)
    ((a n).lower (a (n+1))
      (s.climb_mono hc (Nat.le_succ n))
      (t.climb_mono hc (Nat.le_succ n))
      (u.climb_mono hc (Nat.le_succ n))
      (l₁ n) (l₂ n) (l₃ n))

end Detection
end BSD.Depth.Lv

end OAI.NumberTheory.BirchSwinnertonDyer
