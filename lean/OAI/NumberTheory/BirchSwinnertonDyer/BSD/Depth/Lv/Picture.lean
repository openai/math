module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Depth.Focus
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Depth.Lv.Fix
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Depth.Growth

/-! # Fixed realizations on the plane -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory BSD.P3 Vol Germ Paired

namespace BSD.Depth.Lv

variable {C : Type*} [Category* C] [Preadditive C] [CostCat C]
  {X Y : EntCat C} {f : X ⟶ Y} {p q : ℝ → ℝ} {ρ : Power}
  {Q : Pair (EntCat C) ℤ} {s : ℤ → Speed}

structure Strict (f : X ⟶ Y) (ρ : Power) (u v : Speed) : Prop where
  source : X.toShape.Nonneg
  target : Y.toShape.Nonneg
  bound : ∃ l, EBound l f.mat ∧ Fits ρ u v l

/-- Strict schedule on the plane. -/
def Plan (Q : Pair (EntCat C) ℤ) (ρ : Power) (s : ℤ → Speed) : Prop :=
  ∀ t i, Strict ((Q.blocks - Blocks.basic _).get t i) ρ (s i) (s (t.dst i))

lemma Plan.nonneg (h : Plan Q ρ s) (i) : (Q.R i).toShape.Nonneg :=
  (h .p i).source

lemma Plan.disk (h : Plan Q ρ s) (r : ℝ) :
    Scheduled (Q.map (onDiskCat _ r)) ρ s := by
  intro t i
  obtain ⟨x,y,_,h,k⟩ := h t i
  erw [Pair.map_blocks,← Blocks.map_basic (onDiskCat _ r) Q.R,← Blocks.map_sub,Blocks.map_get]
  exact ⟨x,y,_,DWt.toLocal h r,k⟩

variable [HasTower C] [Linear ℝ C]

abbrev radius (X : EntCat C) (p : ℝ → ℝ) (x : X.ι) := p (X.d x)

/-- Realization on the plane. -/
def Shows (f : X ⟶ Y) (p q : ℝ → ℝ) (a : stage X ⟶ stage Y) : Prop :=
  Emits f.mat (radius X p) (radius Y q) a.series

lemma shows_of_disks
    (h : ∀ r, ∃ a, Operates ((onDiskCat _ r).map f) p q a) : ∃ a, Shows f p q a := by
  obtain ⟨a,k⟩ := h 0
  refine ⟨⟨_,IsLocal.isEntire_iff.mpr ?_⟩, k⟩
  intro r _
  obtain ⟨b,k'⟩ := h r
  change IsLocal r a.series
  erw [k.emits.unique k'.emits]
  exact b.2

/-- Fixed realization of a pair on the plane. -/
structure Picture (Q : Pair (EntCat C) ℤ) (ρ : Power) (s : ℤ → Speed) where
  blocks : Blocks (fun i => stage (Q.R i))
  shows (t : Tag) (i : ℤ) :
    Shows (Q.blocks.get t i) (geo ρ (s i)) (geo ρ (s (t.dst i))) (blocks.get t i)

def Picture.disk (x : Picture Q ρ s) (r : ℝ) : Fixed (Q.map (onDiskCat _ r)) ρ s where
  blocks := x.blocks.map (onDisk _ r)
  operates t i := by
    erw [Pair.map_blocks,Blocks.map_get,Blocks.map_get]
    exact x.shows t i

variable [TowerCost C]

lemma Picture.isDiff (x : Picture Q ρ s) : IsDiff x.blocks := by
  have : (onDisk C 0).Faithful := ⟨fun h => Entire.ext (congrArg LSeries.Hom.series h)⟩
  exact (isDiff_map_iff (F := onDisk _ 0)).mp (x.disk 0).isDiff

@[instance_reducible] def Picture.pair (x : Picture Q ρ s) : Pair (Entire C) ℤ where
  R i := stage (Q.R i)
  blocks := x.blocks
  isDiff := x.isDiff

section
variable [CostLinear ℝ C]

lemma Plan.picture (h : Plan Q ρ s) : Nonempty (Picture Q ρ s) := by
  have H (t : Tag) (i : ℤ) :
      ∃ a, Shows (Q.blocks.get t i) (geo ρ (s i)) (geo ρ (s (t.dst i))) a :=
    shows_of_disks fun r => by
      have e := (h.disk r).fixed.operates t i
      erw [Pair.map_blocks,Blocks.map_get] at e
      exact ⟨_,e⟩
  choose a ha using H
  exact ⟨Blocks.of a, fun t i => by rw [Blocks.of_apply]; exact ha t i⟩

lemma shows_jump (hx : X.toShape.Nonneg) (β : Slow) (u v : Speed) :
    ∃ a, Shows (𝟙 X) (geo β u) (geo linear v) a :=
  shows_of_disks fun _ => by
    rw [CategoryTheory.Functor.map_id]
    exact ⟨_,(Room.exp hx β u v).operates⟩

end

variable [Linear ℂ C] [CostLinear ℂ C] {D : Disk}

omit [HasTower C] [Linear ℝ C] [TowerCost C] in
lemma Strict.focus {u v} (h : Strict f ρ u v) (g : Hol D) :
    Slack ((g.coneCat _).map f) ρ u v :=
  let ⟨_,k,h'⟩ := h.bound
  ⟨h.source, h.target, _, k.focus g, h'⟩

omit [HasTower C] [Linear ℝ C] [TowerCost C] in
lemma Plan.focus (h : Plan Q ρ s) (g : Hol D) :
    Scheduled (Q.map (g.coneCat _)) ρ s := by
  intro t i
  erw [Pair.map_blocks,← Blocks.map_basic (g.coneCat _) Q.R,
    ← Blocks.map_sub,Blocks.map_get]
  exact (h t i).focus g

lemma Shows.focus {a : stage X ⟶ stage Y} (h : Shows f p q a) (g : Hol D) :
    Operates ((g.coneCat _).map f) p q ((g.cone _).map a) :=
  Emits.focus h a.isEntire g

@[instance_reducible] def Picture.focus (x : Picture Q ρ s) (g : Hol D) :
    Fixed (Q.map (g.coneCat _)) ρ s where
  blocks := x.blocks.map (g.cone _)
  operates t i := by
    erw [Pair.map_blocks,Blocks.map_get,Blocks.map_get]
    exact (x.shows t i).focus g

end BSD.Depth.Lv

end OAI.NumberTheory.BirchSwinnertonDyer
