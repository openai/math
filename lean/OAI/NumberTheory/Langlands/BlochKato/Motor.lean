module

public import OAI.NumberTheory.Langlands.BlochKato.Meter
public import OAI.NumberTheory.Langlands.BlochKato.Descent.Dial
public import OAI.NumberTheory.Langlands.BlochKato.Section.DescentSweep

/-!
# Sweeping external heat dials
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato

namespace Descent.Dial

variable {E : Type} [CompleteLattice E] (d : Dial E)

def cuts := Section.thresholds d.f

lemma sep : Section.Distinguishes d.cuts := Section.distinguishes_thresholds d.inj

end Descent.Dial

open Section Fam Scope Descent _root_.Filter _root_.Topology

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
variable {B : Surface G} {F : Fam B.D}

namespace Cart

variable [Scene F] [Gates F] (C : Cart F)

def Gloss (g : F.Glint) (x y : Score2 C.Ext) (z : g.R.Room) : Prop :=
  g.R.J (C.hom.mapScore2 x) z + g.R.J (C.hom.mapScore2 y) z = 0

namespace Meter

variable {C} (A : C.Meter) (g : F.Glint) (d : Dial C.Ext)

abbrev wheels : Framer F d.ι := C.ext.framer d.frame A.std

def turn : g.R.Room → g.R.Room := (A.wheels d).sweep g d.cuts

def spin : F.Model → F.Model := (A.wheels d).batch d.cuts
private lemma binaryCell {E : Type} [Lattice E] [BoundedOrder E] {x y : E}
    (h : IsCompl x y) :
    ∃ (f : CellFrame E Bool) (s : Set Bool), f s = x ∧ f sᶜ = y := by
  classical
  let f (s : Set Bool) := (if true ∈ s then x else ⊥) ⊔ (if false ∈ s then y else ⊥)
  have p : x ⊔ y = ⊤ := h.sup_eq_top
  have q : x ⊓ y = ⊥ := h.inf_eq_bot
  have fs s t : f (s ∪ t) = f s ⊔ f t := by
    by_cases a : true ∈ s <;> by_cases b : true ∈ t <;>
      by_cases c : false ∈ s <;> by_cases d : false ∈ t <;>
      simp [f,a,b,c,d,p, h.symm.sup_eq_top]
  have fi s t : f (s ∩ t) = f s ⊓ f t := by
    by_cases a : true ∈ s <;> by_cases b : true ∈ t <;>
      by_cases c : false ∈ s <;> by_cases d : false ∈ t <;>
      simp [f,a,b,c,d,p,q,h.symm.inf_eq_bot]
  have ft : f Set.univ = ⊤ := by simp [f,p]
  have fb : f ∅ = ⊥ := by simp [f]
  refine ⟨⟨⟨⟨⟨f,fs⟩,fi⟩,ft,fb⟩⟩,{true},?_⟩
  change f _ = _ ∧ f _ = _
  simp [f]

lemma splits_spin (m) : (A.wheels d).Splits (A.spin d m) :=
  (A.wheels d).splits_batch d.sep m

variable [F.Sound] [AxisAPI] [BasicAPI] [OrdinaryAPI] [RoomAPI] [SunAPI]
omit [SunAPI] in
lemma turn_pt {m} (h : Near g.d F.free m) :
    A.turn g d (g.R.pt m) = g.R.pt (A.spin d m) :=
  (A.wheels d).sweep_pt g _ h

omit [SunAPI] in
lemma turn_lip : LipschitzWith 1 (A.turn g d) := (A.wheels d).sweep_lip g d.cuts

lemma turn_gloss (z) : C.Gloss g d.up d.down (A.turn g d z) := by
  refine (A.wheels d).sweep_split g _ _ ?_ d.sep z
  intro t
  simp only [RankHom.toScore_mapScore2, RankHom.ge_mapScore, RankHom.gt_mapScore,
    d.ge_up,d.gt_down]
  exact ⟨d.north t,rfl,rfl⟩

lemma turn_J (z) :
    g.R.J (C.hom.mapScore2 d.up) (A.turn g d z) = g.R.J (C.hom.mapScore2 d.up) z := by
  refine (A.wheels d).sweep_J g _ _ ?_ z
  intro s hs t
  obtain ⟨i,rfl⟩ := mem_thresholds.mp hs
  rw [RankHom.toScore_mapScore2, RankHom.ge_mapScore, d.ge_up]
  refine ⟨d.north t,rfl,?_⟩
  rcases le_total t (d.f i) with p|p
  · exact .inl fun _ k => p.trans k
  · exact .inr fun _ k => p.trans k

include A

variable {x y : Score2 C.Ext}

lemma shadow_still (o : ConeOpposite x y) {z} (p : C.Gloss g x y z) (t) :
    g.R.shadow (C.hom.mapScore2 x) (C.hom.mapScore2 y) z t = 0 := by
  refine g.valid.no_shadow ?_ p t
  intro u s
  obtain ⟨f,q,a,b⟩ := binaryCell (Dial.isCompl o s)
  simp only [shadow, RankHom.toScore_mapScore2, RankHom.ge_mapScore, RankHom.gt_mapScore,
    ← a, ← b]
  exact (C.ext.framer f A.std).defect_nonneg g q u

lemma turn_fixed (o : ConeOpposite x y) (h : d.Trims x y) {z} (p : C.Gloss g x y z) :
    A.turn g d z = z := by
  apply (A.wheels d).sweep_fixed
  intro s hs
  obtain ⟨i,rfl⟩ := mem_thresholds.mp hs
  let t := d.f i
  change rk z - g.R.J (Score2.ind (C.hom (d.frame (d.north t)))) z -
    g.R.J (Score2.ind (C.hom (d.frame (d.north t)ᶜ))) z = 0
  rw [← d.ge_up, ← d.gt_down]
  rcases h t with ⟨a,b⟩ | ⟨a,b⟩ | ⟨r,a,b⟩
  · simp [a,b,g.valid.J_top,g.valid.J_bot]
  · simp [a,b,g.valid.J_top,g.valid.J_bot]
  · rw [a,b]
    simpa [shadow] using A.shadow_still g o p r

end Meter
end Cart
end OAI.NumberTheory.Langlands.BlochKato
