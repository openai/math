module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Delta.Scene
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Delta.Platform.Pass

/-!
# The pins

Blanks (coin blanks): integral dressed projectives for scenes.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Delta

open _root_.CategoryTheory CategoryTheory P2 P3.Stars P4 SharedCat

variable {s : Setting}

/-- Stripe (scalar) or coefficient at a vertex with a log cutoff. -/
inductive Motif
  | stripe
  | lead (i : ℝ) (c : ℝ)

def Motif.Fits (J : Finset ℝ) : Motif → Prop
  | .stripe => True
  | .lead i _ => i ∈ J

lemma Motif.Fits.mono {I J : Finset ℝ} {q : Motif} (h : q.Fits I) (l : I ⊆ J) :
    q.Fits J := by
  cases q with
  | stripe => exact True.intro
  | lead => exact l h

@[instance_reducible] def Setting.word (s : Setting) : Motif → Wrd ℝ
  | .stripe => 1
  | .lead i c => s.ink i c

abbrev monochrome (w : Window) : Spoke := fun _ => w

@[instance_reducible] def Setting.stroke (s : Setting) : SpanCut → Cut (TT ℝ)
  | .pin i t => s.pin i t
  | .edge i j w =>
    LegTwist.edgeCut i j ⟨(monochrome w).seam,(monochrome w).seam_nonneg⟩

abbrev Scene.cell (X : Scene s) (q : Motif) : TCell :=
  ⟨s.word q,X.cuts.map s.stroke,s.nominal⟩

/-- A pin presented in integral coordinates. -/
structure Blank (X : Scene s) (q : Motif) where
  fits : q.Fits X.face
  dress : Dress s.C
  valid : dress.Valid
  support : dress.support = X.face
  cell : dress.cell = X.cell q

namespace Setting

variable (s : Setting)

abbrev Raw := Log.Raw s.R.A
abbrev cash : s.Raw ⥤ s.A := Wallet.add _

abbrev ring (I : Finset ℝ) := s.C.inBlock I

abbrev ringQ (I : Finset ℝ) : Subring s.R.AQ := s.R.paletteAQ.live (s.B.model.spread I)

/-- Support in test block. -/
def Over (I : Finset ℝ) {A B : s.Raw} (f : A ⟶ B) : Prop := f.over (s.ring I)

def QOver (I : Finset ℝ) {A B : s.A} (f : A ⟶ B) : Prop := f.hom.over (s.ringQ I)

def HasLift (I : Finset ℝ) {A B : s.Raw} (f : A ⟶ B) : Prop :=
  ∃ g : B ⟶ A, s.Over I g ∧ g ≫ f = 𝟙 _

def UnitOver (I : Finset ℝ) {A B : s.Raw} (f : A ⟶ B) : Prop :=
  IsIso f ∧ s.HasLift I f

variable {s} {I J : Finset ℝ} {A B C : s.Raw} {D E F : s.A}

lemma Over.q {f : A ⟶ B} (h : s.Over I f) : s.QOver I (s.cash.map f) := h

lemma Over.mono {f : A ⟶ B} (h : s.Over I f) (l : I ⊆ J) : s.Over J f :=
  fun i j => s.C.inBlock_mono l (h i j)

lemma Over.zero : s.Over I (0 : A ⟶ B) := Log.Proj.Hom.over.zero
lemma Over.add {f g : A ⟶ B} (hf : s.Over I f) (hg : s.Over I g) : s.Over I (f+g) :=
  Log.Proj.Hom.over.add hf hg
lemma Over.neg {f : A ⟶ B} (hf : s.Over I f) : s.Over I (-f) :=
  Log.Proj.Hom.over.neg hf
lemma Over.sub {f g : A ⟶ B} (hf : s.Over I f) (hg : s.Over I g) : s.Over I (f-g) := by
  rw [sub_eq_add_neg]
  exact hf.add hg.neg
lemma Over.sum {T : Type*} {l : Finset T} {f : T → (A ⟶ B)} (h : ∀ i ∈ l, s.Over I (f i)) :
    s.Over I (∑ i ∈ l, f i) := Finset.sum_induction _ _ (fun _ _ => Over.add) Over.zero h

lemma Over.comp {f : A ⟶ B} {g : B ⟶ C} (h : s.Over I f) (j : s.Over I g) :
    s.Over I (f ≫ g) :=
  Log.Proj.Hom.over.comp h j

lemma QOver.zero : s.QOver I (0 : D ⟶ E) := Log.Proj.Hom.over.zero
lemma QOver.add {f g : D ⟶ E} (hf : s.QOver I f) (hg : s.QOver I g) : s.QOver I (f+g) :=
  Log.Proj.Hom.over.add hf hg
lemma QOver.neg {f : D ⟶ E} (hf : s.QOver I f) : s.QOver I (-f) :=
  Log.Proj.Hom.over.neg hf
lemma QOver.sub {f g : D ⟶ E} (hf : s.QOver I f) (hg : s.QOver I g) : s.QOver I (f-g) := by
  rw [sub_eq_add_neg]
  exact hf.add hg.neg
lemma QOver.sum {T : Type*} {l : Finset T} {f : T → (D ⟶ E)} (h : ∀ i ∈ l, s.QOver I (f i)) :
    s.QOver I (∑ i ∈ l, f i) := Finset.sum_induction _ _ (fun _ _ => QOver.add) QOver.zero h

lemma QOver.comp {f : D ⟶ E} {g : E ⟶ F} (h : s.QOver I f) (j : s.QOver I g) :
    s.QOver I (f ≫ g) :=
  Log.Proj.Hom.over.comp h j

lemma QOver.mono {f : D ⟶ E} (h : s.QOver I f) (l : I ⊆ J) : s.QOver J f :=
  fun i j => s.R.paletteAQ.live.mono (s.B.model.spread_mono l) (h i j)

lemma Over.support {f : A ⟶ B} (h : s.Over I f) (l : (I : Set ℝ) ⊆ s.k.axes) :
    f.over (SWallet.ring s.B) :=
  fun i j => s.C.inBlock_mono l (h i j)

lemma QOver.support {f : D ⟶ E} (h : s.QOver I f) (l : (I : Set ℝ) ⊆ s.k.axes) :
    f.hom.over (SWallet.ringQ s.B) :=
  fun i j => s.R.paletteAQ.live.mono (s.B.model.spread_mono l) (h i j)

lemma HasLift.split {f : A ⟶ B} (h : s.HasLift I f) : IsSplitEpi f :=
  let ⟨g,_,u⟩ := h
  ⟨⟨g,u⟩⟩

lemma UnitOver.inv {f : A ⟶ B} (h : s.UnitOver I f) [IsIso f] :
    s.Over I (CategoryTheory.inv f) := by
  obtain ⟨g,v,e⟩ := h.2
  rwa [← IsIso.eq_inv_of_inv_hom_id e]

end Setting

namespace Blank

variable {X Y : Scene s} {q q' : Motif} (A : Blank X q) (B : Blank Y q)

abbrev raw : s.Raw := A.dress.raw
abbrev obj := s.cash.obj A.raw

lemma over : A.raw.over (s.ring X.face) := by
  simpa only [A.support] using A.valid.over

lemma id_over : s.Over X.face (𝟙 A.raw) := A.over.id
lemma id_qOver : s.QOver X.face (𝟙 A.obj) := A.id_over.q

abbrev res : A.raw ⟶ B.raw := A.dress.res B.dress
abbrev restrict : A.obj ⟶ B.obj := s.cash.map (A.res B)

lemma mem {i c} (B : Blank X (.lead i c)) : i ∈ X.face := B.fits

/-- Please use this cast for definitional equality of presentations. -/
@[instance_reducible] def as (e : q = q') : Blank X q' where
  fits := e ▸ A.fits
  dress := A.dress
  valid := A.valid
  support := A.support
  cell := by rw [A.cell,e]

end Blank

namespace Platform

variable (P : Platform s)

@[instance_reducible] def word : Motif → P.Word
  | .stripe => 1
  | .lead i c => P.ink i c

abbrev edge (i j : ℝ) (w : Window) : Cut P.W.T :=
  LegTwist.edgeCut (P.a i) (P.a j)
    ⟨Ctrl.const _ (monochrome w).seam,fun _ => (monochrome w).seam_nonneg⟩

@[instance_reducible] def stroke : SpanCut → Cut P.W.T
  | .pin i t => P.pin i t
  | .edge i j w => P.edge i j w

/-- Reverse to put the root pin first on a venue. -/
abbrev cuts (X : Scene s) := X.cuts.reverse.map P.stroke

lemma pin_cuts {X : Scene s} {i t} (p : X.Pin i t) : P.pin i t ∈ P.cuts X :=
  List.mem_map.mpr ⟨_,List.mem_reverse.mpr p,rfl⟩

lemma edge_cuts {X : Scene s} {i j w} (p : X.Edge i j w) : P.edge i j w ∈ P.cuts X :=
  List.mem_map.mpr ⟨_,List.mem_reverse.mpr p,rfl⟩

end Platform

namespace Scene

/-- Ordinary restriction by incidence, an arrow from X to Y. -/
structure Inc (X Y : Scene s) : Prop where
  sub : X.face ⊆ Y.face
  restr {P : Platform s} : P.Has Y.face → P.Restr (P.cuts X) (P.cuts Y)

end Scene

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Delta
