module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Artin.Helpers
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Sheaf.Sub
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Sheaf.Const

/-!
# Sheaves with locally constant cohomology

Preparations for effacing cohomology.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Artin

open Filter _root_.Topology Topology DG Function

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]

abbrev hh (A : Sheaf X) (x : X) := (A.stalk x).H

/-- Family of stalk-cohomology classes locally induced by a cycle. -/
def GoodH (A : Sheaf X) (x : X) (w : ∀ y, hh A y) : Prop :=
  ∃ s, A.Good x s ∧ ∀ᶠ y in 𝓝 x, ∃ c, (A.stalk y).cl (s y) c = w y

variable {A B : Sheaf X} {x : X} {w : ∀ y, hh A y}

namespace GoodH

lemma op (h : GoodH A x w) : ∀ᶠ y in 𝓝 x, GoodH A y w := by
  obtain ⟨s,hs,h⟩ := h
  exact (hs.eventually.and h.eventually_nhds).mono fun _ p => ⟨s,p⟩

lemma through (x : X) (m : hh A x) : ∃ w, GoodH A x w ∧ w x = m := by
  classical
  obtain ⟨a,c,rfl⟩ := (A.stalk x).exists_cl m
  obtain ⟨s,hs,rfl⟩ := A.realize a
  exact ⟨fun y => if h : _ then (A.stalk y).cl (s y) h else 0,
    ⟨s,hs,(hs.cycle c).mono fun _ h => ⟨h,(_root_.dite_eq_left h).symm⟩⟩,_root_.dite_eq_left c⟩

lemma eq {w' : ∀ y, hh A y} (h : GoodH A x w) (h' : GoodH A x w') (e : w x = w' x) :
    ∀ᶠ y in 𝓝 x, w y = w' y := by
  obtain ⟨s,hs,h⟩ := h
  obtain ⟨t,ht,h'⟩ := h'
  obtain ⟨c,ec⟩ := h.self_of_nhds
  obtain ⟨c',ec'⟩ := h'.self_of_nhds
  rw [← ec,← ec',cl_eq] at e
  obtain ⟨a,ha⟩ := e
  obtain ⟨r,hr,rfl⟩ := A.realize a
  filter_upwards [h,h',hr.d.eq (hs.sub ht) ha] with y Hy Hy' H
  obtain ⟨_,e⟩ := Hy
  obtain ⟨_,e'⟩ := Hy'
  rw [← e,← e']
  exact (cl_eq ..).mpr ⟨r y,H⟩

lemma map (h : GoodH A x w) (f : A.Hom B) :
    GoodH B x (fun y => (f y).H (w y)) := by
  obtain ⟨s,hs,h⟩ := h
  refine ⟨_,f.good hs,h.mono fun y hy => ?_⟩
  obtain ⟨c,e⟩ := hy
  dsimp only
  rw [← e]
  exact ⟨_,(Hom.H_cl ..).symm⟩

lemma pull (p : CMap Y X) (y : Y) (h : GoodH A (p y) w) :
    GoodH (A.pull p) y (fun z => w (p z)) := by
  obtain ⟨s,hs,h⟩ := h
  exact ⟨_,(A.toPull p).good hs,(p.tendsto y).eventually h⟩

end GoodH
/-- Finite local system of cohomologies. -/
def Habitable (A : Sheaf X) : Prop := FlatFamily (hh A) (GoodH A)

lemma Habitable.of (hf : ∀ x, Finite (hh A x))
    (h : ∀ x, ∃ (U : Set X) (D : DG) (m : ∀ y ∈ U, (hh A y).Hom D),
      x ∈ U ∧ IsOpen U ∧ (∀ y hy, Bijective (m y hy)) ∧
      ∀ d : D, ∃ w, ∀ y (hy : y ∈ U), GoodH A y w ∧ m y hy (w y) = d) :
    Habitable A := by
  classical
  refine ⟨hf,fun _ => isOpen_iff_mem_nhds.mpr fun _ => GoodH.op,GoodH.through,fun x => ?_⟩
  obtain ⟨U,D,m,hx,hu,b,g⟩ := h x
  refine ⟨U,D,fun y => if hy : y ∈ U then m y hy else 0,hx,hu,
    fun y hy => by simpa [hy] using b y hy,?_⟩
  intro y hy s hs
  obtain ⟨w,hw⟩ := g (m y hy (s y))
  filter_upwards [hu.eventually_mem hy,(hw _ hy).1.eq hs ((b _ hy).1 (hw _ hy).2)] with z hz e
  simpa [hz,hy,e] using (hw z hz).2

/-- Constant cohomology classified by `D` through degree d and vanishing above.
Used in induction on d. -/
def PeakH (A : Sheaf X) (D : DG) (d : ℤ) : Prop :=
  ∃ m : ∀ x, (hh A x).Hom D,
    (∀ x, Peak d (m x)) ∧ ∀ x w, GoodH A x w → ∀ᶠ y in 𝓝 x, m y (w y) = m x (w x)

variable {D : DG} {d : ℤ}

private lemma PeakH.of_pull (p : CMap Y X) (m : ∀ y, (hh A (p y)).Hom D)
    (peak : ∀ y, Peak d (m y))
    (lc : ∀ y w, GoodH A (p y) w →
      ∀ᶠ z in 𝓝 y, m z (w (p z)) = m y (w (p y))) :
    PeakH (A.pull p) D d := by
  refine ⟨m,peak,?_⟩
  intro y s hs
  obtain ⟨w,hw,e⟩ := GoodH.through (A := A) (p y) (s y)
  filter_upwards [lc y w hw,(hw.pull p y).eq hs e] with z hz ez
  change w (p z) = s z at ez
  change m z (s z) = m y (s y)
  exact ((congrArg _ ez).symm.trans hz).trans (congrArg _ e)

lemma PeakH.pull (h : PeakH A D d) (p : CMap Y X) : PeakH (A.pull p) D d := by
  obtain ⟨m,h,g⟩ := h
  exact .of_pull p (fun y => m (p y)) (fun _ => h _) fun y _ hw =>
    (p.tendsto y).eventually (g _ _ hw)

lemma Habitable.trivial (h : Habitable A) (x : X) :
    ∃ (Y : Type) (_ : TopologicalSpace Y) (p : CMap Y X) (D : DG) (d : ℤ),
      IsFiniteCover p ∧ x ∈ Set.range p ∧ Finite D ∧ PeakH (A.pull p) D d := by
  obtain ⟨Y,_,p,m,hp,hx,b,g⟩ := FlatFamily.trivialize h x
  have := FlatFamily.fin h x
  obtain ⟨_,d,_,l⟩ := finite_bounds (hh A x)
  exact ⟨Y,_,⟨p,hp.continuous⟩,_,d,hp,hx,this,
    .of_pull _ m (fun y => Peak.of_bijective l (b y)) g⟩

lemma PeakH.acyclic (h : PeakH A D d) {i} (g : D.GE i) (hi : d < i) :
    A.Acyclic := by
  obtain ⟨_,h,_⟩ := h
  exact fun x => (h x).acyclic g hi

private lemma tau_through (a : ((A.stalk x).tau d).dg) :
    ∃ s, A.Good x s ∧ s x = a ∧ ∀ᶠ y in 𝓝 x, s y ∈ (A.stalk y).tau d := by
  induction a using DG.induction with
  | add a b ha hb =>
    obtain ⟨_,hs,es,h⟩ := ha
    obtain ⟨_,ht,et,k⟩ := hb
    exact ⟨_,hs.add ht,congrArg₂ _ es et,h.mp (k.mono fun _ u v => Sub.add_mem _ v u)⟩
  | deg i a da =>
    rcases a with ⟨a,ha⟩
    have di : (A.stalk x).Deg i a := Sub.dg_deg.mp da
    obtain ⟨s,hs,ds,rfl⟩ := A.realize_deg di
    refine ⟨s,hs,rfl,?_⟩
    rcases lt_trichotomy i d with h|rfl|h
    · exact .of_forall fun y => (ds y).mem_tau_lt h
    · exact (hs.cycle (di.cycle_of_tau ha)).mono fun y => (ds y).mem_tau le_rfl
    · exact (hs.eq_zero (di.eq_zero_of_tau ha h)).mono fun _ e => e.symm ▸ Sub.zero_mem _

@[instance_reducible] private def trunc (A : Sheaf X) (d : ℤ) : A.Sub where
  at_ x := (A.stalk x).tau d
  stable' {x s} hs hx := by
    obtain ⟨_,ht,e,h⟩ := tau_through ⟨s x,hx⟩
    filter_upwards [h,ht.eq hs e] with _ a b
    rwa [← b]

abbrev UnitSheaf (X : Type) [TopologicalSpace X] (M : Type) [AddCommGroup M] (d : ℤ) :=
  Sheaf.const X (single M d) ⟨_,(single_single M d).ge⟩

private lemma phi_good (m : ∀ x, (hh A x).Hom D)
    (g : ∀ x w, GoodH A x w → ∀ᶠ y in 𝓝 x, m y (w y) = m x (w x))
    {s} (hs : (trunc A d).sheaf.Good x s) :
    (UnitSheaf X (D.slice d) d).Good x (fun y => peakMap d (m y) (s y)) := by
  apply Sheaf.const_good _ |>.mpr
  have h := ((trunc A d).sheaf_good.mp hs).part d
  have c (y) : (A.stalk y).Cycle ((A.stalk y).part d (s y)) := cycle_part_of_tau (s y).property
  filter_upwards [g x (fun y => (A.stalk y).cl _ (c y)) ⟨_,h,.of_forall fun y => ⟨c y,rfl⟩⟩]
    with y e
  exact Subtype.ext (((peakMap_apply _ (m y) (s y)).trans e).trans
    (peakMap_apply _ (m x) (s x)).symm)

lemma PeakH.step (h : PeakH A D d) :
    ∃ (B : Sheaf X) (u : B.Hom A) (p : B.Hom (UnitSheaf X (D.slice d) d)),
      (∀ x, (u x).QI) ∧ p.Surjective ∧ PeakH p.ker.sheaf D (d-1) := by
  obtain ⟨m,h,g⟩ := h
  let p : (trunc A d).sheaf.Hom (UnitSheaf X (D.slice d) d) :=
    ⟨fun x => peakMap d (m x), phi_good m g⟩
  let v := (trunc A d).ι.comp p.ker.ι
  exact ⟨_,(trunc A d).ι,p,
    fun x => qi_tau_ι.mpr (h x).le, fun x => (h x).surj,
    fun x => (m x).comp (v x).H, fun x => (h x).step,
    fun _ _ hw => g _ _ (hw.map v)⟩

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Artin
