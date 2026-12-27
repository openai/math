module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Mirror.Panel
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Cable.Signal.Accessor
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Cable.Signal.Ports
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.Weight

/-!
# Coordinate comparisons

Construct the panels for Cable's positive side. This uses its realization
at archimedean weight zero; compare to the direct archimedean realization
of the Laurent model in the static archive.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Cable

open CategoryTheory Log BSD.Bound Depth P3.Vol Mirror

variable {P : Probe} [P.Saturated] {W : Ban ℝ P}
variable {V : Type} {R : Type*} [Ring R]

namespace Badge

variable (ρ : R →+* End W) {X Y : Raw R} (x : Badge X) (y : Badge Y)

def incl (i : x.target.shape) : W ⟶ (Ban.evalRaw ρ).obj X :=
  Ban.evalIncl ρ x.target i ≫ (Ban.evalRaw ρ).map x.decode

def proj (i : x.target.shape) : (Ban.evalRaw ρ).obj X ⟶ W :=
  (Ban.evalRaw ρ).map x.encode ≫ Ban.evalProj ρ x.target i

lemma total : ∑ i, x.proj ρ i ≫ x.incl ρ i = 𝟙 _ := by
  have h : ∑ i, Ban.evalProj ρ x.target i ≫ Ban.evalIncl ρ x.target i = 𝟙 _ :=
    (Ban.rawFrame ρ x.target).total
  simp only [proj, incl, Category.assoc]
  rw [← Preadditive.comp_sum]
  simp_rw [← Category.assoc (Ban.evalProj _ _ _)]
  rw [← Preadditive.sum_comp, h, Category.id_comp, ← Functor.map_comp, roundtrip,
    CategoryTheory.Functor.map_id]

lemma block_map (f : X ⟶ Y) (k j) :
    block ρ x y f k j = x.incl ρ j ≫ (Ban.evalRaw ρ).map f ≫ y.proj ρ k := by
  rw [block_apply, ← Ban.evalIncl_map_proj, incl, proj]
  simp only [Functor.map_comp, Category.assoc]

end Badge

namespace Signal

section

variable (s : Signal V R W) {I : Type} {u : I → ℝ} {X Y : I → Raw R}

abbrev expand := Ban.evalRaw s.ρ.f

lemma expand_weight (hx : (Raw.tameSys s.L).GoodObj u X) (hy : (Raw.tameSys s.L).GoodObj u Y)
    {f} (hf : (Raw.tameSys s.L).GoodMap u (X := X) (Y := Y) f) :
    Weight u (fun _ => 0) (fun i => s.expand.map (f i)) := by
  have g := s.ρ.map_good ((Raw.goodMap_iff hx hy).mp hf)
  exact Ban.scaledWeight_evalRaw g.col g.row g.tame

lemma incl_weight {x : ∀ i, Badge (X i)}
    (h : (Raw.tameSys s.L).GoodObj u X)
    (hx : Badge.Tame (Raw.tameSys s.L) u x) :
    Weight (fun j : Σ i, (x i).target.shape => u j.1) (fun _ => 0)
      (fun j => (x j.1).incl s.ρ.f j.2) := by
  have g := s.ρ.map_good (Raw.goodObj_iff.mp hx.target)
  have a := Ban.scaledWeight_evalIncl (ρ := s.ρ.f) (X := fun i => (x i).target)
    (w := fun _ => 0) g.row g.tame
  exact (a.comp ((s.expand_weight hx.target h hx.decode).reindex Sigma.fst)).of_le
    (fun _ => (zero_add _).le)

lemma proj_weight {x : ∀ i, Badge (X i)}
    (h : (Raw.tameSys s.L).GoodObj u X)
    (hx : Badge.Tame (Raw.tameSys s.L) u x) :
    Weight (fun j : Σ i, (x i).target.shape => u j.1) (fun _ => 0)
      (fun j => (x j.1).proj s.ρ.f j.2) :=
  ((s.expand_weight h hx.target hx.encode).reindex Sigma.fst).of_ocost_le
    (fun _ _ => Ban.ocost_comp_evalProj_le ..)

end

variable [∀ A B : Raw R, TopologicalSpace (A ⟶ B)] [BSD.IsTopCat (Raw R)]
variable {s : Signal V R W} {b : PBase W Unit}

lemma layer_near {d : ℤ} (hd : 0 ≤ d) : |((layer d:ℤ):ℝ) - d| ≤ 1 := by
  exact_mod_cast (show |(layer d:ℤ) - d| ≤ 1 by have := layer_bounds d; rw [abs_le]; omega)

abbrev mural (s : Signal V R W) (A : DSeq (Raw R)) : DSeq (Ban ℝ P) :=
  A.map s.expand.obj

/-- The optic's rectangular blocks have coefficients supported on the PCat base;
in coordinates against the raw-slot projectors. -/
def Etched (s : Signal V R W) (X : DSeq (Raw R)) {A : PCat b}
    (o : Optic A (s.mural X).prop) : Prop :=
  (∀ i (j : X.ι) k n,
    (o.hom.f j i n ≫ Ban.evalProj s.ρ.f (X.obj j) k : End W) ∈ b.S ()) ∧
  ∀ i (j : X.ι) k n,
    (Ban.evalIncl s.ρ.f (X.obj j) k ≫ o.inv.f i j n : End W) ∈ b.S ()

namespace Sturdy

variable {X Y : Unit → DSeq (Raw R)} {x : ∀ i, Rope (X i)} {y : ∀ i, Rope (Y i)}
    (hx : s.Sturdy b x) (hy : s.Sturdy b y)
    (dx : ∀ i, 0 ≤ (X ()).d i) (dy : ∀ i, 0 ≤ (Y ()).d i)

def panel (hx : s.Sturdy b x) (dx : ∀ i, 0 ≤ (X ()).d i) :
    Panel W (hx.port.l ()) (s.mural (X ())) := by
  let u (i) := ell (((X ()).d i) : ℝ)
  have m : Moderate u (fun i => ((X ()).d i:ℝ)) := Poly.refl _
  have a := (hx.id.tame.source.test (fun _ => ()) (.const ..)).get (fun i => i) m
  have t := hx.printed.tame (fun _ => ()) (.const ..) (fun i => i) m
  change Panel W (x ()).list _
  exact {
    index := Sigma.fst
    near j := layer_near (dx j.1)
    put j := ((x ()).badge j.1).incl s.ρ.f j.2
    get j := ((x ()).badge j.1).proj s.ρ.f j.2
    complete := Panel.completeSigma (X := s.mural (X ()))
      (J := fun i => ((x ()).badge i).target.shape) (fun i => ((x ()).badge i).total s.ρ.f)
    wput := s.incl_weight (u := u) (x := (x ()).badge) a t
    wget := s.proj_weight (u := u) (x := (x ()).badge) a t }

lemma panel_carved (f : ∀ i, X i ⟶ Y i)
    (g : hx.port ⟶ hy.port) (h : (s.mural (X ())).prop ⟶ (s.mural (Y ())).prop)
    (gs : g.Static) (gf : g.floor = s.send x y f)
    (hf : h.mat = (f ()).mat.map s.expand) :
    (hx.panel dx).Carved (hy.panel dy) g h := by
  refine Panel.carved _ _ _ _ gs ?_
  rintro ⟨k,r⟩ ⟨j,c⟩
  rw [gf, hf]
  exact Badge.block_map s.ρ.f ((x ()).badge j) ((y ()).badge k) ((f ()).mat k j) r c

lemma panel_id :
    (hx.panel dx).Carved (hx.panel dx) (𝟙 hx.port) (𝟙 _) := by
  exact panel_carved hx hx dx dx (fun i => 𝟙 _) _ _ PCat.static_id rfl
    (Mat.map_id s.expand).symm

def optic := (hx.panel dx).optic (hx.panel_id dx)

lemma optic_reads (f : ∀ i, X i ⟶ Y i)
    (g : hx.port ⟶ hy.port) (h : (s.mural (X ())).prop ⟶ (s.mural (Y ())).prop)
    (gs : g.Static) (gf : g.floor = s.send x y f)
    (hf : h.mat = (f ()).mat.map s.expand) :
    (hx.optic dx).Reads (hy.optic dy) g h :=
  Panel.reads _ _ (hx.panel_carved hy dx dy f g h gs gf hf)

lemma etched : s.Etched (X ()) (hx.optic dx) := by
  have hp := fun i => hx.printed.support () _root_.id (Poly.refl _) (fun _ => i) (.const ..)
  let p := hx.panel dx
  constructor
  · intro i j k n
    cases n with
    | succ n =>
      change (0 ≫ Ban.evalProj s.ρ.f _ k : End W) ∈ _
      rw [Limits.zero_comp]
      exact zero_mem _
    | zero =>
      change (p.matPut j i ≫ Ban.evalProj s.ρ.f _ k : End W) ∈ _
      by_cases h : p.index i = j
      · subst j
        rw [p.put_eq]
        change ((((x ()).badge i.1).incl s.ρ.f i.2) ≫ _ : End W) ∈ _
        erw [Badge.incl, Category.assoc, Ban.evalIncl_map_proj]
        exact (hp i.1).decode () k i.2
      · rw [p.put_ne h, Limits.zero_comp]
        exact zero_mem _
  · intro i j k n
    cases n with
    | succ n =>
      change (Ban.evalIncl s.ρ.f _ k ≫ 0 : End W) ∈ _
      rw [Limits.comp_zero]
      exact zero_mem _
    | zero =>
      change (Ban.evalIncl s.ρ.f _ k ≫ p.matGet i j : End W) ∈ _
      by_cases h : p.index i = j
      · subst j
        rw [p.get_eq]
        change (_ ≫ ((x ()).badge i.1).proj s.ρ.f i.2 : End W) ∈ _
        erw [Badge.proj, Ban.evalIncl_map_proj]
        exact (hp i.1).encode () i.2 k
      · rw [p.get_ne h, Limits.comp_zero]
        exact zero_mem _

end Sturdy

variable [Nontrivial V]

abbrev canvas (s : Signal V R W) (x : Oval V R) := (s.mural (x.film s.D).Y).prop

structure Plaque (b : PBase W Unit) (p : Mechanism.PlusBox s) where
  optic {X : Unit → Oval V R} (hx : s.Good b X) : Optic (p.y hx) (s.canvas (X ()))
  etched {X : Unit → Oval V R} (hx : s.Good b X) :
    s.Etched ((X ()).film s.D).Y (optic hx)
  reads {X Y : Unit → Oval V R} (hx : s.Ready b X) (hy : s.Ready b Y)
    {f : ∀ i, (X i).wide ⟶ (Y i).wide} {a : ℝ} (hf : s.ReadyMap b a f)
    (g : s.canvas (X ()) ⟶ s.canvas (Y ()))
    (hg : g.mat = (s.script X Y f ()).mat.map s.expand) :
    (optic hx.toGood).Reads (optic hy.toGood) (p.mapY hx hy hf) g

def plaque_plus (s : Signal V R W) (b : PBase W Unit) : Plaque b s.plus where
  optic {X} hx := hx.sturdyY.optic ((X ()).film s.D).Y_nonneg
  etched {_} hx := hx.sturdyY.etched _
  reads {X Y} hx hy {f} {_} hf g hg :=
    hx.sturdyY.optic_reads hy.sturdyY
      ((X ()).film s.D).Y_nonneg ((Y ()).film s.D).Y_nonneg
      (s.script X Y f) (s.plus.mapY hx hy hf) g rfl rfl hg

def plaque (s : Signal V R W) (b : PBase W Unit) : Plaque b s.box.plus :=
  s.box_eq.symm ▸ (s.plaque_plus b : Plaque b s.studio.plus)

variable {X Y : Unit → Oval V R}

/-- Comparison on a positive cable port at a singleton index. -/
def Good.optic (hx : s.Good b X) : Optic hx.y (s.canvas (X ())) :=
  (s.plaque b).optic hx

lemma Good.optic_etched (hx : s.Good b X) :
    s.Etched ((X ()).film s.D).Y hx.optic :=
  (s.plaque b).etched hx

lemma Ready.reads (hx : s.Ready b X) (hy : s.Ready b Y)
    {f : ∀ i, (X i).wide ⟶ (Y i).wide} {a : ℝ} (hf : s.ReadyMap b a f)
    (g : s.canvas (X ()) ⟶ s.canvas (Y ()))
    (hg : g.mat = ((X ()).play s.D (Y ()) (f ())).mat.map s.expand) :
    hx.optic.Reads hy.optic (hx.mapY hy hf) g :=
  (s.plaque b).reads hx hy hf g hg

end Signal
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Cable
