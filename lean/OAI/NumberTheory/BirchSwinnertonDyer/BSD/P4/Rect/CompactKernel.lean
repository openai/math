module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Rect.Compact
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Rect.GermFace

/-!
# Kernel of compact-to-pane

Overgetting zero on-pane means each finite-support probe is a Step germ.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Rect
open _root_.CategoryTheory CategoryTheory Limits
open P3.Stars


open SharedCat Category
attribute [local instance_reducible] Tunnel.id
  IP.const PIP.const PIP.ofPro

universe v
variable {p : Cfg} {C D D' : Type*}
  [Category.{v} C] [Category.{v} D] [Category.{v} D']
  [Abelian C] [Abelian D] [Abelian D']
  {X : Raw p C} {Y : Raw p D} {Z : Raw p D'}
  {x : Valid X} {y : Valid Y} {z : Valid Z}

lemma Clear.plate {s : Scene} {I : Slab} {d} (h : Clear d s I.lo) :
    ∃ B : Plate, Gen s B ∧ B.slab s.root = I ∧ B.Above d := by
  choose b hb using fun i ↦ (s.wind i ()).compact.bddBelow
  let B : Plate := ⟨_,s.nonempty,fun i ↦ if i = s.root then I else ⟨d i,I.hi - b i + 1⟩⟩
  have e : B.slab s.root = I := by simp [B]
  refine ⟨B,⟨rfl,e.symm ▸ h.thin,fun i hi ↦ ?_⟩,e,fun i _ ↦ ?_⟩
  · rw [e]
    intro x hx
    simp only [B,hi.2,↓reduceIte]
    exact ⟨h.leaf i hi x hx, by linarith only [hb i hx]⟩
  · by_cases eq : i = s.root
    · rw [eq,e]; exact h.le
    · simp [B,eq]

variable [fl : Flooring p]
namespace Valid
variable (x)


/-- Inclusion. -/
def KR : x.K.diagram ⟶ x.R :=
  x.liftR {
    top := 0
    empty := x.K.empty
    probe := fun s hs a _ ↦ x.K.proj s hs ≫ (x.panel s).inc a
    pass := by
      intro i s t a b p ha hb hs
      rw [assoc, ← x.k_map_inc (homOfLE (show s ≤ t from p.le)) (p.flow ha hb),
        x.K.proj_map_assoc]
    agree := by
      intro i s B g a ha le hi hs
      have e : (0 : x.K.diagram ⟶ x.A).app i = 0 := rfl
      have z : (x.panel s).inc a ≫ x.EvGet s le = 0 :=
        Panel.inc_get (x.panel s) le
      rw [assoc,e,zero_comp,z,comp_zero]
    res := by
      intro i j u s hs a ha
      exact x.K.map_proj_assoc u.le s hs _
  }

@[reassoc] lemma KR_RA (i) : x.KR.app i ≫ x.RA.app i = 0 := by
  rw [KR,x.liftR_RA]
  rfl

@[reassoc] lemma KR_probe (i s hs a ha) :
    x.KR.app i ≫ x.probe s hs a ha = x.K.proj s hs ≫ (x.panel s).inc a := by
  rw [KR,x.liftR_probe]

instance (i) : Mono (x.KR.app i) :=
  ⟨fun _ _ e ↦ x.K.hom_ext (by
    intro s h
    obtain ⟨a,ha⟩ := (eventually_clear p.level s).exists
    rw [← cancel_mono ((x.panel s).inc a), assoc, assoc,
      ← KR_probe x i s h.ge a ha, ← assoc, e, assoc])⟩


lemma lift_probe {i} {W} (f : W ⟶ x.R.obj i) (h : f ≫ x.RA.app i = 0)
    (s : p.Plays) (hs : i ⊆ s.val.face) :
    ∃ g : W ⟶ x.k.obj s, ∀ a ha, g ≫ (x.panel s).inc a = f ≫ x.probe s hs a ha := by
  have point (a) ha :
      ∃ g : W ⟶ x.k.obj s, g ≫ (x.panel s).inc a = f ≫ x.probe s hs a ha := by
    refine ⟨_, (x.panel s).lift_inc _ ((Panel.reduce_zero_iff ..).mpr ?_)⟩
    intro I i'
    change _ ≫ x.EvGet s i' = _
    obtain ⟨B,g,rfl,hi⟩ := (ha.mono i').plate
    rw [assoc,x.probe_get g ha i' hi hs,x.ra_eq,← assoc,h,zero_comp]
  have later {a b} {ha hb} {g : W ⟶ x.k.obj s}
      (ab : a ≤ b) (e : g ≫ (x.panel s).inc a = f ≫ x.probe s hs a ha) :
      g ≫ (x.panel s).inc b = f ≫ x.probe s hs b hb := by
    rw [← x.probe_go (Flow.self s ab).toPassTail ha hb hs, ← assoc, ← e, assoc]
    rw [x.EvGo_self ab, Panel.inc_jump]
  obtain ⟨a,ha⟩ := (eventually_clear p.level s).exists
  obtain ⟨g,e⟩ := point a ha
  refine ⟨g, fun b hb ↦ ?_⟩
  rcases le_total a b with ab | ba
  · exact later ab e
  obtain ⟨g',e'⟩ := point b hb
  rwa [(cancel_mono _).mp (e.trans (later ba e').symm)]


lemma lift_KR {i} {W} (f : W ⟶ x.R.obj i) (h : f ≫ x.RA.app i = 0) :
    ∃ g, g ≫ x.KR.app i = f := by
  obtain rfl | n := i.eq_empty_or_nonempty
  · exact ⟨0,x.R_empty.eq_of_tgt ..⟩
  choose g e using x.lift_probe f h
  obtain ⟨k,r⟩ := x.K.postExists n g (by
    intro s t d hs
    obtain ⟨a,ha⟩ := (eventually_clear p.level s).exists
    obtain ⟨b,hb,pp⟩ :=
      ((eventually_clear p.level t).and (eventually_passTail d.le a)).exists
    rw [← cancel_mono ((x.panel t).inc b), e _ _ b hb, assoc,
      x.k_map_inc d (pp.flow ha hb), ← assoc,e _ hs a ha, assoc,x.probe_go pp])
  refine ⟨k,x.R_ext ?_ fun s hs a ha ↦ ?_⟩
  · rw [h,assoc,KR_RA,comp_zero]
  · rw [assoc,KR_probe,← assoc,r,e s hs a ha]

lemma KR_RA_exact : ExactPair x.KR x.RA :=
  .of_app fun i ↦ .of_isKernel (x.KR_RA i)
    (KernelFork.IsLimit.ofι' _ _ fun _ h ↦ ⟨_,(x.lift_KR _ h).choose_spec⟩)

end Valid

@[reassoc] lemma Between.KMap_KR (f : Between x y) (i) :
    f.KMap.app i ≫ y.KR.app i =
      f.t.pip.map (x.KR.app i) ≫ f.RMap.app i := by
  apply y.R_ext
  · rw [assoc,y.KR_RA,comp_zero,assoc,f.RMap_RA,← Functor.map_comp_assoc,x.KR_RA,
      Functor.map_zero,zero_comp]
  · intro s hs a ha
    rw [assoc,y.KR_probe,f.KMap_proj_assoc,f.kMap_inc,
      assoc (f.t.pip.map (x.KR.app i)),f.RMap_probe,← Functor.map_comp_assoc,
      ← Functor.map_comp_assoc,x.KR_probe]

variable {Y : Raw p C} {y : Valid Y}

abbrev Valid.Rhom (x : Valid X) (y : Valid Y) (f : X ⟶ Y) : x.R ⟶ y.R :=
  (x.hom y f).RMap

@[reassoc] lemma Valid.Khom_KR (x : Valid X) (y : Valid Y) (f : X ⟶ Y) :
    x.Khom y f ≫ y.KR = x.KR ≫ x.Rhom y f := by
  ext i : 2
  exact (x.hom y f).KMap_KR i


/-! ## The singleton probe is monic. -/

namespace Cfg
variable (p) (i : ℝ)

omit fl in
lemma noLeaf (j : ℝ) : ¬ (p.single i).val.Leaf j :=
  fun h ↦ h.2 (Finset.mem_singleton.mp h.1)

lemma clear : Clear p.level (p.single i) (p.level i) :=
  ⟨le_rfl, fun j h ↦ (p.noLeaf i j h).elim,
    fun j h ↦ (p.noLeaf i j h).elim⟩

omit fl in
lemma gen {B} (h : B.face = {i}) : Gen (p.single i) B :=
  ⟨h.symm, fun j l ↦ (p.noLeaf i j l).elim, fun j l ↦ (p.noLeaf i j l).elim⟩

lemma pass {s : p.Plays} {a} (hs : {i} ⊆ s.val.face) (ha : Clear p.level s a) :
    PassTail (p.single i) s (p.level i) a :=
  ⟨⟨hs, fun _ h ↦ ⟨fun j hj ↦ h.1 j (hs hj),
      fun j hj ↦ (p.noLeaf i j hj).elim⟩⟩, fun e ↦ (show p.level (p.single i).val.root ≤ a from by rw [e]; exact ha.le),
    fun ne ↦ ha.leaf _ ⟨hs (Finset.mem_singleton_self i),ne⟩⟩

end Cfg

namespace Valid
variable (x) (i : ℝ)

abbrev probeSingle : x.R.obj {i} ⟶ x.Ev (p.single i) (p.level i) :=
  x.probe (i := {i}) (p.single i) le_rfl _ (p.clear i)


lemma viaSingle {W} {f g : W ⟶ x.R.obj {i}}
    (e : f ≫ x.probeSingle i = g ≫ x.probeSingle i) : f = g := by
  unfold probeSingle at e
  apply x.R_ext
  · have n := Finset.singleton_nonempty i
    refine (x.paneLimit n).hom_ext fun b ↦ ?_
    let B := (p.paneSlab b.unop).plate {i} n
    have gen : Gen (p.single i) B := p.gen i rfl
    have above : B.Above p.level := fun _ _ ↦ le_rfl
    have k := x.probe_get gen (p.clear i) le_rfl above
      (le_refl ({i} : Finset ℝ))
    have := x.sight.skim_single gen rfl
    rw [ra_eq] at k
    change _ ≫ x.cell (i := {i}) B above le_rfl = _ ≫ x.cell (i := {i}) B above le_rfl
    rw [← cancel_mono (PIP.const.map (X.sight.skim gen))]
    simp only [assoc]
    rw [← k,← assoc,e,assoc]
  · intro s hs a ha
    rw [← x.probe_go (i := {i}) (p.pass i hs ha) (p.clear i) ha le_rfl, ← assoc,e,assoc]

instance : Mono (x.probeSingle i) := ⟨fun _ _ ↦ x.viaSingle i⟩

end Valid

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Rect
