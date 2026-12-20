module
public import OAI.NumberTheory.BSD.RADCOM.C05.Sat.Service
import OAI.NumberTheory.BSD.RADCOM.C05.Sat.UL
import OAI.NumberTheory.BSD.RADCOM.C05.Sat.Cartesian
import OAI.NumberTheory.BSD.RADCOM.C05.Sat.Split

noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.C05.Sat

open OAI.NumberTheory.HeckeWeil.AR Sheet
open scoped Classical

variable {T : Tower} {C : Sheet} {k : Kinds}

open Filter Topology

variable {d : Dial k} {s : Finset ℕ} {W : Grid T C} {V : ℕ → Grid T C}
    [C.Length] [C.Linear KB]

/-- A sequence of thin modifications of a ready grid. -/
structure Mods (d : Dial k) (s : Finset ℕ) (W : Grid T C) (V : ℕ → Grid T C)
    : Prop where
  ready : Ready d s W
  thin (n : ℕ) : Nonempty (Thin d s n W (V n))
  smooth (n : ℕ) : Smooth (dom k s) (V n)

theorem exists_mods [T.Laws] [C.Reg] (d : Dial k) (s : Finset ℕ) (W : Grid T C) :
    ∃ V, Ready d s W → Mods d s W V := by
  by_cases h : Ready d s W
  · choose V t m using h.exists_thin
    exact ⟨V, fun _ => ⟨h, t, m⟩⟩
  · exact ⟨fun _ => W, fun w => (h w).elim⟩

def Mods.data (m : Mods d s W V) (n : ℕ) : Thin d s n W (V n) :=
  Classical.choice (m.thin n)

variable (U : Ultrafilter ℕ) [FreeUl U]

omit [FreeUl U] [C.Linear KB] in
theorem fits_const (W : Grid T C) (D : GridDom) :
    Grid.Fits U (C := fun _ => C) (fun _ => W) D where
  fits_X _ _ := .const ..
  fits_arrow _ := .const ..

theorem Mods.fits (m : Mods d s W V) :
    Grid.Fits U (C := fun _ => C) V (dom k s) := by
  apply Grid.fits_of_typed ((k.coord s).dom_closed true)
    (.of_forall fun n => (m.data n).typedV)
  intro F A hf ha
  rcases Shape.Node.cases hf with hp | hc
  · simp only [fun n => (m.data n).point_X (A := A) hp]
    exact UP.Fits.const ..
  · obtain ⟨b, hb⟩ := m.ready.spin hc ha
    apply UP.Fits.of_tendsto (r := b)
    simp only [fun n => (m.data n).rank hc ha]
    exact hb.mono_left (FreeUl.le_atTop U)

variable [UPTheory] [T.Laws] [C.Ab]

theorem Mods.result (m : Mods d s W V) :
    Result U d s W (Grid.ul U V) := by
  have cl := (k.coord s).dom_closed true
  have u := (m.fits U).ul
  have sm := Smooth.ul (.of_forall m.smooth) cl u
  have lex {F} {r : Trial T} (h : r.Valid (dom k s) F) :
      (r.line (Grid.ul U V) F).Lex :=
    (h.complex cl sm).lex (tendsto_nhds_unique (h.defect_ul cl u)
      ((m.ready.mod_defect m.data m.smooth h).mono_left (FreeUl.le_atTop U)))
  refine ⟨sm.regular cl @lex, cuts @lex, ?_, ?_, ?_⟩
  · intro F A hp ha
    have h := u.rk hp.node ha
    simp only [fun n => (m.data n).point_X (A := A) hp] at h
    exact tendsto_nhds_unique h tendsto_const_nhds
  · intro F A hc ha
    simpa only [fun n => (m.data n).rank hc ha] using u.rk hc.node ha
  · intro hw
    choose b i using fun n => (m.data n).exists_iso_of_regular hw
    exact ⟨_, (fits_const U W (dom k s)).ul.iso u cl (.of_forall i)⟩

variable [C.Ranked] [C.Tensor] [C.Rectangle] [C.ProductLength] [C.Biexact]

theorem produce_contract (d : Dial k) :
    ∃ S, Contract (T := T) (C := C) U d S := by
  choose V m using exists_mods (T := T) (C := C) d
  refine ⟨fun s W => Grid.ul U (V s W), ?_, ?_, ?_⟩
  · intro s W w
    exact (m s W w).result U
  · intro s W Y Z w y z h
    have a := m s W w
    have b := m s Y y
    have c := m s Z z
    exact Left.ul (fun n => (a.data n).left (b.data n) (c.data n) h)
      ((k.coord s).dom_closed true) (a.fits U).ul (b.fits U).ul (c.fits U).ul
  · intro s p W Y dis ready tail split
    have a b (hb : b ⊆ p) := m _ _ (ready b hb)
    choose Z hz e using fun n =>
      exists_split dis (fun b hb => (a b hb).thin n) tail split
    refine ⟨PadGrid.ul U Z, PadGrid.Split.ul (Y := fun _ => Y) (k.apart_coord dis) ?_
      (fun _ _ => fits_const ..) (.of_forall fun _ => tail.split) (.of_forall hz), ?_⟩
    · intro b hb
      rw [← k.coord_union (dis.mono_right hb)]
      simp only [e]
      exact (a b hb).fits U
    · intro b _
      simp only [PadGrid.ul_grid, e]

public theorem saturation : Saturation where
  produce U _ _ d := produce_contract U d

end OAI.NumberTheory.BSD.RADCOM.C05.Sat
