module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Pool.Layout.HdrPair
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Pack.Stitch
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Log.VP.VPWaist

/-!
# Pair test implies horizontal identification

See `Pass.plot` for the main result. Also `Pass.read_real`, a row criterion
in the archimedean fiber.

-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Pool.Layout
open _root_.CategoryTheory CategoryTheory Log Pack

variable {C : Context} {I : Type} {b : Budget I} {q : Layout C b}
  {V : Primary} {X Y : q.Slot} {j : q.Cue V X Y}

private theorem exists_streams (e : q.PairIso V X Y) :
    ∃ u : q.PackIso V X Y, ∀ i,
      Streams (q.pool i).patchS.rational ((q.pool i).patchD V).rational
        (fun n => (e.hom.raw (i,n)).matrix) (q.knot u i) := by
  have side := (armedRational C).side _ _ q.disjoint
  have ready := (armedRational C).readyLeft _ _ q.disjoint
  have s := (alignS C).rational.atPools q.pool q.light
  have d := (alignD C V).rational.atPools q.pool q.light
  have l := (s.fits side.source_le).whiskerLeft side Y
  have r := (d.fits side.source_le).whiskerLeft side X
  let u : (VP.tensor q.cross).obj Y s.glob.vp ≅ q.tens V X :=
    ready.mapIso q.light.ordinary l r e
  let t : (VP.tensor q.cross).obj Y s.glob.vp ≅ q.wide Y :=
    VP.waist q.cross (fun _ => Knot.simple_unit.push _) Y rfl
  let g : q.PackIso V X Y := u.symm ≪≫ t
  have E : t.hom ≫ g.inv = u.hom :=
    Iso.hom_inv_id_assoc t u.hom
  refine ⟨g,fun i => ?_⟩
  have hd := (ready.has_map q.light.ordinary l r e.hom i).encodes
  have EQ := congrArg (fun f => (VP.Hom.raw f i).matrix) E
  exact hd.congr (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) EQ.symm

namespace Pass

variable {e : q.PairIso V X Y} (h : q.Pass V X Y j e)
include h

theorem over (i) : (j i).Over (q.spur i) := ⟨X.over i,Y.over i,h.row i⟩

private theorem reads_of_streams (u : q.PackIso V X Y) (i)
    (hs : Streams (q.pool i).patchS.rational ((q.pool i).patchD V).rational
        (fun n => (e.hom.raw (i,n)).matrix) (q.knot u i)) :
    (q.pool i).Reads (j i) (q.knot u i) where
  tight := q.knot_tight u i
  read p v :=
    (hs.push (C.R.af p)).read ((armedFinite C p).sep _)
      ((C.R.paletteFPlus p).live.crossUnion (q.disjoint i))
      ((armedFinite C p).away _ _ (q.disjoint i)) (simple_unit_finite C p)
      ((X.over i).toFinitePlus p) ((Y.over i).toFinitePlus p)
      (((alignS C).finite p).over _) (h.row i p v)
      (((q.pool i).has_jetD V p).row v) (((q.pool i).jetD_over V p).row v)
      (fun n => h.square i n p v)

theorem plot : q.HdrPlot V X Y j := by
  obtain ⟨u,s⟩ := exists_streams e
  exact q.plot_of_reads u (fun i => h.reads_of_streams u i (s i)) h.over

theorem streams (i) :
    Streams (q.pool i).patchS.rational ((q.pool i).patchD V).rational
        (fun n => (e.hom.raw (i,n)).matrix) ((q.pool i).hdr (j i)) := by
  obtain ⟨u,s⟩ := exists_streams e
  rw [(h.reads_of_streams u i (s i)).hdr_eq (q.disjoint i) (X.over i)]
  exact s i

/-- Archimedean row transport. For a fixed index i, bead trial rows g
packing to a pool row G. A row f in native coordinates is given by G
if it passes the square test jointly with g. -/
theorem read_real (i)
    {g : ∀ n : ℕ, (((q.pool i).trial n).D V).real ⟶ ((q.pool i).trial n).S.real}
    {G : ((q.pool i).D V).real ⟶ (Raw.unit C.R.A).real}
    (hg : ((q.pool i).patchD V).real.Has (q.pool i).patchS.real g G)
    (hG : G.over (C.R.paletteReal.live (q.pool i).supp))
    {f : (Y.raw i).toReal ⟶ (X.raw i).toReal}
    (hf : f.over (C.R.paletteReal.live (q.spur i)))
    (sq : ∀ n, mkron (X.raw i).toReal.proj (g n).matrix *
        ((e.hom.raw (i,n)).matrix.map C.R.W.archAQ) =
      mkron f.matrix ((q.pool i).trial n).S.real.proj) :
    (((q.pool i).hdr (j i)).push C.R.W.archAQ).map (Knot.waist _ _) (𝟙 _) G = f :=
  ((h.streams i).push C.R.W.archAQ).read ((armedReal C).sep _)
    (C.R.paletteReal.live.crossUnion (q.disjoint i)) ((armedReal C).away _ _ (q.disjoint i))
    ((Knot.simple_unit.push _).push _)
    (fun _ _ => C.R.mem_aqSupport.mp (X.over i ..)) (fun _ _ => C.R.mem_aqSupport.mp (Y.over i ..))
    ((alignS C).real.over _) hf hg hG sq

end Pass
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Pool.Layout
