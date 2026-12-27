module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Jazz.Track
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.GearChord

/-!
# The arrangement for Gear

Take the Riffs from the given Lyres in the Gear deck; pack as a Combo.
This chooses hooks directly in terms of the corresponding Gear
restriction maps (`tap`), so that the diagonal snake identity will say
exactly what we need for Gear.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Jazz

open _root_.CategoryTheory CategoryTheory Limits BSD.SharedCat Log P3.Vol
open P4.Dawn P4.Snake P4.Maneuver
open Motion Gear

open P3.Stars Epoch

variable {C : Type*} [Category C] [Preadditive C] [Linear ℝ C]
  [CostCat C] [CostLinear ℝ C]
  {W : C}

  {r s t : Region W} {K U V : Finset ℝ}

/-! ## Positive arcs from Lyres -/

section

variable {D : Type*} [Category* D] [Preadditive D]
  {X : Faces K ⥤ D} {Y : CochainComplex D ℤ}

lemma offset_fan_deg (i : Faces K) :
    ((fan K).offset 1).deg i = (simplex K).deg i := by
  simp only [fan, Cell.offset_deg]
  omega

-- The simplex cell is the fan shifted back by one.
abbrev offsetFrame (a : (simplex K).Frame X Y) :
    ((fan K).offset 1).Frame X Y where
  π := a.π
  ι := a.ι
  π_zero h := a.π_zero (by rwa [← offset_fan_deg])
  ι_zero h := a.ι_zero (by rwa [← offset_fan_deg])
  ι_π h := a.ι_π (by rwa [← offset_fan_deg])
  ι_π_ne := a.ι_π_ne
  total := a.total
  matrix n i j h := a.matrix n i j (by rwa [← offset_fan_deg])

end

variable {tune : Tempo}

abbrev riff {m : tune.Tuned K} {st : K ⊆ V}
    {X : Short V ⥤ PCat r.stage} (x : Lyre X m st) :
    Riff r K where
  arc := ⟨x.reel, (sample m st).stars ⋙ X, offsetFrame x.frame⟩
  drv := ⟨x.drv.drive, x.drv.π, x.drv.ι⟩

/-! ## Either endpoint restriction -/

abbrev Pairing (r s t : Region W) :=
  BiAdd (r.pm false).Cat (s.pm false).Cat (t.pm false).Cat

variable {vac : s.Vacuum Motion.Place.cost} {p : Motion.Place → End W}

/-- Unitor frame: extend on the smaller positive block by spectator
vacuum. We will use both orientations of the Kronecker product. -/
structure Padding (h : r.Adds vac t p) (k : Pairing r s t) where
  iso (X : PCat r.stage) :
    k.obj (r.soft X) vac.softD ≅ t.soft (h.extend.obj X)
  read {X Y : PCat r.stage} {f : X ⟶ Y} (hf : Forward f) :
    k.map (r.read hf) (𝟙 _) ≫ (iso Y).hom =
      (iso X).hom ≫ t.read (hf.map h.extend)

attribute [reassoc] Padding.read

namespace Padding

variable (h : r.Adds vac t p)

abbrev left : Padding h h.joint.swap.k.biAdd.flip where
  iso X := (h.leftSoft X).iso
  read hf := h.left_read hf

abbrev right : Padding h h.joint.k.biAdd where
  iso X := (h.unitSoft X).iso
  read hf := h.unit_read hf

variable {h} {k : Pairing r s t} (k' : Padding h k)

/-- Change to the extended coordinates along the entire complex. -/
def clothe (X : Riff r K) :
    stop k X.diagonal.curve vac.softD ≅
      (X.go.map h.extend).cut t.stage.Dcut :=
  HomologicalComplex.Hom.isoOfComponents (fun n => k'.iso (X.term n))
    (fun m n _ => (k'.read (X.go m n)).symm)

lemma padded {X Y : PCat r.stage} {f : X ⟶ Y} (hf : Forward f)
    {Z Z' : (t.pm false).Cat} (a : Z ⟶ t.soft (h.extend.obj X))
    (b : t.soft (h.extend.obj Y) ⟶ Z') :
    (a ≫ (k'.iso X).inv) ≫ k.map (r.read hf) (𝟙 _) ≫ (k'.iso Y).hom ≫ b =
      a ≫ t.read (hf.map h.extend) ≫ b := by
  erw [Category.assoc, k'.read_assoc hf b, Iso.inv_hom_id_assoc]

variable {m : tune.Tuned U} {st : U ⊆ V}
  {X : Short K ⥤ PCat r.stage} {Y : Short V ⥤ PCat t.stage}
  (sub : K ⊆ U) (x : Lyre X (m.sub sub) (Finset.Subset.refl _)) (y : Lyre Y m st)
  {w : Move (short_mono (sub.trans st)) h.extend X Y} (g : w.Flows)

/-- The Hook at diagonal, from the Lyres and a port extending by
spectator vacuum. Its bell at each positive face: unitor then port. -/
abbrev hook :
    Hook sub k (riff x).diagonal vac.softD (riff y).diagonal where
  bell i :=
    let s := starOf (m.sub sub) (Finset.Subset.refl _) i
    k'.iso ((riff x).face i) ≪≫ readIso (w.iso.app s) (g.hom s) (g.inv s)
  pull := y.tap sub x g t.stage.Dcut ≫ (k'.clothe (riff x)).inv
  square n i :=
    let s := starOf (m.sub sub) (Finset.Subset.refl _) i
    (k'.padded (x.forward n i) ((y.tap sub x g t.stage.Dcut).f n) (t.read (g.hom s))).trans
      (y.tap_π sub x g t.stage.Dcut n i)

end Padding

/-! ## Arrangement with an actual Deck -/

variable {e : Epoch} {T : Theme} {q : ℝ → ℝ}

abbrev stage (h : e.Zone T.all) : Backdrop e.R.W.arch where
  region v := e.region (v.axes T)
  joint d := by
    cases d
    · exact T.split_BA.joint (h.mono T.BA_all)
    · exact T.split_AL.joint (h.mono T.AL_all)
    · exact (T.split_L.joint h).swap
    · exact T.split_B.joint h

lemma growL (h : e.Zone T.all) (q : ℝ → ℝ) :
    PureGrow e q T.L T.all (fun i => e.p (T.all \ T.L) (Docking.plate i).dock) :=
  P4.Context.Grows.incl T.L_all h Docking.plate q

lemma growB (h : e.Zone T.all) (q : ℝ → ℝ) :
    PureGrow e q T.B T.all (fun i => e.p (T.all \ T.B) (Docking.plate i).dock) :=
  P4.Context.Grows.incl T.B_all h Docking.plate q

abbrev padL (h : e.Zone T.all) (q : ℝ → ℝ) :=
  Padding.left ((growL h q).adds Motion.Place.cost T.split_L)

abbrev padB (h : e.Zone T.all) (q : ℝ → ℝ) :=
  Padding.right ((growB h q).adds Motion.Place.cost T.split_B)

variable {h : e.Zone T.all} (d : Chord.Deck e T h q) (N : Bass (e.region T.A) T)

/-- Lyres + negative terms, packaged for Dawn. -/
abbrev arrangement : Combo T (stage h) where
  B := riff d.b
  L := riff d.l
  Y := riff d.y
  u := (h.mono T.BA_all).air
  w := (h.mono T.AL_all).air
  r := (padL h q).hook T.L_pos d.l d.y
    (puff_flows e Bgt.orb_plasma Bgt.orb_plasma (growL h q))
  s := (padB h q).hook T.B_pos d.b d.y
    (puff_flows e Bgt.orb_plasma Bgt.orb_plasma (growB h q))
  N := N

/-- Spec for the motion part of the grid criterion. The required
actions on positive faces are epoch pulse; on vacuums, any that
intertwine the vacuum inclusion. Supply a compatible action on each
negative term. -/
def Responsive (f : (arrangement d N).track.factors) : Prop :=
  ∀ (R : Ray e.R.W.arch) (j : e.Covers R.G T.all) u w, R.Inside u → R.Inside w →
    ∃ a, (arrangement d N).Moved f R
      (Sockets.sample (slots e R (j.mono T.B_all) q)
        (sample (T.good.pos.sub T.B_pos) (Finset.Subset.refl _)))
      (Sockets.sample (slots e R (j.mono T.L_all) q)
        (sample (T.good.pos.sub T.L_pos) (Finset.Subset.refl _)))
      u w a

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Jazz
