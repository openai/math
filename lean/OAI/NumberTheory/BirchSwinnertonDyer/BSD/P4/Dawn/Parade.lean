module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Dawn.Pitline
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Maneuver.Split.Crease

/-!
# Grid painting yields a stitch
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits BSD.SharedCat
open Category _root_.HomologicalComplex HomologicalComplex BSD.P4.Maneuver BSD.P4.Snake

namespace BSD.P4.Dawn
open Cell BiAdd
attribute [local instance] Abelian.hasFiniteBiproducts

universe u v k l r s
variable {A B D : Room.{u,v,k,l,r,s}} {I J : Finset ℝ}
  {p : ℤ} {T : Theme}

variable {X : PosSys T.scene A.Ch I} {G : PGrid T.scene D.Ch I T.A}
  {m : Socket Form A B D} {s : Seat A X p} {w : Spoke B T p}
  {g : m.split.GridX X w.Y G}

namespace Paint
variable (c : Paint m s w g)



abbrev uniform (G : PGrid T.scene D.Ch I T.A) (p) := G.swap.reel (horizon T p)

abbrev diag (G : PGrid T.scene D.Ch I T.A) (p) := G.swap.spool (horizon T p) p

variable (m w g) in
abbrev raw (n) (i) :
    m.outer.obj ((A.picture X 0).obj i) (w.ribbon.F (d T-n)) ≅
      D.see.obj ((film G p i).F (d T-n)) :=
  (g.col (apex_in i)).lap g.calmNeg (g.pos.rays i) (horizon T p) (d T-n)

private lemma unsee (i : Faces I) :
    (𝟙 ((A.picture X 0).obj i)) = A.see.map (𝟙 _) := (A.see.map_id _).symm

lemma raw_inc (n) (i) :
    (raw m w g n i).hom ≫ D.see.map ((film G p i).inc (d T-n)) =
      m.outer.map (𝟙 ((A.picture X 0).obj i)) (w.ribbon.inc (d T-n)) ≫
        (m.raw (m.pane g.plus i) .zero).hom := by
  erw [unsee (X := X) i]
  exact (g.col (apex_in i)).lap_inc g.calmNeg (g.pos.rays i)
    (forest_rays i) (horizon T p) (d T-n)

lemma raw_proj (n) (i) :
    (raw m w g n i).hom ≫ D.see.map ((film G p i).proj (d T-n)) =
      m.outer.map (𝟙 _) (w.ribbon.proj (d T-n)) ≫ c.brush n i := by
  by_cases h : Nonempty (Notehead T p n)
  · obtain ⟨a⟩ := h
    erw [unsee (X := X) i]
    have k := c.brush_on a i
    erw [unsee (X := X) i] at k
    exact (g.col (apex_in i)).lap_proj a.dot (c.spot a).flip g.calmNeg (g.pos.rays i)
      (forest_rays i) (c.brush n i) k
  · exact (D.see.map_isZero (blank i h)).eq_of_tgt _ _

variable [∀ i, CochainLower ((A.picture X 0).obj i)]
  [CochainLower (B.view w.Y.tuple 0)]

variable (m w g) in
abbrev cloth : m.F.CellBox (fan I) (A.picture X 0) (B.view w.Y.tuple 0)
    (G.swap.base.wall ⋙ D.see) :=
  m.panes g.plus

def tint (n) (i) :
    Hue (cloth m w g) w.ribbon ((uniform G p).whisker D.O) p i (d T-n) (d T-n) where
  level := (m.reorder _ _).hom ≫ (raw m w g n i).hom
  gr := (m.reorder _ _).hom ≫ c.brush n i
  inc := by
    erw [assoc, raw_inc n i, ← assoc, ← m.naturality, assoc]
    rfl
  proj := by
    erw [assoc, c.raw_proj n i, ← assoc, ← m.naturality, assoc]
  color := c.swatch n i
  cup := (c.traced n i).cup
  pure := (c.stamp n i).thin

/-- Reindex tints by the grade b rather than note n. -/
def ink (i) (b : ℤ) :
    Hue (cloth m w g) w.ribbon ((uniform G p).whisker D.O) p i b b :=
  (show d T - (d T - b) = b by omega) ▸ c.tint (d T - b) i

private lemma reflect {α : ℤ → Type*} (f : ∀ n, α (d T-n))
    (b : ℤ) (n : ℤ) (h : d T-b=n) (k : d T-n=b) :
    ((show d T - (d T - b) = b by omega) ▸ f (d T-b) : α b) = (k ▸ f n) := by
  cases h
  rfl

lemma ink_tint (n) (i) : c.ink i (d T-n) = c.tint n i :=
  reflect (α := fun b => Hue _ _ _ _ _ b b) (fun r => c.tint r i) _ n (by omega) rfl

def dip (i) (b j : ℤ) (h : j=b) :
    Hue (cloth m w g) w.ribbon ((uniform G p).whisker D.O) p i b j := by
  subst j
  exact c.ink i b

end Paint

namespace Stripe
variable {K : Finset ℝ}
  {F : BiAdd A.H B.H D.H}
  {P : Faces K ⥤ A.View} {Q : B.View} {R : Faces K ⥤ D.Ch}
  [∀ i, CochainLower (P.obj i)] [CochainLower Q]
  (e : F.CellBox (fan K) P Q (R ⋙ D.see)) (U : Tail Q) (V : Tail R) (p : ℤ)

abbrev shift :=
  V.diagonal (fun i => (fan K).deg i+p)
    (fun f => add_le_add_left (fan_deg_mono (leOfHom f)) _)

variable (fin : V.Finite) (quiet : (shift V p).Quiet (fan K))
  (u : ∀ i b j, j=b → Hue e U (V.whisker D.O) p i b j)

/-- Offset tints into diagonal hues. -/
def gloss (i) (b z : ℤ) (h : (fan K).deg i + p + b = z) :
    Hue e U ((shift V p).whisker D.O) p i b z :=
  let l := u i b (z - ((fan K).deg i + p)) (by omega)
  { level := l.level
    gr := l.gr
    inc := l.inc
    proj := l.proj
    color := l.color
    cup := l.cup
    pure := l.pure }

def gala : Stitch (O := D.O) (Z := R) e U (shift V p) p where
  hue := gloss e U V p u
  quiet := quiet.whisker _
  finite := (Tail.Finite.diagonal V (fun i => (fan K).deg i+p)
    (fun f => add_le_add_left (fan_deg_mono (leOfHom f)) _) fin).whisker _
  silent := quiet

lemma shade (i) (b z : ℤ) (h : (fan K).deg i + p + b = z) :
    (gala e U V p fin quiet u).shade i b z h =
    (ornament D.O ((V.G (z - ((fan K).deg i + p))).obj i) _).along
      (u i b (z - ((fan K).deg i + p)) (by omega)).color := by rfl

end Stripe
namespace Paint
variable (c : Paint m s w g)
variable [∀ i, CochainLower ((A.picture X 0).obj i)]
  [CochainLower (B.view w.Y.tuple 0)]

abbrev parade := Stripe.gala (A := A) (B := B) (D := D)
  (cloth m w g) w.ribbon (uniform G p) p
  (G.swap.reel_finite _) (G.swap.spool_quiet _ _) c.dip

private lemma dip_credit {n} (a : Notehead T p n) (i) (j) (h : j = d T-n) :
    ((ornament D.O (((uniform G p).G j).obj i) _).along
      (c.dip i (d T-n) j h).color).Fits (c.credit a i) (key m s w n i).hom := by
  subst j
  erw [show c.dip i _ _ rfl = c.tint n i from c.ink_tint n i]
  exact c.paid a i

lemma paid_shade {n} (a : Notehead T p n) (i) (z) (h : (fan I).deg i + p + (d T-n) = z) :
    (c.parade.shade i (d T-n) z h).Fits (c.credit a i) (key m s w n i).hom := by
  rw [parade, Stripe.shade]
  exact c.dip_credit a i (z - ((fan I).deg i + p)) (by omega)

end Paint

/-! ## Applying the parade to produce raw factors -/

lemma calm_wheel (w : Spoke B T p) (h : B.temp.CalmNeg w.Y) :
    CochainLower (B.view w.Y.tuple 0) :=
  B.lower (h.tuple 0)

namespace Paint
variable {V : Bundle T.scene D.Ch}

section Up
variable (j : Merge Form A B D) (x : j.split.GridX X w.Y G)
  (t : Ticket D V (d T)) (c : Paint j.forward s w x)

variable (s w) in
abbrev reelUp (n) :=
  j.cmp.pair ((s.x.lamp A).term n) (w.key n)

/-- Up strictness at a face, conveniently using Tracks. -/
def Filed (f : t.wick.lamp ⟶ j.F.box s.scene w.model) : Prop :=
  ∀ n (a : Notehead T p n) (η : t.y ⟶ j.μ.obj (s.x.curve.X n) (w.back n)),
    Tracks t.light (reelUp s w j n) η (takeη (d T) f n) →
    ∀ i, t.credit.Fits (c.credit a i)
      (D.rep.map (η ≫ j.μ.map (s.x.frame.π n i) (𝟙 _)))

theorem lift_up {N : D.Ch} (fwd : V.obj.obj 0 ⟶ N)
    (back : G.swap.base.tuple.obj.obj 0 ⟶ N) [QuasiIso back] :
    ∃ f : t.wick.lamp ⟶ j.F.box s.scene w.model,
      UpSound (D.see.map fwd) (D.see.map back) t.wick.shine
        (j.F.boxAll.map s.rise.tuple w.ribbon.launch ≫ (j.stamp x.plus.tuple .zero).hom) f ∧
      (UpCut fwd back G.swap.base.beam (G.swap.eddy (horizon T p) p) (d T) →
        c.Filed j x t f) := by
  have := calm_pix x.calmPos
  have := calm_tuple x.calmPos
  have := calm_wheel w x.calmNeg
  have := G.swap.base.beam_qi
  obtain ⟨f, hf, bill⟩ := Stitch.up c.parade t.wick s.rise fwd back
    (aug := G.swap.base.beam) (i := (j.stamp x.plus.tuple .zero).hom)
    (j.through_peel x.plus)
  refine ⟨f,hf,fun cut n a η tr i => ?_⟩
  by_cases h : (fan I).deg i + p = n
  · exact settle t.paid (c.paid_shade a i (d T) (by omega))
      (bill cut n ⟨i,h⟩) (tr.comp (j.cmp.tracks (s.π n ⟨i,h⟩) (.id _)))
  · rw [s.x.frame.π_zero h, map_zero₁, comp_zero, D.rep.map_zero]
    exact Decor.fits_zero ..

end Up

section Down
variable (j : Merge Form B A D) (x : j.split.flip.GridX X w.Y G)
  (t : Ticket D V (d T)) (c : Paint j.rev s w x)

variable (s w) in
abbrev reelDown (n) :=
  j.cmp.pair (w.key n) ((s.x.lamp A).term n)

def Tiled (g : j.F.box w.model s.scene ⟶ t.wick.lamp) : Prop :=
  ∀ n (a : Notehead T p n) (e : j.μ.obj (w.back n) (s.x.curve.X n) ⟶ t.y),
    Tracks (reelDown s w j n) t.light e (takeE (d T) g n) →
    ∀ i, (c.credit a i).Fits t.credit
      (D.rep.map (j.μ.map (𝟙 _) (s.x.frame.ι n i) ≫ e))

theorem lift_down {N : D.Ch} (back : N ⟶ G.base.tuple.obj.obj 0) [QuasiIso back]
    (fwd : N ⟶ V.obj.obj 0) :
    ∃ f : j.F.box w.model s.scene ⟶ t.wick.lamp,
      DownSound (D.see.map back) (D.see.map fwd)
        (j.F.boxAll.map w.ribbon.launch s.rise.tuple ≫
          (j.stamp x.minus.tuple .zero).hom) t.wick.shine f ∧
      (DownCut back fwd G.song (G.swap.eddy (horizon T p) p) (d T) →
        c.Tiled j x t f) := by
  have := calm_pix x.calmPos
  have := calm_tuple x.calmPos
  have := calm_wheel w x.calmNeg
  have := G.song_qi (j.rev.exchange_qi x)
  have : ∀ n, Projective ((j.F.flip.box s.scene w.model).X n) :=
    box_project j.flip s w
  obtain ⟨f, hf, bill⟩ := Stitch.down t.wick (G := j.F) c.parade s.rise back fwd
    (aug := G.song) (i := (j.stamp x.minus.tuple .zero).hom) (j.through_down x)
  refine ⟨f,hf,fun cut n a e tr i => ?_⟩
  by_cases h : (fan I).deg i + p = n
  · exact settle (c.paid_shade a i (d T) (by omega)) t.paid
      (bill cut n ⟨i,h⟩) ((j.cmp.tracks (.id _) (s.ι n ⟨i,h⟩)).comp tr)
  · erw [s.x.frame.ι_zero h, map_zero₂, zero_comp, D.rep.map_zero]
    exact Decor.fits_zero ..

end Down
end Paint
end BSD.P4.Dawn

end OAI.NumberTheory.BirchSwinnertonDyer
