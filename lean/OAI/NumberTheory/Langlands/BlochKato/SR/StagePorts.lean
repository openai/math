module

public import OAI.NumberTheory.Langlands.BlochKato.SR.Ash
public import OAI.NumberTheory.Langlands.BlochKato.SR.GroveWindow

/-!
# Bed, deck and ports

Construct balconies in both orientations. To keep the port
order fixed we commute the two bed racks in passing to
the mirror; the duet surpluses still compare by tack-on
of empty racks and naturality.

-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.BlochKato.SR

open _root_.Filter
open scoped Topology

open Cal

section

variable {κ : Type} {E : κ → Type} {G : Grove E}
    {a b c : Rack E} {ι : Type} [Fintype ι] [DecidableEq ι]

lemma Torch.Lit.surplus_plain {U : Torch G b} (h : U.Lit)
    (j : Join a b c) (x t) {u v} (hu : 0 < u) (hv : 0 < v) :
    (G.d c).surplus u v (U.act j x t) =
      (G.d (a.sum b)).surplus u v (U.act (.plain ..) x t) := by
  have q : j.Square (.nil _) (.nil _) j :=
    ⟨fun _ => rfl,fun _ => rfl,fun i => nomatch i⟩
  rw [←h.base.surplus_ins (.nil c) _ 1 hu hv,
    ←h.base.surplus_ins ((Join.nil a).exchange j) _ 1 hu hv,
    h.ins q,h.ins ((Join.nil a).square_exchange j).symm]

lemma Balcony.mirror_comm {T : Torch G a} {U : Torch G b}
    {p : Ports ι G.ground} {q : Ports ι G.flip.ground}
    {j : Join a b c} (A : Balcony T U j p) (B : Balcony U.flip T.flip (.plain ..) q) :
    p.Mirror q where
  horiz x _ s ht := (A.H x s ht).trans (B.V x s ht).symm
  vert x _ r ht := (A.V x r ht).trans (B.H x r ht).symm
  both := by
    intro x u v s r hu hv
    rw [A.S _ _ _ hu hv,B.S _ _ _ hv hu,A.ok.swap,mul_comm u,
      duet,A.ok.left.surplus_plain j.swap _ _ hu hv]
    congr 1
    exact ((G.d _).surplus_swap v u _).symm

lemma Glass.switch {f : Windowpane G a} (h : Glass G f) (o : Bool) :
    Glass (G.orient o) f := by
  cases o; exact h
  exact ⟨h.base.flip,h.metric,
    fun i x _ ht => by cases i; exact h.mono true x ht; exact h.mono false x ht,
    fun i x _ ht => by cases i; exact h.limit true x ht; exact h.limit false x ht⟩
end

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K]
  {n m : ℕ} {B : Movie K n m} {S : Roll K}
  {T : Screen B S}

namespace Screen
variable (T : Screen B S) (o : Bool)

abbrev pit := (T.bedPart o).sum (T.bedPart (!o))

abbrev table := (T.pit o).sum (T.pit o)

abbrev lrJoin := Join.plain (T.bedPart o) (T.bedPart (!o))

abbrev lrSeats : Seats (Entries n) (T.lrJoin o) := ⟨.refl _,.refl _⟩
end Screen

namespace Sky
variable (Y : Sky T) (o : Bool)

abbrev hor : Torch (Y.G o) (T.bedPart o) :=
  ⟨false,(Y.star o 0).tip⟩

abbrev ver : Torch (Y.G o) (T.bedPart (!o)) :=
  ⟨true,(Y.star (!o) 0).tip⟩

/-- Duet patch, in ordered ports. -/
abbrev pan : Briar Y.g (T.pit o) :=
  duo (Y.star o 0) (Y.star (!o) 0) (T.lrJoin o)

abbrev tray : Briar Y.g (T.table o) :=
  (Y.pan o).tack (.plain _ (T.pit o))

abbrev swatch {f} (w : Y.stage.FaceSpot f) : (Y.roof o w).TraceOf (T.table o) :=
  (Y.roof o w).extra _ (Y.pattern o w (T.lrJoin o))

/-- Table window in precision coordinates. -/
abbrev pane := (Y.tray o).window

namespace Ignited
variable [Hearing] [Compression] {Y} (h : Y.Ignited)
include h

lemma pan_pair : (Y.star o 0).Pair (Y.star (!o) 0) :=
  h.pair _ (h.levels _) (h.levels _)

lemma pan : Y.Scorched o (Y.pan o) (fun _ w => Y.pattern o w (T.lrJoin o)) :=
  h.duo_scorched (h.levels _) (h.levels _) _

lemma tray : Y.Scorched o (Y.tray o) (fun _ => Y.swatch o) :=
  (h.pan o).tack _

lemma couple : Couple (Y.hor o) (Y.ver o) := by
  have e : Couple (Y.hor false) (Y.ver false) := ⟨h.pan_pair _,rfl,rfl⟩
  cases o
  · exact e
  · exact e.flip

def showcase : WindowPair (Y.hor o) (Y.ver o) (T.lrJoin o) :=
  let k := (h.pan_pair o).window _ (h.pan o).patch (h.tray o).patch
  { small := k.small
    large := k.large
    glass := k.glass.switch o
    small_axis := k.small_axis
    prod := k.prod }

omit [Hearing] [Compression] in
lemma cap : (Y.G o).Capped (bound n m) := by
  cases o
  · exact h.crown.capped
  · exact h.crown.capped.flip

def ports : Y.Ports :=
  (h.showcase o).ports (T.lrSeats o) (h.couple o) ((h.cap o).reserve _)

def balcony :
    Balcony (Y.hor o) (Y.ver o) (T.lrJoin o) (h.ports o) :=
  (h.showcase o).balcony _ _ _

lemma ins (x Q) : (h.ports o).ins x Q = Y.pane o x Q := by
  change Y.pane o x (Q.reindex (T.lrSeats o).full) = _
  have e : (T.lrSeats o).full = .refl _ := by
    ext ((i|i)|(i|i)) <;> rfl
  rw [e]; rfl

lemma mirror : (h.ports false).Mirror (h.ports true) :=
  (h.balcony false).mirror_comm (h.balcony true)

lemma warmth : (h.ports false).Warming √(mass n m) :=
  (h.balcony false).warming h.hot le_rfl

private lemma bed_line (x) : Y.Line o ((Y.star o 0).act (T.bedJoin o) x) where
  iso := Isometry.of_dist_eq fun s t => by
    rw [Real.dist_eq]
    refine (sq_eq_sq₀ dist_nonneg (abs_nonneg _)).mp ?_
    rw [(h.levels 0 o).metric,dist_self,sq_abs]; ring
  chill := ⟨x,(h.levels 0 o).chills _ _⟩
  axis t u _ ha := by
    have g := h.glows (T.bedJoin o) (h.levels _) ha x
    rw [←g.gain u t]
    have k := (h.flare o (T.bedJoin o).right ha).tends
    exact (k _).sub (k _)

def ride : Y.Ride (h.ports false) where
  hop x s := duet (Y.star false 0) (Y.star (!false) 0) (T.lrJoin false) x s s
  metric _ _ _ _ := by rw [(h.pan_pair false).duet_metric]; exact le_of_eq (by ring)
  H _ _ _ ht := ((h.balcony false).H _ _ ht).trans ((h.couple false).h_duet _ _ _ _ ht).symm
  V _ _ _ ht := ((h.balcony false).V _ _ ht).trans ((h.couple false).v_duet _ _ _ _ ht).symm
  line x s o := by
    cases o
    · rw [(h.pan_pair false).swap]
      exact ⟨_,h.bed_line false _,rfl⟩
    · exact ⟨_,h.bed_line true _,rfl⟩

/-- Stage deck at any rack. -/
abbrev stage (a : T.R) :
    Y.Stage o ((Y.G o).deck a ((h.cap o).reserve _)) :=
  ⟨a,_,rfl⟩

/-- Stage for ports. -/
abbrev platform : Y.Stage o (h.ports o).D :=
  h.stage o (T.table o)

/-- A pane on a strip with arbitrary added markers. -/
abbrev railPane {a b} (j : Join (T.bedPart o) a b)
    : StripPane (Y.hor o) j :=
  let k := h.solo_scorched o (h.levels 0)
  let w := k.patch.strip j (k.tack _).patch
  {window := w.window, glass := w.glass.switch o, axis := w.axis}

end Ignited
end Sky
end OAI.NumberTheory.Langlands.BlochKato.SR
