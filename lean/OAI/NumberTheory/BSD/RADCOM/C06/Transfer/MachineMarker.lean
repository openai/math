module
public import OAI.NumberTheory.BSD.RADCOM.C06.Transfer.Machine
public import OAI.NumberTheory.BSD.RADCOM.C04.Wall.Ultra
public import OAI.NumberTheory.BSD.RADCOM.C04.Wall.Map
import OAI.NumberTheory.BSD.RADCOM.C04.Wall.MarkBasic

/-!
# Transport of a marker in a rank ultrapower through the machine

We isolate the precise input needed from the diagonal push.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.C06.Transfer

open Sheet Filter

variable [UPTheory]
  {ι : Type} {W : Coh} [W.Coords] {P : GoodSet} [W.RRegular P]
  {E : Curve} {T : Tower}
  {U : Ultrafilter ι} {s : Finset ℕ} {q : ι → PacketRF W P E}
  {C : Controls E} {a : ι → ℝ} {c : ℝ}

local notation "D" => WallDom.rat s
local notation "R" => W.R P

omit [UPTheory] in
theorem rat_mark_closed (s : Finset ℕ) :
    (WallDom.rat s).MarkClosed (WallDom.rat s).Valid :=
  WallDom.markClosed_rat false (Finset.Subset.refl s)

section
variable (U s q)

abbrev ultraWall : WallRep (ultrapower U (R)) ℤ :=
  WallRep.ultra U (fun i => (q i).toWallRep)

/-- The ultrapower cut. -/
def ultraCut (A : HMat ℕ) (B : Box) (w : ℝ) (v : QRow ℕ)
    (g : E.dyadic) (b : ℝ) : (ultrapower U W.G).Cut :=
  UP.cut U (fun i => (q i).cut A B w v g b)

/-- Suitable marker in the rank ultrapower for a sequence of packets.
Not necessarily componentwise! -/
structure UltraMarkedOn (grades : HMat ℕ → Prop)
    (domain : HMat ℕ → QRow ℕ → Prop) (depth : ℝ → Prop)
    (m : MarkMap T (ultrapower U (R))) : Prop where
  laws : (ultraWall U q).MarkLaws D grades m
  linear : (ultraWall U q).MarkLinear D m
  cover : (ultraWall U q).MarkCover D grades m
  map_cut {A H f v} : (D).Valid A → grades H → f ∈ T.H H →
    PacketRow s v → domain A v → ∀ B w g b, depth b →
    ((ugv W P U (.slot B w)).arr (m H A f)).map (ultraCut U q A B w v g b) ≤
      ultraCut U q (A + H) B w v g b

end

omit [UPTheory] in
theorem Controlled.uLaws (h : Controlled C U s q a c) :
    WallRep.ULaws U (fun i => (q i).toWallRep) D :=
  ⟨.of_eventually (h.basic.mono fun _ hi => hi.wall.laws), WallDom.rat_closed s, h.fits⟩

variable {grades : HMat ℕ → Prop} {domain : HMat ℕ → QRow ℕ → Prop}
  {depth : ℝ → Prop}

def SeesMarks (r : PacketRF W P E) (s₀ : Finset ℕ) (depth : ℝ → Prop) : Prop :=
  ∀ ⦃A A' v⦄, (WallDom.rat s₀).Valid A → (WallDom.rat s₀).Valid A' → PacketRow s₀ v →
    ∀ ⦃f⦄, (f :ₒ r.X A ⟶ r.X A') → ∀ B w g,
      let ok (b : ℝ) := ((W.gv P (.slot B w)).arr f).map (r.cut A B w v g b) ≤
        r.cut A' B w v g b
      (∀ b, depth b → ok b) → ∀ b, ok b

omit [UPTheory] in
theorem SeesMarks.all (r : PacketRF W P E) (s₀) : SeesMarks r s₀ (fun _ => True) :=
  fun _ _ _ _ _ _ _ _ _ _ _ h b => h b trivial

theorem Machine.Laws.send_marker {M : Machine W P U} {pins} (h : M.Laws C pins)
    (hc : Controlled C U s q a c) (gc : (D).MarkClosed grades)
    (detects : SeesMarks (M.run q) s depth)
    {m : MarkMap T (ultrapower U (R))}
    (hm : UltraMarkedOn U s q grades domain depth m) :
    (M.run q).MarkedOn s grades domain (m.map M.F) := by
  have ml := hm.laws.map M.F (WallDom.rat_closed s) gc hc.uLaws.laws.typed
  refine ⟨ml, hm.cover.map M.F, hm.linear.map M.F, ?_⟩
  intro A H f v hA hH hf hv hd B w g
  apply detects hA (gc.valid hA hH) hv (ml.on hA hH hf) B w g
  intro b hb
  have qf := (h.result hc).qualified
  exact h.send (qf hA hv B w g b)
    (qf (gc.valid hA hH) hv B w g b)
    (hm.laws.on hA hH hf) (hm.map_cut hA hH hf hv hd B w g b hb)

omit [UPTheory] in
theorem Controlled.fitsCut (h : Controlled C U s q a c) {A v}
    (hA : (D).Valid A) (hv : PacketRow s v) (B w g b) :
    UP.FitsCut U (fun i => (q i).cut A B w v g b) :=
  ((h.fits hA).ob (fun _ => W.gv P (.slot B w))).cut
    (h.basic.mono fun _ hi => hi.le hA hv B w g b)

theorem ugv_arr_map_le {j : SlotV} {p r : ι → W.G.Cut} {f : ι → (R).Arr}
    (hf : UP.FitsArr U f) (hp : UP.FitsCut U p) (hr : UP.FitsCut U r)
    (h : ∀ᶠ i in U, ((W.gv P j).arr (f i)).map (p i) ≤ r i) :
    ((ugv W P U j).arr (UP.arr U f)).map (UP.cut U p) ≤ UP.cut U r := by
  rw [ugv, UP.map_arr _ hf, ← UP.cut_map (hf.arr (fun _ => W.gv P j)) hp]
  exact UP.cut_mono hr h

theorem Controlled.ultraMarked (h : Controlled C U s q a c)
    (gc : (D).MarkClosed grades) {m : ι → MarkMap T (R)}
    (hm : ∀ᶠ i in U, (q i).MarkedOn s grades domain (m i)) :
    UltraMarkedOn U s q grades domain (fun _ => True) (MarkMap.ultra U m) := by
  have e : WallRep.EMarkLaws U (fun i => (q i).toWallRep) D grades m :=
    .of_eventually (hm.mono fun _ hi => hi.laws)
  have u : WallRep.UAdd U (fun i => (q i).toWallRep) D grades m :=
    ⟨h.uLaws, gc, e.toEMarkAdd⟩
  exact
    { laws := u.markLaws e.markMulAtLimit
      linear := h.uLaws.markLinear (.of_eventually (hm.mono fun _ hi => hi.linear))
      cover := u.markCover (.of_eventually (hm.mono fun _ hi => hi.cover))
      map_cut := by
        intro _ _ _ _ hA hH hf hv hd B w g b _
        exact ugv_arr_map_le (u.fits_mark hA hH hf) (h.fitsCut hA hv B w g b)
          (h.fitsCut (gc.valid hA hH) hv B w g b)
          (hm.mono fun _ hi => hi.map_cut hA hH hf hv hd B w g b) }

/-- The internal limit on marker data. -/
def Machine.mark (M : Machine W P U) (m : ι → MarkMap T (R)) : MarkMap T (R) :=
  (MarkMap.ultra U m).map M.F

theorem Machine.Laws.markedOn {M : Machine W P U} {pins}
    (h : M.Laws C pins) (hc : Controlled C U s q a c)
    (gc : (D).MarkClosed grades) {m : ι → MarkMap T (R)}
    (hm : ∀ᶠ i in U, (q i).MarkedOn s grades domain (m i)) :
    (M.run q).MarkedOn s grades domain (M.mark m) :=
  h.send_marker hc gc (.all ..) (hc.ultraMarked gc hm)

theorem Machine.Laws.marked {M : Machine W P U} {pins}
    (h : M.Laws C pins) (hc : Controlled C U s q a c)
    {m : ι → MarkMap T (R)} (hm : ∀ᶠ i in U, (q i).Marked s (m i)) :
    (M.run q).Marked s (M.mark m) :=
  h.markedOn hc (rat_mark_closed s) hm

end OAI.NumberTheory.BSD.RADCOM.C06.Transfer
