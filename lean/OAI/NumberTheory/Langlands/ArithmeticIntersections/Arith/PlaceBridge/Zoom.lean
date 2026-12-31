module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Win
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.LLift
public import OAI.CategoryTheory.Langlands.FBZoom.Zoom
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bridge.CutOps
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bridge.Mor
public import OAI.NumberTheory.Langlands.FB.TauUnit
public import OAI.CategoryTheory.Langlands.FBWin

/-! # Passing bounded local maps -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.PlaceBridge

open CategoryTheory.Langlands

open scoped Ac

variable {I : Type} {U : UFrame I} {R : I → Arith} {S : Arith} {p : Passage U R S}
  {v : ∀ i, (R i).Place} {w : S.Place} (br : PlaceBridge p v w)
  {A B E : ∀ i, (R i).Bundle} {X Y Z : S.Bundle}
  (a : Bridge p A X) (b : Bridge p B Y) (c : Bridge p E Z)

theorem lineUnit_mor :
    p.unit.mor (br.line 0) (fun i => (v i).lineUnit.inv) = w.lineUnit.inv := by
  apply S.unit.map_injective (w.lineBundle 0)
  rw [w.map_lineUnit_inv]
  have hg := p.unit.GenMor_mor (br.line 0) (fun i => (v i).lineUnit.inv)
  simp only [Place.map_lineUnit_inv] at hg
  exact hg.unique (br.unit _)

theorem shiftUnit_mor :
    a.mor (a.tensor (br.line 0)) (fun i => ((v i).shiftUnit (A i).obj).inv) =
      (w.shiftUnit X.obj).inv := by
  have j : a.mor (a.tensor p.unit) (fun i => (tRUnit (A i).obj).inv) =
      (tRUnit X.obj).inv := by
    have h : (a.tensor p.unit).morIso a (fun i => tRUnit (A i).obj) = tRUnit X.obj :=
      IsoA.ext (a.mor_tRUnit)
    exact congrArg IsoA.inv h
  refine (a.mor_seq (a.tensor p.unit) (a.tensor (br.line 0))
    (fun i => (tRUnit (A i).obj).inv) (fun i => (A i).obj ◁ₐ (v i).lineUnit.inv)).trans ?_
  rw [j, a.mor_tMap p.unit a (br.line 0) (fun _ => aid _) _, a.mor_aid, br.lineUnit_mor]
  rfl

theorem cutTail_mor (m : GoodModel p) (d : ℝ) :
    (a.good m).mor (br.reduceFrame m a (-d) 0) (fun i => (v i).cutTail d (A i).obj) =
      w.cutTail d X.obj := by
  unfold Place.cutTail
  rw [(a.good m).mor_seq ((a.tensor (br.line 0)).good m), Bridge.good_mor,
    br.shiftUnit_mor, br.mor_proj]

variable [GoodModelAPI]

theorem tailDrop_mor {d e : ℝ} (h : d ≤ e) :
    br.mor a a (fun i => (v i).tailDrop h (A i).obj) = w.tailDrop h X.obj := by
  apply (w.cutTail_epic e X.obj).cancel.mp
  rw [w.cut_tailDrop, ← br.cutTail_mor a p.model, mor, ← GoodBridge.mor_seq]
  simp only [Place.cut_tailDrop, br.cutTail_mor]

theorem mor_exact {a₁ a₂ b₁ b₂ c₁ c₂}
    {f : ∀ i, Mor ((v i).reduce a₁ a₂ (A i).obj) ((v i).reduce b₁ b₂ (B i).obj)}
    {g : ∀ i, Mor ((v i).reduce b₁ b₂ (B i).obj) ((v i).reduce c₁ c₂ (E i).obj)}
    (h : ∀ᶠ i in U.f, ExactA (f i) (g i)) :
    ExactA (br.mor a b f) (br.mor b c g) := by
  rw [ExactA.iff_range, ← br.win_range a b f, ← br.win_ker b c g]
  exact br.win_congr b (h.mono fun _ hi => hi.range)

/-- `mor` on the formal tails. -/
def tailMor {d e} (f : ∀ i, Mor ((v i).tailT d (A i).obj) ((v i).tailT e (B i).obj)) :
    Mor (w.tailT d X.obj) (w.tailT e Y.obj) :=
  br.mor (a := -d) (b := 0) (c := -e) (d := 0) a b f

theorem tailMor_seq {d e h}
    (f : ∀ i, Mor ((v i).tailT d (A i).obj) ((v i).tailT e (B i).obj))
    (g : ∀ i, Mor ((v i).tailT e (B i).obj) ((v i).tailT h (E i).obj)) :
    br.tailMor a c (fun i => f i ≫ₐ g i) = br.tailMor a b f ≫ₐ br.tailMor b c g :=
  br.mor_seq (a := -d) (b := 0) (c := -e) (d := 0) (e := -h) (f := 0) a b c f g

variable [∀ i, (v i).Central] [w.Central]

-- Typed on `win` in place of `tailT`.
def wtMor {d e}
    (f : ∀ i, Mor (Langlands.win d ((v i).formal (A i))) (Langlands.win e ((v i).formal (B i)))) :
    Mor (Langlands.win d (w.formal X)) (Langlands.win e (w.formal Y)) :=
  br.tailMor (d:=d) (e:=e) a b f

theorem wtMor_seq {d e h}
    (f : ∀ i, Mor (Langlands.win d ((v i).formal (A i))) (Langlands.win e ((v i).formal (B i))))
    (g : ∀ i, Mor (Langlands.win e ((v i).formal (B i))) (Langlands.win h ((v i).formal (E i)))) :
    br.wtMor a c (fun i => f i ≫ₐ g i) = br.wtMor a b f ≫ₐ br.wtMor b c g :=
  br.tailMor_seq (d:=d) (e:=e) (h:=h) a b c f g

theorem wtMor_exact {d e h}
    {f : ∀ i, Mor (Langlands.win d ((v i).formal (A i))) (Langlands.win e ((v i).formal (B i)))}
    {g : ∀ i, Mor (Langlands.win e ((v i).formal (B i))) (Langlands.win h ((v i).formal (E i)))}
    (hh : ∀ᶠ i in U.f, ExactA (f i) (g i)) :
    ExactA (br.wtMor a b f) (br.wtMor b c g) :=
  br.mor_exact (a₁ := -d) (a₂ := 0) (b₁ := -e) (b₂ := 0) (c₁ := -h) (c₂ := 0) a b c
    (f:=f) (g:=g) hh

theorem wtMor_down {d e} (h : d ≤ e) :
    br.wtMor a a (fun i => down ((v i).formal (A i)) h) = down (w.formal X) h :=
  br.tailDrop_mor a h

/-- Limiting integral map on formal bundles. -/
def formalMor (f : ∀ i, Mor ((v i).formal (A i)) ((v i).formal (B i))) :
    Mor (w.formal X) (w.formal Y) :=
  FB.mkMor (fun d => br.wtMor a b (fun i => (Langlands.win d).map (f i))) (by
    intro d e h
    rw [← br.wtMor_down a, ← br.wtMor_down b, ← br.wtMor_seq, ← br.wtMor_seq]
    simp only [down_nat])

theorem win_formalMor (f : ∀ i, Mor ((v i).formal (A i)) ((v i).formal (B i))) (d : ℝ) :
    (Langlands.win d).map (br.formalMor a b f) = br.wtMor a b (fun i => (Langlands.win d).map (f i)) :=
  rfl

theorem formalMor_formalMap (f : ∀ i, Mor (A i).obj (B i).obj) :
    br.formalMor a b (fun i => (v i).formalMap (f i)) = w.formalMap (a.mor b f) :=
  FB.ext fun d => br.mor_reduce (a := -d) (b := 0) a b f

structure ZoomObj (p : Passage U R S) where
  A : ∀ i, (R i).Bundle
  X : S.Bundle
  frame : Bridge p A X

def formalZoom : FBZoom (fun a : ZoomObj p => fun i => (v i).formal (a.A i))
    (fun a => w.formal a.X) U.f (fun _ t => t) where
  add _ _ _ := rfl
  nonneg _ _ h := h
  lim a b := br.formalMor a.frame b.frame
  congr a b f g h := FB.ext fun d => br.mor_congr
    (a := -d) (b := 0) (c := -d) (d := 0) a.frame b.frame
    (g := fun i => (Langlands.win d).map (f i)) (h := fun i => (Langlands.win d).map (g i))
    (h.mono fun _ hi => congrArg _ hi)
  lim_add a b f g := FB.ext fun d => by
    simp only [AF.map_add, win_formalMor]
    exact br.mor_add (a := -d) (b := 0) (c := -d) (d := 0) a.frame b.frame
      (fun i => (Langlands.win d).map (f i)) (fun i => (Langlands.win d).map (g i))
  lim_aid a := FB.ext fun d => by
    simp only [win_formalMor, AF.map_aid]
    exact br.mor_aid (a := -d) (b := 0) a.frame
  lim_seq a b c f g := FB.ext fun d => by
    simp only [win_formalMor, AF.map_seq]
    rw [br.wtMor_seq a.frame b.frame c.frame]
  lim_tau a _ ht := FB.tau_unit _ ht (by
    intro d h
    rw [win_formalMor, ← br.wtMor_down a.frame]
    exact br.wtMor_exact _ _ _ (.of_forall fun _ => exact_tau_down _ _))

/-- Limit of a uniformly bounded family of local arrows. -/
def LMaps (f : ∀ i, (v i).Lhom (A i) (B i)) (F : w.Lhom X Y) : Prop :=
  br.formalZoom.Maps ⟨_,_,a⟩ ⟨_,_,b⟩ (fun i => (v i).toBF (f i)) (w.toBF F)

theorem LMaps_aid : br.LMaps a a (fun _ => aid _) (aid _) :=
  br.formalZoom.maps_aid ⟨_,_,a⟩

theorem LMaps_zero : br.LMaps a b (fun _ => 0) 0 :=
  br.formalZoom.maps_zero ⟨_,_,a⟩ ⟨_,_,b⟩

theorem LMaps_formal (p : ∀ i, Mor ((v i).formal (A i)) ((v i).formal (B i))) :
    br.LMaps a b (fun i => (v i).formalToL (p i)) (w.formalToL (br.formalMor a b p)) :=
  br.formalZoom.maps_lim ⟨_,_,a⟩ ⟨_,_,b⟩ p

theorem LMaps_mor (p : ∀ i, Mor (A i).obj (B i).obj) :
    br.LMaps a b (fun i => (v i).ambToL (p i)) (w.ambToL (a.mor b p)) := by
  have h := br.LMaps_formal a b (fun i => (v i).formalMap (p i))
  rw [br.formalMor_formalMap] at h
  exact h

variable {f : ∀ i, (v i).Lhom (A i) (B i)} {F : w.Lhom X Y} {t : ℝ}

theorem exists_LMaps (h : ∀ᶠ i in U.f, (v i).HasBound (f i) t) :
    ∃ F, br.LMaps a b f F :=
  br.formalZoom.exists_maps (a := ⟨_,_,a⟩) (b := ⟨_,_,b⟩) (t := t)
    (f := fun i => (v i).toBF (f i)) h

namespace LMaps

variable {br a b c}

theorem zoom (h : br.LMaps a b f F) :
    br.formalZoom.Maps ⟨_,_,a⟩ ⟨_,_,b⟩ (fun i => (v i).toBF (f i)) (w.toBF F) := h

theorem unique {G} (h : br.LMaps a b f F) (k : br.LMaps a b f G) : F = G :=
  h.zoom.unique k.zoom

theorem bounded (h : br.LMaps a b f F) :
    ∃ t, ∀ᶠ i in U.f, (v i).HasBound (f i) t := h.zoom.bounded

theorem hasBound (h : br.LMaps a b f F) (hb : ∀ᶠ i in U.f, (v i).HasBound (f i) t) :
    w.HasBound F t :=
  h.zoom.bound (t := t) hb

theorem congr {g : ∀ i, (v i).Lhom (A i) (B i)} (h : br.LMaps a b f F) (hg : ∀ᶠ i in U.f, f i = g i) :
    br.LMaps a b g F :=
  by unfold LMaps; exact h.zoom.congr hg

theorem add {g G} (h : br.LMaps a b f F) (hg : br.LMaps a b g G) :
    br.LMaps a b (fun i => f i + g i) (F + G) :=
  h.zoom.add hg.zoom

theorem neg (h : br.LMaps a b f F) : br.LMaps a b (fun i => - f i) (-F) :=
  h.zoom.neg

theorem seq {g G} (h : br.LMaps a b f F) (hg : br.LMaps b c g G) :
    br.LMaps a c (fun i => f i ≫ₐ g i) (F ≫ₐ G) :=
  h.zoom.seq hg.zoom

/-- Integral lifts agree up to unit on the source (the depth parameters on both
sides are from possibly different central structures). -/
theorem lift_eq (h : br.LMaps a b f F) (hb : ∀ i, (v i).HasBound (f i) t)
    (hF : w.HasBound F t) :
    ∃ e : IsoA (w.formal X) (w.formal X),
      hF.costLift = e.hom ≫ₐ br.formalMor a b (fun i => (hb i).costLift) := by
  obtain ⟨e,he⟩ := h.zoom.lift_eq (t := t) (fun i => (hb i).costLift)
    (.of_forall fun i => (hb i).toBF.bd_lift)
  exact ⟨e,(hF.costLift_eq _).mpr he⟩

theorem win_costImage (h : br.LMaps a b f F) (hb : ∀ i, (v i).HasBound (f i) t)
    (hF : w.HasBound F t) (d : ℝ) :
    br.win b (-d) 0 (fun i => (hb i).costImage d) = hF.costImage d := by
  obtain ⟨e,he⟩ := h.lift_eq hb hF
  unfold Place.HasBound.costImage
  rw [he, w.readTail_seq, (w.readTail_epic d e).range_seq, br.win_range a]
  rfl

end LMaps
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.PlaceBridge
