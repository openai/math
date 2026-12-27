module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Basin.Sky
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Reflex.Billow
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Rect.Awning
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Raw.Col
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Landing.Echo
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Landing.Octave
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Landing.Eye.Lark
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Raw.Cabin.Radio

/-!
# Reading the activated jet columns

Start with a phase column at a singleton having the same leg jets
as a de Rham column (`Amber`). Apply `flameTrans` and the matching
by sections to compute its high reading (`dew_sun`).
The reading after sending the singleton to the hub is
`singer_snow`. Also compare with the high projection of the
arithmetic Lie cycle in `sun_crest`.
-/

@[expose] public section
noncomputable section

set_option maxHeartbeats 30000

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits Category


namespace BSD.P4.Basin

open Landing Echo Eye Soundings Local Rec Depth Log Shore Reflex
open Common P3.Raw Rect Backdrop Opposite

section
variable (B : Basin) (Y : Primary) (p : Nat.Primes)
  {c : Cabin B.toContext} (e : c.Seats B.bow) (q : ℕ) (x : PoleCol Y p)

abbrev dewLeaf := source (eyes Y p B.bow e) (grid p q)

lemma pour_leaf : (B.dewLeaf Y p e q).Factors (pour e Y p q x) := by
  erw [dewLeaf, source, Mobile.slot_base]
  exact (factors_beach ..).mpr fun n => pour_depth e Y p q x n.unop

def dewPin : Torch B.toContext p ⟶ (B.dewLeaf Y p e q : B.R.sat.RAb) :=
  (B.dewLeaf Y p e q).factorThru _ (B.pour_leaf Y p e q x)

lemma dew_pour :
    B.dewPin Y p e q x ≫ (B.dewLeaf Y p e q).arrow = pour e Y p q x :=
  Subobject.factorThru_arrow ..

def dewVapor (n : ℕᵒᵖ) :
    Torch B.toContext p ⟶
      (Eye.flash (B.buoy Y B.bow).toShore p (grid p q)).obj n :=
  lamp.π p _ n.unop ≫ e.covers.col Y (grid p q) p n.unop (sprig p n.unop x)

lemma dew_point (n) :
    B.dewPin Y p e q x ≫ point (eyes Y p B.bow e) (grid p q) n = B.dewVapor Y p e q x n := by
  have := shutter_mono (eyes Y p B.bow e) (grid p q) n
  rw [← cancel_mono ((shutter (B.buoy Y B.bow).toShore p (grid p q)).app n), assoc, point_shutter]
  erw [← assoc (B.dewPin ..), dew_pour, pour_π _ _ _ _ _ n.unop, dewVapor, assoc, shutter_app,
    ← assoc (e.covers.col Y (grid p q) p _ _)]
  rfl

open Hodge Disk

def Amber (b : Y.dR p) : Prop :=
  ∀ k : ℤ, 1 ≤ k → k < q+1 →
    algebraMap (BDRPlus p) (Jet p Y.height) ∘ legPlus p k ∘ x =
      algebraMap (BDRPlus p) (Jet p Y.height) ∘
        (Y.obj.localRep p).jet k ((Y.obj.localRep p).frame (q+1)) b

lemma dew_glaze {b : Y.dR p} (a : Amber Y p q x b)
    (I : Slab) (lo : 0 ≤ I.lo) (hi : I.hi ≤ grid p q) (l : I.lo ≤ I.hi) :
    B.dewPin Y p e q x ≫
        (singer (B.buoyPilot Y B.bow) l (eyes Y p B.bow e) 0).app (grid p q) =
      B.lucid p ≫ (shell p _).i ≫ bridgeF p (B.blaze Y p b ≫ (B.lightUp Y I).toFinite p) ≫
        bridge p (facet Y B.bow I) := by
  obtain ⟨v,pos,j,ej,col⟩ := e.flameTrans B.pool
    (fun h => Set.disjoint_left.mp B.pool_free h (B.axis_park 0))
    I (le_min lo (lo.trans l)) hi b a
  refine (berg_nsmul_bij p pos).1 ?_
  dsimp only
  rw [← Preadditive.nsmul_comp]
  refine choral _ _ lo _ _ (fun d => ?_)
  obtain ⟨J,h⟩ := Eye.findPose (B.buoy Y B.bow).toShore (grid p q) (col d)
  obtain ⟨u,t⟩ := h (J.trivial p) J.eff J.high
  refine match_clear (J:=J) (j:=j) _ _ (Echo.high Y B.bow I _ l J.high)
    (Echo.low Y B.bow I _ J.eff) ?_ u (fun n => (t n).1) (fun n => ?_)
  · rw [blaze,assoc]
    exact ej
  · rw [← assoc, dew_point, dewVapor, assoc, ← Preadditive.comp_nsmul, lucid_π_assoc]
    exact congrArg (_ ≫ ·) (t n).2.symm

def sun {I : Slab} (l : I.lo ≤ I.hi) :
    (B.pool.J Y).rational ⟶ ((B.lane Y 1).step I.lo I.hi).rational :=
  B.lightUp Y I ≫ facet Y B.bow I ≫ ferryQ l (B.legal_draw Y)

lemma sun_flash {I : Slab} (l : I.lo ≤ I.hi) :
    (weakens B.R).map (B.sun Y l).bulb = B.flash Y I := by
  rw [flash_eq _ _ l]
  refine congrArg (Rec.small B.R).map ?_
  symm
  erw [kindle, nock_hom, Calm.Legal.dmap_eq, ← Rect.Backdrop.map_gaugeQ, ← Functor.map_comp,
    ← Functor.map_comp]
  rfl

private lemma glow_bridge {R : P2.Realization} {p : Nat.Primes}
    {L J X Y Z : Raw R.A} {W : R.sat.RAb}
    (a : L.finite p ⟶ J.finite p)
    (f : J.rational ⟶ X.rational) (g : X.rational ⟶ Y.rational)
    (h : Y.rational ⟶ Z.rational)
    {u : W ⟶ (power R p).obj L} {v : W ⟶ berg p L}
    (e : u ≫ (shell p L).i = v) :
    (u ≫ (shell p L).i ≫ bridgeF p (a ≫ f.toFinite p) ≫ bridge p g) ≫ bridge p h =
      (v ≫ bridgeF p a) ≫ bridge p (f ≫ g ≫ h) := by
  rw [bridgeF_comp, bridge_finite,bridge_comp,bridge_comp,← e]
  simp only [assoc]

lemma dew_sun {b : Y.dR p} (a : Amber Y p q x b)
    (I : Slab) (lo : 0 ≤ I.lo) (hi : I.hi ≤ grid p q) (l : I.lo ≤ I.hi) :
    B.dewPin Y p e q x ≫
        (singer (B.buoyPilot Y B.bow) l (eyes Y p B.bow e) 0).app (grid p q) ≫
        Landing.cross p l (B.legal_draw Y) =
      B.glow Y p b ≫ bridge p (B.sun Y l) := by
  erw [← assoc, B.dew_glaze Y p e q x a I lo hi l]
  exact glow_bridge (B.blaze Y p b) (B.lightUp Y I) (facet Y B.bow I) (ferryQ l (B.legal_draw Y)) (B.lucid_win p)
end

section
variable (B : Basin) (Y : Primary) (p : Nat.Primes)
  (g : B.Gravel) (q : ℕ) (x : PoleCol Y p)

abbrev snow :=
  pour (g.seats (shoreTip B)) Y p q x ≫ (reefswell B.R p p).map (float B Y)

lemma dew_snow :
    B.dewPin Y p (g.sat B.bow_cell) q x ≫
        (B.dewLeaf Y p (g.sat B.bow_cell) q).arrow ≫ (reefswell B.R p p).map (B.draw Y).carry =
      B.snow Y p g q x := by
  erw [← assoc, dew_pour, draw, Calm.comp_carry, Functor.map_comp, ← assoc,
    ← Context.pond_arr_fixed]
  exact congrArg (· ≫ _) (pour_send Y p B.bow_cell rfl (g.sat B.bow_cell) (g.seats _) q x)


open Subobject

private lemma compare {C : Type*} [Category* C] [Abelian C]
    {A B W R S : C} {a : Subobject A} {b c : Subobject B}
    {f : A ⟶ B} (l : MapsTo f a b) (k : c ≤ b)
    {u : (a : C) ⟶ R} {v : (b : C) ⟶ S} {w : (c : C) ⟶ S} {g : R ⟶ S}
    (comm : l.restrict ≫ v = u ≫ g) (sub : ofLE _ _ k ≫ v = w)
    {x : W ⟶ (a : C)} {y : W ⟶ (c : C)}
    (e : x ≫ a.arrow ≫ f = y ≫ c.arrow) :
    y ≫ w = x ≫ u ≫ g := by
  have d : x ≫ l.restrict = y ≫ ofLE _ _ k := by
    rw [← cancel_mono b.arrow, assoc, assoc, l.restrict_arrow, ofLE_arrow, e]
  rw [← comm, ← assoc, d, assoc, sub]

local notation "μ" => g.lane Y p 1

lemma singer_snow {b : Y.dR p} (a : Amber Y p q x b)
    (I : Slab) (lo : 0 ≤ I.lo) (hi : I.hi ≤ grid p q) (l : I.lo ≤ I.hi)
    {β : ℝ} (hb : 0 ≤ β) {w}
    (hw : w ≫ (((μ).slot β).U (grid p q) 0).arrow = B.snow Y p g q x) :
    w ≫ (singer (B.lanePilot Y 1) l μ β).app (grid p q) =
      B.glow Y p b ≫ bridge p (B.sun Y l) := by
  refine Eq.trans ?_ (B.dew_sun Y p (g.sat B.bow_cell) q x a I lo hi l)
  have d : (B.draw Y).carry.Spends (pdepth p 0) (pdepth p 0) :=
    fun _ => (B.fits_draw Y).carry_allows (by simp)
  exact compare _ _
    (app_cross l (B.legal_draw Y) (eyes Y p B.bow (g.sat B.bow_cell)) μ d _)
    (singer_anti _ l μ hb _) ((B.dew_snow ..).trans hw.symm)

end

open Keel

section

private lemma viaTip {C : Type*} [Category* C] [Preadditive C]
    (X Y : Slots C) (i : ℤ) (h : IsZero (Y.lane (i-1)))
    (f : ∀ n, X.lane n ⟶ Y.lane n) (g : ∀ n, Y.lane n ⟶ X.lane n)
    {A : C} {z : A ⟶ X.term i} {w : A ⟶ Y.lane i}
    (e : z ≫ (X.sum i).snd ≫ f i = w) :
    z ≫ X.dia Y f i ≫ Y.dia X g i = w ≫ g i ≫ (X.sum i).inr := by
  have d : z ≫ X.dia Y f i = w ≫ (Y.sum i).inr := by
    refine (Y.sum i).hom_ext (h.eq_of_tgt ..) ?_
    rw [assoc, assoc, Slots.dia_snd, e, BinaryBicone.inr_snd, comp_id]
  rw [← assoc, d, assoc, Slots.inr_dia]

private lemma sunrise {R : P2.Realization} {X : ℤ → Shore R}
    (L : Loom r₀ X) {s t : ℝ} (hs : r₀.ν ≤ s) (l : s ≤ t)
    {A : Current R} {z : A ⟶ ((ridge L).slot t).term 1}
    {w : A ⟶ crystals X s t 1}
    (e : (weakens R).map z ≫ ((L.stack.slot t).sum 1).snd ≫ L.cut s t 1 =
      (weakens R).map w) :
    z ≫ crest (ridge L) s t 1 =
      w ≫ hoot L s t 1 ≫ (((ridge L).slot t).sum 1).inr := by
  apply viaForget
  erw [Functor.map_comp, forget_crest _ hs l, Functor.map_comp, Functor.map_comp]
  exact viaTip (L.stack.slot t) (strips X s t) 1
    ((earth R).map_isZero (L.mute (by decide) s t)) (L.cut s t) (L.raise s t) e

lemma sun_crest (B : Basin) (Y : Primary) {I : Slab}
    (hs : r₀.ν ≤ I.lo) (l : I.lo ≤ I.hi) :
    (B.driftwood Y).zeta I.hi ≫ crest (B.spire Y) I.lo I.hi 1 =
      (B.sun Y l).bulb ≫ hoot (B.refrain Y) I.lo I.hi 1 ≫ (((B.spire Y).slot I.hi).sum 1).inr :=
  sunrise (B.refrain Y) hs l
    (((B.song Y).zeta_tip hs I.hi).trans (B.sun_flash Y l).symm)
end

section
variable {Y : Primary} {p : Nat.Primes}

lemma glow_shift (B : Basin) (b : Y.dR p) (m : ℕ) :
    B.glow Y p (-(m • b)) = -(m • B.glow Y p b) := by
  have e : B.blaze Y p (-(m • b)) = -(m • B.blaze Y p b) := by
    unfold blaze
    change _ ≫ (B.pool.jetJ Y p).colLinear _ = _
    rw [map_neg,map_nsmul,map_neg,map_nsmul,Preadditive.comp_neg,Preadditive.comp_nsmul]
    rfl
  erw [glow,e,bridgeF_neg,bridgeF_nsmul,Preadditive.comp_neg,Preadditive.comp_nsmul]
  rfl

end

end BSD.P4.Basin

end OAI.NumberTheory.BirchSwinnertonDyer
