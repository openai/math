module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Light
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Timepiece.Escapement.Belfry.Ground

/-!
Polarized tests in the finite windows and on Laurent arrays.
-/

@[expose] public noncomputable section

/-! ## Polarized unary tests -/

namespace OAI.NumberTheory.BirchSwinnertonDyer

namespace BSD.P3.Timepiece.Escapement.Drama

open _root_.CategoryTheory CategoryTheory Limits P2 SharedCat Prism BSDSpec.Timepiece.Comb

variable {R : Realization} [R.World] {z : ℝ} {c p : Nat.Primes} {n : ℕ}
    (A : Drama R z c p n)
variable {I : Type} [Fintype I] [LinearOrder I]
    (B : Block z I) (i : I)

open Absolute Refinement

def Focused (u : Folio (T I p)) : Prop :=
  ∃ d, pin i d ∈ u.ps

omit [LinearOrder I] in
lemma focused (s : State p I) (h : s.Live i) : Focused i s.folio := ⟨_, s.box.pin_mem h⟩

/-- Operation natural on all slots with a marked window on one axis. -/
structure LitOp where
  app {I : Type} [Fintype I] [LinearOrder I] (B : Block z I) (i : I) (u : Folio (T I p)) :
    Focused i u → End (u.val (A.X B))
  res {I : Type} [Fintype I] [LinearOrder I] (B : Block z I) (i : I) {u v} (hu hv) (h : u ≤ v) :
    app B i u hu ≫ Folio.restrict _ h = Folio.restrict _ h ≫ app B i v hv
  pad {I J : Type} [Fintype I] [LinearOrder I] [Fintype J] [LinearOrder J]
    (B : Block z I) (C : Block z J) (e : I ↪ J) (h : B.Sub e C)
    (s : State p I) (t : State p J) (k : Wider R e s t) (i : I) (l : s.Live i) :
    app B i s.folio (focused i s l) ≫ (A.grow e h k).hom.hom =
      (A.grow e h k).hom.hom ≫ app C (e i) t.folio (focused _ t ((k.live i).mpr l))

variable (x : Axis z) (w : Wet R p)

abbrev screenOp := Prism.filters (A.production (blockAt x) (fun _ => w))

/-- A polarized test, more generally something commuting with every `LitOp`. -/
def Polarized (f : A.screenOp x w) : Prop :=
  ∀ (η : A.LitOp) (s),
    Commute (η.app (blockAt x) () _ (focused _ _ (State.canvas_live (fun _ => w) s ())))
      (show End _ from (f.val s).hom)

end BSD.P3.Timepiece.Escapement.Drama

namespace BSD.P3.Refinement

open Timepiece.Escapement Prism _root_.CategoryTheory CategoryTheory Limits P2 SharedCat FM Common.Hodge MeasureTheory
  BSDSpec.Timepiece.Comb Absolute

variable {R : Realization} [R.World] {z : ℝ} {p : Nat.Primes}
  (M : Refinement R z p p) (n : ℕ) (a : SimpleFunc (Phase p) (WInt p n))
local notation "A" => M.drama n
variable {I : Type} [Fintype I] [LinearOrder I]
    (B : Block z I) (i : I)

omit [LinearOrder I] in
lemma bright {u} (hu : Drama.Focused i u) :
    QSlot.Live ((A).mat B) [expPin p i 1] u.ps := by
  obtain ⟨d,h⟩ := hu
  exact live_expPin _ _ _ (QSlot.killed _ h)

lemma lit_conjugate {C D : Type*} [Category* C] [Category* D]
    (F : C ⥤ D) {X Y X' Y'} {f g} {e : F.obj X ≅ X'} {d : F.obj Y ≅ Y'}
    (h : F.map f ≫ d.hom = e.hom ≫ g)
    {x y} (p : x ≫ f = f ≫ y) :
    (e.inv ≫ F.map x ≫ e.hom) ≫ g = g ≫ d.inv ≫ F.map y ≫ d.hom := by
  rw [Category.assoc,Category.assoc, ← h, ← F.map_comp_assoc, p, F.map_comp_assoc,
    ← cancel_epi e.hom, Iso.hom_inv_id_assoc, ← Category.assoc e.hom, ← h,
    Category.assoc, Iso.hom_inv_id_assoc]

def litOp : (A).LitOp where
  app B i u hu :=
    let e := (Txn.pushSlot ((A).cashier B) ((A).mat B) u.ps).app u.d
    e.inv ≫ ((A).cashier B).map
      (TowerEnd.gamma _ (M.bright n B i hu) u.d ((M.phaseActions n B).act i a)) ≫ e.hom
  res B i _ _ hu hv h :=
    lit_conjugate ((A).cashier B) (Txn.pushSlot_folio _ _ h)
      (TowerEnd.gamma_res ((M.phaseActions n B).act i a) (Folio.sends _ h)
        (M.bright n B i hu) (M.bright n B i hv))
  pad B C e h _ _ k i l := congrArg (fun f => f.hom) (M.ψSimple_grow n B C e h k i l a)

variable (x : Axis z) (w : Wet R p)

lemma beam_polarized (f : (M.drama n).screenOp x w) (hf : (A).Polarized x w f) :
    Commute (M.beam n x w a) (focus _ f) := by
  suffices Commute (M.lens n (blockAt x) (fun _ => w) () a) f from this.map (focus _)
  refine Subtype.ext (funext fun s => ?_)
  exact ObjectProperty.hom_ext _ (hf (M.litOp n a) s)

lemma beam_phase (b) : Commute (M.beam n x w a) (M.beam n x w b) :=
  (Commute.all a b).map (M.beam n x w)

-- As in `Twist.preserved_ext`, extend commutation from the valuation ring by inversion.
lemma field_commute (r : WeilGroup p) (ρ : Tilt p →+* LM Unit (End (W R p 1)))
    (ok : ∀ a : TiltInt p, ρ a.val = M.beamOne x r a)
    (f) (hf : ∀ b, Commute (M.beam 1 x ((Fob.mk 0 r).wet R) b) f)
    (a) : Commute (ρ a) f := by
  have h (b : TiltInt p) : Commute (ρ b.val) f := by rw [ok]; exact hf _
  rcases (localSubring (Tilt p)).mem_or_inv_mem a with ha|ha
  · exact h ⟨a,ha⟩
  by_cases z : a = 0
  · rw [z,map_zero]; exact Commute.zero_left _
  let u := Units.map ρ.toMonoidHom (Units.mk0 _ z)
  have g : Commute (u⁻¹ : _ˣ).val f := h ⟨a⁻¹,ha⟩
  have e := Commute.units_inv_left g
  rw [inv_inv] at e
  exact e

end BSD.P3.Refinement


/-! ## Transfer intertwining -/

-- Follow `Belfry.Echo`, which gives compatible maps on all slots at once.
namespace BSD.P3.Timepiece.Escapement.Belfry.Voice

open _root_.CategoryTheory CategoryTheory Limits P2 SharedCat

variable {I : Type} [Fintype I] [LinearOrder I]
  {p : Nat.Primes} {C : Type*} [Category* C] [Abelian C]
  [HasColimitsOfShape (Cut ℝ) C] [HasExactColimitsOfShape (Cut ℝ) C]
  {s : Score I (RefinedPole p)}
  {X : Sh I (Absolute.T I p) C}
  (A : Tuned X)
  (r t : Voice s)

abbrev card (D : Absolute.T I p) (h : Hand I) : Folio (Absolute.T I p) := ⟨r.page h, r.d D⟩

lemma card_le {D E h k} (a : D ≤ E) (b : h ⊆ k) :
    r.card D h ≤ r.card E k := Folio.le_of_subset (r.le.mpr a) (pins_mono b)

lemma intertwine
    (f : ∀ D h, r.box X D h ⟶ t.box X D h)
    (nat : ∀ D h E k (a : r.card D h ≤ r.card E k) (b : t.card D h ≤ t.card E k),
       Folio.restrict X a ≫ f E k = f D h ≫ Folio.restrict X b)
    (u : s.Test) :
    r.play A u ≫ f s.base [] = f s.base [] ≫ t.play A u := by
  let a : r.W X ⟶ t.W X := f s.base []
  change _ ≫ a = a ≫ _
  have hn : ∀ v (c : s.Clear u.D ((u.i,v)::u.h)),
      r.ring A c ≫ a = f u.D u.h ≫ t.ring A c := by
    intro v c
    let l := ((u.i,v)::u.h)
    have ear : (r.ear A.deck c).hom ≫ a =
        f u.D l ≫ (t.ear A.deck c).hom := by
      have := t.climb_iso A.deck (c.peak c.base) (below_r ..)
      let k := below_r u.D s.base
      have eq : r.climb X l k ≫ f _ l = a ≫ t.climb X l k :=
        nat s.base [] _ l (r.card_le k (List.nil_subset _)) (t.card_le k (List.nil_subset _))
      rw [← cancel_mono (t.climb X l k), Category.assoc, Category.assoc (f u.D l),
        ← eq, t.ear_peak, r.ear_peak_assoc]
      exact nat _ l _ l (r.card_le (below_l ..) (.refl l)) (t.card_le (below_l ..) (.refl l))
    have le : u.h ⊆ l := List.subset_cons_of_subset _ (.refl _)
    have eq : r.strike X u.D u.h u.i v ≫ f u.D l = f u.D u.h ≫ t.strike X u.D u.h u.i v :=
      nat u.D u.h u.D l (r.card_le le_rfl le) (t.card_le le_rfl le)
    rw [ring, ring, Category.assoc, ear, ← Category.assoc, eq, Category.assoc]
  have := r.ring_iso A u.left u.hole u.width
  rw [← cancel_epi (r.ring A u.left), ring_play_assoc, ← Category.assoc _ a, hn,
    hn _ u.left, Category.assoc, ring_play]

end BSD.P3.Timepiece.Escapement.Belfry.Voice

/-! ## Polarized gates -/

namespace BSD.P3.Timepiece.Escapement.Prism

open _root_.CategoryTheory CategoryTheory Limits P2 SharedCat Cast Absolute
open Refinement Belfry

variable {R : Realization} {z : ℝ} {p : Nat.Primes}
    {I : Type} [Fintype I] [LinearOrder I]

def polarScore (R : Realization) (p : Nat.Primes) (i : I) : Score I (RefinedPole p) where
  r := (Rim.base R p).pole
  p := .finite (ratPlace p)
  pos := by
    rw [Rim.pole_base, RefinesPole.mass_ordinary, R.width_ref]
    exact R.b_pos
  finite := by nofun
  marks := [i]
  single := by simp
  passive := fun _ _ => Bright.fill (w:=arch) (by nofun) R.b

variable (i : I) (w : Wet R p)

def soundboard (s : Ramp.Seg) : State p I :=
  .rect (fun j => if j = i then Rim.roll w s else Rim.base R p)

variable (s : Ramp.Seg)
omit [Fintype I] in
lemma sound_live : (soundboard i w s).Live i := by simp [soundboard]

local notation "sc" => polarScore R p i
local notation "st" => soundboard i w

def polarVoice : Voice sc where
  ps := (st s).box.pins
  rack := by
    refine ⟨?_, by simp [polarScore]⟩
    have e : (st s).box.active = {i} := by
      ext j
      by_cases h : j = i <;> simp [soundboard,h]
    have eq : (st s).box.members = (sc).marks := by simp [Row.members,e,polarScore]
    rw [← eq]
    exact Gates.of_fn _ (fun j => stamp ((st s).box.d j))
  bounded := by
    intro j h
    have : j = i := by simpa [polarScore] using h
    subst j
    let f := (st s).box.d i
    refine ⟨stamp f,⟨‖f.val‖,norm_nonneg _⟩, (st s).box.pin_mem (sound_live ..), ?_⟩
    change RefinedPole.ofDuration f.val ≤ ordinary _ (‖f.val‖ • Pole.atBase (.finite p))
    rw [RefinedPole.ordinary_uniform, RefinedPole.ofDuration_le_ofDuration]
    exact (le_abs_self _).trans (Duration.abs_le_const_norm _)
  d D := (st s).tw + (D - (sc).base)
  diff D E := by abel
  seam := by rw [sub_self,add_zero]; rfl
  width D j hj := by
    have : j ≠ i := by simpa [polarScore] using hj
    simp [Twist.width, soundboard, this, Score.base, polarScore]

local notation "vc" => polarVoice i w

omit [Fintype I] in
lemma sound_anti : Antitone (soundboard i w) := by
  intro s t h
  refine State.rect_mono (fun j => ?_)
  split
  · exact Rim.roll_anti _ h
  · exact le_rfl

lemma card_base : (vc s).card (sc).base [] = (st s).folio := by
  simp only [Voice.card,polarVoice,sub_self,add_zero]; rfl

lemma flash (D h) : Drama.Focused i ((vc s).card D h) :=
  ⟨_,List.mem_append.mpr (.inr ((st s).box.pin_mem (sound_live ..)))⟩

lemma card_anti (D h) : Antitone (fun s => (vc s).card D h) := by
  intro s t l
  have g := State.folio_mono (sound_anti i w l)
  have a : (st t).tw ≤ (st s).tw := g.1
  refine ⟨add_le_add a le_rfl,fun e he => ?_⟩
  rcases List.mem_append.mp he with k | k
  · exact ⟨e,List.mem_append.mpr (.inl k), sub_le_sub (add_le_add a le_rfl) le_rfl⟩
  · obtain ⟨v,hv,p⟩ := g.2 e k
    refine ⟨v,List.mem_append.mpr (.inr hv), ?_⟩
    change (st t).tw + _ - _ ≤ (st s).tw + _ - _
    rw [add_sub_right_comm,add_sub_right_comm (st s).tw]
    exact add_le_add p le_rfl

local notation "solo" => State.canvas (fun _ : Unit => w)

omit [Fintype I] in
lemma louder (f : Unit → Ramp.Seg) :
    Wider R (oneRole i) (solo f) (st (f ())) where
  rim := by simp [soundboard,oneRole]
  out := by simp [soundboard,oneRole]; grind
  seam := fun _ _ => rfl

variable [R.World] {c : Nat.Primes} {n : ℕ} (A : Drama R z c p n) (B : Block z I)

local notation "B1" => blockAt (B.k i)
local notation "gx" f:arg => A.grow (oneRole i) (blockAt_sub B i) (louder i w f)
lemma favor : Tuned (A.X B) := Tuned.measured (A.eco B).price (A.eco B).sheaf

def polarGlass (f : Unit → Ramp.Seg) :
    (A.obj B1 (solo f)).obj ≅ (vc (f ())).W (A.X B) :=
  (ObjectProperty.ι _).mapIso (gx f) ≪≫
    (Folio.values (A.X B)).mapIso (eqToIso (card_base i w (f ())).symm)

def polarWindow (u : (sc).Test) (f : Unit → Ramp.Seg) : End (A.obj B1 (solo f)) :=
  ⟨(polarGlass i w A B f).symm.conj ((vc (f ())).play (favor A B) u)⟩

open Category

private lemma loop {C : Type*} [Category* C] {W W' X X' Y Y' : C}
    (g : W ≅ X) (g' : W' ≅ X') (h : X ≅ Y) (h' : X' ≅ Y')
    (w : W ⟶ W') (x : X ⟶ X') (y : Y ⟶ Y') (a : End Y) (b : End Y')
    (e : w ≫ g'.hom = g.hom ≫ x)
    (d : x ≫ h'.hom = h.hom ≫ y)
    (p : a ≫ y = y ≫ b) :
    (g ≪≫ h).symm.conj a ≫ w = w ≫ (g' ≪≫ h').symm.conj b := by
  let s := g ≪≫ h
  let t := g' ≪≫ h'
  have q : w ≫ t.hom = s.hom ≫ y := by
    change w ≫ g'.hom ≫ h'.hom = (g.hom ≫ h.hom) ≫ _
    rw [← assoc,e,assoc,d,assoc]
  change (s.hom ≫ a ≫ s.inv) ≫ w = w ≫ t.hom ≫ b ≫ t.inv
  rw [← cancel_mono t.hom]
  simp only [assoc, Iso.inv_hom_id, comp_id, q, Iso.inv_hom_id_assoc, p]
  rw [← assoc w, q, assoc]

lemma polar_travel
    (u : (sc).Test)
    (j k : Unit → Ramp.Seg)
    (f : ∀ D h, (vc (j ())).box (A.X B) D h ⟶ (vc (k ())).box (A.X B) D h)
    (nat : ∀ D h E r
       (a : (vc (j ())).card D h ≤ (vc (j ())).card E r)
       (b : (vc (k ())).card D h ≤ (vc (k ())).card E r),
       Folio.restrict (A.X B) a ≫ f E r = f D h ≫ Folio.restrict (A.X B) b)
    (x : (A.obj B1 (solo j)).obj ⟶ (A.obj B1 (solo k)).obj)
    (y : (A.obj B (st (j ()))).obj ⟶ (A.obj B (st (k ()))).obj)
    (ex : x ≫ (gx k).hom.hom = (gx j).hom.hom ≫ y)
    (ey : y ≫ Folio.restrict (A.X B) (card_base i w (k ())).ge =
      Folio.restrict (A.X B) (card_base i w (j ())).ge ≫ f _ []) :
    (polarWindow i w A B u j).hom ≫ x = x ≫ (polarWindow i w A B u k).hom :=
  loop ((ObjectProperty.ι _).mapIso (gx j)) ((ObjectProperty.ι _).mapIso (gx k))
    ((Folio.values (A.X B)).mapIso (eqToIso (card_base i w (j ())).symm))
    ((Folio.values (A.X B)).mapIso (eqToIso (card_base i w (k ())).symm))
    x y _ _ _ ex ey (Voice.intertwine (favor A B) _ _ f nat u)

/-- Any test transferring through a line in B. The score fixes which
axis is distinguished (left as the window); it is not the transfer axis. -/
def polarOp (u : (sc).Test) : A.screenOp (B.k i) w :=
  ⟨polarWindow i w A B u, fun {j k} h => by
    have s := State.canvas_anti (fun _ => w) h
    have t := sound_anti i w (h ())
    apply ObjectProperty.hom_ext
    exact polar_travel i w A B u j k
      (fun D r => Folio.restrict (A.X B) (card_anti i w D r (h ())))
      (fun _ _ _ _ a b => (flow _ a _).trans (flow _ _ b).symm)
      (A.arr _ s).hom (A.arr _ t).hom
      (congrArg (fun f => f.hom)
        (A.grow_naturality _ (blockAt_sub B i) (louder i w j) (louder i w k) s t))
      ((flow _ (State.folio_mono t) _).trans (flow ..).symm)⟩

theorem polarOp_polarized (u) : A.Polarized (B.k i) w (polarOp i w A B u) := by
  intro η j
  have s := State.canvas_live (fun _ : Unit => w) j ()
  have t := sound_live i w (j ())
  exact polar_travel i w A B u j j
    (fun D r => η.app B i _ (flash i w (j ()) D r))
    (fun _ _ _ _ a _ => (η.res B i _ _ a).symm)
    (η.app B1 () _ (Drama.focused _ _ s)) (η.app B i _ (Drama.focused _ _ t))
    (η.pad B1 B _ (blockAt_sub B i) _ _ (louder i w j) () s)
    (η.res B i ..)

end BSD.P3.Timepiece.Escapement.Prism

end OAI.NumberTheory.BirchSwinnertonDyer
