module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Timepiece.Escapement.Center
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Refinement.Heavy
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Timepiece.Escapement.Panel
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Timepiece.Escapement.Growth
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Origin.Azimuth
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.PushSlot
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Track.Matching

/-! Link to a panel. -/

/-!
### Prism

Measuring an identification of sections with raw representatives. -/

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

@[expose] public noncomputable section

namespace BSD.P3.Timepiece.Escapement
open _root_.CategoryTheory CategoryTheory Limits
open P2 SharedCat Log

variable {R : Realization} {m : ℕ} {S : Subring (End (R.Wmod m))}
  {I T : Type} [Finite I] [Preorder T]
  {X : Sh I T (Obj (RawOver S))} {d : T} {U : RawOver S}

local notation "F" => R.apply m S

def prism (e : (Γ X).obj d ≅ (reps _).obj U) :
    (Γ ((Sh.push F).obj X)).obj d ≅ (R.read m S).obj U :=
  ((Sh.Γpush F X).app d).symm ≪≫ (F).mapIso e ≪≫ (R.applyReps m S).app U

lemma prism_lamp (e : (Γ X).obj d ≅ (reps _).obj U) (θ h) :
    (Γmap (lamp θ h X)).app d ≫ (prism e).hom = (prism e).hom ≫ (lampRead θ h).app U := by
  have a : (prism e).inv = bill X d U e.inv := Category.assoc ..
  rw [← cancel_epi (prism e).inv, Iso.inv_hom_id_assoc, ← Category.assoc,
      a, ← lamp_bill, ← a, Category.assoc, Iso.inv_hom_id, Category.comp_id]

end BSD.P3.Timepiece.Escapement

end

/-!
### ImagePlane

Recover the ray and its projection from measured booth. -/

@[expose] public noncomputable section

namespace BSD.P3.Timepiece.Escapement
open _root_.CategoryTheory CategoryTheory Limits
open P2 SharedCat Log

open Track Filter Refinement
open scoped RootOrder Topology ERankMetric

variable {R : Realization} [R.World] {z : ℝ} {p : Nat.Primes} (M : Refinement R z p p) (n : ℕ)
  {I : Type} [Fintype I] [LinearOrder I] (B : Block z I)

attribute [local irreducible] QSlot

local notation "H" => hall R p n B.ord
local notation "Y" => Γ (Pod.X H)
local notation "F" => R.framem (p.val ^ n)
local notation "V" => Window.ray R p n B.booth

variable (R p)

local notation "Z" => Pod.X (hall R p n B.booth)
local notation "ps" => ([seat p R.b] : List (Cut (Root I)))
local notation "P" => poolTest R p n B.booth
local notation "A" => Daylight.X R p n B.booth

/-- Recover V from the measured booth. -/
def card : V ⋙ Tray.fold ≅ Γ (QSlot Z ps) :=
  NatIso.ofComponents (fun x => (Txn.pushSlot P A ps).app x)
    (fun f => (Txn.pushSlot P A ps).naturality f.le)

def printRay : Γ Z ⟶ V ⋙ Tray.fold :=
  Γmap (QSlot.π Z ps) ≫ (card R p n B).inv

omit [R.World] [LinearOrder I] in
private lemma anyOp {v : Root I ⥤ Cinema R} {X : Sh (Option I) (Root I) R.sat.RAb}
    (e : v ⋙ Tray.fold ≅ Γ (QSlot X ps)) (η : X ⟶ X) :
    ∃ u : End v, ∀ x,
      (Γmap η).app x ≫ (Γmap (QSlot.π X ps) ≫ e.inv).app x =
        (Γmap (QSlot.π X ps) ≫ e.inv).app x ≫ (u.app x).hom := by
  let u := e.hom ≫ Γmap (QSlot.map ps η) ≫ e.inv
  refine ⟨{ app x := ObjectProperty.homMk (u.app x)
            naturality _ _ f := ObjectProperty.hom_ext _ (u.naturality f) }, fun x => ?_⟩
  rw [NatTrans.comp_app, ← Category.assoc, ← NatTrans.comp_app,
    ← Γmap_comp, ← QSlot.π_map, Γmap_comp, NatTrans.comp_app, Category.assoc, Category.assoc]
  congr 1
  exact (Iso.inv_hom_id_app_assoc _ _ _).symm

lemma print_rayOp (η : End Z) :
    ∃ u : End V, ∀ x,
      (Γmap η).app x ≫ (printRay R p n B).app x =
        (printRay R p n B).app x ≫ (u.app x).hom :=
  anyOp R p (card R p n B) η

set_option backward.isDefEq.respectTransparency false in
lemma print_ray_aux (x) :
    (Sh.Γpush P A).hom.app x ≫ (printRay R p n B).app x =
      (P).map ((filmπ R p p n B.booth).app x) := by
  rw [printRay, NatTrans.comp_app, ← cancel_mono ((card R p n B).hom.app x),
    Category.assoc, Category.assoc, Iso.inv_hom_id_app, Category.comp_id]
  exact (Txn.natRel_push_π P A ps x).symm

variable {R p}

/-!
### Lens

Comparison to the measured ray. Agreement on time events. -/

variable (U : Plain I)

local notation "P₀" => R.apply (p.val ^ n) (R.paletteMod _ B.ord.s)

section

variable {m : ℕ} {S T W : Subring (End (R.Wmod m))} (h : S ≤ T) (k : T ≤ W)
omit [R.World]
local notation "i" => Obj.change (RawOver.enlarge h)
local notation "j" => Obj.change (RawOver.enlarge k)

/-- Two-stage version of `budget`. Used on ordinary → plus → booth. -/
def vault :
    R.apply m S ≅ i ⋙ j ⋙ R.apply m W :=
  budget h ≪≫ Functor.isoWhiskerLeft _ (budget k)

-- Budget coherence by proof irrelevance; avoiding large definitional comparisons.
private lemma cycle {C D : Type*} [Category* C] [Category* D] (Q : C ⥤ D)
    {a b : D} {c d : C} {f : a ⟶ b} {g : b ⟶ Q.obj c} {u : c ⟶ d} {v : a ⟶ Q.obj d}
    (hf : ∃ e, f = eqToHom e) (hg : ∃ e, g = eqToHom e)
    (hu : ∃ e, u = eqToHom e) (hv : ∃ e, v = eqToHom e) :
    (f ≫ g) ≫ Q.map u = v := by
  obtain ⟨_, rfl⟩ := hf
  obtain ⟨_, rfl⟩ := hg
  obtain ⟨_, rfl⟩ := hu
  obtain ⟨_, rfl⟩ := hv
  subst_vars; simp

private lemma step (x) : ∃ e, (budget h).hom.app x = eqToHom e :=
  ⟨rfl, rfl⟩

end

abbrev vaultSeat := vault (M.le_plus n B.s) (M.plus_le n B.s)

local notation "v" => vaultSeat M n B

universe u

-- Keep defeq in the generic categories for performance.
private lemma change_flows {C D E : Type*} [Category.{u} C] [Category.{u} D] [Category.{u} E]
    [Preadditive C] [Preadditive D] [Preadditive E]
    (f : C ⥤ D) [f.Additive] (g : D ⥤ E) [g.Additive] (x) :
    ∃ e, (Obj.changeComp f g).inv.app x = eqToHom e :=
  ⟨rfl, rfl⟩

omit [Fintype I] [LinearOrder I] in
private lemma hop_id (x) : ∃ e, (hop M n B).hom.app x = eqToHom e :=
  change_flows (M.agreeOver n B) (visor M n B) x

omit [Fintype I] [LinearOrder I] in
private lemma vault_hop (x) :
    (v).hom.app x ≫ (P).map ((hop M n B).hom.app x) =
      (budget ((M.le_plus n B.s).trans (M.plus_le n B.s))).hom.app x :=
  cycle P (step (M.le_plus n B.s) x) (step (M.plus_le n B.s) _) (hop_id M n B x) (step _ x)

abbrev intake :=
  (Sh.Γpush P₀ ((F).mat B.ord)).app U

/-- Measured comparison isomorphism across an ordinary envelope. -/
def lens : (Y).obj U ≅ ((V).obj (hang R.ref U)).obj :=
  (intake (R := R) (p := p) n B U).symm ≪≫ (v).app _ ≪≫
    without_expected_type (@asIso _ _ _ _ _ (curtain_iso_measured M n B U))

local notation "i" => intake (R := R) (p := p) n B

lemma lens_curtain :
    (i U).hom ≫ (lens M n B U).hom = (v).hom.app _ ≫ (P).map (curtain M n B U) :=
  (i U).hom_inv_id_assoc _

private theorem via_hop {C D : Type*} [Category* C] [Category* D] (Q : C ⥤ D)
    {x y z w : C} {a b c : D} {f : x ⟶ y} {g : y ⟶ z} {h : z ⟶ w}
    {r : a ⟶ Q.obj x} {s : a ⟶ Q.obj y} {j : Q.obj z ⟶ c}
    {k : b ⟶ Q.obj w} {p : b ⟶ c} {u : c ⟶ Q.obj w}
    (t : a ≅ b)
    (reach : t.hom ≫ p = (s ≫ Q.map g) ≫ j)
    (pays : j ≫ u = Q.map h)
    (hop : r ≫ Q.map f = s)
    (tax : t.hom ≫ k = r ≫ Q.map (f ≫ g ≫ h)) :
    k = p ≫ u := by
  rw [← cancel_epi t.hom, tax, ← Category.assoc t.hom, reach, Category.assoc, pays,
    Q.map_comp, Q.map_comp, ← Category.assoc, hop, Category.assoc]

lemma lens_recover :
    (lens M n B U).hom =
      ((hallLink R p n B.sub_booth).atEq (D := U) rfl).hom ≫
        (printRay R p n B).app (hang R.ref U) := by
  have a := via_hop P (g := ((reach R p n B).app U).hom) (i U)
    (pay_step (reach R p n B) U) (print_ray_aux R p n B (hang R.ref U))
    (vault_hop M n B _) (lens_curtain M n B U)
  exact a

variable {U}

lemma lens_natural {T : Plain I} (l : U ≤ T) :
    (Y).map (homOfLE l) ≫ (lens M n B T).hom =
      (lens M n B U).hom ≫ ((V).map (homOfLE ((hang_le ..).mpr l))).hom := by
  rw [lens_recover, lens_recover]
  let t := homOfLE ((hang_le R.ref _ _).mpr l)
  have a := CommSq.vert_comp
    ⟨(hallLink R p n B.sub_booth).nat rfl rfl (homOfLE l) t⟩
    ⟨(printRay R p n B).naturality t⟩
  exact a.w

section
omit [R.World]
variable {m : ℕ} {S T W : Subring (End (R.Wmod m))} (h : S ≤ T) (k : T ≤ W)

private lemma budget_rep (x : RawOver S) :
    (budget h).hom.app ((reps _).obj x) ≫
      (R.applyReps m T).hom.app ((RawOver.enlarge h).obj x) =
      (R.applyReps m S).hom.app x :=
  Category.id_comp ((R.applyReps m S).hom.app x)

private lemma chain {C : Type*} [Category* C]
    {a b c d : C} {f : a ⟶ b} {g : b ⟶ c} {h : c ⟶ d} {x : a ⟶ d} {y : b ⟶ d}
    (p : f ≫ y = x) (q : g ≫ h = y) : (f ≫ g) ≫ h = x := by
  rw [Category.assoc, q, p]

private lemma vault_rep (x : RawOver S) :
    (vault h k).hom.app ((reps _).obj x) ≫
      (R.applyReps m W).hom.app ((RawOver.enlarge k).obj ((RawOver.enlarge h).obj x)) =
      (R.applyReps m S).hom.app x := by
  have a := chain (budget_rep h x) (budget_rep k ((RawOver.enlarge h).obj x))
  exact a

end

private lemma route {C D : Type*} [Category* C] [Category* D] (Q : C ⥤ D)
    {x y z : C} {a b c d : D} (s : a ≅ b) (t : Q.obj y ≅ d)
    {h : x ⟶ z} {f : x ⟶ y} {g : y ⟶ z}
    {r : a ⟶ Q.obj x} {j : a ⟶ c} {q : c ⟶ Q.obj y} {k : c ⟶ d}
    (p : h = f ≫ g) (m : j ≫ q = r ≫ Q.map f) (n : q ≫ t.hom = k) :
    s.inv ≫ r ≫ Q.map h =
      (s.inv ≫ j ≫ k) ≫ t.inv ≫ Q.map g := by
  rw [p, Q.map_comp, ← Category.assoc r, ← m, ← n]
  simp

lemma lens_green (u : U.Green) :
    (lens M n B U).hom =
      (prism ((F).atIso (viaLoc R B u))).hom ≫
        Tray.fold.map (focus M .absolute n B u).hom := by
  have a := route P (i U) ((R.applyReps (p.val ^ n) _).app (inlet R p n B u))
    (curtain_at M n B u)
    ((v).hom.naturality ((F).atIso (viaLoc R B u)).hom)
    (vault_rep (M.le_plus n B.s) (M.plus_le n B.s) _)
  exact a

section Light

variable (E : Set ℝ)

omit [Fintype I] [LinearOrder I] in
lemma clock_palette :
    ((M.clock n E).hom : End _) ∈
       (Subring.centralizer ((R.paletteMod (p.val ^ n) B.ord.s) : Set _) :
          Subring (End (R.Wmod (p.val ^ n)))) := by
  rw [M.clock_apply]
  intro f h
  exact (M.knotAllClear n B.s _).commute (M.le_plus n B.s h)

def shade : End (H).X :=
  lamp (M.clock n E).hom (clock_palette M n B E) ((F).mat B.ord)

lemma shade_code : (H).code (Γmap (shade M n B E)) = M.clock n E :=
  (H).decode.mp (lamp_meter (M.clock n E).hom (clock_palette M n B E) ((F).unitPt B.ord))

private lemma shade_green (u : U.Green) :
    (Γmap (shade M n B E)).app U ≫ (lens M n B U).hom =
      (lens M n B U).hom ≫ ((Window.sun R p n B.booth E).app (hang R.ref U)).hom := by
  let J : inlet R p n B u ⟶ inlet R p n B u :=
    (visor M n B).map ((M.knotAllClear n B.s (Events.taut _ _ E)).center.app (Origin.midst M n B u))
  have m : (lampRead (M.clock n E).hom (clock_palette M n B E)).app
      ((F).here ((viaLoc R B u).on _)) = (R.read _ _).map J := by
    refine congrArg (R.evalMod _).map ((lampRinse ..).unique ?_)
    rw [M.clock_apply]
    rfl
  have g := Origin.glass_knotAll M n B u (Events.taut _ _ E)
  rw [wave_eq, Daylight.signal_taut] at g
  have h := glass_naturality R p p n B u u J _ g
  unfold shade
  rw [lens_green M n B u]
  have a := prism_lamp ((F).atIso (viaLoc R B u)) _ (clock_palette M n B E)
  rw [m] at a
  have b := CommSq.vert_comp ⟨a⟩ ⟨h⟩
  exact b.w

private lemma descend {C : Type*} [Category* C] {a b c d : C}
    (j : a ≅ b) (k : c ≅ d) {f : a ⟶ c} {g : b ⟶ d}
    {p : a ⟶ a} {q : b ⟶ b} {r : c ⟶ c} {s : d ⟶ d} (m : Mono f)
    (i' : f ≫ k.hom = j.hom ≫ g)
    (first : f ≫ r = p ≫ f) (last : g ≫ s = q ≫ g)
    (e : r ≫ k.hom = k.hom ≫ s) :
    p ≫ j.hom = j.hom ≫ q := by
  have : Mono g := by
    rw [show g = j.inv ≫ f ≫ k.hom by rw [i', Iso.inv_hom_id_assoc]]
    infer_instance
  rw [← cancel_mono g, Category.assoc, Category.assoc, ← i', ← Category.assoc, ← first,
    Category.assoc, e, ← Category.assoc, i', Category.assoc, last]

lemma lens_shade (U : Plain I) :
    (Γmap (shade M n B E)).app U ≫ (lens M n B U).hom =
      (lens M n B U).hom ≫ ((Window.sun R p n B.booth E).app (hang R.ref U)).hom := by
  obtain ⟨T, l, t, w⟩ := U.exists_null_ge_wideWith 0
  let f := homOfLE ((hang_le R.ref _ _).mpr l)
  exact descend (lens M n B U) (lens M n B T) ((H).mono (homOfLE l))
    (lens_natural M n B l)
    ((Γmap (shade M n B E)).naturality _)
    (congrArg (·.hom) ((Window.sun R p n B.booth E).naturality f))
    (shade_green M n B E ⟨t, w.le_width⟩)

end Light

def spot : W R p n ≅ (V).obj (hang R.ref (.base R.ref)) :=
  ObjectProperty.isoMk _ ((H).ticket ≪≫ lens M n B _)

lemma spot_clock (E : Set ℝ) : (M.clock n E).coeHom =
    (spot M n B).hom ≫ ((Window.sun R p n B.booth E).app _)
      ≫ (spot M n B).inv := by
  rw [← cancel_mono (spot M n B).hom, Category.assoc, Category.assoc, Iso.inv_hom_id,
    Category.comp_id]
  apply ObjectProperty.hom_ext
  change (M.clock n E).hom ≫ (H).ticket.hom ≫ (lens M n B _).hom = (_ ≫ _) ≫ _
  rw [← Category.assoc, (H).decode.mpr (shade_code M n B E), Category.assoc,
    lens_shade, Category.assoc]

open scoped RankMetric

lemma clock_data : (M.clock n).IsCountablyAdditive ∧
    M.clock n (Set.Ico 0 (Phase.period p)) = 1 := by
  let C : Block z (Fin 0) := ⟨Function.Embedding.ofIsEmpty, ∅, fun j => Fin.elim0 j⟩
  constructor
  · intro s hs hm
    change Tendsto (fun k => (M.clock n (s k)).coeHom) _ (𝓝 (M.clock n _).coeHom)
    simp only [spot_clock M n C]
    exact ((RankMetric.continuous_comp.tendsto _).comp (tendsto_const_nhds.prodMk_nhds
      ((RankMetric.continuous_comp.tendsto _).comp
        ((Window.sun_countable _ _ _ _ _ hs hm).prodMk_nhds tendsto_const_nhds))))
  · change (M.clock n _).coeHom = _
    rw [spot_clock M n C, Window.range]
    change _ ≫ 𝟙 _ ≫ _ = _
    rw [Category.id_comp, Iso.hom_inv_id]
    rfl

/-- The clock acts on ordinary measured sections (without z in the block),
uniquely by passive coordinate. -/
def ticks : Events ℝ (End Y) where
  toFun E := Γmap (shade M n B E)
  not_measurable' h := (H).injective (by rw [shade_code, map_zero]; exact (M.clock n).not_measurable h)
  univ' := (H).injective (by rw [shade_code, map_one, Events.univ])
  compl' h := (H).injective (by rw [shade_code, map_sub, map_one, shade_code, Events.compl _ h])
  inter' h k := (H).injective (by rw [shade_code, map_mul, shade_code, shade_code, Events.inter _ h k])

lemma ticks_code (E : Set ℝ) : (H).code (ticks M n B E) = M.clock n E :=
  shade_code M n B E

lemma lens_ticks (U : Plain I) (E : Set ℝ) :
    (ticks M n B E).app U ≫ (lens M n B U).hom =
      (lens M n B U).hom ≫ ((Window.sun R p n B.booth E).app (hang R.ref U)).hom :=
  lens_shade M n B E U

end BSD.P3.Timepiece.Escapement

end

end OAI.NumberTheory.BirchSwinnertonDyer
