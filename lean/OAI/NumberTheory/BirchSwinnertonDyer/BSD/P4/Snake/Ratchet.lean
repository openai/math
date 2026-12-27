module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Snake.Escalator
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Snake.Reel
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Tail.Cell
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.StdD

/-!
# Suffix-filtration ratchet for coevaluation stages

One rung at stage j consists of an exact sequence W→T→Q of face
diagrams, with map T→D such that W→D vanishes on faces of
degree ≥ j−1. For k ≥ j−1 the map hence descends to [k]Q→D,
where [k] means restricted to faces of degree ≥ k.

We call the rung clear if the descent dies on derived total for
k=j. Given a map to a clear rung at stage j+1, if the induced Q
map dies in derived at each face individually, then our stage
is also clear.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits BSD.SharedCat



namespace BSD.P4.Snake.Ratchet

variable {I : Type*} [Preorder I]
  {C : Type*} [Category* C] [Abelian C]
  {c : Cell I} (u : Monotone c.deg)
  (X Y Z : ChDiagram I C)

def late : Tail X :=
  (Tail.spike X 0).diagonal (fun i => c.deg i + 0)
    (fun f => add_le_add_left (u (leOfHom f)) _)

lemma jump (i : I) : ((late u X).atObj i).Jump (c.deg i) := by
  rw [show c.deg i = c.deg i+0+0 by omega]
  exact ((Tail.spike_jump X 0).map ((evaluation _ _).obj i)).offset (c.deg i+0)

lemma quiet : (late u X).Quiet c :=
  Tail.diagonal_quiet _ _ _ u

variable {X Y Z}

lemma whole {i k} (h : k ≤ c.deg i) : IsIso (((late u X).inc k).app i) :=
  (jump u X i).top _ h

lemma small {i k} (h : c.deg i < k) : IsZero (((late u X).F k).obj i) :=
  (jump u X i).bot _ h

lemma dies {f : X ⟶ Y} (k) (h : ∀ i, k ≤ c.deg i → f.app i = 0) :
    (late u X).inc k ≫ f = 0 := by
  apply NatTrans.ext; funext i
  rcases le_or_gt k (c.deg i) with hi|hi
  · rw [NatTrans.comp_app, h i hi, comp_zero]; rfl
  exact (small u hi).eq_of_src ..

def pass (f : X ⟶ Y) : (late u X).Map (late u Y) f where
  level k := ((late u Y).row k).lift ((late u X).inc k ≫ f) (by
    rw [Category.assoc]
    refine dies _ _ fun i hi => ?_
    have h := (((late u Y).row k).app i).isIso_f_iff.mp (whole u hi)
    exact h.eq_of_tgt ..)
  level_inc _ := IsSES.lift_f _ _ _

private lemma empty {A : Type*} [Category* A] [Abelian A] {X Y Z : A}
    (f : X ⟶ Y) (g : Y ⟶ Z)
    (x : IsZero X) (y : IsZero Y) (z : IsZero Z) : IsSES f g := by
  have := x.isIso y f
  have e := (IsSES.cokernel f).isIso_f_iff.mp inferInstance
  exact (IsSES.cokernel f).of_iso (Iso.refl _) (Iso.refl _) (e.iso z)
    (x.eq_of_src ..) (y.eq_of_src ..)

def porch (X : ChDiagram I C) {k i} (hi : k ≤ c.deg i) :=
  have := whole (X := X) u hi
  (asIso (((late u X).inc k).app i)).symm

lemma porch_level (f : X ⟶ Y) {k i} (hi : k ≤ c.deg i) :
    (porch u X hi).hom ≫ ((pass u f).level k).app i =
      f.app i ≫ (porch u Y hi).hom := by
  rw [← cancel_epi (porch u X hi).inv, Iso.inv_hom_id_assoc,
    ← cancel_mono (porch u Y hi).inv, Category.assoc, Category.assoc,
    Iso.hom_inv_id, Category.comp_id]
  exact NatTrans.congr_app ((pass u f).level_inc k) i

lemma ses {f : X ⟶ Y} {g : Y ⟶ Z} (h : IsSES f g) (k) :
    IsSES ((pass u f).level k) ((pass u g).level k) := by
  refine .of_app fun i => ?_
  rcases le_or_gt k (c.deg i) with hi|hi
  · exact (h.app i).of_iso _ _ _ (porch_level u f hi) (porch_level u g hi)
  exact empty _ _ (small u hi) (small u hi) (small u hi)

lemma dies_gr (f : X ⟶ Y) (k i)
    (h : k = c.deg i → locD.map (f.app i) = 0) :
    locD.map (((pass u f).gr k).app i) = 0 := by
  by_cases hi : k = c.deg i
  · have : IsIso (((late u X).proj k).app i) := (jump u X i).proj_iso k hi.ge
    rw [← cancel_epi (locD.map (((late u X).proj k).app i)), comp_zero,
      ← locD.map_comp, ← NatTrans.comp_app, Tail.Map.proj_gr, NatTrans.comp_app,
      ← cancel_epi (locD.map (porch u X hi.le).hom), comp_zero,
      ← locD.map_comp, ← Category.assoc, porch_level, Category.assoc,
      locD.map_comp, h hi, zero_comp]
  exact (locD.map_isZero ((jump u X i).zero k hi)).eq_of_src ..

lemma shift {A B : CochainComplex C ℤ} (f : A ⟶ B) (h : locD.map f = 0) (k : ℤ) :
    locD.map (f⟦k⟧') = 0 := by
  erw [← cancel_mono ((locD.commShiftIso k).hom.app B), locD.commShiftIso_hom_naturality,
    h, Functor.map_zero, comp_zero, zero_comp]

section
variable [Finite I]

abbrev gather (c : Cell I) : ChDiagram I C ⥤ StdD C :=
  c.totalFunctor ⋙ locD

lemma hush (f : X ⟶ Y) (h : ∀ i, locD.map (f.app i) = 0) (s : c.Mute X) (t : c.Mute Y) :
    (gather c).map f = 0 := by
  refine (t.parts.map locD).π_ext fun i => ?_
  change locD.map (c.totalMap f) ≫ locD.map (t.π i) = _
  erw [← locD.map_comp, s.naturality, locD.map_comp, shift _ (h _), comp_zero, zero_comp]

lemma hush_gr (f : X ⟶ Y) (k)
    (h : ∀ i, k = c.deg i → locD.map (f.app i) = 0) :
    (gather c).map ((pass u f).gr k) = 0 :=
  hush _ (fun i => dies_gr _ f k i (h i)) (quiet _ _ _) (quiet _ _ _)

lemma desc {f : X ⟶ Y} {g : Y ⟶ Z} (e : IsSES f g) {D : StdD C}
    (y : (gather c).obj Y ⟶ D) (h : (gather c).map f ≫ y = 0) :
    ∃ z, y = (gather c).map g ≫ z :=
  StdD.sesDesc (e.map c.totalFunctor) y h

end

/-- A single obstruction rung. -/
structure Rung (c : Cell I) (D : ChDiagram I C) (j : ℤ) where
  W : ChDiagram I C
  T : ChDiagram I C
  Q : ChDiagram I C
  back : W ⟶ T
  π : T ⟶ Q
  row : IsSES back π
  emit : T ⟶ D
  zero (i) (hi : j ≤ c.deg i + 1) : (back ≫ emit).app i = 0

variable {D : ChDiagram I C} {j j' k l : ℤ}

namespace Rung

variable (R : Rung c D j)

def slate (h : j ≤ k+1) : (late u R.Q).F k ⟶ D :=
  (ses u R.row k).desc ((late u R.T).inc k ≫ R.emit) (by
    rw [Tail.Map.level_inc_assoc]
    apply dies
    exact fun i hi => R.zero i (by omega))

@[reassoc] lemma π_slate (h : j ≤ k+1) :
    (pass u R.π).level k ≫ R.slate u h = (late u R.T).inc k ≫ R.emit :=
  (ses u R.row k).g_desc ..

lemma weak (h : j ≤ k+1) (v : k ≤ l) :
    (late u R.Q).weak v ≫ R.slate u h = R.slate u (show j ≤ l+1 by omega) := by
  have := (ses u R.row l).epi
  rw [← cancel_epi ((pass u R.π).level l), ← Tail.Map.weak_assoc, π_slate,
    π_slate, Tail.weak_inc_assoc]

variable (S : Rung c D j')

lemma wave (t : R.T ⟶ S.T) (q : R.Q ⟶ S.Q)
    (square : t ≫ S.π = R.π ≫ q) (agree : t ≫ S.emit = R.emit)
    (r : j ≤ k+1) (s : j' ≤ k+1) :
    (pass u q).level k ≫ S.slate u s = R.slate u r := by
  have := (ses u R.row k).epi
  have e : (pass u R.π).level k ≫ (pass u q).level k =
      (pass u t).level k ≫ (pass u S.π).level k := by
    rw [← cancel_mono ((late u S.Q).inc k), Category.assoc, Category.assoc,
      Tail.Map.level_inc, Tail.Map.level_inc, Tail.Map.level_inc_assoc,
      Tail.Map.level_inc_assoc, square]
  rw [← cancel_epi ((pass u R.π).level k), ← Category.assoc, e, Category.assoc,
    π_slate, π_slate, Tail.Map.level_inc_assoc, agree]

variable [Finite I]

def Clear : Prop :=
  (gather c).map (R.slate u (show j ≤ j+1 by omega)) = 0

lemma last (h : ∀ i, c.deg i < j) : R.Clear u := by
  have z : IsZero ((late u R.Q).F j) :=
    (Functor.isZero_iff _).mpr fun i => small u (h i)
  exact ((gather c).map_isZero z).eq_of_src ..

lemma first (h : ∀ i, j ≤ c.deg i) (w : R.Clear u) :
    (gather c).map R.emit = 0 := by
  have : IsIso ((late u R.T).inc j) :=
    @NatIso.isIso_of_isIso_app _ _ _ _ _ _ _ (fun i => whole u (h i))
  unfold Clear at w
  rw [← cancel_epi ((gather c).map ((late u R.T).inc j)),
    ← (gather c).map_comp, ← R.π_slate u (by omega), (gather c).map_comp,
    w, comp_zero, comp_zero]

lemma prior (adj : j + 1 = j')
    (t : R.T ⟶ S.T) (q : R.Q ⟶ S.Q)
    (square : t ≫ S.π = R.π ≫ q) (agree : t ≫ S.emit = R.emit)
    (pad : ∀ i, j = c.deg i → locD.map (q.app i) = 0)
    (h : S.Clear u) : R.Clear u := by
  subst j'
  obtain ⟨z,e⟩ := desc ((late u S.Q).ses j) ((gather c).map (S.slate u le_rfl)) (by
    rw [← (gather c).map_comp, weak]
    exact h)
  rw [Clear, ← R.wave u S t q square agree _ le_rfl, (gather c).map_comp, e,
    ← Category.assoc, ← (gather c).map_comp, ← Tail.Map.proj_gr,
    (gather c).map_comp, hush_gr _ _ _ pad, comp_zero, zero_comp]

end Rung

/-- Target for measuring the obstruction: remove the cutoff level. -/
abbrev target (S : Tail X) (d) (f : X ⟶ Y) :=
  cokernel (S.inc d ≫ f)

abbrev pour (S : Tail X) (d) (f : X ⟶ Y) : Y ⟶ target S d f :=
  cokernel.π _

lemma pours (S : Tail X) (d) (f : X ⟶ Y) (t : Z ⟶ X)
    (i) (h : t.app i ≫ (S.π d).app i = 0) :
    (t ≫ f ≫ pour S d f).app i = 0 := by
  rw [NatTrans.comp_app]
  refine ((S.row d).app i).comp_eq_zero h ?_
  rw [← NatTrans.comp_app, ← Category.assoc, pour, cokernel.condition]
  rfl

variable [Finite I]

lemma sesLift {f : X ⟶ Y} {g : Y ⟶ Z} (e : IsSES f g) {D : StdD C}
    (y : D ⟶ (gather c).obj Y) (h : y ≫ (gather c).map g = 0) :
    ∃ x, y = x ≫ (gather c).map f :=
  StdD.sesLift (e.map c.totalFunctor) y h

/-- The obstruction dies if it dies after passing to the target,
when f has quasi-isomorphic total. -/
lemma retrieve (S : Tail X) (d) (f : X ⟶ Y) (mono : Mono f)
    (q : QuasiIso (c.totalMap f)) {P : StdD C}
    (x : P ⟶ (gather c).obj X)
    (h : (x ≫ (gather c).map f) ≫ (gather c).map (pour S d f) = 0) :
    x ≫ (gather c).map (S.π d) = 0 := by
  have : IsIso ((gather c).map f) := inferInstanceAs (IsIso (locD.map (c.totalMap f)))
  obtain ⟨y,e⟩ := sesLift (IsSES.cokernel (S.inc d ≫ f)) _ h
  rw [(gather c).map_comp, ← Category.assoc, cancel_mono] at e
  rw [e, Category.assoc, ← (gather c).map_comp, (S.row d).zero,
    Functor.map_zero, comp_zero]

end BSD.P4.Snake.Ratchet

/-!
# UpCut from the coevaluation stairs

Apply the ratchet argument with the final enlarged bill, whose back
arrow is still a quasi-isomorphism. Working in positive-face diagrams
lets us use cokernels of monic composites to measure the obstruction,
before taking the total complex.
-/

namespace BSD.P4.Snake

variable {ι T C : Type*} [AddCommGroup T] [Preorder T] [IsOrderedAddMonoid T]
  [Category* C] [Abelian C]
  {S : Scene ι T} {V : Bundle S (CochainComplex C ℤ)}

variable [LinearOrder ι] {I J : Finset ι} {g : S.Tri J} {a : ℕ → ι → Cut T}

namespace Coeval.Stairs
variable {G : NGrid S (CochainComplex C ℤ) I J}
    {E : Coeval G (PosSys.const V g)} (r : E.Stairs a)

variable (m p : ℤ) {j : ℕ}

open Ratchet

lemma peak_lit : QuasiIso r.peak.short.lit := by
  have := G.base.beam_qi
  have := r.peak.pair.beam_qi
  have := r.peak_back
  erw [← quasiIso_iff_comp_left G.base.beam _, r.peak.short.beam_lit]
  exact inferInstanceAs (QuasiIso (r.peak.back.hom.app 0 ≫ r.peak.pair.beam))

abbrev vat := target (G.spool m p) (m+p) r.peak.short.panel

abbrev pour : r.peak.pair.wall ⟶ r.vat m p := Ratchet.pour ..

abbrev rung (hj : j ≤ J.card) : Rung (fan J) (r.vat m p) j where
  W := (G.sub (prefn_subset I j)).base.wall
  T := (r.step hj).pair.wall
  Q := (r.step hj).scalar.wall
  back := (r.step hj).short.panel
  π := (r.step hj).gr.panel
  row := (r.step hj).ses.panel
  emit := (r.rise hj).pair.panel ≫ r.pour m p
  zero i hi := by
    have e : (r.step hj).short.panel ≫ (r.rise hj).pair.panel =
        (G.res (prefn_subset I j)).panel ≫ r.peak.short.panel :=
      congrArg PosSys.Hom.panel (r.rise hj).short
    rw [← Category.assoc, e, Category.assoc]
    exact pours _ _ _ _ i (G.panel_π m p i hi)

lemma clear (hj : j ≤ J.card) : (r.rung m p hj).Clear fan_deg_mono := by
  induction hj using Nat.decreasingInduction with
  | self => exact Rung.last _ _ fan_deg_lt
  | of_succ j hj ih =>
    refine Rung.prior _ _ (r.rung m p hj) (by omega) (r.stride hj).pair.panel
      (r.stride hj).scalar.panel ?_ ?_ (fun i _ => r.stride_pad hj i) ih
    · exact congrArg PosSys.Hom.panel (r.stride hj).gr
    · have e : (r.stride hj).pair.panel ≫ (r.rise hj).pair.panel =
          (r.rise hj.le).pair.panel :=
        congrArg PosSys.Hom.panel (r.pair_comp hj)
      unfold rung
      rw [← Category.assoc, e]

lemma poured :
    locD.map r.peakF ≫ locD.map r.peak.pair.beam ≫
      (gather (fan J)).map (r.pour m p) = 0 := by
  have h0 : 0 ≤ J.card := Nat.zero_le _
  have hz : locD.map (r.rise h0).pair.lit ≫ (gather (fan J)).map (r.pour m p) = 0 := by
    have h : (gather (fan J)).map ((r.rise h0).pair.panel ≫ r.pour m p) = 0 :=
      Rung.first _ (r.rung m p h0) fan_deg_nonneg (r.clear m p h0)
    rw [(gather (fan J)).map_comp] at h
    exact h
  erw [← r.riseF h0, ← locD.map_comp_assoc, Category.assoc, ← (r.rise h0).pair.beam_lit,
    locD.map_comp_assoc, locD.map_comp_assoc _ (r.rise h0).pair.lit, hz, comp_zero, comp_zero]

include r

/-- Cancellation of the obstruction beyond diagonal level d. This
is `Maneuver.UpCut` for the coevaluation span with positive-beam
augmentation and diagonal paired filtration. -/
theorem up (x : locD.obj (V.obj.obj 0) ⟶ locD.obj (G.base.tuple.obj.obj 0))
    (h : x ≫ locD.map (E.back.hom.app 0) = locD.map (E.fwd.hom.app 0)) :
    x ≫ locD.map G.base.beam ≫ locD.map ((G.eddy m p).π (m+p)) = 0 := by
  rw [← Category.assoc]
  refine retrieve (c := fan J) (G.spool m p) (m+p) r.peak.short.panel
    r.peak.ses.panel.mono r.peak_lit _ ?_
  change ((x ≫ locD.map G.base.beam) ≫ locD.map r.peak.short.lit) ≫ _ = _
  erw [Category.assoc x, ← locD.map_comp, r.peak.short.beam_lit,
    locD.map_comp, ← Category.assoc x, r.sync x h, Category.assoc]
  exact r.poured m p

end Coeval.Stairs

end BSD.P4.Snake

end OAI.NumberTheory.BirchSwinnertonDyer
