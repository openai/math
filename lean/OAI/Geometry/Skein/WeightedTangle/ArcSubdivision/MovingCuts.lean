import OAI.Geometry.Skein.WeightedTangle.ArcSubdivision.LocalConnectivity

/-!
Compatible choices throughout a parameter family identify the transports assigned by common moving
refinements.
-/

namespace OAI.Geometry.Skein.WeightedTangle

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option genInjectivity false

open Manifold.Gluing Set Function Filter _root_.Topology PhasedTangle FramedFamily
open TangleCategory (Frame support pullFrame)

namespace ArcSubdivision
open Subdivision
open Cylinder (PlacementPiecewiseSmooth)
open PortAction _root_.CategoryTheory

open OAI.Topology.Prism

variable {M : Manifold.Collars.CollaredPiece 2} {P Q : Topology.Prism}
  {I : Type} [Finite I] {L : I → Manifold.Collars.CollaredPiece 2}
  {s : WeightedTangle.Site M} {t : ∀ i, WeightedTangle.Site (L i)} {A : RegularOp t s}
  {X : Manifold.Collars.OrientedManifold 3} (B : DoubledChamber M X)
  {C : Type} [Category.{0} C] (S : Subdivision.Diagram arcModels A C)

variable (A) in abbrev MovingSeams (P : Topology.Prism) := CompatibleSeams (fun _ : P => A)

abbrev movingSeamsPt (T : MovingSeams A P) (p : P) : MovingSeams A unit :=
  T.res (const unit p)

def movingSeams (D : Cutting arcModels A) : MovingSeams A unit :=
  seamSystem (D.const unit)

lemma movingSeams_pt (D : MovingCuts P arcModels A) (p : P) :
    movingSeams (D.pt p) = movingSeamsPt (seamSystem D) p :=
  seamSystem_res D (const unit p)

omit [Finite I] in
lemma movingSeams_unit (T : MovingSeams A unit) (x : unit) :
    movingSeamsPt T x = T := by
  have e : Topology.Prism.const unit x = 𝟙 unit := ext (fun _ => unit_eq _ _)
  rw [movingSeamsPt, e, SeamSystem.res_id]

variable {D E F G H : Cutting arcModels A}

def agrees (D E : Cutting arcModels A) :=
  Agree unit.point (D.const unit) (E.const unit)

def cuts (D : Cutting arcModels A) :=
  marks (D.const unit) unit.point

lemma cuts_fin (D : Cutting arcModels A) : (cuts D).Finite :=
  marks_finite ..

lemma agrees_symm (h : agrees D E) : agrees E D :=
  Agree.symm h

lemma agrees_of (f : Refine D E) : agrees D E :=
  Agree.sub .refl (finer_const.mpr f)

lemma movingSeams_eq (f : Refine D E) : movingSeams D = movingSeams E :=
  (finer_const.mpr f).preserves

include B in
lemma fresh_star (T : MovingSeams A unit) (L : List (Cutting arcModels A)) :
    ∃ D, movingSeams D = T ∧ ∀ E ∈ L, T = movingSeams E → agrees D E := by
  have y := (List.finite_toSet L).biUnion (fun E _ => cuts_fin E)
  obtain ⟨_, u, F⟩ := fresh_localPlot B (RegularOpPlot.const A) unit.point T y
  obtain ⟨D, d, h⟩ := F (const unit unit.point) (fun _ => mem_of_mem_nhds u)
  have t : movingSeams (D.pt unit.point) = T := by
    rw [movingSeams_pt, d, movingSeams_unit]
    exact movingSeams_unit _ _
  refine ⟨_, t, fun E m e => Agree.of_intersection_subset (t.trans e) ?_⟩
  rintro x ⟨a, b⟩
  exact h unit.point rfl ⟨a, mem_iUnion₂.mpr ⟨E, m, b⟩⟩

include B in
lemma common_star (w : agrees D E) (L : List (Cutting arcModels A)) :
    ∃ F, Refine D F ∧ Refine E F ∧
      ∀ G ∈ L, agrees D G → agrees E G → agrees F G := by
  have y := (List.finite_toSet L).biUnion (fun E _ => cuts_fin E)
  obtain ⟨_, u, J⟩ := common_localPlot B (RegularOpPlot.const A) w y
  obtain ⟨R, d, e, h⟩ := J (const unit unit.point) (fun _ => mem_of_mem_nhds u)
  let F := R.pt unit.point
  have l : Refine D F := d.grows.pt unit.point
  have r : Refine E F := e.grows.pt unit.point
  refine ⟨F, l, r, ?_⟩

  intro G m a b k g f t v
  rcases h unit.point rfl ⟨f.marks,mem_iUnion₂.mpr ⟨G,m,v.symm ▸ t.marks⟩⟩ with z|z
  · exact a _ _ (Agree.force (agrees_symm (agrees_of l)) f z) t v
  · exact b _ _ (Agree.force (agrees_symm (agrees_of r)) f z) t v

include B in
lemma common_pair (w : agrees D E) : ∃ F, Refine D F ∧ Refine E F :=
  let ⟨F, l, r, _⟩ := common_star B w []
  ⟨F, l, r⟩

section
variable {x y z : C}

lemma iso_cancel (g : y ≅ z) {f h : x ≅ y}
    (e : f ≪≫ g = h ≪≫ g) : f = h := by
  have := congrArg (fun k => k ≪≫ g.symm) e
  rwa [Iso.trans_assoc, Iso.trans_assoc, Iso.self_symm_id,
    Iso.trans_refl, Iso.trans_refl] at this

lemma bridge_iso (f : x ≅ y) (g : z ≅ y) :
    (f ≪≫ g.symm) ≪≫ g = f := by
  rw [Iso.trans_assoc, Iso.symm_self_id, Iso.trans_refl]

end

def commonRefinementIso (l : Refine D F) (r : Refine E F) :=
  S.finer l ≪≫ (S.finer r).symm

omit [Finite I] in
lemma commonRefinementIso_up (l : Refine D F) (r : Refine E F)
    (i : Refine D G) (j : Refine E G) (k : Refine F G) :
    commonRefinementIso S l r = commonRefinementIso S i j := by
  apply iso_cancel (S.finer j)
  unfold commonRefinementIso
  rw [bridge_iso, ← S.triangle r k j, ← Iso.trans_assoc, bridge_iso, S.triangle l k i]

include B

lemma commonRefinementIso_agree (l : Refine D F) (r : Refine E F)
    (i : Refine D G) (j : Refine E G) (h : agrees F G) :
    commonRefinementIso S l r = commonRefinementIso S i j :=
  let ⟨_, u, v⟩ := common_pair B h
  let a := refine_trans l u
  let b := refine_trans r u
  (commonRefinementIso_up S l r a b u).trans (commonRefinementIso_up S i j a b v).symm

lemma commonRefinementIso_equal (w : agrees D E) (l : Refine D F) (r : Refine E F)
    (i : Refine D G) (j : Refine E G) :
    commonRefinementIso S l r = commonRefinementIso S i j := by
  obtain ⟨H, a, b, k⟩ := common_star B w [F, G]
  exact (commonRefinementIso_agree B S a b l r (k F (by simp) (agrees_of l)
        (agrees_of r))).symm.trans
    (commonRefinementIso_agree B S a b i j (k G (by simp) (agrees_of i) (agrees_of j)))

def refinementIso (w : agrees D E) : S.val D ≅ S.val E :=
  commonRefinementIso S (common_pair B w).choose_spec.1 (common_pair B w).choose_spec.2

lemma refinementIso_tip (w : agrees D E) (l : Refine D F) (r : Refine E F) :
    refinementIso B S w ≪≫ S.finer r = S.finer l := by
  rw [show refinementIso B S w = commonRefinementIso S l r from commonRefinementIso_equal B S w _ _
      l r]
  exact bridge_iso ..

lemma refinementIso_finer (w : agrees D E) (l : Refine D E) :
    refinementIso B S w = S.finer l :=
  iso_cancel (S.finer refine_refl)
    ((refinementIso_tip B S w l refine_refl).trans (S.triangle l refine_refl l).symm)

lemma refinementIso_trans (a : agrees D E) (b : agrees E F) (c : agrees D F) :
    refinementIso B S a ≪≫ refinementIso B S b = refinementIso B S c := by
  obtain ⟨G, d, e, h⟩ := common_star B a [F]
  obtain ⟨H, g, f⟩ := common_pair B (h F (by simp) c b)
  apply iso_cancel (S.finer f)
  rw [Iso.trans_assoc,
    refinementIso_tip B S b (refine_trans e g) f,
    refinementIso_tip B S a (refine_trans d g),
    refinementIso_tip B S c (refine_trans d g)]

include B in
lemma movingSeams_agree (w : agrees D E) : movingSeams D = movingSeams E :=
  let ⟨_, l, r⟩ := common_pair B w
  (movingSeams_eq l).trans (movingSeams_eq r).symm

def comparisonIso (l : agrees D F) (r : agrees E F) :=
  refinementIso B S l ≪≫ (refinementIso B S r).symm

lemma comparisonIso_up (l : agrees D F) (r : agrees E F)
    (i : agrees D G) (j : agrees E G) (k : agrees F G) :
    comparisonIso B S l r = comparisonIso B S i j := by
  apply iso_cancel (refinementIso B S j)
  unfold comparisonIso
  rw [bridge_iso, ← refinementIso_trans B S r k j, ← Iso.trans_assoc, bridge_iso,
      refinementIso_trans B S l k i]

lemma fresh_agrees (T : MovingSeams A unit) (L : List (Cutting arcModels A)) :
    ∃ F, ∀ D ∈ L, T = movingSeams D → agrees D F :=
  let ⟨_, _, h⟩ := fresh_star B T L
  ⟨_, fun d m e => agrees_symm (h d m e)⟩

lemma comparisonIso_equal (w : movingSeams D = movingSeams E)
    (l : agrees D F) (r : agrees E F) (i : agrees D G) (j : agrees E G) :
    comparisonIso B S l r = comparisonIso B S i j := by
  obtain ⟨H, k⟩ := fresh_agrees B (movingSeams D) [D, E, F, G]
  have a := k D (by simp) rfl
  have b := k E (by simp) w
  exact (comparisonIso_up B S l r a b (k F (by simp) (movingSeams_agree B l))).trans
    (comparisonIso_up B S i j a b (k G (by simp) (movingSeams_agree B i))).symm

/-- Fixed-thread comparison. -/
def commonCut (w : movingSeams D = movingSeams E) : S.val D ≅ S.val E :=
  let k := (fresh_agrees B (movingSeams D) [D, E]).choose_spec
  comparisonIso B S (k D (by simp) rfl) (k E (by simp) w)

lemma commonCut_tip (w : movingSeams D = movingSeams E)
    (l : agrees D F) (r : agrees E F) :
    commonCut B S w ≪≫ refinementIso B S r = refinementIso B S l := by
  rw [show commonCut B S w = comparisonIso B S l r from comparisonIso_equal B S w _ _ l r]
  exact bridge_iso ..

lemma commonCut_trans (a : movingSeams D = movingSeams E) (b : movingSeams E = movingSeams F) :
    commonCut B S a ≪≫ commonCut B S b = commonCut B S (a.trans b) := by
  obtain ⟨_, k⟩ := fresh_agrees B (movingSeams D) [D, E, F]
  have d := k D (by simp) rfl
  have e := k E (by simp) a
  have f := k F (by simp) (a.trans b)
  apply iso_cancel (refinementIso B S f)
  rw [Iso.trans_assoc, commonCut_tip B S b e, commonCut_tip B S a d, commonCut_tip B S _ d]

lemma commonCut_refl (D : Cutting arcModels A) :
    commonCut B S (D := D) rfl = Iso.refl _ :=
  iso_cancel (commonCut B S rfl) ((commonCut_trans B S rfl rfl).trans (Iso.refl_trans _).symm)

lemma commonCut_finer (l : Refine D E) :
    commonCut B S (movingSeams_eq l) = S.finer l := by
  rw [← refinementIso_finer B S (agrees_of l) l]
  have e : agrees E E := Agree.refl
  exact iso_cancel (refinementIso B S e)
    ((commonCut_tip B S _ (agrees_of l) e).trans (refinementIso_trans B S _ _ _).symm)

structure Trivialization (Y : C) where
  base : MovingSeams A unit
  iso (D : Cutting arcModels A) : movingSeams D = base → (S.val D ≅ Y)
  law : ∀ (D E) (d : movingSeams D = base) (e : movingSeams E = base),
    commonCut B S (d.trans e.symm) ≪≫ iso E e = iso D d

section
variable {Y : C}

def trivializeOfIso (D : Cutting arcModels A) (i : S.val D ≅ Y) : Trivialization B S Y where
  base := movingSeams D
  iso _ e := commonCut B S e ≪≫ i
  law _ _ _ _ := by rw [← Iso.trans_assoc,commonCut_trans]

lemma trivializeOfIso_iso (D : Cutting arcModels A) (i : S.val D ≅ Y) :
    (trivializeOfIso B S D i).iso D rfl = i :=
  (congrArg (· ≪≫ i) (commonCut_refl B S D)).trans (Iso.refl_trans _)

end

variable {B S} {Y : C}

lemma Trivialization.trivializeOfIso_eq (s : Trivialization B S Y) {D : Cutting arcModels A}
    (d : movingSeams D = s.base) :
    trivializeOfIso B S D (s.iso D d) = s := by
  obtain ⟨T, i, h⟩ := s
  change movingSeams D = T at d
  subst T
  have e : (fun E d => commonCut B S d ≪≫ i D rfl) = i :=
    funext fun E => funext fun d => h E D d rfl
  dsimp [trivializeOfIso]
  congr

lemma Trivialization.unique {s t : Trivialization B S Y} {D : Cutting arcModels A}
    (d : movingSeams D = s.base) (e : movingSeams D = t.base)
    (h : s.iso D d = t.iso D e) : s = t :=
  (s.trivializeOfIso_eq d).symm.trans ((congrArg _ h).trans (t.trivializeOfIso_eq e))

section
variable {x y z : C}

omit B in
lemma iso_comp_inj (f : x ≅ y) (g : y ≅ z) (h : y ≅ z) :
    f ≪≫ g = f ≪≫ h ↔ g = h :=
  ⟨fun e => by rw [← Iso.refl_trans g, ← Iso.refl_trans h, ← Iso.symm_self_id f,
    Iso.trans_assoc, Iso.trans_assoc, e], fun e => e ▸ rfl⟩

end

variable (D : MovingCuts P arcModels A) (s : P → Trivialization B S Y)

/-- States linked along a slide. -/
structure CompatibleOver (p q : P) : Prop where
  left : movingSeams (D.pt p) = (s p).base
  right : movingSeams (D.pt q) = (s q).base
  eq (h k) : S.move D p q ≪≫ (s q).iso _ k = (s p).iso _ h

variable {D s} {p q z : P}

lemma CompatibleOver.trans (a : CompatibleOver D s p q) (b : CompatibleOver D s q z) :
    CompatibleOver D s p z where
  left := a.left
  right := b.right
  eq h k := by rw [← S.move_trans D p q z, Iso.trans_assoc, b.eq b.left, a.eq h]

omit B [Finite I] in
lemma move_here (S : Subdivision.Diagram arcModels A C) (D : MovingCuts P arcModels A) (p : P) :
    S.move D p p = Iso.refl _ :=
  iso_cancel (S.move D p p) ((S.move_trans _ _ _ _).trans (Iso.refl_trans _).symm)

lemma CompatibleOver.symm (a : CompatibleOver D s p q) : CompatibleOver D s q p where
  left := a.right
  right := a.left
  eq h k := by rw [← a.eq _ h, ← Iso.trans_assoc, S.move_trans, move_here, Iso.refl_trans]

lemma compatibleOver_res {f : Q ⟶ P} {x y : Q} :
    CompatibleOver (D.res f) (fun z => s (f z)) x y ↔ CompatibleOver D s (f x) (f y) := by
  constructor
  · rintro ⟨l, r, e⟩; exact ⟨l, r, fun h k => by rw [← S.move_res]; exact e h k⟩
  · rintro ⟨l, r, e⟩; exact ⟨l, r, fun h k => by rw [S.move_res]; exact e h k⟩

lemma CompatibleOver.unique {t} (a : CompatibleOver D s p q) (b : CompatibleOver D t p q)
    (e : s p = t p) : s q = t q := by
  have i : (s p).iso _ a.left = (t p).iso _ b.left := by
    generalize_proofs h k
    revert h k
    rw [e]; intros; rfl
  exact Trivialization.unique a.right b.right
    ((iso_comp_inj (S.move D p q) _ _).mp ((a.eq a.left _).trans (i.trans (b.eq b.left _).symm)))

lemma Trivialization.finer {D E : Cutting arcModels A} (u : Trivialization B S Y)
    (l : Refine D E) (d : movingSeams D = u.base) (e : movingSeams E = u.base) :
    S.finer l ≪≫ u.iso _ e = u.iso _ d := by
  rw [← commonCut_finer B S l]; exact u.law _ _ d e

variable {E : MovingCuts P arcModels A}

lemma compatibleOver_grows (h : RefinesFamily D E) :
    CompatibleOver D s p q ↔ CompatibleOver E s p q := by
  constructor
  · rintro ⟨l, r, k⟩
    refine ⟨(movingSeams_eq (h.pt p)).symm.trans l, (movingSeams_eq (h.pt q)).symm.trans r, ?_⟩
    intro x y
    rw [← iso_comp_inj (S.finer (h.pt p)), ← Iso.trans_assoc, S.square h, Iso.trans_assoc,
      Trivialization.finer _ _ r, Trivialization.finer _ _ l, k l]
  · rintro ⟨l, r, k⟩
    refine ⟨(movingSeams_eq (h.pt p)).trans l, (movingSeams_eq (h.pt q)).trans r, ?_⟩
    intro x y
    rw [← Trivialization.finer _ (h.pt q) y r, ← Iso.trans_assoc, ← S.square h,
      Iso.trans_assoc, k l, Trivialization.finer _ _ x]

lemma compatibleOver_refinementConnected (h : RefinementConnected D E) :
    CompatibleOver D s p q ↔ CompatibleOver E s p q := by
  induction h with
  | rel _ _ g => exact compatibleOver_grows g.grows
  | refl => rfl
  | symm _ _ _ k => exact k.symm
  | trans _ _ _ _ _ k u => exact k.trans u

def CompatibleThroughout (D : MovingCuts P arcModels A) (s : P → Trivialization B S Y) :=
  ∀ p q, CompatibleOver D s p q

lemma CompatibleThroughout.res (h : CompatibleThroughout D s) (r : Q ⟶ P) :
    CompatibleThroughout (D.res r) (fun x => s (r x)) :=
  fun _ _ => compatibleOver_res.mpr (h _ _)

lemma CompatibleThroughout.of_local (h : ∀ p, Loc p (fun f =>
      CompatibleThroughout (D.res f) (fun x => s (f x)))) :
    CompatibleThroughout D s := by
  refine propagate (R := CompatibleOver D s) ?_ (fun _ _ => CompatibleOver.symm)
    (fun _ _ _ => CompatibleOver.trans)
  intro p
  obtain ⟨_, u, H⟩ := h p
  obtain ⟨f, m, n⟩ := exists_local_reparam u
  filter_upwards [n] with q e
  have a := compatibleOver_res.mp (H f m p q)
  rwa [n.self_of_nhds, e] at a

lemma CompatibleThroughout.switch (h : CompatibleThroughout D s) (e : seamSystem D = seamSystem E) :
    CompatibleThroughout E s := by
  apply CompatibleThroughout.of_local
  intro p
  obtain ⟨_, u, H⟩ := line_refinementConnected B (RegularOpPlot.const A) p e
  exact ⟨_, u, fun r m p q => (compatibleOver_refinementConnected (H r m)).mp (h.res r p q)⟩

lemma CompatibleThroughout.base (h : CompatibleThroughout D s) (p : P) :
    (s p).base = movingSeamsPt (seamSystem D) p :=
  ((h p p).left).symm.trans (movingSeams_pt D p)

lemma compatibleThroughout_exists (D : MovingCuts P arcModels A) (o : Trivialization B S Y) (p)
    (e : movingSeamsPt (seamSystem D) p = o.base) :
    ∃ s, CompatibleThroughout D s ∧ s p = o := by
  let i := o.iso _ ((movingSeams_pt D p).trans e)
  refine ⟨fun q => trivializeOfIso B S (D.pt q) (S.move D q p ≪≫ i), ?_, ?_⟩
  · intro x y
    exact ⟨rfl, rfl, fun h k => by
      rw [trivializeOfIso_iso, trivializeOfIso_iso, ← Iso.trans_assoc, S.move_trans]⟩
  dsimp only
  rw [move_here, Iso.refl_trans]
  exact o.trivializeOfIso_eq _

lemma compatibleThroughout_const (D : Cutting arcModels A) (o : Trivialization B S Y)
    (P : Topology.Prism)
    (e : movingSeams D = o.base) :
    CompatibleThroughout (D.const P) (fun _ => o) := by
  intro p q
  refine ⟨e, e, ?_⟩
  have u : S.move (D.const P) p q = Iso.refl (S.val D) :=
    (S.move_res (D.const P) (const P p) p q).trans (move_here ..)
  intro _ _
  rw [u]
  exact Iso.refl_trans (o.iso D e)

end ArcSubdivision

end

end OAI.Geometry.Skein.WeightedTangle
