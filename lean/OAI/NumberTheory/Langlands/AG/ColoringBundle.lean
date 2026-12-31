module

public import OAI.NumberTheory.Langlands.AG.Openness
public import OAI.NumberTheory.Langlands.AG.Picked
public import OAI.NumberTheory.Langlands.AG.Classifier
import OAI.NumberTheory.Langlands.AG.MorphismsClosed
import OAI.NumberTheory.Langlands.AG.ColoringTint
import OAI.NumberTheory.Langlands.AG.Swatch
import OAI.NumberTheory.Langlands.AG.UniversallyClosed
import OAI.NumberTheory.Langlands.AG.Immersion
import OAI.NumberTheory.Langlands.AG.Separated
import OAI.NumberTheory.Langlands.AG.MorphismsFiniteMono

/-!
# The unit palette classifies single clopen pieces
-/

noncomputable section

namespace OAI.NumberTheory.Langlands.AG
open Space _root_.CategoryTheory
variable {k : Type} [CommRing k]
    {X Z : Space k} {f : Z ⟶ X} {α : Type}
    {A B C : CommAlgCat.{0} k}

namespace palette

open colors
variable {J T : Space k}

public lemma Branch_colorable (h : Branch f) : Colorable f :=
  h.finiteMap.affine.isColorable

private lemma classify (h : Branch f) {a : J ⟶ Z} {j : J ⟶ T} {b : T ⟶ X}
    (e : a ≫ f = j ≫ b) (hj : ClosedImm j) (ho : OpenImm (pb.lift a j e)) :
    ∃ c : T ⟶ palette f Unit, c ≫ palette.proj .. = b ∧
      ∀ {A} (t : T A) (z : Z A),
        Picked (c.app t) z () ↔ ∃ v, a.app v = z ∧ j.app v = t := by
  classical
  let u := pb.lift a j e
  have hc : ClosedImm u :=
    ClosedImm.of_comp (f := u) hj (h.finiteMap.pb_snd b).affine.separated
  let D := Set.range (ptMap u)
  let σ (p : (pb f b).Pt) := if p ∈ D then some () else none
  have cl : IsClopen D := ⟨hc.universallyClosed.isClosed_range, ho.isOpen⟩
  have lc : IsLocallyConstant σ := by
    rw [IsLocallyConstant.iff_eventually_eq]
    intro x
    by_cases hx : x ∈ D
    · filter_upwards [cl.isOpen.mem_nhds hx] with y (hy : y ∈ D)
      simp [σ, hx, hy]
    · filter_upwards [cl.compl.isOpen.mem_nhds hx] with y (hy : y ∉ D)
      simp [σ, hx, hy]
  obtain ⟨a', ha', hs⟩ := colors.exists_shade (Branch_colorable h) σ lc

  have single {A} (t : T A) : (colors.read (a'.app t)).Single := by
    intro B φ p z z' eq eq'
    have et : X.map φ (colors.read (a'.app t)).base = b.app (T.map φ t) := by
      rw [b.naturality, ← heart ha' t]; rfl
    rw [color_shade ha' _ _ _ _ (eq.symm.trans et),
        color_shade ha' _ _ _ _ (eq'.symm.trans et), hs]
    simp only [σ, ne_eq, ite_eq_right_iff, not_forall]
    rintro ⟨mem, _⟩ ⟨mem', _⟩
    obtain ⟨v, ev⟩ := ho.range_iff_residue _ _ |>.mp mem
    obtain ⟨v', ev'⟩ := ho.range_iff_residue _ _ |>.mp mem'
    have : v = v' := (Space.mono_iff_injective _).mp hj.mono _
      ((congrArg (pb.snd ..).app ev).trans (congrArg (pb.snd ..).app ev'.symm))
    subst v'
    exact congrArg (pb.fst ..).app (ev.symm.trans ev')
  let c : T ⟶ palette f Unit :=
    ⟨fun t => ⟨a'.app t, single t⟩, fun _ _ => Subtype.ext (a'.naturality ..)⟩
  refine ⟨c, ha', ?_⟩
  intro A t z
  constructor
  · intro hp
    let w : pb f b A := ⟨(z, t), hp.over.symm.trans (heart ha' t)⟩
    have ok (p) : shade ha' (point w p) = some () := hp.color _ p
    have mem (p) : point w p ∈ D := by simpa [hs, σ] using ok p
    obtain ⟨v, ev⟩ := ho.exists_lift_point _ mem
    exact ⟨v, congrArg (pb.fst ..).app ev, congrArg (pb.snd ..).app ev⟩
  · rintro ⟨v, rfl, rfl⟩
    let w := u.app v
    refine ⟨(X.map_id _).trans ((heart ha' _).trans w.2.symm), fun p => ?_⟩
    change shade ha' (point w p) = some ()
    have mem : point w p ∈ D := ⟨point v p, rfl⟩
    simp [hs, σ, mem]

private structure Token (f : Z ⟶ X) where
  i : Z ⟶ palette f Unit
  comm : i ≫ palette.proj .. = f
  picked_iff {A : _} (x y : Z A) : Picked (i.app x) y () ↔ y = x

private lemma token (h : Branch f) : Nonempty (Token f) := by
  obtain ⟨i, hi, hp⟩ := classify h (a := 𝟙 Z) (j := 𝟙 Z) (b := f)
    rfl (.of_isIso _) h.diagonal
  exact ⟨⟨i, hi, fun x y => (hp ..).trans (by simp)⟩⟩

namespace Token

open Langlands

variable (t : Token f)

private lemma picked (x : Z A) : Picked (t.i.app x) x () :=
  (t.picked_iff ..).mpr rfl

private lemma picked_eq (u : palette f Unit A) (x : Z A) :
    Picked u x () ↔ t.i.app x = u :=
  ⟨fun hp => (t.picked x).ext hp, fun e => e ▸ t.picked x⟩

private lemma mono : Mono t.i :=
  (Space.mono_iff_injective _).mpr
    (fun _ x y e => (t.picked_iff y x).mp ((t.picked_eq ..).mpr e))

private lemma pb_picked {a : J ⟶ Z} {j : J ⟶ T} {b : T ⟶ palette f Unit}
    (sq : IsPullback a j t.i b) (u : T A) (x : Z A) :
    Picked (b.app u) x () ↔ ∃ v, a.app v = x ∧ j.app v = u := by
  rw [t.picked_eq]
  refine ⟨sq.exists_app x u, ?_⟩
  rintro ⟨v, rfl, rfl⟩
  exact sq.w_app v

private lemma closed (h : Branch f) : ClosedImm t.i := by
  let p := palette.proj f Unit
  let g : Z ⟶ pb f p := pb.lift (𝟙 _) t.i t.comm.symm
  have ho : OpenImm g := Diag.graph OpenImm (palette.diagonal_open h Unit) t.comm.symm
  have e : inclusion f Unit ≫ colors.proj .. = p := rfl
  have eq : Set.range (ptMap g) = shade e ⁻¹' {some ()} := by
    apply Set.Subset.antisymm
    · rintro _ ⟨z, rfl⟩
      induction z with | point A x q =>
      exact (t.picked x).color _ q
    · intro z
      induction z with | point A x q =>
      rw [← point_toResidue]
      let y := (pb f p).map (toResidue q) x
      intro (hy : shade e (point y ⊥) = some ())
      have hp : Picked y.val.2 y.val.1 () := by
        refine ⟨(X.map_id _).trans y.2.symm, fun q' => ?_⟩
        rw [Subsingleton.elim q' ⊥]
        exact hy
      have : g.app y.val.1 = y :=
        Subtype.ext (Prod.ext rfl ((t.picked_eq ..).mp hp))
      exact ⟨point y.val.1 ⊥, by rw [ptMap_point, this]⟩
  have hc : ClosedImm g :=
    ho.immersion.closedImm (by
      rw [eq, ← isOpen_compl_iff]
      exact lc_shade e {some ()}ᶜ)
  have := t.mono
  exact (show FiniteMap t.i from hc.finiteMap.comp (h.finiteMap.pb_snd p)).closedImm_of_mono

private lemma classifier (h : Branch f) :
    IsClassifier f t.i (palette.proj f Unit) where
  branch := h
  w := t.comm
  closedImm := t.closed h
  diagonal := palette.diagonal_open h Unit
  lift := by
    intro J T a j b e hj ho
    obtain ⟨c, hc, hp⟩ := classify h e hj ho
    refine ⟨c, hc, isPullback_of_app ?_ ?_ ?_⟩
    · ext A v
      exact (t.picked_eq ..).mp ((hp ..).mpr ⟨v, rfl, rfl⟩)
    · exact fun _ _ _ _ hj' => (Space.mono_iff_injective _).mp hj.mono _ hj'
    · exact fun _ _ _ e => (hp ..).mp ((t.picked_eq ..).mpr e)
  unique e sq sq' :=
    hom_ext_picked e (fun _ _ u x _ => (t.pb_picked sq u x).trans (t.pb_picked sq' u x).symm)

end Token

public lemma exists_classifier (h : Branch f) :
    ∃ i, IsClassifier f i (palette.proj f Unit) ∧
      ∀ {A} (z : Z A), Picked (i.app z) z () := by
  obtain ⟨t⟩ := token h
  exact ⟨t.i, t.classifier h, t.picked⟩

end OAI.NumberTheory.Langlands.AG.palette
