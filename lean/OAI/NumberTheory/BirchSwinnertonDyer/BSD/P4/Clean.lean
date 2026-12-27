module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Rig.Rinse
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Detector
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.OpsPatch
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.ModelEcho

/-!
# Exactness on wide wires

Here we establish

* reflection of rinsing for the mist on represented rigs,
* wide rinsing as an exactness criterion (`Urn.Clean`),
* transfer across a wash,
* patching.
-/

public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4
open _root_.CategoryTheory CategoryTheory Limits SharedCat P2 Log Filter Short

variable {R : Realization} [R.World]
    {α I : Type} {b : Budget α} {B : α → AxBlock ℝ I}

namespace Rig

variable {X : Seen R b B} {x : Rig (saw R b B) X} {d : X ⟶ X}

lemma descend_rinse (a : x.Represented)
    (h : x.misty.Rinse ((mist R b B).map d)) :
    x.Rinse d := by
  obtain ⟨f,rfl⟩ := (lift_extract_iff a a).mpr (descend_lift a a h.lift)
  have t := above_echo_extract a
  obtain ⟨k,l,m⟩ := h.contract
  have s : (x.extract a).echo.Rinse _ :=
    ⟨(t.lift t).mp h.lift,h.sq,k,(t.lift t).mp l,m⟩
  have z : (x.extract a).Rinse ((x.extract a).ap (x.extract a) f) :=
    Rinse.of_abs (AbsExact.of_map (House.echo R b B) (House.reflects ..)
      (s.abs_exact (ap_injective ..) (ap_push _ f))) rfl
  obtain ⟨k,l,m⟩ := z.contract
  exact ⟨(lift_extract_iff a a).mp z.lift,z.sq,k,(lift_extract_iff a a).mp l,m⟩

lemma rinse_patch {κ : Type*} [Finite κ] (t : α → κ) (a : x.Represented)
    (h : ∀ j, (x.slice t j).Rinse ((Seen.slice t j).map d)) :
    x.Rinse d := by
  choose k l m using fun j => (h j).contract
  obtain ⟨f,g⟩ := Seen.patch_maps t k
  exact ⟨lift_patch t a a (fun j => (h j).lift),
    Seen.patch_ext t (fun j => (h j).sq),
    f,lift_patch t a a (fun j => by rw [g]; exact l j),
    Seen.patch_ext t (fun j => by
      have := m j
      rw [← g] at this
      exact this)⟩

end Rig

namespace Urn
variable [Finite I] [LinearOrder I]
    {w v : α → Wrd I}
    {u : Urn R b B w} {t : Urn R b B v}
    {P Q U : Panel b I} {x y : OTb b I}

lemma Warm.lses (h : u.Warm P x) (hp : P.Safe) (hq : Q.Safe) (hu : U.Safe)
    (s : Stripe x y P Q U) :
    (u.rig hp x).LSES (u.rig hq y) (u.rig hu y)
      ((s.fst R B).arrow w) ((s.snd R B).arrow w) := by
  obtain ⟨i,p⟩ := h.stripe hp hq hu s
  have := i.split
  have := p.split
  exact ⟨⟨s.exact (hu.regular R B) w,inferInstance,inferInstance⟩,i,p⟩

/-- Rinsing on wires wide for a given margin. -/
@[expose]
def Clean (u : Urn R b B w) (m : Short.Profile b.u I) (f : BrushAll ∅ w w) : Prop :=
  ∀ ⦃x⦄, Twist.WideWith m x →
    (u.rig Panel.safe_nil x).Rinse ((openOn_empty R B _).arrow f x)

variable {f : BrushAll ∅ w w} {g : BrushAll ∅ v v}
    {m : Short.Profile b.u I} {V : Set I} {e : WashAll V w v}

lemma rinse_of_wash {hp : P.Safe} {z : Rig (saw R b B) _}
    (h : OpenOn R B P V) (k : z.LIso (t.rig hp x) (h.iso e x))
    (sq : ∀ i p a, (e i).hom.op.mat p a * (f i).op.mat p a =
      (g i).op.mat p a * (e i).hom.op.mat p a)
    (d : (t.rig hp x).Rinse ((openOn_empty R B _).arrow g x)) :
    z.Rinse ((openOn_empty R B _).arrow f x) :=
  d.conjugate k
    ((((openOn_empty R B _).evidence f x).arch_mono (Set.empty_subset V)).comp
      (h.evidence_hom e x) |>.arch_eq
      ((h.evidence_hom e x).comp
        (((openOn_empty R B _).evidence g x).arch_mono (Set.empty_subset V)))
      h sq)

lemma Clean.of_tints (k : u.Tints t Panel.safe_nil e) (h : t.Clean m g)
    (sq : ∀ i p a, (e i).hom.op.mat p a * (f i).op.mat p a =
      (g i).op.mat p a * (e i).hom.op.mat p a) :
    u.Clean m f :=
  fun _ d => rinse_of_wash k.active (k.run _) sq (h d)

lemma Clean.marker (a : u.Frame m) (h : u.Clean m f) (i : I) (s)
    (d : Twist.WideWith m x) (g : Twist.WideWith m (x - (iarch i s).val)) :
    (u.rig (Panel.safe_beacon i s) x).Rinse ((openOn_empty R B _).arrow f x) :=
  have c : u.Warm .nil (x - (iarch i s).val) := a.conc g
  let w := Stripe.flag .nil x i s
  (c.lses Panel.safe_nil Panel.safe_nil (Panel.safe_beacon i s) w).coker
    ((openOn_empty R B _).step (openOn_empty _ _ _) f (w.fst R B)).symm
    ((openOn_empty R B _).step (openOn_empty _ _ _) f (w.snd R B)).symm (h g) (h d)

lemma Clean.patch {κ : Type*} [Finite κ] (col : α → κ) (a : u.Frame m)
    (h : ∀ j, ∃ z, u.Pulls (fiberIn col j) .rfl z ∧
      z.Clean (Ctrl.reindex (fiberIn col j) (.refl _) ∘ m) (fun i => f i.val)) :
    u.Clean m f :=
  fun y d =>
    have c : u.Warm .nil y := a.conc d
    Rig.rinse_patch col (c.repr Panel.safe_nil) (fun j =>
      let ⟨_,k,g⟩ := h j
      (g (d.reindex _ (.refl _))).replace
        (k.atSeat Panel.safe_nil Panel.safe_nil _).symm)

end Urn
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4
