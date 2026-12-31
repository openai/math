module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Point.Seed
public import OAI.NumberTheory.Langlands.BlochKato.TP.Spec.Probe.Exhibit
import OAI.NumberTheory.Langlands.BlochKato.TP.Spec.Probe.Entropy
import OAI.NumberTheory.Langlands.BlochKato.TP.Point.Stone

/-!
# Germinating an exhibit
-/

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Spec.Probe

open Filter

variable {T K A : Type} [CommRing A] {P : Palette T K A} {p : Obj P → ℝ}

private theorem stable {X : Type} [MulAction (Thread P) X] {S : Set X}
    (hs : Point.Pre.stable (Thread P) S) : Stable P S :=
  fun _ hx m => hs m hx

private def seed (hp : Valid p) : Point.Seed where
  M := Thread P
  D := Data P
  inh := ⟨0⟩
  h := h p
  laws := {
    mono := fun _ _ _ _ => h_mono
    self := fun ha => h_zero hp (stable ha) (fun _ => id)
    empty := fun _ => h_empty
    inter := fun ha hb _ => h_triangle hp (stable ha) (stable hb) _
    union := fun _ _ _ => h_union
    preimage := fun _ _ hf => h_preimage _ hf _
    chain := by
      intro i j _ _ _ _ _ _ ha hb hu ht na nb fin
      let f : _ → (i → Data P) × (j → Data P) := Point.Seed.split
      have surj : Function.Surjective f := fun ⟨x,y⟩ => ⟨Sum.elim x y,rfl⟩
      rw [h_preimage f (fun _ _ => rfl), Set.image_preimage_eq _ surj]
      exact h_product hp (stable ha) na (stable hu) (lt_top_iff_ne_top.mpr fin)
        (stable hb) nb (stable ht) }

variable {hp : Valid p} (L : (seed hp).Lift)

private def env : Filter (L.Ω × Coord P) := comap Prod.fst L.env

private theorem eventually (R : L.Ω × Coord P → Prop) :
    (∀ᶠ i in env L, R i) ↔ ∀ᶠ w in L.env, ∀ c, R (w,c) := by
  constructor
  · rintro ⟨s,hs,h⟩
    exact (show ∀ᶠ w in L.env, w ∈ s from hs).mono fun _ hw _ => h hw
  · exact fun h => ⟨_,h,fun _ hi => hi _⟩

private def rep (x : L.X) (w : L.Ω) : Data P := L.rep x w

private def r (x : L.X) (i : L.Ω × Coord P) := (rep L x i.1).val i.2

private theorem sep (x y) (e : ∀ᶠ i in env L, r L x i = r L y i) : x=y := by
  apply L.ext
  filter_upwards [(eventually L _).mp e] with _ hw
  exact Subtype.ext (funext hw)

private def unary (P : Palette T K A) (S : Set A) : Set (Unit → Data P) :=
  (fun f => f ()) ⁻¹' (Data.pull P S)

private theorem stable_unary (S) : Point.Pre.stable (Thread P) (unary P S) :=
  fun m _ hx => Data.stable_pull S hx m

private theorem unary_eq (S) :
    {x : Unit → L.X | ∀ᶠ w in L.env, (fun i => L.rep (x i) w) ∈ unary P S} =
      (fun f => f ()) ⁻¹' lifted (env L) (r L) S :=
  Set.ext fun x => (eventually L fun i => r L (x ()) i ∈ S).symm

private theorem surj (X : Type) : Function.Surjective (fun f : Unit → X => f ()) :=
  fun x => ⟨fun _ => x,rfl⟩

private theorem equiv : L.target.Equivar (fun f : Unit → L.X => f ()) := fun _ _ => rfl

private theorem compact (S) : L.target.Compact (lifted (env L) (r L) S) := by
  have h := (L.compact (stable_unary (P := P) S)).image (equiv L)
  erw [unary_eq,Set.image_preimage_eq _ (surj _)] at h
  exact h

private theorem cost (S U) :
    L.target.h (lifted (env L) (r L) S) (lifted (env L) (r L) U) =
      h p (Data.pull P S) (Data.pull P U) := by
  have e := L.cost (stable_unary (P := P) S) (stable_unary (P := P) U)
  erw [unary_eq, unary_eq, (equiv L).h_preimage, Set.image_preimage_eq _ (surj _)] at e
  rw [e]
  change h p (unary P S) (unary P U) = _
  rw [unary,unary,h_preimage _ (fun _ _ => rfl), Set.image_preimage_eq _ (surj _)]

private def graph3 (P : Palette T K A) (t : Term T Bool) (a b c : Data P) : Prop :=
  ∀ i, c.val i = binary P t (a.val i) (b.val i)

private theorem closed3 (t : Term T Bool) (a b : Data P) : ∃ c, graph3 P t a b c := by
  refine ⟨⟨fun i => binary P t (a.val i) (b.val i),?_⟩,fun _ => rfl⟩
  intro U
  induction t with
  | var c =>
    cases c
    · exact a.property U
    · exact b.property U
  | atom => exact obs_atom _
  | int => exact obs_int _
  | add _ _ ih jh => exact ih.add jh
  | mul _ _ ih jh => exact ih.mul jh
  | cut _ _ ih => exact ih.cut _

private theorem eq3 (t x y z) :
    graph (env L) (r L) (binary P t) x y z ↔
      ∀ᶠ w in L.env, graph3 P t (L.rep x w) (L.rep y w) (L.rep z w) :=
  eventually L _

private theorem closed (t x y) :
    ∃ z, graph (env L) (r L) (binary P t) x y z := by
  let R : Set ((Bool → (seed hp).D) × (Unit → (seed hp).D)) :=
    {u | graph3 P t (u.1 false) (u.1 true) (u.2 ())}
  have hs : Point.Pre.stable (seed hp).M R := fun _ _ h _ => h _
  obtain ⟨z,hz⟩ := L.solve R hs (fun b => if b then y else x)
    (Eventually.of_forall fun w =>
      let ⟨c,hc⟩ := closed3 (P := P) t (L.rep x w) (L.rep y w)
      ⟨fun _ => c,hc⟩)
  exact ⟨z (), (eq3 L ..).mpr hz⟩

private theorem respect (t x y z) (g : graph (env L) (r L) (binary P t) x y z)
    (m : L.target.M) : graph (env L) (r L) (binary P t) (m • x) (m • y) (m • z) := by
  let R : Set (Option Bool → (seed hp).D) :=
    {u | graph3 P t (u (.some false)) (u (.some true)) (u none)}
  have hs : Point.Pre.stable (seed hp).M R := fun _ _ h _ => h _
  let u (i : Option Bool) := i.elim z (fun b => if b then y else x)
  apply (eq3 L ..).mpr
  exact (L.compact hs).stable m (x := u) ((eq3 L ..).mp g)

public theorem museum (germ : Point.Germination) : Museum := by
  intro T K A _ P ht
  obtain ⟨p,hp⟩ := dim_exists ht
  obtain ⟨L⟩ := germ (seed hp)
  have h : Raw P L.target (env L) (r L) :=
    ⟨sep L, closed L, respect L, L.stone, compact L,
      fun k => (cost L _ _).trans (h_price hp k)⟩
  exact h.exhibit (Classical.choice L.inh)

end OAI.NumberTheory.Langlands.BlochKato.TP.Spec.Probe
