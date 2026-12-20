module
public import OAI.NumberTheory.HeckeWeil.T.Strip.Square

/-!
# Optional envelopes
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.HeckeWeil.T

open OAI.NumberTheory.Transcendence Tensor
open OAI.NumberTheory.ExtendedRiemannHypothesis (View)
open scoped Classical

namespace Strip

open Gen Gen.Ctx

variable {K : Type}
variable {r J : ℝ} {s : Finset Plane}

variable {M R : Type} {g : Gen K M} {a : Site}

/-- Optional cloud word. -/
def box (r : ℝ) (s : Finset Plane) (g : Gen K M) : View Site (Option g.X) :=
  (opt s g.view).map (cloud r)

lemma box_sup : (box r s g).supp ⊆ zone r s := by
  rw [box, View.supp_map]
  rintro _ ⟨x, ⟨y, z, h⟩, rfl⟩
  exact Finset.mem_image_of_mem _ (Classical.not_imp.mp h).1

lemma box_rel (ig : g.In s) {x y} :
    (box r s g).rel a (some x) (some y) ↔ (g.view.map (cloud r)).rel a x y :=
  forall_congr' fun _ => imp_congr_right fun _ => some_rel ig

lemma box_tag (ha : a ∈ zone r s) : (box r s g).Has a Option.isSome := by
  obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp ha
  rintro (_ | x) (_ | y) e <;> first | rfl | exact False.elim (e b rfl hb)

lemma box_sep (ig : g.In s) : (box r s g).Separates :=
  sep_map (opt_sep ig) _

/-- Parcel payload or empty. -/
abbrev Parcel (R : Type) (g : Gen K M) := Option (R × g.X)

/-- Optional row and cloud word together. -/
def mail (r : ℝ) (s : Finset Plane) (J : ℝ) (R : Type) (g : Gen K M) :
    View Site (Parcel R g) :=
  ((View.atom (hub (-J)) (Option R)).prod (box r s g)).comap
    (fun p => (p.map Prod.fst, p.map Prod.snd))

lemma mail_sup : (mail r s J R g).supp ⊆ market r s (hub (-J)) :=
  (View.supp_comap ..).trans ((View.supp_prod ..).trans (Set.union_subset
    ((View.supp_atom ..).trans (Set.singleton_subset_iff.mpr (Finset.mem_insert_self ..)))
    (fun _ h => Finset.mem_insert_of_mem (box_sup h))))

lemma mail_rel (ig : g.In s) {i j x y} :
    (mail r s J R g).rel a (some (i, x)) (some (j, y)) ↔
      (a = hub (-J) → i = j) ∧ (g.view.map (cloud r)).rel a x y :=
  and_congr (imp_congr_right fun _ => Iff.of_eq (Option.some.injEq i j)) (box_rel ig)

lemma mail_tag (ha : a ∈ market r s (hub (-J))) : (mail r s J R g).Has a Option.isSome := by
  intro x y e
  rcases Finset.mem_insert.mp ha with rfl | hb
  · simpa using congrArg Option.isSome (e.1 rfl)
  · simpa using box_tag hb e.2

lemma mail_sep (ig : g.In s) : (mail r s J R g).Separates := by
  intro x y e
  have e₁ : x.map Prod.fst = y.map Prod.fst := (e _).1 rfl
  have e₂ : x.map Prod.snd = y.map Prod.snd := box_sep (r := r) ig fun b => (e b).2
  cases x <;> cases y <;> simp_all [Prod.ext_iff]

/-- Parcel score. -/
def stamp (R : Type) (g : Gen K M) (α : ℝ) (p : Parcel R g) :=
  p.elim α (g.s ∘ Prod.snd)

lemma mail_score (ig : g.In s) (α : ℝ) : (mail r s J R g).Score (stamp R g α) := by
  have q := (opt_score ig (g.hs.add (.const (-α)))).map (cloud r)
  convert (q.comap (W := mail r s J R g) (fun p => p.map Prod.snd)
    (fun _ _ _ e => e.2)).add (.const α) using 1
  ext (_ | p) <;> simp [stamp]

end Strip

end OAI.NumberTheory.HeckeWeil.T
