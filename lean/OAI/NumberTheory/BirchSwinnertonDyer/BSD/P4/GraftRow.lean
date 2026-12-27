module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.GraftPlate
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Hatch

/-!
# Batches under the horizon
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4
open P2 Log _root_.CategoryTheory CategoryTheory Factor
universe u v w h

variable {α γ I : Type} {R : Realization} [R.World] {b : Budget α}
    {B : α → AxBlock ℝ I} {D : α × ℕ → AxBlock ℝ I}
    {β : α → Type} [∀ i, Fintype (β i)] (he : b.ExpBatch β)

namespace Horizon
variable (H : Horizon.{u,v} R)

instance (d) : (H.gate d).Additive := Functor.additive_of_preserves_binary_products _

abbrev adj : BatchAdj (H.pull Sigma.fst) (H.size.total he) := H.size.adj he

abbrev glimpse (i : α) :=
  P4.scrub R b B ⋙ Pi.comap (fun _ => R.sat.RAb) (Prod.mk i)

variable {X Y : Seen R b B}

private lemma glimpse_sum
    (g : X ⟶ Y) (i : α) {J : Type} [Fintype J]
    (terms : J → (((glimpse i).obj X) ⟶ ((glimpse i).obj Y)))
    (h : ∀ p, let s : Sonde R b B := (i,p)
      s.sense.apply.map (g s) = ∑ j, terms j p)
    (d) :
    (H.scrub b B).map g (i,d) = ∑ j, (H.gate d).map (terms j) := by
  suffices (glimpse i).map g = ∑ j, terms j from
    (congrArg (H.gate d).map this).trans (Functor.map_sum ..)
  funext p
  exact (h p).trans (Functor.map_sum (Pi.eval _ p) ..).symm

lemma scrub_sum
    (f : (Seen.reindex (Sigma.fst (β := β))).obj X ⟶ (Seen.reindex Sigma.fst).obj Y) :
    (H.scrub b B).map ((Seen.adj β).sum f) =
      (SensorPi.adj β).sum
        (Y := (H.scrub b B).obj X) (Y' := (H.scrub b B).obj Y)
        (without_expected_type (H.scrub ..).map f) := by
  funext ⟨i,d⟩
  unfold SensorPi.adj
  rw [BundlePi.adj_sum]
  refine H.glimpse_sum _ i (fun j : β i => without_expected_type (glimpse (α := Sigma β) ⟨i,j⟩).map f) ?_ d
  intro p s
  rw [Seen.adj_sum,Functor.map_sum]
  rfl

omit [R.World] in
lemma echo_sum {X Y : H.Ent α}
    (f : (SensorPi.pull (Sigma.fst (β := β))).obj X ⟶ (SensorPi.pull Sigma.fst).obj Y) :
    (H.size.echo b).map ((SensorPi.adj β).sum f) =
      (H.adj he).sum
        (Y := (H.size.echo b).obj X) (Y' := (H.size.echo b).obj Y)
        (without_expected_type (H.size.echo (b.comp Sigma.fst)).map f) := by
  erw [(H.size.echoAdj he).map_sum]
  simp
  erw [Category.id_comp]

lemma mist_sum
    (f : (Seen.reindex (Sigma.fst (β := β))).obj X ⟶ (Seen.reindex Sigma.fst).obj Y) :
    (H.mist b B).map ((Seen.adj β).sum f) =
      (H.adj he).sum
        (Y := (H.mist b B).obj X) (Y' := (H.mist b B).obj Y)
        (without_expected_type (H.mist ..).map f) :=
  (congrArg (H.size.echo b).map (H.scrub_sum f)).trans (H.echo_sum he _)

variable {X Y : Seen R b.bump D}
    (f : (Seen.reindex (pan β ℕ)).obj X ⟶ (Seen.reindex (pan β ℕ)).obj Y)

lemma scrub_pan_sum :
    (H.scrub b.bump D).map ((Seen.panAdj β).sum f) =
      (SensorPi.panAdj β ℕ).sum
        (Y := (H.scrub b.bump D).obj X) (Y' := (H.scrub b.bump D).obj Y)
        (without_expected_type (H.scrub (b.bump.comp (pan β ℕ)) (D ∘ pan β ℕ)).map f) := by
  funext ⟨⟨i,k⟩,d⟩
  unfold SensorPi.panAdj
  rw [BundlePi.panAdj_sum]
  refine H.glimpse_sum _ (i,k)
    (fun j : β i => without_expected_type (glimpse (α := Sigma β × ℕ) (⟨i,j⟩,k)).map f) ?_ d
  intro p s
  rw [Seen.pan_sum,Functor.map_sum]
  rfl

lemma haze_sum :
    (H.haze b D).map ((Seen.panAdj β).sum f) =
      (H.adj he).sum (Y := (H.haze b D).obj X) (Y' := (H.haze b D).obj Y)
        (without_expected_type (H.haze (b.comp Sigma.fst) (D ∘ pan β ℕ)).map f) := by
  unfold haze
  rw [Functor.comp_map,scrub_pan_sum]
  erw [(H.size.QAdj he).map_sum]
  simp
  erw [Category.id_comp]
  rfl

end Horizon

variable {S : Drapery.{u,v,w,h} R}

variable {M : ModelPlan} {n : ℕ∞}
    {j : Job R M n b I S}
    {X : Seen R b j.A}

lemma Factor.Sail.boat_sum (v : Sail j)
    (f : (Seen.reindex (Sigma.fst (β := β))).obj X ⟶ (Seen.reindex Sigma.fst).obj X) :
    v.boat.map ((Seen.adj β).sum f) =
      (Seen.panAdj β).sum (Y := v.boat.obj X) (Y' := v.boat.obj X)
        (without_expected_type (v.pull (Sigma.fst (β := β))).boat.map f) := by
  funext s
  rw [Seen.pan_sum]
  change ((s.tensor j.bump.fork).day.left (v.piece (s.withBlock _))).map
    ((Seen.adj β).sum f (s.over b j.A Prod.fst)) = _
  erw [Seen.adj_sum,Functor.map_sum]
  rfl

lemma Factor.Sail.ferry_sum (v : Sail j)
    (f : (Seen.reindex (Sigma.fst (β := β))).obj X ⟶ (Seen.reindex Sigma.fst).obj X) :
    v.ferry.map ((Seen.adj β).sum f) =
      (S.adj he).sum (Y := v.ferry.obj X) (Y' := v.ferry.obj X)
        (without_expected_type (v.pull (Sigma.fst (β := β))).ferry.map f) :=
  (congrArg (S.haze ..).map (v.boat_sum f)).trans (S.haze_sum he _)

namespace Rig

lemma Cover.as_kw {v : Sail j} (r : Suit v) (T : Dawn S.toHorizon)
    {Z} {w : Rig (saw R (b.comp (Sigma.fst (β := β))) (j.pull Sigma.fst).A) Z}
    {u : Rig (saw R (b.comp Sigma.fst) (j.pull Sigma.fst).A)
      ((Seen.reindex (Sigma.fst (β := β))).obj X)}
    {f} (h : Cover (Seen.adj β) w u f)
    (hw : w.Represented) (hu : u.Represented) :
    Cover (S.adj he) (x := v.ferry.obj X)
      (without_expected_type (r.pull Sigma.fst).kw T w hw)
      (without_expected_type (r.pull Sigma.fst).kw T u hu)
      (without_expected_type (v.pull (Sigma.fst (β := β))).ferry.map f) := by
  obtain ⟨k,hk,e⟩ := h.section_
  have p := (r.pull Sigma.fst).paint T hw hu
  refine ⟨p.lift h.lift, _, p.back hk, ?_⟩
  have d := v.ferry_sum he (k ≫ f)
  rw [e, CategoryTheory.Functor.map_id] at d
  erw [Functor.map_comp] at d
  exact d.symm

end Rig
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4
