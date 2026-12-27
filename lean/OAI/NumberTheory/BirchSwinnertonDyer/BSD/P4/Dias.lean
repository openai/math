module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Log.SensorCat
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Sense.Len
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Seen


@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits

namespace BSD.P4
open Log P2

variable {α β γ I : Type}
variable (R : Realization) [R.World] (b : Budget α)
variable (B : α → AxBlock ℝ I)

abbrev Ent (R : Realization) (α : Type) :=
  SensorPi (fun _ : Nat.Primes × ℕ => R.sat.RAb) α

abbrev Dias := R.eyes.Cat b.error

abbrev fogQ : Ent R (α × ℕ) ⥤ Dias R b := R.eyes.Q b.error

@[instance_reducible]
def scrub : Seen R b B ⥤ Ent R α :=
  Functor.pi' fun p =>
    let s : Sonde R b B := ⟨p.1,p.2.1,p.2.2⟩
    Pi.eval _ s ⋙ s.sense.apply

instance : PreservesFiniteLimits (scrub R b B) := by unfold scrub; infer_instance
instance : PreservesFiniteColimits (scrub R b B) := by unfold scrub; infer_instance
instance : (scrub R b B).Additive := by unfold scrub; infer_instance


abbrev listenE := saw R b B ⋙ scrub R b B

variable (C : α × ℕ → AxBlock ℝ I)

abbrev haze := scrub R b.bump C ⋙ fogQ R b

abbrev listenQ := saw R b.bump C ⋙ haze R b C

variable {R b B C}

abbrev Ent.pull (r : β → α) : Ent R α ⥤ Ent R β := SensorPi.pull r

theorem Dias.error_pull (b : Budget α) (r : β → α) :
    b.error.pull (fun i => (r i.1,i.2)) = (b.comp r).error :=
  ErrorRate.pull_decay _

abbrev Dias.pull (r : β → α) : Dias R b ⥤ Dias R (b.comp r) :=
  R.eyes.pull _ (Dias.error_pull b r).le


omit [R.World] in
theorem fogQ_pull (r : β → α) :
    fogQ R b ⋙ Dias.pull r =
      Ent.pull (fun i => (r i.1,i.2)) ⋙ fogQ R (b.comp r) :=
  R.eyes.Q_pull _ _

omit [R.World] in
theorem fogQ_pull_map (r : β → α) {X Y} (f : X ⟶ Y) :
    (Dias.pull r).map ((fogQ R b).map f) =
      (fogQ R (b.comp r)).map ((Ent.pull (fun i => (r i.1,i.2))).map f) :=
  R.eyes.pull_map _ _ f

namespace Dias

omit [R.World]

theorem pull_id :
    pull (R:=R) (b:=b) id = 𝟭 _ :=
  R.eyes.pull_id _

theorem pull_id_map {X Y : Dias R b} (f : X ⟶ Y) : (pull id).map f = f :=
  R.eyes.pull_id_map _ _

theorem pull_comp (r : β → α) (t : γ → β) :
    pull (R:=R) (b:=b) r ⋙ pull t = pull (fun i => r (t i)) :=
  R.eyes.pull_pull ..


theorem pull_comp_map (r : β → α) (t : γ → β) {X Y : Dias R b} (f : X ⟶ Y) :
    (pull t).map ((pull r).map f) = (pull (fun i => r (t i))).map f :=
  R.eyes.pull_pull_map ..

end Dias

namespace Rig

section
variable {P S T : Type*} [Category* P] [Category* S] [Category* T] {F : P ⥤ S}
    (G : S ⥤ T) {X Y : S} {u : Rig F X} {v : Rig F Y} {f : X ⟶ Y}

def after (u : Rig F X) : Rig (F ⋙ G) (G.obj X) := ⟨u.rep, G.mapIso u.iso⟩

lemma ap_after (x : u.rep ⟶ v.rep) :
    (u.after G).ap (v.after G) x = G.map (u.ap v x) := by
  unfold ap
  rw [G.map_comp,G.map_comp]
  rfl

lemma Lift.after (h : u.Lift v f) : (u.after G).Lift (v.after G) (G.map f) := by
  obtain ⟨x, rfl⟩ := h
  exact ⟨x, ap_after G x⟩

lemma LIso.after {e} (h : u.LIso v e) : (u.after G).LIso (v.after G) (G.mapIso e) :=
  ⟨h.hom.after G, h.inv.after G⟩

lemma LSM.after (h : u.LSM v f) : (u.after G).LSM (v.after G) (G.map f) :=
  let ⟨_, h', e⟩ := h.exists_ret
  ⟨h.lift.after G, _, h'.after G, by rw [← Functor.map_comp,e,G.map_id]⟩


lemma LSE.after (h : u.LSE v f) : (u.after G).LSE (v.after G) (G.map f) :=
  let ⟨_, h', e⟩ := h.exists_sec
  ⟨h.lift.after G, _, h'.after G, by rw [← Functor.map_comp,e,G.map_id]⟩

end

variable {X Y : Seen R b.bump C} {u : Rig (saw R b.bump C) X} {v : Rig (saw R b.bump C) Y}
variable {f : X ⟶ Y}

abbrev hazy (u : Rig (saw R b.bump C) X) :
    Rig (listenQ R b C) ((haze R b C).obj X) :=
  u.after (haze R b C)

lemma Lift.hazy (h : u.Lift v f) :
    u.hazy.Lift v.hazy ((haze R b C).map f) :=
  h.after _

lemma LIso.hazy {e} (h : u.LIso v e) :
    u.hazy.LIso v.hazy ((haze R b C).mapIso e) :=
  h.after _

lemma LSM.hazy (h : u.LSM v f) :
    u.hazy.LSM v.hazy ((haze R b C).map f) :=
  h.after _

lemma LSE.hazy (h : u.LSE v f) :
    u.hazy.LSE v.hazy ((haze R b C).map f) :=
  h.after _

end Rig
end BSD.P4

end OAI.NumberTheory.BirchSwinnertonDyer
