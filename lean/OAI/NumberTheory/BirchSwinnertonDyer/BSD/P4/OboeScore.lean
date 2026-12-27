module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Log.Trim
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Baskets

/-!
# Size bookkeeping for the integral model

We call an object of the abelian envelope **trim** if represented by
a VP with exp(O(u))-size compatible chart. Preserved under split subobjects
and sufficiently small batches. On represented objects we can also test on
finite partitions.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4
open _root_.CategoryTheory CategoryTheory P2 Log _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound SharedCat

variable {R : Realization} [R.World]
    {α β I : Type} {b : Budget α} {B : α → AxBlock ℝ I}

namespace House

variable {X Y : Obj (House R b B)}

/-- Represented by a trim VP. -/
def Trim (X : Obj (House R b B)) : Prop :=
  ∃ A : House R b B, VP.Trim A ∧ Nonempty ((reps _).obj A ≅ X)

lemma Trim.rep (h : Trim X) : (reps _).essImage X :=
  ⟨_, h.choose_spec.2⟩

lemma Trim.vp (h : Trim X) {A : House R b B} (e : Retract ((reps _).obj A) X) :
    VP.Trim A := by
  obtain ⟨A',h',⟨i⟩⟩ := h
  let d := e.trans (.ofIso i.symm)
  let F := reps (House R b B)
  exact h'.retract ⟨F.preimage d.i, F.preimage d.r, F.map_injective (by simp)⟩

lemma Trim.retract (e : Retract X Y) (hx : (reps _).essImage X) (h : Trim Y) : Trim X := by
  obtain ⟨A,⟨i⟩⟩ := hx
  exact ⟨_, h.vp ((Retract.ofIso i).trans e), ⟨i⟩⟩

lemma trim_ice {X : Obj (House R b.ice B)}
    (h : (reps _).essImage X) : Trim X := by
  obtain ⟨A,hA⟩ := h
  exact ⟨A, VP.trim_ice b A, hA⟩

lemma Trim.pull {c : Budget β} (r : β → α) (le : (b.comp r).LinLe c)
    (h : Trim X) : Trim ((Obj.change (pull B r le.le)).obj X) := by
  obtain ⟨A,hA,⟨i⟩⟩ := h
  exact ⟨(House.pull B r le.le).obj A, hA.pull r le _,
    ⟨(Obj.change (House.pull B r le.le)).mapIso i⟩⟩

lemma Trim.partition {κ : Type*} [Finite κ] (k : α → κ) (hx : (reps _).essImage X)
    (h : ∀ j, Trim ((Obj.change (House.pull B (Subtype.val : {i // k i = j} → α) .rfl)).obj X)) :
    Trim X := by
  obtain ⟨A,⟨i⟩⟩ := hx
  refine ⟨A, VP.Trim.partition k fun j => ?_, ⟨i⟩⟩
  exact (h j).vp (.ofIso ((Obj.change (House.pull B Subtype.val .rfl)).mapIso i))

end House

namespace Rig

variable {X Y : Seen R b B} {u : Rig (saw R b B) X} {v : Rig (saw R b B) Y}

abbrev Slim (u : Rig (saw R b B) X) := House.Trim u.rep

lemma LSM.slim {f} (h : u.LSM v f) (hu : u.Represented) (hv : v.Slim) : u.Slim := by
  obtain ⟨k,e⟩ := h.lift
  have := h.split_lift (hu.ap_injective hu) e
  exact hv.retract ⟨k,retraction k,IsSplitMono.id k⟩ hu

lemma LSE.backward {f} (h : u.LSE v f) : ∃ g, v.LSM u g := by
  obtain ⟨g,l,e⟩ := h.exists_sec
  exact ⟨g,l,_,h.lift,e⟩

variable {δ : α → Type} [∀ i, Fintype (δ i)] [∀ i, DecidableEq (δ i)]

/-- Transfer through a split batch row lifting. -/
lemma Cover.slim {Z} {w : Rig (saw R (b.comp (Sigma.fst (β := δ))) (fun i => B i.1)) Z}
    {f} (h : Cover (Seen.adj δ) w (u.reindex Sigma.fst) f) (hu : u.Represented)
    (m : ExpLin b.u (fun i => (Fintype.card (δ i) : ℝ))) (hw : w.Slim) :
    u.Slim := by
  have hb : b.Batch δ := b.scaledModerate_of_expLin m
  let H := House.batch R b B hb
  let w' := w.extract hw.rep
  let t' := w'.push H.totalIso
  let t := t'.post
  have kt : t.Slim :=
    ⟨_, (hw.vp (.ofIso (w.extractIso hw.rep))).total hb m, ⟨.refl _⟩⟩
  have ks : Spans (Seen.adj δ) w (t.reindex Sigma.fst) := by
    have k := (spans H w').post
    erw [post_batch] at k
    exact k.replace (lIso_extract hw.rep) (lIso_refl _)
  obtain ⟨g,l,e⟩ := h.section_
  have ku : u.LSM t ((Seen.adj δ).lift g) :=
    ⟨ks.col (resums_batch hb hu kt.rep) l, _, ks.desc (resums_batch hb kt.rep hu) h.lift,
       by rw [BatchAdj.lift_desc, e]⟩
  exact ku.slim hu kt

end Rig
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4
