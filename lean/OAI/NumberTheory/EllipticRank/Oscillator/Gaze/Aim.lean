module
public import OAI.NumberTheory.EllipticRank.Oscillator.Gaze.Chord

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.inferInstanceAs.wrap.reuseSubInstances false

namespace OAI.NumberTheory.RankCircuits.Ramp

open NSA Growth ScaleSeq Igneous Leaf
open scoped Rack

set_option synthInstance.maxSize 4096

variable (E : EC.Env)

@[internal] def singers : Packet E ⟶ᵢ Marks E := opack marks

theorem singers_val (p : Packet E) : singers E p = marks p :=
  opack_apply (by legal) p

theorem singers_uniform : hUniform (singers E) := by
  standardize; exact Uniform.fst

theorem singers_note (j : Marker) : Leaf.coord (singers E) j = note E j := by standardize; rfl

open HChannel

theorem info_marks_mod : (QS 600).Mod (info (Marks E)) := by rw [info_marks]; trop

theorem intent_out (F s) : out (intent E F s) = Marks E := boil_out _

theorem intent_tuneful {F s} (b : Briefly F) (a : Briefly s) : Tuneful (intent E F s) :=
  ⟨by brief,by rw [Gentle,intent_out]; trop [info_marks_mod E]⟩

theorem intent_keyed (F s) : Keyed (singers E) (intent E F s) := by
  standardize
  intro p q h
  change p.1 = q.1 at h
  simp only [heat,h]

theorem intentKeys_one (F j) : intentKeys F (1 : ReadPerm E) j = intent E F (stamp j) := by
  standardize; rfl

theorem playable_intent {F} (b : Briefly F) : Playable (intentKeys F (1 : ReadPerm E)) := by
  apply playable; intro j h
  rw [intentKeys_one]; exact intent_tuneful E b (by brief [terse_tick h])

theorem hears_intent (F) : Hears tickDepth (intentKeys F 1) (singers E) := by
  intro _ _; rw [intentKeys_one]; exact intent_keyed ..

namespace Console

open Arena.Pt
variable {E} {A : Arena topS} {V : A.Obj} (c : Console E V)

/-- Word with the shaped marker channels (no bit disclosures here). -/
def aim (F : Shape) := c.rise (intentKeys F 1)

variable [Oven V]

@[legal] theorem legal_intentKeys : Legal (@intentKeys E) := by
  let f : Shape ⟶ᵢ ReadPerm E ⟶ᵢ Keys E := opack fun F => opack (intentKeys F)
  rw [show @intentKeys E = (fun F o => f F o) by funext; standardize; rfl]
  legal

@[legal] theorem legal_aim : Legal c.aim := by unfold aim rise; legal

/-- Refined radius. -/
theorem rise_sized {k : Keys E} (w : Playable k) {g : Scale} (gains : g.Mod U)
    (h : ∀ j < 2^tickDepth, g.Mod (info (out (k j)))) :
    g.Mod ((c.rise k).d c.center).val := by
  obtain ⟨j,hj,e⟩ := worse_d w.full
    (f:=fun j => c.leaf (k j)) (g:=fun _ => c.center)
    (by legal) (by legal)
  rw [bake_const w.full] at e
  change (c.rise k).d c.center ≤ _ at e
  rtrop [d_nonneg (c.rise k) c.center,c.leaf_le (w.ok j hj),h j hj]

theorem aim_mod {F} (b : Briefly F) :
    (QS 600).Mod ((c.aim F).d c.center).val := by
  apply c.rise_sized (playable_intent E b) (by trop)
  intro _ _; rw [intentKeys_one,intent_out]; exact info_marks_mod E

@[legal] theorem legal_bow : Legal (@bow E) := by
  let f : (Packet E ⟶ᵢ Tone E) ⟶ᵢ ℕˢ ⟶ᵢ fixed ℝ ⟶ᵢ Keys E :=
    opack fun x => opack fun t => opack (bow x t)
  rw [show @bow E = (fun x t z => f x t z) by funext; standardize; rfl]
  legal
