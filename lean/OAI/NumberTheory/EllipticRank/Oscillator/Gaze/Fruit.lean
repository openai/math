module
public import OAI.NumberTheory.EllipticRank.Oscillator.Gaze.Luster
public import OAI.NumberTheory.RankCircuits.Ramp.Echo
public import OAI.NumberTheory.EllipticRank.Oscillator.Gaze.Replay

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Ramp

open NSA Growth ScaleSeq Igneous Leaf
open scoped Rack

set_option synthInstance.maxSize 4096

open Hearth Arena.Pt HChannel

variable {A : Arena topS} {V : A.Obj} {E : EC.Env}

theorem kiln_shift {X Y u v : V.Pt} {s : Scale}
    (x : Split u v X) (y : Split u v Y) : Echo s (X+u) (Y+u) X Y :=
  ⟨by rw [x.d_tr y]; trop,
   fun _ => by rw [x.tail_tr y]; trop,
   fun _ => by rw [y.tail_tr x]; trop⟩

theorem kiln_free (E : EC.Env) : hIndep (codon E) (letterbook E) := by
  -- As RC Ramp/Independent; also used separately as independent_books in Trial/Cost.
  standardize
  exact (Indep.fst_snd.pull (Uniform.equiv (Equiv.prodAssoc _ _ _).symm)).of (.refl _)
    (fun _ _ e => congrArg Prod.fst e)

private theorem small_beacon (E : EC.Env) (F : Shape) (j : ℕˢ) :
    (QS 600).Mod (info (out (beaconKeys F (1 : ReadPerm E) j))) := by
  rw [show out _ = (Marks E ×ᵢ Bits E) by standardize; rfl,info_prod]
  trop [info_marks_mod E,info_bits_bound E]

namespace Console
variable [Oven V] (c : Console E V)

/-- Seed allowing variable shape. -/
def fruit (F : Shape) := c.rise (beaconKeys F 1) + c.beam (letterbook E)

theorem urn_fruit (e : Enamel E) (b) : (c.urn e).seed b = c.fruit (frame b) :=
  c.urn_seed e b

theorem scat {F G} (f : Briefly F) (g : Briefly G) :
    Echo sampleS (c.fruit F) (c.fruit G) (c.aim F) (c.aim G) ∧
    (QS 600).Mod ((c.fruit F).d (c.fruit G)).val := by
  obtain ⟨v,_,p⟩ := c.beam_span (kiln_free E).symm (by brief) (by brief)
  let b := fun H => c.rise (beaconKeys H 1)
  have xf := (p _ (c.beacon_warm f)).1
  have xg := (p _ (c.beacon_warm g)).1
  have mod {H} (h : Briefly H) : (QS 600).Mod ((b H).d c.center).val :=
    c.rise_sized (playable_beacon E h) (by trop) fun _ _ => small_beacon ..
  have m : (QS 600).Mod ((b F).d (b G)).val := by
    rtrop [mod f,mod g,d_triangle (b F) c.center (b G),d_comm c.center (b G)]
  obtain ⟨u,w,p⟩ := c.beacon_peel
  exact ⟨(kiln_shift xf xg).trans ((Echo.near (p f).1 (p g).1 (by unfold b at m; trop)).trans
      (kiln_shift (p f).2 (p g).2)),
    by rw [fruit,fruit,xf.d_tr xg]; exact m⟩

theorem fruit_link {F G} (f : Briefly F) (g : Briefly G)
    {p : ReadPerm E} (bp : Briefly p) (fixed : rewind (letterbook E) p = letterbook E)
    {k : Scale} (lo : QS 600 ≤ k) (hi : k ≤ sampleS)
    (link : ∀ j : ℕˢ, Relates k (beacon E F (stamp j))
      (pull (beacon E G (stamp j)) (opack fun x => p x))) :
    (c.fruit F).Near k (c.twist p (c.fruit G)) := by
  have wf := playable_beacon E f; have wg := playable_beacon E g
  have b : Broad p := by brief
  rw [fruit,fruit,(c.twist p).map_add,c.twist_beam (by brief) b,fixed]
  refine Near.add ?_ (.refl _)
  rw [rise,c.twist_word b wg]
  refine near_bake tick_ok (by legal) (by legal) (fun j hj =>
    c.leaf_near (wf.ok j hj) ((replay_playable wg bp).ok j hj)
      (by trop [small_beacon E F j]) (by trop) hi ?_)
  have unit (K : HChannel (Packet E)) : pull K (opack fun x => (1 : ReadPerm E) x) = K := by standardize; rfl
  rw [replay_eval,beaconKeys_val,beaconKeys_val,unit,unit]
  exact link j
