module
public import OAI.NumberTheory.EllipticRank.Oscillator.Aura.Beam
public import OAI.NumberTheory.EllipticRank.Oscillator.Clay.Twist

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.inferInstanceAs.wrap.reuseSubInstances false

namespace OAI.NumberTheory.RankCircuits.Ramp

open NSA Growth ScaleSeq Igneous Leaf
open scoped Rack

set_option synthInstance.maxSize 4096

variable {E : EC.Env} {A : Arena topS} {V : A.Obj}
variable {B C : Obj.{0}}

variable {d : ℕˢ} {k l : Keys E} {X : Packet E ⟶ᵢ B} {Y : Packet E ⟶ᵢ C}

/-- Pullbacks. -/
@[internal] def rewind (X : Packet E ⟶ᵢ B) (p : HPerm (Packet E)) : Packet E ⟶ᵢ B :=
  ★(fun z => X (p z))

@[internal] def replay (k : Keys E) (p : HPerm (Packet E)) : Keys E :=
  ★(fun i => (k i).pull p)

@[internal] def feeder (p : HPerm (Packet E)) : HPerm (Feed E) :=
  ★(p.prodCongr (Equiv.refl _))

variable {p : HPerm (Packet E)}

theorem Horn.twist_eq (h : Horn E V) (p : HPerm (Packet E)) :
    h.twist p = (h.act (Radio.feed p))⁻¹ := by
  rw [twist,act,show hitEar p = relaySource (Radio.feed p) by standardize; rfl]

namespace Quarry

variable (q : Quarry E V)

theorem twist_beam (x : WideArrow X) (b : Broad p) :
    q.twist p (q.beam X) = q.beam (rewind X p) := by
  have h := q.pos_route (p:=Radio.feed p) (by brief) (pure_wide x)
    (Z:=pureRay (rewind X p)) (by standardize; intro; rfl)
  rw [q.twist_eq,beam,beam,← h]
  simp

theorem twist_back (x : WideArrow X) (b : Broad p) :
    q.twist p (q.back X) = q.back (rewind X p) := by
  rw [q.twist_eq,back,back,← (q.gold.transport (Radio.feed p) (halo_wide x) (by brief)).2]
  simp
  congr 1; standardize; rfl

theorem back_same (h : hSame X Y) : q.back X = q.back Y := by
  unfold back Gourd.neg
  congr 1
  obtain ⟨u,v⟩ := (hSame_iff ..).mp h
  have a := halo_halo u; have b := halo_halo v
  standardize with a b
  funext p; exact propext ⟨fun e => b e,fun e => a e⟩

end Quarry

namespace Console

variable (c : Console E V)

theorem twist_turn (p : HPerm (Packet E)) : c.twist p = (c.turn (feeder p))⁻¹ := by
  rw [c.twist_eq,turn,show Radio.feed p = steerLobby (feeder p) by standardize; rfl]

variable [Oven V]

@[internal] private def retake (s : Draw E B) (p : HPerm (Packet E)) : Draw E B :=
  ★(fun z => s (p z.1,z.2))

theorem twist_leaf {K : PipeKey E} (b : Broad p) (x : Broad K) :
    c.twist p (c.leaf K) = c.leaf (HChannel.pull K (opack fun z => p z)) := by
  have bf : Broad (feeder p) := by brief
  rw [twist_turn,leaf,leaf, ← c.sample_same (s:=retake (pen leftPen K) p)
    (u:=pen leftPen (HChannel.pull K (opack fun z => p z))) (by
    standardize; exact ⟨fun _ _ h => h,fun _ _ h => h⟩)]
  set S := c.turn (feeder p)
  have h : S (c.sample (retake (pen leftPen K) p)) = c.sample (pen leftPen K) := by
    unfold S sample play
    rw [spin_bake _ (by legal)]
    refine bake_congr (by legal) (by legal) (fun j hj => ?_)
    rw [(c.turn _).map_add,c.turn_center bf,c.turn_note
      (coupon_wide (s:=pen leftPen K) (by brief) hj) bf (by standardize; intro; rfl)]
  rw [← h]; simp

theorem twist_word (b : Broad p) (w : Works d k) :
    c.twist p (c.word d k) = c.word d (replay k p) := by
  rw [word,word,spin_bake _ (by legal)]
  refine bake_congr (by legal) (by legal) (fun j hj => ?_)
  rw [c.twist_leaf b ((w.ok j hj).name.mono normal_wide)]
  congr 1; standardize; rfl

theorem twist_fix (b : Broad p) (w : Works d k) (h : Hears d k X)
    (e : ∀ z, X (p z) = X z) :
    c.twist p (c.word d k) = c.word d k := by
  rw [c.twist_word b w]
  refine c.word_congr (fun j hj => ?_)
  have a := h j hj
  standardize with a e
  have s := funext (fun z => a (e z))
  unfold Channel.pull
  beta_reduce
  rw [s]
