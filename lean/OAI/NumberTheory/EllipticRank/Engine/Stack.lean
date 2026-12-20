module
public import OAI.NumberTheory.EllipticRank.Engine.Glue
public import OAI.NumberTheory.EllipticRank.Engine.Tuple
public import OAI.NumberTheory.EllipticRank.Engine.Band

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.inferInstanceAs.wrap.reuseSubInstances false
namespace OAI.NumberTheory.EllipticRank.Engine
open OAI.NumberTheory.RankCircuits NSA Growth
set_option synthInstance.maxSize 4096

open HX Motor Market
variable {s : AlphabetH} {G : Scale} {b : Budget G s} {K : Sig G}
  {H : Motor b K} {o : Obs G} {A B C : K.Wire}

namespace Motor

open Knobs

variable (H)
section
variable {J : NSA.Obj.{0}} [G.Small J] {W : J → K.Wire}
variable (E : ∀ j, H.Ticket (W j)) (hw : Legal W) (he : Legal E)

/-- Small product of tickets via channels. -/
def stack (hw : Legal W) (he : Legal E) : H.Ticket (pi W) :=
  ⟨gather (opack fun j => plug (channel s j) ▷ (E j).g),
    H.pack (fun j => plug (channel s j) ⋆ₑ (E j).x),
    b.ok_gather _ (fun j => by rw [opack_apply (by legal)]; exact (E j).ok.inPlug _),
    H.pack_good hw (by legal) (fun j => (E j).good.inPlug _)⟩

@[legal] theorem legal_stack : Legal (@stack _ _ _ _ H) := by unfold stack; legal

theorem eval_stack (j) :
    H.send (eval W j) (H.stack E hw he).x = plug (channel s j) ⋆ₑ (E j).x :=
  H.pack_eval hw (x := fun i => plug (channel s i) ⋆ₑ (E i).x) (by legal) j

/-- Product of subgroups. In the reverse direction, use legal choice of
solutions with distinct nonces, then glue sockets. -/
theorem pts_stack [o.q.Small J] (p : H.Point o (pi W)) :
    p ∈ H.pts (H.stack E hw he) o ↔ ∀ j, H.act (eval W j) p ∈ H.pts (E j) o := by
  let T := H.stack E hw he
  have tests {k} (w : H.Ready o k) :
      H.Silent o (plug k ▷ T.g) ↔
      ∀ j : J, H.Silent o (plug (k.comp (channel s j)) ▷ (E j).g) := by
    simp only [T,stack]
    rw [Silent.gather_plug w]
    exact forall_congr' fun j => by rw [opack_apply (by legal),← Op.mul_load,plug_plug]
  have act {k} (w : H.Ready o k) (j) :
      H.act (eval W j) (H.snap o (plug k ⋆ₑ T.x)) =
      H.snap o (plug (k.comp (channel s j)) ⋆ₑ (E j).x) := by
    rw [(w.plays.live T.good).act,← H.plug_send,H.eval_stack,← Op.mul_act,plug_plug]
  constructor
  · intro m j
    obtain ⟨k,w,g,rfl⟩ := mem_pts.mp m
    rw [act w]
    exact plays_mem (E j) (w.comp _).plays ((tests w).mp g j)
  · intro h
    have fin := G.small_hFinite J
    obtain ⟨n,inj⟩ : ∃ n : J ⟶ᵢ ℕˢ, ∀ j j', n j = n j' → j = j' := by
      standardize with fin
      let j := Encodable.ofCountable J
      exact ⟨Encodable.encode,fun _ _ h => Encodable.encode_injective h⟩
    obtain ⟨v,lv,y⟩ := legal_owned E _ h n
    obtain ⟨k,w,c⟩ := Ready.glue (fun j => (v j).socket) (by legal)
      (fun j => (y j).2.1) (fun j j' a => Owner.apart (fun e => a (inj j j' (by
        rw [← (y j).1,← (y j').1,e]))))
    refine mem_pts.mpr ⟨k,w,(tests w).mpr (fun j => ?_), Point.tuple_ext hw _ _ (fun j => ?_)⟩
    · rw [c]; exact (y j).2.2.1
    · rw [act w,c]; exact (y j).2.2.2

end

namespace Band
variable {H}

def pi {J : NSA.Obj.{0}} [G.Small J] {W : J → K.Wire}
    (U : ∀ j, H.Band (W j)) : H.Band (Knobs.pi W) :=
  byTop (fun a => ∀ j, H.act (Knobs.eval W j) a ∈ (U j).pts ⊤)

theorem pi_band {J : NSA.Obj.{0}} [G.Small J] {W : J → K.Wire}
    (E : ∀ j, H.Ticket (W j)) (hW : Legal W) (hE : Legal E) :
    pi (fun j => H.band (E j)) = H.band (H.stack E hW hE) :=
  byTop_eq (H.pts_stack E hW hE)

theorem pts_pi {J : NSA.Obj.{0}} [o.q.Small J] [G.Small J] {W : J → K.Wire} (hW : Legal W)
    {U : ∀ j, H.Band (W j)} (hU : Legal U) (a : H.Point o (Knobs.pi W)) :
    a ∈ (pi U).pts o ↔ ∀ j, H.act (Knobs.eval W j) a ∈ (U j).pts o := by
  obtain ⟨E,h,rfl⟩ := present hU
  rw [pi_band E hW h]
  exact H.pts_stack E hW h a

@[legal] theorem legal_pi : Legal (@pi _ _ _ _ H) := by
  legal_intro I J hJ sm hsm W hW U hU
  obtain ⟨E,h,k⟩ := select2 hJ.asLegal (fun i j E => U i j = H.band E) (by
    intro _ _ i hi j hj
    obtain ⟨E,h,k⟩ := present (U := fun p => U (i p) (j p)) (by legal)
    exact ⟨E,h,congrFun k⟩)
  rw [show U = fun i j => H.band (E i j) from funext fun i => funext (k i)]
  simp only [fun i => pi_band (E i) (hW.legal i) (by legal)]
  legal
