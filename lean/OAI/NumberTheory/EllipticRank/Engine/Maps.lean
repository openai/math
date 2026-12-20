module
public import OAI.NumberTheory.EllipticRank.Engine.Band
public import OAI.NumberTheory.EllipticRank.Engine.Locked

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Engine
open OAI.NumberTheory.RankCircuits NSA Growth
set_option synthInstance.maxSize 4096

open HX Motor Market
variable {s : AlphabetH} {G : Scale} {b : Budget G s} {K : Sig G}
  {H : Motor b K} {o : Obs G} {A B C : K.Wire}

namespace Motor

variable (H)

/-- Image ticket by composing output. Can work with socket solutions,
which commute with wiring. -/
def image (E : H.Ticket A) (f : K.Arr A B) : H.Ticket B :=
  ⟨E.g,H.send f E.x,E.ok,E.good.send f⟩

/-- Kernel ticket by imposing a locked constraint. -/
def cutBy (E : H.Ticket A) (f : K.Arr A B) : H.Ticket A :=
  E.plus (H.ok_eye (E.good.send f))

@[legal] theorem legal_image : Legal (@image _ _ _ _ H) := by unfold image; legal
@[legal] theorem legal_cutBy : Legal (@cutBy _ _ _ _ H) := by unfold cutBy; legal

variable (E : H.Ticket A) (f : K.Arr A B)

theorem pts_image (p : H.Point o B) :
    p ∈ H.pts (H.image E f) o ↔ ∃ a ∈ H.pts E o, H.act f a = p := by
  constructor
  · intro m
    obtain ⟨i,w,g,rfl⟩ := mem_pts.mp m
    refine ⟨_,plays_mem E w.plays g,?_⟩
    rw [(w.plays.live E.good).act,← H.plug_send]; rfl
  · rintro ⟨_,m,rfl⟩
    obtain ⟨i,w,g,rfl⟩ := mem_pts.mp m
    rw [(w.plays.live E.good).act,← H.plug_send]
    exact plays_mem (H.image E f) w.plays g

theorem wired (o : Obs G) :
    H.Knows o (E.full (H.eye A)) {see (H.eye B) 0 (H.send f E.x)} :=
  (Knows.of_le (E.ok_full (H.sense_eye _)) le_sup_right).send f

theorem pts_cutBy (a : H.Point o A) :
    a ∈ H.pts (H.cutBy E f) o ↔ a ∈ H.pts E o ∧ H.act f a = 0 := by
  by_cases m : a ∈ H.pts E o
  · rw [and_iff_right m]
    obtain ⟨i,w,g,rfl⟩ := mem_pts.mp m
    rw [cutBy,locked (H.wired E f o) w.plays g,(w.plays.live E.good).act,← H.plug_send,
      (w.plays.live (E.good.send f)).snap_eq_zero,Op.load_only,Op.run_see]
  · exact iff_of_false (fun k => m (pts_plus _ k)) (fun k => m k.1)

theorem dim_cutBy :
    H.dim (H.cutBy E f) = H.dim E - H.dim (H.image E f) :=
  dim_plus (H.wired E f ⊤) _

namespace Band

variable {H}
variable (U : H.Band A) (k : K.Arr A B)

def image : H.Band B := byTop (fun p => ∃ a ∈ U.pts ⊤, H.act k a = p)

def cut : H.Band A := byTop (fun a => a ∈ U.pts ⊤ ∧ H.act k a = 0)

theorem image_band : (H.band E).image k = H.band (H.image E k) :=
  byTop_eq (H.pts_image E k)
theorem cut_band : (H.band E).cut k = H.band (H.cutBy E k) :=
  byTop_eq (H.pts_cutBy E k)

theorem pts_image (p : H.Point o B) :
    p ∈ (U.image k).pts o ↔ ∃ a ∈ U.pts o, H.act k a = p := by
  obtain ⟨E,rfl⟩ := U.rep; rw [image_band]; exact H.pts_image E k p

theorem pts_cut (a : H.Point o A) :
    a ∈ (U.cut k).pts o ↔ a ∈ U.pts o ∧ H.act k a = 0 := by
  obtain ⟨E,rfl⟩ := U.rep; rw [cut_band]; exact H.pts_cutBy E k a

@[legal] theorem legal_image : Legal (@image _ _ _ _ H) := by
  legal_intro I A hA B hB U hU k hk
  obtain ⟨E,h,rfl⟩ := present hU.asLegal
  simp only [image_band]; legal

@[legal] theorem legal_cut : Legal (@cut _ _ _ _ H) := by
  legal_intro I A hA B hB U hU k hk
  obtain ⟨E,h,rfl⟩ := present hU.asLegal
  simp only [cut_band]; legal

theorem rank_length : (U.cut k).dim + (U.image k).dim = U.dim := by
  obtain ⟨E,rfl⟩ := U.rep
  rw [cut_band,image_band]
  simp [H.dim_cutBy]

/-- Lifting along images for plots, via solver for image ticket. -/
theorem lift_image {I : Probe} {A B : I → K.Wire} {U : ∀ i, H.Band (A i)}
    {f : ∀ i, K.Arr (A i) (B i)} {p : ∀ i, H.Point o (B i)}
    (hA : Legal A) (hB : Legal B) (hU : Legal U) (hf : Legal f) (hp : Legal p)
    (k : ∀ i, p i ∈ ((U i).image (f i)).pts o) :
    ∃ a : ∀ i, H.Point o (A i), Legal a ∧ ∀ i, a i ∈ (U i).pts o ∧ H.act (f i) (a i) = p i := by
  obtain ⟨E,h,rfl⟩ := present hU
  simp only [image_band,band_pts] at k
  obtain ⟨j,lj,w⟩ := legal_owned _ _ k (fun _ => 0)
  have q i := (w i).2.1.plays.live (E i).good
  refine ⟨_,legal_snap q,fun i => ⟨plays_mem (E i) (w i).2.1.plays (w i).2.2.1,?_⟩⟩
  rw [(q i).act,← H.plug_send]
  exact (w i).2.2.2
