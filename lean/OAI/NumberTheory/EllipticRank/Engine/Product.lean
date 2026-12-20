module
public import OAI.NumberTheory.EllipticRank.Engine.Band

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Engine
open OAI.NumberTheory.RankCircuits NSA Growth
set_option synthInstance.maxSize 4096

open HX Motor Market
variable {s : AlphabetH} {G : Scale} {b : Budget G s} {K : Sig G}
  {H : Motor b K} {o : Obs G} {A B C : K.Wire}

theorem LR_cases (x : Store s) : (∃ y, L s y = x) ∨ ∃ y, R s y = x := by
  standardize
  obtain ⟨(_|_),y,e⟩ := Alphabet.channel_surj (I := Bool) x
  · exact .inl ⟨_,e⟩
  · exact .inr ⟨_,e⟩

theorem Market.Ready.pair {M : Market b} {f i : Socket s}
    (r : M.Ready o f) (t : M.Ready o i) (a : f.Apart i) :
    ∃ k : Socket s, M.Ready o k ∧ k.comp (L s) = f ∧ k.comp (R s) = i := by
  obtain ⟨k,rfl,rfl⟩ := from_pair a
  obtain ⟨_,d,hl⟩ := r
  obtain ⟨_,e,hr⟩ := t
  refine ⟨k,⟨_,d.sup e,?_⟩,rfl,rfl⟩
  intro x m
  obtain ⟨y,rfl⟩ := k.mem_range.mp m
  rcases LR_cases y with ⟨z,rfl⟩|⟨z,rfl⟩ <;> rw [← Socket.comp_apply]
  · exact Board.area_mono le_sup_left (hl (Socket.mem ..))
  · exact Board.area_mono le_sup_right (hr (Socket.mem ..))

namespace Motor
open Knobs

theorem Point.prod_ext {p q : H.Point o (prod A B)}
    (l : H.act (fst A B) p = H.act (fst A B) q)
    (r : H.act (snd A B) p = H.act (snd A B) q) : p = q := by
  rw [← act_id p,← act_id q,← Coherent.sum_id A B,act_add_map,act_add_map]
  simp only [act_comp,l,r]

variable (H)

def pair (x : H.Signal A) (y : H.Signal B) : H.Signal (prod A B) :=
  H.send (inl A B) x + H.send (inr A B) y

@[legal] theorem legal_pair : Legal (@pair _ _ _ _ H) := by unfold pair; legal

@[simp] theorem fst_pair (x : H.Signal A) (y : H.Signal B) :
    H.send (fst A B) (H.pair x y) = x := by
  rw [pair,send_add,← send_comp,← send_comp,Coherent.fst_inl,Coherent.fst_inr]
  simp

@[simp] theorem snd_pair (x : H.Signal A) (y : H.Signal B) :
    H.send (snd A B) (H.pair x y) = y := by
  rw [pair,send_add,← send_comp,← send_comp,Coherent.snd_inl,Coherent.snd_inr]
  simp

/-- Product ticket via left and right sockets. -/
def product (E : H.Ticket A) (F : H.Ticket B) : H.Ticket (prod A B) :=
  let w := E.into (L s)
  let v := F.into (R s)
  ⟨w.g ⊔ v.g,H.pair w.x v.x,w.ok.sup v.ok,(w.good.send _).add (v.good.send _)⟩

@[legal] theorem legal_product : Legal (@product _ _ _ _ H) := by unfold product; legal

variable (E : H.Ticket A) (F : H.Ticket B)

theorem pts_product (p : H.Point o (prod A B)) :
    p ∈ H.pts (H.product E F) o ↔ H.act (fst A B) p ∈ H.pts E o ∧ H.act (snd A B) p ∈ H.pts F o := by
  have g (k : Socket s) :
      H.Silent o (plug k ▷ (H.product E F).g) ↔
      H.Silent o (plug (k.comp (L s)) ▷ E.g) ∧ H.Silent o (plug (k.comp (R s)) ▷ F.g) := by
    simp [product,Card.into,← Op.mul_load]
  have eval {k} (w : H.Ready o k) :
      H.act (fst A B) (H.snap o (plug k ⋆ₑ (H.product E F).x)) =
        H.snap o (plug (k.comp (L s)) ⋆ₑ E.x) ∧
      H.act (snd A B) (H.snap o (plug k ⋆ₑ (H.product E F).x)) =
        H.snap o (plug (k.comp (R s)) ⋆ₑ F.x) := by
    have h := w.plays.live (H.product E F).good
    rw [h.act,h.act,← H.plug_send,← H.plug_send]
    simp [product,Card.into,← Op.mul_act]
  constructor
  · intro m
    obtain ⟨k,w,h,rfl⟩ := mem_pts.mp m
    rw [(eval w).1,(eval w).2]
    exact ⟨plays_mem E (w.comp _).plays ((g k).mp h).1,
      plays_mem F (w.comp _).plays ((g k).mp h).2⟩
  · rintro ⟨l,r⟩
    obtain ⟨i,ni,wi,hi,ei⟩ := owned l 0
    obtain ⟨j,nj,wj,hj,ej⟩ := owned r 1
    have n : i ≠ j := by intro e; rw [e,nj] at ni; exact one_ne_zero ni
    obtain ⟨k,w,kl,kr⟩ := wi.pair wj (Owner.apart n)
    refine mem_pts.mpr ⟨k,w,(g k).mpr ?_,Point.prod_ext ?_ ?_⟩
    · rw [kl,kr]; exact ⟨hi,hj⟩
    · rw [(eval w).1,kl,ei]
    · rw [(eval w).2,kr,ej]

namespace Band

variable {H}
variable (U : H.Band A) (V : H.Band B)

def prod : H.Band (Knobs.prod A B) :=
  byTop (fun p => H.act (fst A B) p ∈ U.pts ⊤ ∧ H.act (snd A B) p ∈ V.pts ⊤)

theorem prod_band : (H.band E).prod (H.band F) = H.band (H.product E F) :=
  byTop_eq (H.pts_product E F)

theorem pts_prod (p : H.Point o (Knobs.prod A B)) :
    p ∈ (U.prod V).pts o ↔ H.act (fst A B) p ∈ U.pts o ∧ H.act (snd A B) p ∈ V.pts o := by
  obtain ⟨E,rfl⟩ := U.rep; obtain ⟨F,rfl⟩ := V.rep
  rw [prod_band]; exact H.pts_product E F p

@[legal] theorem legal_prod : Legal (@prod _ _ _ _ H) := by
  legal_intro I A hA B hB U hU V hV
  obtain ⟨E,_,rfl⟩ := present hU.asLegal
  obtain ⟨F,_,rfl⟩ := present hV.asLegal
  simp only [prod_band]; legal
