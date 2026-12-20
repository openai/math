module
public import OAI.NumberTheory.BSD.RADCOM.C02.Enlarge.Drop.Price

/-!
# Revealing syntax
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Enlarge

open OAI.NumberTheory.HeckeWeil G AR C02 Mark Layout Exp Web Lat Loose
open scoped Classical

variable {F : Frame} [Copies F] {τ : Type} {D : τ → Slots}
  {A B C A' B' C' : F} {L M : Layout τ}
  {W : Web (Mark.frame F τ)}
  {σ : Type 1} {S : Signals F} {r : σ → Meter S τ} {k : Fixed r}


variable [Full F] {g : Grove r D} {a : σ} {X Y : Exp.frame F D}

namespace Gray
variable (s : Gray g a)

lemma iso_reveal : Isometry (s.reveal (X := X)) :=
  Isometry.of_dist_eq (fun x y => (dist_act _ _ _ _).trans (s.e.dist_see x y))

lemma reveal_zero (X : Exp.frame F D) :
    s.reveal (0 : s.V X) = g.hat a X.lay 0 := by
  rw [reveal, s.see_zero, g.apex_inv]

lemma reveal_anchor (X : Exp.frame F D) (t) :
    s.reveal (anchor t : s.V X) = g.hat a X.lay (anchor t) := by
  unfold reveal anchor
  rw [s.see_shift, act_shift, s.see_zero, g.apex_inv, g.hat_shift]

lemma reveal_up (x : base (r a).W A) :
    s.reveal (s.e.up x) = g.hat a .empty x := by
  rw [reveal, inv_act_eq_iff]
  exact (s.e.see_up x).trans (g.plain_hat a x).symm

lemma reveal_stack (I : Slots) (x : I → s.V X) :
    s.reveal (stack I x) = coreStack I (fun i => s.reveal (x i)) := by
  unfold reveal
  rw [inv_act_eq_iff,s.see_stack]
  erw [fit_stack]
  simp only [act_inv]


lemma reveal_mix (I : Slots) (m : I.GLQ) (x : s.V ((Exp.frame F D).copy I ▣ X)) :
    s.reveal (mix I m x) = coreMix I (A := X.spine) m (s.reveal x) := by
  unfold reveal
  rw [inv_act_eq_iff,s.see_mix]
  erw [fit_mix,act_inv]

end Gray

namespace Recipes
variable {s : ∀ a, Gray g a} (h : Recipes s)

include h

lemma cue (m : Cue X) :
    ∃ n : Cue X.spine, ∀ a t,
      (s a).reveal (m.run (s a).V t) =
        g.hat a X.lay (n.run (base (r a).W) t) := by
  induction m with
  | anchor X v => exact ⟨.anchor _ v, fun a t => (s a).reveal_anchor ..⟩
  | act u m ih =>
    obtain ⟨n,hn⟩ := ih
    obtain ⟨v,_,e⟩ := h.act u
    exact ⟨.act v n, fun _ _ => by simp only [Cue.run,e,hn,g.gate_hat]⟩
  | mix I p m ih =>
    obtain ⟨n,hn⟩ := ih
    exact ⟨.mix I p n, fun a t => by
      rw [Cue.run, Gray.reveal_mix, hn]
      exact g.mix_hat ..⟩
  | stack I m ih =>
    choose n hn using ih
    exact ⟨.stack I n, fun a t => by
      simp only [Cue.run,Gray.reveal_stack,hn]
      exact g.stack_hat ..⟩
  | @ten X Y m m' ih ih' =>
    obtain ⟨n,hn⟩ := ih
    obtain ⟨n',hn'⟩ := ih'
    obtain ⟨I,p,v,e⟩ := h.ten X Y
    exact ⟨.act v (.stack I (fun _ => .ten n n')), fun _ _ => by
      simp only [Cue.run,e,hn,hn',g.zip_hat,g.ruffle_hat,g.gate_hat]⟩

variable {T : Signals (Exp.frame F D)} {p : ∀ a, Run T (s a).V}
  (split : ∀ {X} (x : T.Var X) (v : ℝ) (_ : 0 < v),
    Shadow k (v * T.cost x) (fun t a => (s a).reveal (p a x (t*v))))

include split

lemma broadcast (z : Broadcast T X) :
    Shadow k z.cost (fun t a => (s a).reveal (z.run (p a) t)) := by
  induction z with
  | var x v hv => exact split x v hv
  | cue m =>
    obtain ⟨n,e⟩ := h.cue m
    simp only [Broadcast.run,Broadcast.cost,e]
    exact Shadow.hat k g _ (.cue n)
  | @ten X Y z z' ih ih' =>
    obtain ⟨I,w,v,e⟩ := h.ten X Y
    simp only [Broadcast.run,Broadcast.cost,e]
    exact ((ih.zip ih').ruffle I w).gate v (.refl _)


lemma compares [Nonempty σ] [∀ a, TrivialCenter (r a).W]
    (clear : Clear (fun a => (r a).room)) (fixed : ∀ L, k.has (g.y L))
    {Δ : (σ → ℝ) →ₗ[ℝ] ℝ} {c : ℝ}
    (hd : TestDiff Δ) (hc : k.Compares Δ c) :
    Compares (fun a => ({ W := (s a).V, play := p a } : Room T)) Δ c := by
  intro X z m t ht
  obtain ⟨n,e⟩ := h.cue m
  exact Shadow.price clear hd hc (fun a => (s a).iso_reveal) (fixed _)
    (fun a => (s a).reveal_zero X)
    (fun a => z.run (p a)) (h.broadcast split z) (fun a => m.run (s a).V t) n ht
    (fun a => e a t)

end Recipes
end OAI.NumberTheory.BSD.RADCOM.Enlarge
