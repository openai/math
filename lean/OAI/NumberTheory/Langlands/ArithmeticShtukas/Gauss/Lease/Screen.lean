module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Gauss.BareZone

/-!
# Specialization on available Mist
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Gauss

open CategoryTheory.Langlands

open _root_.Filter Topology BT
open LatticeModifications EN Lab
open scoped Ac

variable [GenericKit.{0}] {C : Ac.{0}} [Abel C] [TauDepth C] [Measured C]
variable [LengthComplete C] [LocalCore C] [SemTensor C] [TailTensor C]
variable {K : LabelKit} {G : Geo K} {R : KitRep K (FB C)}
variable {I J : Type} {U : Ultrafilter I} {V : Ultrafilter J}
variable {A B : Lab K} {d e : ℝ}


namespace Lease.Screen
variable {L : Lease R U} (S : L.Screen V)

def Graph (p : Mist U (R.space A)) (q : Mist V (R.space A)) : Prop :=
  ∃ d, 0 < d ∧ ∃ (X : CineCut R I A d) (Y : CineCut R J A d), S.sp X Y ∧
    ∃ b, p = shift (X.frame U) b ∧ q = shift (Y.frame V) b

variable {S} {p p' : Mist U (R.space A)} {q q' : Mist V (R.space A)}

lemma Graph.bare (h : S.Graph p q) : L.Bare p := by
  obtain ⟨d,hd,X,_,s,b,hp,_⟩ := h
  exact ⟨d,hd,X,S.source s,b,hp⟩

lemma Graph.shifted (h : S.Graph p q) (t : ℝ) : S.Graph (shift p t) (shift q t) := by
  obtain ⟨d,hd,X,Y,s,b,rfl,rfl⟩ := h
  exact ⟨d,hd,X,Y,s,b+t,shift_shift ..,shift_shift ..⟩

lemma exists_graph (S : L.Screen V) (hp : L.Bare p) : ∃ q, S.Graph p q := by
  obtain ⟨d,hd,X,hX,b,hp⟩ := hp
  obtain ⟨Y,s⟩ := S.target hd hX
  exact ⟨_,d,hd,X,Y,s,b,hp,rfl⟩

lemma Graph.wide (h : S.Graph p q) :
    ∀ᶠ z : ℝ in atTop, ∃ (X : CineCut R I A z) (Y : CineCut R J A z), S.sp X Y ∧
      X.frame U = shift p (z/2) ∧ Y.frame V = shift q (z/2) := by
  obtain ⟨d,hd,X,Y,s,b,rfl,rfl⟩ := h
  filter_upwards [can_wide d b] with z hz
  exact ⟨X.wide b z hz.1 hz.2,Y.wide b z hz.1 hz.2,
    S.lower (hd.trans_le hz.1) hz.2 (S.raise hd hz.1 s),
    CineCut.frame_wide U hd .., CineCut.frame_wide V hd ..⟩

lemma Graph.mono (h : S.Graph p q) (k : S.Graph p' q') (le : p ≤ p') : q ≤ q' := by
  obtain ⟨z,hz,⟨X,Y,s,x,y⟩,X',Y',s',x',y'⟩ :=
    ((eventually_gt_atTop (0:ℝ)).and (h.wide.and k.wide)).exists
  have g := S.mono hz s s'
  rw [CineCut.loss_frame U hz, x,x', CineCut.loss_frame V hz, y,y', gap_shift_shift, gap_shift_shift,
    gap_eq_zero,gap_eq_zero] at g
  exact g le

lemma Graph.ranked (h : S.Graph p q) :
    rk p - rk (0 : Mist U (R.space A)) = rk q - rk (0 : Mist V (R.space A)) := by
  obtain ⟨d,hd,X,Y,s,b,rfl,rfl⟩ := h
  have e := S.size hd s
  rw [CineCut.size_frame U hd, CineCut.size_frame V hd] at e
  rw [rk_shift,rk_shift,Mist.mass,Mist.mass]
  linarith

lemma Graph.unique (h : S.Graph p q) (k : S.Graph p q') : q = q' :=
  le_antisymm (h.mono k le_rfl) (k.mono h le_rfl)

variable (S)

structure Sends (f : Mist U (R.space A) → Mist V (R.space A)) : Prop where
  drift : Drift (L.shore A) f
  lip : LipschitzWith 1 f
  lands {p : _} {q : _} : S.Graph p q → f p = q

lemma exists_sends [AptAPI.{0}] (A : Lab K) :
    ∃ f : Mist U (R.space A) → Mist V (R.space A), S.Sends f := by
  choose! f h using (fun p : Mist U (R.space A) => fun hp => S.exists_graph (p:=p) hp)
  have drift : Drift (L.sand A) f := {
    mono := fun hp hp' => (h _ hp).mono (h _ hp')
    mass := fun hp hp' => by linarith [(h _ hp).ranked, (h _ hp').ranked]
    move := fun hp t => (h _ ((L.sand A).shifted hp t)).unique ((h _ hp).shifted t) }
  obtain ⟨g,d,l,eq⟩ := drift.sail ⟨_, L.bare_zero A⟩
  exact ⟨g,d,l,fun k => (eq _ k.bare).trans ((h _ k.bare).unique k)⟩

end Lease.Screen
end OAI.NumberTheory.Langlands.ArithmeticShtukas.Gauss
