module

public import OAI.NumberTheory.Langlands.EN.Socket.Pole
public import OAI.NumberTheory.Langlands.EN.Screen.ScreenLimit
public import OAI.NumberTheory.Langlands.EN.GeoUL.Stream
public import OAI.NumberTheory.Langlands.EN.Patchbay

/-!
# Horizontal poles in ultralimits

In a Patchbay, poles representing a lifted arrow are represented by
micro poles. Pathwise, track arrows in general have internal poles.
With screen limits, the passive views are strongly represented.
-/

public section

namespace OAI.NumberTheory.Langlands.EN

open Logic.Langlands

variable {I : Type} {F : LabelFamily I} {σ : ULScale I} {M : I → Type}
variable {Gs : (i : I) → Geo (F.K i)} {G : Geo F.kit} (L : GeoUL F.lens σ Gs G)

section Tracks

variable [GeoULResults L] [SortTheorem] [Env] [Control G] [Split G]
variable (S : Socket G) {A : ALab F.kit} (w : S.plan.Wire A)

local notation "T" => L.tracks S M

lemma GeoUL.tracks_poles (f : Mor ((T).const (S.box w)) ((T).const (S.box w))) (a t) :
    L.Stream (fun p => (S.poles w).pt a (((T).path p).map f) t) := by
  cases a with
  | pos => exact L.tracks_range S t w f
  | neg => exact (L.tracks_ker S t w f).warm (-t)


variable {D : I → PosReal} {X : I → BTProb} {Y : BTProb}
variable {H : BTProb.Limit F.U D X Y} {s : Screen G A.lab Y}
variable {ss : ∀ i, Screen (Gs i) (A.lab.seq i) (X i)}

lemma Screen.Limit.tracks_poles (h : Screen.Limit L H ss s) (hs : s.Guard A)
    (f : Mor ((T).const (S.box w)) ((T).const (S.box w))) (a t) :
    PathInternal H.Strong (fun p => s.view ((S.poles w).pt a (((T).path p).map f) t)) := by
  obtain ⟨x, hx⟩ := L.tracks_poles S w f a t
  exact ⟨fun i m => (ss i).view (x i m), fun p => h.strong (hx p) (S.poles_tight w hs ..)⟩

end Tracks

namespace Patchbay

open Filter
open scoped Topology

variable (B : Patchbay F σ) (X : B.C) [Env] [PatchTheorem]

lemma rep_poles (f : B.ArrayMor X X) (a t) :
    B.L.Rep (fun i => ((B.Ss i).poles (X.src i)).pt a (f i) (t * σ.T i))
      ((B.S.poles X.tgt).pt a (B.lift X X f) t) := by
  cases a with
  | pos => exact B.rep_range X X t f
  | neg =>
    exact B.L.warm_rep (B.rep_ker X X t f)
      (by simpa only [neg_mul] using (GeoUL.scaled_Tendsto (F := F) (s := σ) (-t)))

lemma lim_weight {f : B.ArrayMor X X} (hf : ∀ᶠ i in F.U.f, VReg (f i)) :
    Tendsto (fun i => ((B.Ss i).poles (X.src i)).weight (f i) / σ.R i) F.U.f
      (𝓝 ((B.S.poles X.tgt).weight (B.lift X X f))) := by
  refine (B.rep_range X X 1 f).lim_len.congr' ?_
  filter_upwards [hf] with i hi
  change rk (((B.Ss i).W.eval (1 * σ.T i)).map (f i)).range / _ = _
  rw [(B.Ss i).poles_rank (X.src i) hi (by simpa using (σ.T_pos i).le),
    one_mul, ← σ.T_mul_R, mul_div_mul_left _ _ (σ.T_pos i).ne']

end Patchbay
end OAI.NumberTheory.Langlands.EN
