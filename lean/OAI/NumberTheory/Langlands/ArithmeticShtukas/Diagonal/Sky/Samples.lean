module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Diagonal.Stage.Rotor
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Diagonal.Skyline

/-!
# Sampling in a covered sky

Reflecting angle relations into the stage. DSL used in bundling rotors.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Diagonal

open scoped Ac Topology
open Filter

namespace Sky

variable {K : Ac.{0}} [Tensor K] {S : Store.{0}} {G H : Stock K S}
  {σ : SpoolData K} (s : Stage σ S)

abbrev pt (X : s.D.N) (i : s.I) : s.D.N :=
  s.root (s.atAngle i X)

abbrev Pics (t : ℝ) (X : s.D.N) := ∀ i, Sb (s.D.W.eval t (pt s X i))
abbrev Brushes (X Y : s.D.N) := ∀ i, s.D.W.Mat (pt s X i) (pt s Y i)

variable [Serre.Available.{0}] [Brew] [Wires.ExtensionKit.{0,0}]
  {s} (k : Sky s G H) {t : ℝ} {X Y Z : s.D.N}

def Samples (a : Sb (s.D.W.eval t X)) (p : Pics s t X) : Prop :=
  k.exp.ex.sub a = s.U.bsub (fun _ => s.D) t (s.spread X) p

def Paints (a : s.D.W.Mat X Y) (f : Brushes s X Y) : Prop :=
  k.exp.ex.mat a = s.U.bmat (fun _ => s.D) (s.spread X) (s.spread Y) f

omit [Serre.Available] [Brew] [Wires.ExtensionKit] in
private theorem agree {m n : s.D.S.Move} : s.D.S.Agree ⊥ m n := by
  intro r hr
  rw [le_bot_iff.mp hr, Store.act_bot, Store.act_bot]

namespace Paints
variable {k} {a a' : s.D.W.Mat X Y} {f f' : Brushes s X Y}

theorem congr (h : k.Paints a f) (hf : ∀ i, f i = f' i) : k.Paints a f' :=
  funext hf ▸ h

theorem eq (h : k.Paints a f) (h' : k.Paints a' f') (he : ∀ i, f i = f' i) : a = a' := by
  apply Wires.coeff_ext
  intro d
  apply k.exp.ex.arr_injective
  rw [Cloud.Emb.arr_coeff,Cloud.Emb.arr_coeff]
  exact congrArg (fun u => (s.U.brew fun _ => s.D).W.coeff u d)
    (Eq.trans (h.congr he) (Eq.symm h'))

theorem seq {b : s.D.W.Mat Y Z} {g : Brushes s Y Z} (h : k.Paints a f) (j : k.Paints b g) :
    k.Paints (a ≫ₐ b) (fun i => f i ≫ₐ g i) := by
  unfold Paints at *
  rw [Cloud.Emb.mat_seq,h,j]
  exact (s.U.bmat_seq (fun _ => s.D) (s.spread X) (s.spread Y) (s.spread Z) f g).symm

theorem wire (k : Sky s G H) (u : Mor X Y) :
    k.Paints (s.D.W.wire.map u) (fun i => s.D.W.wire.map (s.root.map ((s.atAngle i).map u))) := by
  unfold Paints
  rw [Cloud.Emb.mat_wire]
  exact (s.U.bmat_wire _ _ _ (s.spread.map u)).symm

theorem aid (k : Sky s G H) (X : s.D.N) :
    k.Paints (aid (s.D.W.wire X)) (fun _ => aid _) := by
  unfold Paints
  rw [Cloud.Emb.mat_aid]
  exact (s.U.bmat_aid _ (s.spread X)).symm

theorem move (h : k.Paints a f) (m : s.I → S.Move) :
    k.Paints (s.D.R.stored.move (s.U.cls m) a)
      (fun i => s.D.R.stored.move (s.U.cls fun _ => m i) (f i)) := by
  unfold Paints at *
  erw [k.exp.move m a,h]
  exact (s.U.bmat_move _ _ _ _ _).symm

theorem quiet (h : k.Paints a f) (hq : ∀ i, s.D.R.stored.Supports ⊥ (f i)) :
    s.D.R.stored.Supports ⊥ a := by
  intro m n _
  obtain ⟨m,rfl⟩ := s.U.cls_surjective m
  obtain ⟨n,rfl⟩ := s.U.cls_surjective n
  exact (h.move m).eq (h.move n) (fun i => hq i agree)

theorem wr (h : k.Paints a f) (Z : s.D.N) :
    k.Paints (s.D.R.active.wr a Z) (fun i => s.D.R.active.wr (f i) (pt s Z i)) := by
  let B := s.U.brew fun _ => s.D
  have m : B.R.active.wr (k.exp.ex.mat a) (s.spread Z) ≫ₐ B.W.wire.map (Langlands.aid _) =
      B.W.wire.map (Langlands.aid _) ≫ₐ k.exp.ex.mat (s.D.R.active.wr a Z) :=
    k.exp.ex.wr_square a Z
  rw [AF.map_aid,Mor.seq_aid,AF.map_aid,Mor.aid_seq] at m
  unfold Paints at *
  rw [← m,h]
  exact (s.U.bmat_wr _ (s.spread X) (s.spread Y) (s.spread Z) f).symm

theorem wl (h : k.Paints a f) (Z : s.D.N) :
    k.Paints (s.D.R.active.wl Z a) (fun i => s.D.R.active.wl (pt s Z i) (f i)) :=
  (wire k (tBraid Z X).hom).seq ((h.wr Z).seq (wire k (tBraid Z Y).inv))

theorem range (h : k.Paints a f) (t : ℝ) :
    k.Samples (s.D.W.coeff a t).range (fun i => (s.D.W.coeff (f i) t).range) := by
  unfold Samples
  unfold Paints at h
  rw [Cloud.Emb.sub_range, Cloud.Emb.arr_coeff,h]
  erw [← s.U.bedge_coeff _ t (s.spread X) (s.spread Y) f]
  exact (s.U.bsub_range ..).symm

end Paints

namespace Samples
variable {k} {a b : Sb (s.D.W.eval t X)} {p q : Pics s t X}

theorem congr (h : k.Samples a p) (he : ∀ i, p i = q i) : k.Samples a q :=
  funext he ▸ h

theorem le (h : k.Samples a p) (j : k.Samples b q) (hle : ∀ᶠ i in s.U.f, p i ≤ q i) : a ≤ b := by
  apply k.exp.ex.sub_le_sub.mp
  unfold Samples at *
  rw [h,j]
  exact s.U.bsub_mono_ae _ _ _ hle

theorem eq (h : k.Samples a p) (j : k.Samples b q) (he : ∀ i, p i = q i) : a = b :=
  le_antisymm (h.le j (.of_forall fun i => (he i).le)) (j.le h (.of_forall fun i => (he i).ge))

theorem tendsto (h : k.Samples a p) :
    Tendsto (fun i => (len s.D.C).sb (p i)) s.U.f (𝓝 ((len s.D.C).sb a)) := by
  unfold Samples at h
  rw [← k.exp.ex.sb_sub a,h]
  exact s.U.bsub_len _ _ (s.spread X) p

theorem bot (k : Sky s G H) (t : ℝ) (X : s.D.N) :
    k.Samples (⊥ : Sb (s.D.W.eval t X)) (fun _ => ⊥) := by
  unfold Samples
  rw [Cloud.Emb.sub_bot, UFrame.bsub_bot]

theorem inf (h : k.Samples a p) (j : k.Samples b q) :
    k.Samples (a ⊓ b) (fun i => p i ⊓ q i) := by
  unfold Samples at *
  rw [Cloud.Emb.sub_inf,h,j]
  exact (s.U.bsub_inf _ t (s.spread X) p q).symm

theorem push (h : k.Samples a p) (u : Mor X Y) :
    k.Samples (((s.D.W.eval t).map u).push a)
      (fun i => ((s.D.W.eval t).map (s.root.map ((s.atAngle i).map u))).push (p i)) := by
  unfold Samples at *
  rw [Cloud.Emb.sub_push, Cloud.Emb.arr_eval, h]
  erw [← s.U.bedge_map _ t _ _ (s.spread.map u)]
  exact (s.U.bsub_push ..).symm

theorem top (k : Sky s G H) (t : ℝ) (X : s.D.N) :
    k.Samples (⊤ : Sb (s.D.W.eval t X)) (fun _ => ⊤) := by
  unfold Samples
  rw [Cloud.Emb.sub_top, UFrame.bsub_top]

theorem sup (h : k.Samples a p) (j : k.Samples b q) :
    k.Samples (a ⊔ b) (fun i => p i ⊔ q i) := by
  unfold Samples at *
  rw [Cloud.Emb.sub_sup,h,j]
  exact (s.U.bsub_sup _ t (s.spread X) p q).symm

theorem pull (h : k.Samples a p) (u : Mor Y X) :
    k.Samples (((s.D.W.eval t).map u).pull a)
      (fun i => ((s.D.W.eval t).map (s.root.map ((s.atAngle i).map u))).pull (p i)) := by
  unfold Samples at *
  rw [Cloud.Emb.sub_pull, Cloud.Emb.arr_eval, h]
  erw [← s.U.bedge_map _ t _ _ (s.spread.map u)]
  exact (s.U.bsub_pull ..).symm

theorem cyl (h : k.Samples a p) (Z : s.D.N) :
    k.Samples (s.D.R.cyl Z a) (fun i => s.D.R.cyl (pt s Z i) (p i)) := by
  let B := s.U.brew fun _ => s.D
  have m : k.exp.ex.sub (s.D.R.cyl Z a) =
      ((B.W.eval t).map (aid _)).push (B.R.cyl (s.spread Z) (k.exp.ex.sub a)) :=
    k.exp.ex.sub_cyl Z a
  unfold Samples at *
  rw [m,AF.map_aid,Mor.aid_push,h]
  exact (s.U.bsub_cyl _ t (s.spread X) p (s.spread Z)).symm

theorem lcyl (h : k.Samples a p) (ht : 0 < t) (Z : s.D.N) :
    k.Samples ((s.D.R.port ht).ten.lcyl Z a)
      (fun i => (s.D.R.port ht).ten.lcyl (pt s Z i) (p i)) :=
  (h.cyl Z).push (tBraid X Z).hom

theorem move (h : k.Samples a p) (m : s.I → S.Move) :
    k.Samples (s.D.R.moveSb (s.U.cls m) a)
      (fun i => s.D.R.moveSb (s.U.cls fun _ => m i) (p i)) := by
  unfold Samples at *
  erw [(k.exp.move m).sub a,h]
  exact (s.U.bsub_move _ t (s.spread X) p _).symm

theorem quiet (h : k.Samples a p) (hq : ∀ i, s.D.R.SupportsSb ⊥ (p i)) :
    s.D.R.SupportsSb ⊥ a := by
  intro m n _
  obtain ⟨m,rfl⟩ := s.U.cls_surjective m
  obtain ⟨n,rfl⟩ := s.U.cls_surjective n
  exact (h.move m).eq (h.move n) (fun i => hq i agree)

end Samples
end Sky

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Diagonal
