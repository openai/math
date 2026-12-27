module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Passport.Route.Position
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Passport.Kiosk
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Passport.Stamp.Inputs

/-!
# Edge labels
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Passport.Route

open Common TruncPath
open scoped Analytic

open Stamp Columns Interp

variable {D : Desk} {B : Book D} {F : Sheet D.XΩ} {S : Set (F.V.pts Ω)}
    (K : Kiosk B.system F S) (p : Bool → S)

abbrev span : Stamp.Span where
  s := K.s
  wing w := K.wing w (p w)

def manual (t : Trial) (x : Bool → D.Pose) : Manual (span K p) D.height t where
  ref _ _ w _ k := ink B K.along (x w) k

variable {t : Trial} {γ : ArchSector} {x y : Bool → D.Pose}

/-- Compatibility of a seal with some common lift of tags to loops,
tested only at eligible rows. -/
def Lifted (γ : ArchSector) (y : Bool → D.Pose) (s : Seal (span K p) D.height t) : Prop :=
  ∃ f : Tag D t.N → Loop D.src, (∀ z, Image.loop (f z) = z) ∧
    ∀ w i k, (span K p).ok k → s.top w i k = D.frame (f (pos B K.along γ (y w) k))

variable {K p} {s : Seal (span K p) D.height t} {v : Bool → D.XΩ.pts Ω}
    (hp : ∀ w, F.φ.onPts Ω (p w) = v w)
    (hy : ∀ w, (y w).proj = D.spot γ (v w))

include hp in
lemma tip {w i} {n : ℕ+} {k : (span K p).Row n w i} (hk : (span K p).ok k) :
    B.tip K.along k = v w :=
  (K.over _ _ _ _ hk).trans (hp w)

include hp hy


lemma Lifted.inks (hs : Lifted K p γ y s) (hx : ∀ w, (x w).proj = D.spot 1 (v w))
    (m : ℕ+) (h : (m:ℕ) ∣ t.N) :
    s.Inks (manual K p t x) m h
      (D.H m (hx false) (hy false)) (D.H m (hx true) (hy true)) := by
  obtain ⟨f,hf,htop⟩ := hs
  apply s.inks_of_root _ _ _ (D.H m (D.root_spot 1) (D.root_spot γ))
    (fun w => D.H m (hx w) (hy w))
  intro w i k hk
  rw [htop w i k hk]
  exact printed B K.along h (hx w) (hy w) (tip hp hk) (hf _)

lemma lands {w i} {n : ℕ+} {k : (span K p).Row n w i} (hk : (span K p).ok k) :
    B.Lands K.along (D.sect γ) (y w) k :=
  D.aimed (by rw [tip hp hk, hy])


lemma Lifted.locality (hs : Lifted K p γ y s) (hc : IsCoveringMap (Univ.proj (a := D.src)))
    (step : ∃ f, F.Crosses γ (p false) (p true) (Real.exp (-(K.r * (1 + t.h / t.w)))) f ∧
      ∃ g : Path (y false) (y true), ∀ t, (g t).proj = D.project F.φ γ (f t)) :
    s.Local γ := by
  obtain ⟨_, -, htop⟩ := hs
  obtain ⟨f, hf, g, hg⟩ := step
  intro i j k hk
  obtain ⟨l,hl,hc',w,hw,w0,w1,hw'⟩ := K.collision _ _ γ t.w t.pos t.h t.nonneg f hf t.N i j k hk
  refine ⟨l,hl, ?_, hc'⟩
  have hpos : pos B K.along γ (y false) k = pos B K.along γ (y true) l :=
    B.pos_extend K.along _ _ hc (lands hp hy hk) (lands hp hy hl)
      g ⟨w,hw⟩ w0 w1 (fun t => by rw [hg, D.sect_project]; exact hw' t)
  rw [htop _ _ _ hk, htop _ _ _ hl, hpos]

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Passport.Route
