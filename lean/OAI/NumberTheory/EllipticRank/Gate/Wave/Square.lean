module
public import OAI.NumberTheory.EllipticRank.Gate.Wave.Effects
public import OAI.NumberTheory.EllipticRank.Gate.Song.Center

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Gate

namespace Theater
open Gems Apex

open OAI.NumberTheory.RankCircuits DeskTheory
open Flow (Test)
open LEX LEX.Env LEX.Env.Trace
open ANG hiding tap
open Wind hiding Chart
open scoped Classical
open Housing

variable {t : Theater} {r : Shard} (w : t.Mic r)
  {a : t.stock.Table} {f g : t.Note r}

lemma wave_double (h : t.Tune _ f) (a b) (i z k) :
    Agree (proj (t.dais i z) (t.ear _ (i,z,k) (t.wave w a (t.wave w b f))))
      (∑ᶠ v, ∑ᶠ y, ∑ᶠ x, ∑ᶠ u,
        (a z u v * b u x y) • beam (t.dais i z)
          (chime w f i (t.hall i u) k y x) (t.mic w i v)) := by
  refine (wave_proj w (h.wave w) i z k (t.trim_le ..)).trans (agree_fin fun v => ?_)
  refine (agree_fin (fun u => agree_smul _ (wave_after w h i u k (t.mic_typed w _ _).color _))).trans ?_
  refine Agree.of_eq ?_
  simp only [smul_fin,← mul_smul]
  rw [FSum.comm]
  exact finsum_congr fun _ => FSum.comm _

variable {F : t.Frame r} {X : F.Track (t.S r)}

lemma diamond_side {a b} {p : t.stock.Y → t.stock.Y → t.stock.slot → ℤ} (i z k)
    (vote : ∀ v y x, Vote t.toEnv t.stock a b z x v y (p v y x))
    (h : X.Center) :
    Agree (proj (t.dais i z) (t.ear _ (i,z,k) (t.wave w a (t.wave w b X.sig))))
      (∑ᶠ v, ∑ᶠ y, ∑ᶠ x,
        p v y x • beam (t.dais i z)
          (X.ear (i,x,k) * lamp t.k (t.mic w i y)) (t.mic w i v)) := by
  refine (wave_double w X.tune a b i z k).trans ?_
  refine agree_fin fun v => agree_fin fun y => agree_fin fun x => ?_
  specialize vote v y x
  refine routed_trip _ (t.hall i) (h _) (t.mic_typed w _ _) (t.mic_typed w _ _)
    (t.burner_disjoint ..) _ _ ?_ ?_ ?_
  · intro u g
    exact vote.agrees _ (left_ne_zero_of_mul g) (right_ne_zero_of_mul g)
  · intro u n ne d e
    exact (t.goodNode ..).apart t.valid (t.goodNode ..)
      (vote.apart u n ne (left_ne_zero_of_mul d) (right_ne_zero_of_mul d)
        (left_ne_zero_of_mul e) (right_ne_zero_of_mul e))
  · intro pne h₁ m₁ h₂ m₂ h₃ m₃ m n
    obtain ⟨u,g,e,d⟩ := vote.cover pne _ (t.offset_le i.2) _ _ _ (t.trim_tag _ _ _ m₁)
      (((t.fits.bricks y).cone t.valid).mp m₂)
      (((t.fits.bricks v).cone t.valid).mp m₃)
      (t.trim_tag _ _ _ m) n
    exact ⟨u,mul_ne_zero g e,((t.goodNode ..).cone t.valid).mpr d⟩

/-- Wave crossing from square criterion, on cores. -/
lemma diamond {a b c d}
    (sq : Square t.toEnv t.stock a b c d) (h : X.Center) (i z k) :
    Agree (proj (t.dais i z) (t.ear _ (i,z,k) (t.wave w a (t.wave w b X.sig))))
      (proj (t.dais i z) (t.ear _ (i,z,k) (t.wave w c (t.wave w d X.sig)))) := by
  choose p v₁ v₂ using sq z
  refine (diamond_side w i z k (p := fun v y x => p x v y)
    (fun _ _ _ => v₁ ..) h).trans ?_
  refine Agree.symm <| (diamond_side w i z k (p := fun v y x => p x y v)
    (fun _ _ _ => v₂ ..) h).trans (Agree.of_eq ?_)
  rw [FSum.comm]
  refine finsum_congr fun _ => finsum_congr fun _ => finsum_congr fun _ => ?_
  unfold beam
  rw [mul_right_comm]
