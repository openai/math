module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Local.R.Base.Burst
public import OAI.NumberTheory.Langlands.BlochKato.TP.Local.R.Tunnel

/-!
# Avalanche mesh induction
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Local.R

open Studio DC Function

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K]
  [MeasurableSpace K] [BorelSpace K]
  {p : ℕ} [Fact p.Prime]

namespace Base

variable (B : Base K p)

variable (a : Angle) {e f : Seam K} {n m : ℕ} {s t : ℝ} {d d' : Paint K}


open Filter Topology
open scoped ENNReal

variable {B} (P : B.Firing)

private lemma slide {l h b} (he : e.Sash l h b) (u : ℕ → ℕ → ℕ → Duet p)
    (add : ∀ L i m n, u L i (m+n) = u L i m * u L (i+m) n)
    (M : ℕ → ℕ) (ht : 0 ≤ t)
    (base : ∀ d, P.high a d → ∀ i : ℕ → ℕ,
      Tendsto (fun L => B.mass a he.fray 1 d ht (u L (i L) (M L))) atTop (𝓝 0))
    (r n) (hd : P.high a d) (i N : ℕ → ℕ)
    (bound : ∀ᶠ L in atTop, M L * (r+n) ≤ N L)
    (hf : Fray f) (eq : f = r • e) :
    Tendsto (fun L => B.mass a hf n d ht (u L (i L) (N L))) atTop (𝓝 0) := by
  subst f
  let Y := {d // P.high a d}
  have hr (k : ℕ) : Fray (k • e) := by
    rw [← Nat.cast_smul_eq_nsmul ℝ]
    exact (he.smul (by positivity)).fray
  refine avalanche (C := ℕ × ℕ × Y) (fun x => x.1 + x.2.1)
    (fun x L i m => B.mass a (hr x.1) x.2.1 x.2.2.val ht (u L i m))
    M ?_ (r,n,⟨d,hd⟩) i N bound
  rintro ⟨r,n,d,hd⟩
  cases r with
  | zero => exact .inl (fun _ _ _ => B.mass_dead _ _ _ _ ht (.inr (zero_smul ..)) _)
  | succ r =>
  cases n with
  | zero => exact .inl (fun _ _ _ => B.mass_dead _ _ _ _ ht (.inl rfl) _)
  | succ n =>
  dsimp only
  refine .inr ⟨(r,n+1,⟨_,P.sub hd e⟩), (r+1,n,⟨_,hd⟩), by simp, by simp, fun k =>
    ⟨_, base d hd k, fun L v => ?_⟩⟩
  rw [add]
  exact B.burst a P (hr r) he.fray _ (succ_nsmul _ _) _ ht hd _ _

variable {l h b : ℝ} {I J : Gap p} {i : ℤ} {c c' : TiltO p} {tag : Duet p}

def film (I J : Gap p) (i : ℤ) (c c' : TiltO p) (tag : Duet p) (L o N : ℕ) : Duet p :=
  Duet.gap I J * tag * mesh (Duet.x p) (Duet.y p i) c c' (ticks L) o N

lemma film_add (h : tag * tag = tag) (L o m n) :
    film I J i c c' tag L o (m+n) =
      film I J i c c' tag L o m * film I J i c c' tag L (o+m) n := by
  unfold film mesh
  rw [chunk_add, mul_mul_mul_comm (_ * _) (chunk ..) (_ * _),
    mul_mul_mul_comm _ tag _ tag, Duet.gap_mul_self,h]

def Filmed : Prop :=
  ∀ (a : Angle) {e : Seam K} {l h b} (he : e.Sash l h b), 0 < b →
    ∀ {I J : Gap p} {i}, Aligned l h I J i →
    ∀ {c c' tag}, Tunnel c c' tag e →
    ∀ {d}, P.high a d → ∀ {t} (ht : 0 ≤ t) {N}, Long p (b/I.slow) N → ∀ o : ℕ → ℕ,
      Tendsto (fun L => B.mass a he.fray 1 d ht (film I J i c c' tag L (o L) (N L))) atTop (𝓝 0)

theorem cascade (hf : Filmed P)
    (he : e.Sash l h b) (hb : 0 < b) (al : Aligned l h I J i)
    (tun : Tunnel c c' tag e) (hd : P.high a d) (ht : 0 ≤ t) (n) :
    Fleck (B.op a he.fray n d ht) (Duet.x p) (Duet.y p i) c c' (b/I.slow)
      (Duet.gap I J * tag) := by
  intro N hN
  obtain ⟨r,M,hr,hm,bd⟩ := hN.tile (Fact.out : p.Prime).one_lt
    (div_nonneg hb.le I.slow_pos.le) n
  have hpos : 0 < (r:ℝ)⁻¹ := by positivity
  refine slide a P (he.smul hpos.le) (film I J i c c' tag) (film_add tun.idem) M ht
    (fun d hd => hf a (he.smul hpos.le) (mul_pos hpos hb) al (tun.smul _) hd ht ?_)
    r n hd (fun _ => 0) N bd he.fray ?_
  · rw [mul_div_assoc, inv_mul_eq_div]
    exact hm
  · rw [← Nat.cast_smul_eq_nsmul ℝ, smul_inv_smul₀ (by positivity)]

end Base
end OAI.NumberTheory.Langlands.BlochKato.TP.Local.R
