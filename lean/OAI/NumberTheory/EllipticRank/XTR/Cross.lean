module
public import OAI.NumberTheory.RankCircuits.NSA.REval
public import OAI.NumberTheory.RankCircuits.XTrop.Residue

public section
namespace OAI.NumberTheory.RankCircuits.NSA
open HMeasure Growth

variable {G H : Scale} {I : Obj} (μ : HMeasure I)
variable [SlimSupport μ] [G.ModMass μ] [H.ModMass μ]
variable {f : I → G.R} {g : I → H.R} {s : ℝˢ}

theorem reval_cross {L : ℝˢ} (hf : Legal f) (hg : Legal g)
    (hm : mass μ ≼ₐ[s] 1) (m : G.Mod s) (n : H.Mod s) (k : L ≼ₐ[s] 1)
    (h : ∀ i, (g i).val ≤ₐ[s] L * (f i).val) :
    (reval μ g).val ≤ₐ[s] L * (reval μ f).val := by
  obtain ⟨a,u⟩ := hf.approxRes_on μ
  obtain ⟨b,v⟩ := hg.approxRes_on μ
  have r := heval_ale μ (f := b) (g := fun i => L * a i) hm (by legal) (by legal)
    (fun i hi => by xtrop only [m,n,k,u i hi,v i hi,h i])
  rw [heval_mul μ L (by legal)] at r
  xtrop only [m,n,k,r,reval_approx_on μ (by legal) u,reval_approx_on μ (by legal) v]

theorem reval_imp (hf : Legal f) (hg : Legal g)
    (hm : mass μ ≼ₐ[s] 1) (m : G.Mod s) (n : H.Mod s)
    (p : ∀ i, 0 ≤ f i) (q : ∀ i, 0 ≤ g i) (b : ∀ i, (g i).val ≼ₐ[s] 1)
    (h : ∀ i, (f i).val ≺ₐ[s] 1 → (g i).val ≺ₐ[s] 1)
    (tiny : (reval μ f).val ≺ₐ[s] 1) :
    (reval μ g).val ≺ₐ[s] 1 := by
  obtain ⟨x,u⟩ := hf.approxRes_on μ
  obtain ⟨y,v⟩ := hg.approxRes_on μ
  let a i := max (x i) 0
  have la : Legal a := by unfold a; legal
  have pos i : 0 ≤ a i := le_max_right ..
  have near i (hi : i ∈ supp μ) : a i =ₐ[G.v] (f i).val := by
    unfold a; rtrop only [u i hi,p i]
  have t : heval μ a ≺ₐ[s] 1 := by
    trop only [m,tiny,reval_approx_on μ la near]
  obtain ⟨ε,ep,et⟩ := G.exists_tiny
  let c := (hsqrt (ε + |heval μ a|))⁻¹
  have cp : 0 ≤ c ∧ 1 ≺ₐ[s] c ∧ c * heval μ a ≺ₐ[s] 1 := by
    unfold c; trop only [m,t,ep,et]

  have r := heval_ale μ (f:=y) (g:=fun i => c * a i) hm (by legal) (by legal)
    (fun i hi => by
      by_cases e : (f i).val ≺ₐ[s] 1
      · trop only [n,v i hi,h i e,pos i,cp.1]
      · trop only [e,m,n,v i hi,near i hi,b i,pos i,cp])
  rw [heval_mul μ c la] at r
  rtrop only [r,cp,n,reval_nonneg μ hg q,reval_approx_on μ (by legal) v]

end OAI.NumberTheory.RankCircuits.NSA
