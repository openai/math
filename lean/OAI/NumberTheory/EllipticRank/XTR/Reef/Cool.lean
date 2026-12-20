module
public import OAI.NumberTheory.EllipticRank.XTR.Reef.Roll
public import OAI.NumberTheory.EllipticRank.XTR.Empirical

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.inferInstanceAs.wrap.reuseSubInstances false
namespace OAI.NumberTheory.RankCircuits.XTR.Reef
open NSA Growth Tally
set_option synthInstance.maxSize 4096

variable {G : Scale} {κ : HX.Sig G} {C : HX G κ} {V : C.Obj}
open HX HX.Obj ScaleSeq OAI.NumberTheory.EllipticRank.SAM
open Current
open Kayak

variable {A : NSA.Obj.{0}} [locTier.Small A] {X : Board A V}
variable {f : Menu A} {m : G.R} {T : Scale}

theorem observer_mod (h : Surf T f X m) (i : A) (t : V.Sector) :
    ledgerD.Mod (wt t).val ∧ ledgerD.Mod (tick X i t).val ∧
      ∀ a b c d, ledgerD.Mod (rock X a b c d t).val := by
  have l : Legal X := h.legal
  have wtmod : ledgerD.Mod t.obj.dim.val := by
    rtrop only [h.mass,sector_dim t,t.obj.dim_nonneg]
  obtain ⟨u,mu,_,wu⟩ := h.bounded
  let p a b := d2 (fun x => t.see (X a x)) (fun x => t.see (X b x))
  have m₁ a b : ledgerD.Mod (p a b).val := by
    have n : 0 ≤ p a b := d2_nn
    have d : p a b ≤ (2*G.res' u (mu.mono h.coarse))^2 * t.obj.dim := by
      unfold p d2; focus_sum; intro x
      have w v : (t.see (X v x)).Within (-u) u := (wu _ _).map _
      unfold e
      stage (t.see (X a x)) (t.see (X b x)) [w a,w b]
      intros; cash
    rtrop only [n,d,mu,wtmod,h.coarse]
  refine ⟨wtmod,m₁ _ _,fun a b c d => ?_⟩
  have e : rock X a b c d t = p a b+p b c+p c d+p d a-p a c-p b d := by
    unfold rock p d2; focus_sum; intro; rfl
  rw [e]
  rtrop only [m₁ a b,m₁ b c,m₁ c d,m₁ d a,m₁ a c,m₁ b d,h.coarse]

variable {s : HFinset A} {i : A} {J : NSA.Obj.{0}} [Testable J] [Nonempty J] {t : J → V.Sector}

theorem Roll.cool (h : Surf T f X m) (r : Roll X m s i t) :
    ∃ (K : NSA.Obj.{0}) (_ : ledgerD.Small K) (_ : G.Small K) (_ : Nonempty K)
      (v : K → V.Sector), Roll X m s i v := by
  have l : Legal X := h.legal
  have lt : Legal t := r.legal
  classical
  let H := HFinset A
  let F (p : (H ×ᵢ H) ×ᵢ (H ×ᵢ H) ×ᵢ (H ×ᵢ H)) (j : J) :=
    if ifst (ifst p) = ∅ then wt (t j)
    else if isnd (ifst p) = ∅ then tick X i (t j)
    else rock X (ifst (ifst (isnd p))) (isnd (ifst (isnd p)))
      (ifst (isnd (isnd p))) (isnd (isnd (isnd p))) (t j)
  have mf p j : ledgerD.Mod (F p j).val := by
    obtain ⟨a,b,c⟩ := observer_mod h i (t j); unfold F
    split; exact a
    split; exact b
    exact c ..
  let δ := m/G.res ledgerD.v
  obtain ⟨K,sm,g,_,n,x,w⟩ := Scale.empirical h.coarse ((Air.log _).mono root_le_ledger)
    (HDist.unif J) F (by legal) mf δ
    (by unfold δ; rtrop only [h.pos,h.coarse]) (by unfold δ; rtrop only [h.big,h.coarse])
  change ∀ p, |ravg (fun k => F p (x k)) - ravg (fun j => F p j)| ≤ δ at w

  have ne : ({i} : HFinset A) ≠ ∅ := by standardize; simp
  have u := w (ipair (ipair ∅ ∅) (ipair (ipair ∅ ∅) (ipair ∅ ∅)))
  have v := w (ipair (ipair {i} ∅) (ipair (ipair ∅ ∅) (ipair ∅ ∅)))
  simp [δ,F,H,ne] at u v
  refine ⟨K,sm,g,n,fun k => t (x k),by legal,fun k => r.tight _,?_,?_,?_,?_⟩
  · rtrop only [u,r.weight,h.pos,h.coarse]
  · rtrop only [u,r.heavy,h.pos,h.coarse]
  · rtrop only [v,r.signal,h.pos,h.coarse]
  intro a b c d away
  have p := w (ipair (ipair {i} {i}) (ipair (ipair a b) (ipair c d)))
  simp [δ,F,H,ne] at p
  rtrop only [p,r.flat a b c d away,h.pos,h.coarse]
