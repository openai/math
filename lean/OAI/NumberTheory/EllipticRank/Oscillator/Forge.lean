module
import OAI.NumberTheory.RankCircuits.NSA.Named
public import OAI.NumberTheory.EllipticRank.Oscillator.Medoid
public import OAI.NumberTheory.RankCircuits.Rich.Image

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.inferInstanceAs.wrap.reuseSubInstances false
namespace OAI.NumberTheory.RankCircuits.Butterfly.Rig
open NSA Growth HX HX.Obj HX.Swatch Dice
set_option synthInstance.maxSize 4096

variable {G : Scale} {kx : Sig G} {C : HX G kx} {X : C.Obj} {n : ℕˢ}

variable [C.FullStock] [Testable (Dice n)]

/-- Butterfly walks for a family. -/
theorem issue (r : Rig n X) {I : NSA.Obj.{3}} [Testable I]
    {A : I → Swatch (Dice n) X} (l : Legal A) :
    ∃ w : I → ℕˢ → Swatch (Dice n) X, Legal w ∧
      (∀ i, r.Walks (w i)) ∧ ∀ i, w i 0 = A i := by
  have small := Scale.small_hFin r.short
  obtain ⟨mint⟩ := minted_sub (fun _ : Dice n => X)
  let get (t) := mint.get blank t
  have rich_get : Richly get :=
    mint.rich (fun _ => blank) (fun t => t) (by is_internal) (by is_internal)
  have lg := rich_get.legal
  obtain ⟨start,⟨s,rfl⟩,hs⟩ := mint.lift (fun _ => blank)
    (fun j : I ×ᵢ Dice n => (A (ifst j)).val (isnd j)) (by is_internal) (by rich)
  obtain ⟨advance,⟨u,rfl⟩,hu⟩ := mint.lift (fun _ => blank)
    (fun j : HFin n ×ᵢ (mint.T ×ᵢ mint.T) =>
      (r.mask (hval (ifst j))).gate (get (ifst (isnd j))) (get (isnd (isnd j))))
    (by is_internal) (by unfold Hom.gate Hom.dusk; rich)
  obtain ⟨v,z,p⟩ : ∃ v : I ⟶ᵢ ℕˢ ⟶ᵢ Dice n ⟶ᵢ mint.T,
      (∀ i x, v i 0 x = s (ipair i x)) ∧
      (∀ i k, k < n → ∃ j, hval j = k ∧ ∀ x,
         v i (k+1) x = u (ipair j (ipair (v i k x) (v i k (switch k x))))) := by
    std_named [T := mint.T]
    let sw (k : ℕ) (x : Fin n → Bool) := fun b => decide (b.val = k) ^^ x b
    let step k (f : (Fin n → Bool) → T) :=
      if h : k < n then fun x => u (⟨k,h⟩,f x, f (sw k x)) else f
    refine ⟨fun i k => Nat.rec (fun x => s (i,x)) step k,fun _ _ => rfl,fun i k h =>
      ⟨⟨k,h⟩,rfl,fun x => ?_⟩⟩
    change step k _ x = _
    dsimp only [step]; rw [dite_eq_left h]
  refine ⟨fun i k => ⟨fun x => get (v i k x),by legal⟩,by legal,
    fun i => ⟨by legal,fun k h => ?_⟩, fun i => ?_⟩
  · obtain ⟨j,rfl,hj⟩ := p i k h
    refine Swatch.ext fun x => ?_
    simp only [flap_val,hj]
    symm
    simpa using congrFun hu (ipair j (ipair (v i (hval j) x) (v i (hval j) _)))
  · refine Swatch.ext fun x => ?_
    simp only [z]
    simpa using congrFun hs.symm (ipair i x)

theorem print_family (r : Rig n X) {I : NSA.Obj.{3}} [Testable I]
    {A : I → Swatch (Dice n) X} (l : Legal A)
    (h : ∀ i, r.Ink (A i)) :
    ∃ u : I → X.Sub, Legal u ∧ ∀ i, r.Impression (A i) (u i) := by
  obtain ⟨w,m,q,z⟩ := r.issue l
  simpa only [z] using develop m q (by simpa only [z])

theorem print_one {r : Rig n X} {A} (h : r.Ink A) :
    ∃ U, r.Impression A U := by
  obtain ⟨P,_,f,_⟩ := Testable.exists_retract (A:=Dice n)
  obtain ⟨u,_,m⟩ := r.print_family (A:=fun _ : P => A) (by legal) (fun _ => h)
  exact ⟨_,m (f blank)⟩

end OAI.NumberTheory.RankCircuits.Butterfly.Rig
