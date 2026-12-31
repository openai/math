module

public import OAI.NumberTheory.Langlands.BlochKato.TP.CX.Gamma
public import OAI.NumberTheory.Langlands.BlochKato.TP.CX.Tie

/-!
# Recover full access at familiar widths
-/

open OAI.NumberTheory.Langlands.BlochKato

variable {epochIndex : Unit} [epoch : TP.Epoch epochIndex]

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.CX

open Function DC Scale Studio Studio.Fabric

variable {E : Point} {ι J : Type} [Fintype ι]
variable {I : Batch}
variable {K : Type} [Group K] [TopologicalSpace K] [IsTopologicalGroup K]
  [CompactSpace K] [MeasurableSpace K] [BorelSpace K]
variable {U P X : Hull E I K}
variable {s t : Set (HD I K)} {d e : HD I K} {i j : ℤ}




theorem Hull.take_stirs (Y : Hull E I K) {a r}
    (g : Matrix J ι (Y.F.Op Y.F {a} r)) (f : I.Mix)
    (st : ∀ j k, (g j k).Stirs Y.spin Y.spin f)
    (hs : Spread f s) (hd : Laid f d) (ha : Laid f a) (hr : Laid f r) (i z) :
    Op.mpop g s d i (fun k => (Y.spin.act f _ _).H (i-1) (z k)) =
      fun j => (Y.spin.act f s d).H i (Op.mpop g s d i z j) := by
  funext j
  rw [Op.mpop_apply, Op.mpop_apply, map_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp only [Op.pop, LinearMap.comp_apply]
  rw [Y.spin.act_delta hs (.insert ha hs) hd (hd.add ha),
    ((st j k).cut (Op.layer _ _)).H _ ((hd.sub hr).add ha) (hd.add ha)]

def Hull.selfDock (Y : Hull E I K) : Dock Y Y Y := ⟨1,1⟩

namespace Rack

variable {m : Dock U P X} (k : Rack ι J m) {A : HS I K}

/-- Just the single generator on X with itself. -/
def onlyOne (A : HS I K) : Rack ι J X.selfDock where
  r := k.r
  allowed := (· = A)
  cut := k.cut
  gmP := k.gmX
  gmX := k.gmX

private theorem self (x : X.co s d i) :
    X.selfDock.xH s d i x = x := by
  simp [Dock.xH, Hull.selfDock, Op.every]

  change (X.F.slot s d).id.H i x = _
  simp

private theorem onlyOne_eq {v w} (h : (v,w) ∈ (k.onlyOne A).gamma s d i) : v = w :=
  (k.onlyOne A).span (fun t => t.1 = t.2) rfl
    (fun _ _ h h' => congrArg₂ (·+·) h h') (fun _ _ _ => rfl) h

theorem onlyOne_connect (A) (s d i) : (k.onlyOne A).Connect s d i := by
  intro v w h
  have eq := k.onlyOne_eq h
  rw [eq]

theorem onto (ha : k.allowed A) (hs : Spread I.all s) (hd : Laid I.all d)
    (surj : Surjective (m.xH (insert (k.cut A) s) (d-k.r+k.cut A) (i-1)))
    (ep : k.Epic A s d i) (w : J → X.co s d i) (hw : ∀ j, w j ∈ X.dot s d i) :
    ∃ v, (v,w) ∈ k.gamma s d i := by
  obtain ⟨x,hx⟩ := ep w hw
  choose u hu using fun a => surj (x a)
  refine ⟨P.take (k.gmP A) s d i (fun a => m.pH _ _ _ (u a)),?_⟩
  have eq : X.take (k.gmX A) s d i (fun a => m.xH _ _ _ (u a)) = w := by
    rw [funext hu, Hull.take, LinearMap.comp_apply, hx]
    exact funext fun a => X.spin.act_τ_of_mem (hs.of_all _) (hd.of_all _) (hw a)
  rw [← eq]
  exact k.lift ha _


theorem onlyOne_ports (ep : k.Epic A s d i)
    (hs : Spread I.all s) (hd : Laid I.all d) :
    (k.onlyOne A).Ports s d i := by
  have f := (k.onlyOne A).onto (A := A) rfl hs hd (fun x => ⟨x,self x⟩)
    (show (k.onlyOne A).Epic A s d i from ep)
  refine ⟨fun v hv => ?_,f⟩
  obtain ⟨w,h⟩ := f v hv
  obtain rfl := k.onlyOne_eq h
  exact ⟨_,h⟩

theorem epic_of_onlyOne (h : (k.onlyOne A).Ports s d i)
    (st : ∀ j q, (k.gmX A j q).Stirs X.spin X.spin I.τ)
    (hs : Spread I.all s) (hd : Laid I.all d)
    (ha : Laid I.all (k.cut A)) (hr : Laid I.all k.r) :
    k.Epic A s d i := by
  intro v hv
  obtain ⟨w,hw⟩ := h.2 v hv
  suffices v ∈ LinearMap.range (Op.mpop (k.gmX A) s d i) from this
  refine (k.onlyOne A).span
    (fun t => t.2 ∈ LinearMap.range (Op.mpop (k.gmX A) s d i)) (zero_mem _)
    (fun _ _ a b => add_mem a b) ?_ hw
  intro a eq z
  change a = A at eq
  subst a

  exact ⟨_, X.take_stirs (k.gmX A) I.τ st (hs.of_all _) (hd.of_all _) (ha.of_all _)
    (hr.of_all _) i (fun n => X.selfDock.xH _ _ _ (z n))⟩

theorem establish [Fintype J]
    (hs : Spread I.all s) (hd : Laid I.all d)
    (h : Tie E (P.dot s d i) (X.dot s d i))
    (onX : ∀ w, (∀ a, w a ∈ X.dot s d i) → ∃ v, (v,w) ∈ k.gamma s d i)
    (ker : ∀ w, (0,w) ∈ k.gamma s d i → w = 0) :
    k.Connect s d i ∧ k.Ports s d i := by
  let f : k.gamma s d i →ₗ[E.R] (J → P.dot s d i) :=
    { toFun := fun z a => ⟨z.1.1 a,(k.dots hs hd z.2).1 a⟩
      map_add' := by intros; rfl
      map_smul' := by intros; rfl }
  let g : k.gamma s d i →ₗ[E.R] (J → X.dot s d i) :=
    { toFun := fun z a => ⟨z.1.2 a,(k.dots hs hd z.2).2 a⟩
      map_add' := by intros; rfl
      map_smul' := by intros; rfl }
  have fi : Injective f := by
    rw [injective_iff_map_eq_zero]
    rintro ⟨⟨v,w⟩,h⟩ hf
    obtain rfl : v = 0 := funext fun a => congrArg Subtype.val (congrFun hf a)
    obtain rfl := ker w h
    rfl
  have gs : Surjective g := by
    intro w
    obtain ⟨v,h⟩ := onX (fun a => (w a).1) (fun a => (w a).2)
    exact ⟨⟨_,h⟩,rfl⟩
  obtain ⟨fs,gi⟩ := (h.pow J).force f g fi gs
  refine ⟨fun {v w} h => ⟨by rintro rfl; exact ker w h,?_⟩,?_,onX⟩
  · rintro rfl
    have : (⟨_,h⟩ : k.gamma s d i) = 0 := gi rfl
    exact congrArg (fun z => z.1.1) this
  · intro v hv
    obtain ⟨⟨⟨x,y⟩,h⟩,hf⟩ := fs (fun a => ⟨v a,hv a⟩)
    obtain rfl : x = v := funext fun a => congrArg Subtype.val (congrFun hf a)
    exact ⟨y,h⟩

end Rack
end OAI.NumberTheory.Langlands.BlochKato.TP.CX
