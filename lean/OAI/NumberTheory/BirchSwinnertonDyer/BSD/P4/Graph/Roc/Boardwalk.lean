module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Rec.Motif
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Graph.Roc.Bollard

/-!
# Reaching the low residue from sections and early residue
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits Category

namespace BSD.P4.Graph.Roc

open Rec Depth

section
variable {D : Type*} [Category* D] [Preadditive D] [RankCat D] [IntegralCat D]
  {T : TameSys D} {r : Regime}
  [T.Law] [T.RankComplete] [T.integral.RankComplete]
  {ι : Type} [Fintype ι] {W : SCat T r}
  {R : Stack (RCat T r)} {q : Reactor R} {L : Loft q}
  (x : Roc ι W L)

lemma lift_reach {a : ℝ} {X₀ Q : ℤ → RCat T r}
    (f : ∀ i, SumFrame (X₀ i) (Q i) ((L.X L.start).term i))
    (g : ∀ i, SumFrame ((R.slot a).term i) (Q i) ((R.slot L.start).term i))
    (hc : EasyFrame f) (kc : EasyFrame g)
    (low : ∀ i, (g i).inl = R.slide a L.start i)
    (high : ∀ i, L.F L.start i ≫ (g i).snd = (f i).snd)
    (i : ℤ) :
    ∃ v u, 𝟙 _ = v ≫ x.castF i + u ≫ x.stack.slide a L.start i := by
  let v := fun i => (g i).snd ≫ (f i).inr
  let u := fun i => (𝟙 _ - v i ≫ L.F L.start i) ≫ (g i).fst
  have hv : ChargedLo 0 v := kc.snd.then0 hc.inr
  have hu : ChargedLo 0 u := ((ChargeAt.id kc.pt).sub (hv.then0 (x.cost.F _))).then0 kc.fst
  refine ⟨(v i).raiseStrong (hv.potent i), (u i).raiseStrong (hu.potent i), ?_⟩
  apply viaForget
  rw [(SCat.forget ..).map_id, Functor.map_add, Functor.map_comp, Functor.map_comp,
    Stack.forget_slide]
  change 𝟙 _ = v i ≫ L.F L.start i + u i ≫ R.slide a L.start i
  rw [← low]
  apply (g i).hom_ext
  · simp [u]
  · simp [v, high]

end
open P2 Shore P3.Paired Wide

variable {R : Realization} {X : ℤ → Shore R} {r : Radii}
  {L : Loom r X} {x : Blocks X} {M : Motif L x}
  {p : Profile} {hp : Stable x p}

lemma early {ι : Type} [Fintype ι] {W : SCat R.W.tameΛ .H}
    (z : Roc ι W (M.loft hp)) (i : ℤ) :
    ∃ v u, 𝟙 _ = v ≫ z.castF i + u ≫ z.stack.slide r.a r.ell i := by
  have h : r.ν ≤ r.a := by radii r
  refine z.lift_reach _ _ (L.easy_rig_term M.weather r.a_ell hp.tidy) (L.easy_up_term h r.a_ell)
    (L.up_seat_inl h _) (fun _ => ?_) i
  erw [L.up_seat_snd, L.rig_seat_snd]
  exact M.high _ _ le_rfl r.a_ell _

end BSD.P4.Graph.Roc

end OAI.NumberTheory.BirchSwinnertonDyer
