module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Sense.GlintWhite
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Sense.Glimmer

/-!
# Lifting a tint

Any tint on a moored slot lifts to wider moored slots, with glint
data independent of the width. This follows inductively from the
basic glints. No coherence between these lifts is assumed.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Sense

open _root_.OAI.NumberTheory.BirchSwinnertonDyer
open P2 P3 Patch SharedCat _root_.CategoryTheory CategoryTheory
variable {R : Realization} [R.World] {p : Nat.Primes}
variable {I : Type} [Finite I] [LinearOrder I] {S : Sense R p I}
variable {x y z : Wrd I} {ps : List (Cut (STw p I))}
variable {f g : S.slot x ps ⟶ S.slot y ps}
variable {i : I}
variable {m : S.Moored ps i}
variable {M N : Matrix y.ι x.ι (Brume p)}

/-- Uniform existence of lifted glints. -/
def Gleam (i : I) (f : S.slot x ps ⟶ S.slot y ps) (M : Matrix y.ι x.ι (Brume p)) : Prop :=
  ∃ n : ℕ, ∃ A, S.Glimmer i M A (S.per.z^n) ∧
  ∃ k, ∃ hx : (S.basis x).Clears k, ∃ hy : (S.basis y).Clears k,
    ∀ rs, ∀ m : S.Moored rs i, ∀ h : S.Restr rs ps,
      ∃ F, S.res x h ≫ f = F ≫ S.res y h ∧ Glint F hx hy m A (S.per.z^n)

namespace Gleam

lemma neg (hf : Gleam i f M) : Gleam i (-f) (-M) := by
  obtain ⟨n,A,ha,k,hx,hy,hf⟩ := hf
  refine ⟨n,-A,ha.neg,k,hx,hy,fun rs m h => ?_⟩
  obtain ⟨F,e,t⟩ := hf rs m h
  exact ⟨-F, by simp [e], t.neg⟩

lemma comp {g : S.slot y ps ⟶ S.slot z ps} {N}
    (hf : Gleam i f M) (hg : Gleam i g N) : Gleam i (f ≫ g) (N*M) := by
  obtain ⟨n,A,ha,k,hx,hy,hf⟩ := hf
  obtain ⟨d,B,hb,l,_,hz,hg⟩ := hg
  refine ⟨n+d, B*A, ?_⟩
  rw [pow_add]
  refine ⟨ha.comp hb, k⊔l, hx.mono le_sup_left, hz.mono le_sup_right, fun rs m h => ?_⟩
  obtain ⟨F,e,t⟩ := hf rs m h
  obtain ⟨G,r,u⟩ := hg rs m h
  exact ⟨F ≫ G, by rw [← Category.assoc,e,Category.assoc,r,Category.assoc],
    (t.grow le_sup_left).comp (u.grow le_sup_right)⟩

lemma add (hf : Gleam i f M) (hg : Gleam i g N) : Gleam i (f+g) (M+N) := by
  obtain ⟨n,A,ha,k,hx,hy,hf⟩ := hf
  obtain ⟨d,B,hb,l,_,_,hg⟩ := hg
  refine ⟨d+n, S.per.z^d • A + S.per.z^n • B, ?_⟩
  rw [pow_add]
  refine ⟨(ha.scale _).add (by rw [mul_comm]; exact hb.scale _), k⊔l,
    hx.mono le_sup_left, hy.mono le_sup_left, fun rs m h => ?_⟩
  obtain ⟨F,e,t⟩ := hf rs m h
  obtain ⟨G,r,u⟩ := hg rs m h
  exact ⟨F+G, by simp [e,r], ((t.scale _).grow le_sup_left).add
    (by rw [mul_comm]; exact (u.scale _).grow le_sup_right)⟩

variable (m)
variable (bg : Option (Wrd I)) (hu : x.axes ⊆ {i}) (a : x.ι)

lemma ι : Gleam i ((S.white x bg hu m).ι a) (x.put bg _ a) := by
  obtain ⟨k,hk⟩ := (S.basis x).clear
  obtain ⟨l,hl⟩ := (S.basis (bg.getD 1)).clear
  obtain ⟨n,v,hv⟩ := S.per.clear_finite (fun j => (S.basis x i).val j a)
  have e (j) : S.per.incl (v j) = S.per.incl (S.per.z^n) * (S.basis x i).val j a := by
    rw [map_pow]; exact (hv j).symm
  refine ⟨n, x.putVec bg v, Glimmer.put _ _ _ _ a v e, k+l,
    hl.mono le_add_self, (S.stitch_addOn x bg).clear hk hl, fun rs m h => ?_⟩
  exact ⟨_, S.res_white_ι x bg hu m h a, Glint.ι hk m hl hu a v e⟩

lemma π : Gleam i ((S.white x bg hu m).π a) (x.take bg _ a) := by
  obtain ⟨k,hk⟩ := (S.basis x).clear
  obtain ⟨l,hl⟩ := (S.basis (bg.getD 1)).clear
  obtain ⟨n,v,hv⟩ := S.per.clear_finite ((S.basis x i)⁻¹.val a)
  have e j := (hv j).symm
  simp only [← map_pow] at e
  refine ⟨n, x.takeVec bg v, Glimmer.take _ _ _ _ a v e, k+l,
    (S.stitch_addOn x bg).clear hk hl, hl.mono le_add_self, fun rs m h => ?_⟩
  exact ⟨_, S.res_white_π x bg hu m h a, Glint.π hk m hl hu a v e⟩

end Gleam

lemma Tints.gleam (hf : S.Tints i f M) : Gleam i f M := by
  induction hf with
  | comp _ _ h g => exact h.comp g
  | add _ _ h g => exact h.add g
  | neg _ h => exact h.neg
  | ι => exact .ι ..
  | π => exact .π ..
  | @id x =>
    obtain ⟨k,hk⟩ := (S.basis x).clear
    refine ⟨0,1,?_⟩
    rw [pow_zero]
    exact ⟨.one,k,hk,hk,fun rs m h => ⟨𝟙 _, by simp, .id⟩⟩
  | @zero x y =>
    obtain ⟨k,hk⟩ := (S.basis x).clear
    obtain ⟨l,hl⟩ := (S.basis y).clear
    exact ⟨0,0,.zero,k⊔l,hk.mono le_sup_left,hl.mono le_sup_right,fun rs m h =>
      ⟨0, by simp, .zero⟩⟩
  | @brume x _ r =>
    obtain ⟨k,hk⟩ := (S.basis x).clear
    refine ⟨0,Brume.red p S.n r • 1,?_⟩
    rw [pow_zero]
    exact ⟨.scalar r,k,hk,hk,fun rs m h => ⟨_, S.res_brume x m h r, Glint.scalar hk m r⟩⟩
  | @glob x y f F M g hd =>
    obtain ⟨k,hk⟩ := (S.basis x).clear
    obtain ⟨l,hl⟩ := (S.basis y).clear
    refine ⟨0,F.castInt _,?_⟩
    rw [pow_zero]
    refine ⟨.dyed g,k⊔l,hk.mono le_sup_left,hl.mono le_sup_right,fun rs m h =>
      ⟨_, ?_, Glint.glob _ m hd⟩⟩
    change QSlot.res _ _ _ (h x) ≫ _ = _ ≫ QSlot.res _ _ _ (h y)
    rw [← cancel_epi (QSlot.π _ _), QSlot.π_res_assoc, QSlot.π_map,
      QSlot.π_map_assoc, QSlot.π_res]

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Sense
