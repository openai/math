module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Windfall.Wheel.Air
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Windfall.Wheel.Clay

/-! # The return on the joint slot -/

public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Windfall.Wheel
open _root_.CategoryTheory CategoryTheory Limits P2 P3 P4 SharedCat Haul Log BSD.Bound
open scoped SharedCat.Cut
variable {α I : Type} {b : Budget α} {C : Context} {B : α → AxBlock ℝ I} {V : Primary}
variable (f : Loop b.loose I)
  (u : Bill C V b B f.x f.c)
  (v : Bill C V b B f.x f.d)

section
variable (V)

private lemma half : (1:ℝ) / 2 ≤ Real.log 2 :=
  by simpa using Swoop.half_p ⟨2,Nat.prime_two⟩

private def fly : Trip b.loose I :=
  ⟨f.E.flip,V,f.H,f.d,f.lh,f.ld,fun i => (f.pt i).forward_E,false,
    (vat V f.ld).val,fun i => (clay_pays V
      ((HasSpan.of_Icc (f.pt i).time_E).mono (by linarith [half]))
      (Real.exp_pos _).le (f.pt i).height_E).transpose⟩

private def land : Trip b.loose I :=
  ⟨f.G,V,f.c,f.H,f.lc,f.lh,fun i => (f.pt i).forward_G,true,
    (vat V f.lc).val,fun i => clay_pays V
      ((HasSpan.of_Icc (f.pt i).time_G).mono (by linarith [half]))
      (Real.exp_pos _).le (f.pt i).height_G⟩

end

private lemma scales {r s} (hr : Lin b.loose.u r) (hs : Lin b.loose.u s) :
    ∃ t : I → α → ℝ, (∀ j, Lin b.loose.u (t j)) ∧ t f.x = r ∧ t f.y = s := by
  classical
  exact ⟨fun j => if j = f.x then r else s, fun j => by dsimp; split <;> assumption,
    ite_eq_left rfl,ite_eq_right f.ne.symm⟩


variable (m : Bill C V b B f.y f.H)

private lemma near {r s : α → ℝ} (e : s = r) : CloseBy r s :=
  ⟨0,by simp [e]⟩

include v m in
private lemma walk_fly : ∃ s, Walk C b B (fly V f) s := by
  obtain ⟨s,h,x,y⟩ := scales f f.ld f.lh
  have st : f.E.Stunt s := Track.stunt h Swoop.phi_nonneg Swoop.compact_phi
    (fun i => by erw [x,y]; rfl)
  exact ⟨s,v,m,st.flip,near y,near x,fun j _ => vat_cheap V f.ld _ _ x j⟩

include u m in
private lemma walk_land (k : CloseBy f.H f.K) : ∃ s, Walk C b B (land V f) s := by
  obtain ⟨s,h,x,y⟩ := scales f f.lc f.lk
  have st : f.G.Stunt s := Track.stunt h Swoop.psi_nonneg Swoop.compact_psi
    (fun i => by erw [x,y]; rfl)
  exact ⟨s,m,u,st,near x,(by erw [y]; exact k), fun j _ => vat_cheap V f.lc _ _ x j⟩

variable [Finite I] [LinearOrder I]

private lemma note : Receipt u.table f.joint
    (fun i => jump V f.x (f.pt i)) 0 (Sat.ofNat (QSlot.map f.joint (u.jump v))) := by
  erw [u.jump_qslot v f.le (slot f u) (slot f v),Station.eval0,Sat.ofNat_nat]
  exact cheap ((u.jump_works v f.le).has.qslot (slot f u) (slot f v))


/-- Produce the return and polynomial identity on the joint slot. -/
theorem return_song
    (k : CloseBy f.H f.K) (good : ∀ i, V.obj.GoodAt (f.p.p i))
    {a : List (Toll b.loose)}
    (h : ∀ i, Matches V.obj (f.p.p i) (f.pt i).n (a.map fun t => t.val i)) :
    ∃ z, (v.dress.slot f.joint).Paid (u.dress.slot f.joint) z ∧
      song (seq (Sat.ofNat (QSlot.map f.joint (u.jump v))) z) a = 0 := by
  have m : Bill C V b B f.y f.H := ⟨⟨u.low,u.allows,f.lh⟩,u.room⟩
  obtain ⟨_,go⟩ := walk_fly f v m
  obtain ⟨_,back⟩ := walk_land f u m k
  have r : (fly V f).cuts ⊆ f.joint := by
    change [f.E.flip.cut] ⊆ _
    simp [Loop.joint]
  obtain ⟨_,_,e,p⟩ := air f go (Station.restr _ r) _ rfl (vat_apart V f.ld _ good _)
  obtain ⟨_,_,g,q⟩ := air f back f.crossed _ rfl (vat_apart V f.lc _ good _)
  exact ⟨_,(p.comp q).relax (zero_add _).le,concert (note f u v) e g good h⟩

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Windfall.Wheel
