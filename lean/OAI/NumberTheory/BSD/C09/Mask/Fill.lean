module

public import OAI.NumberTheory.BSD.C08.Core.API
public import OAI.NumberTheory.BSD.C08.Cross
public import OAI.NumberTheory.BSD.C08.Gain.Focus
public import OAI.NumberTheory.BSD.C09.Mask.Hardening
public import OAI.NumberTheory.BSD.C09.Mask.Upgrade
public import OAI.NumberTheory.BSD.C09.Star.API
public import OAI.NumberTheory.BSD.C09.Vol.ArenaAPI
public import OAI.NumberTheory.BSD.C09.Vol.VolumeAPI
import OAI.NumberTheory.BSD.C03.Grid.Basic
import OAI.NumberTheory.BSD.C03.NaryStrict
import OAI.NumberTheory.BSD.C03.Slope.Law
import OAI.NumberTheory.BSD.C03.Transport.Nary
import OAI.NumberTheory.BSD.C09.Mask.Weave
import OAI.NumberTheory.BSD.C09.Vol.Spokes
import OAI.NumberTheory.BSD.Cat.Grid.Cyl
import OAI.NumberTheory.BSD.Cat.Grid.NCutLink
import OAI.NumberTheory.BSD.Cat.Neutral.Transport
import OAI.NumberTheory.BSD.Cat.Ultra.Cyl

/-!
# Single enlargement construction
-/

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.BSD.C09.Mask

open HeckeWeil.AR ShaFiniteness Stage Obj

variable {G : PhaseGroup}

variable {A B C : AC} [A.Tensor] [B.Tensor] [C.Tensor]

private lemma twinned [CoreAPI] [KernelCrossAPI] [A.Ambient] (T : Kernel A G) [T.Sound] :
    Nonempty (Twinned T) := by
  obtain ⟨_,_,r,k⟩ := T.exists_good
  have := k.eqDist
  have core := k.core_K
  have tr := k.tr_K
  have h w v := (T.neutral w).tens (T.neutral v)
  exact ⟨{
    R w v z x y := r.Core (T.tape w ⊗ᵦ T.tape v) x ∧ r.tr (T.tape w ⊗ᵦ T.tape v) x z = y
    top w v z := ⟨r.core_top (h w v), r.tr_top (h w v) z⟩
    inf w v z _ _ _ _ a b := ⟨a.1.inf b.1, by rw [a.1.tr_inf b.1, a.2, b.2]⟩
    same w v z _ _ a := by rw [← a.2, a.1.len_tr]
    cross w v z F H := ⟨(core ..).cross (core ..), by rw [(core w F).tr_cross (core v H), tr, tr]⟩
  }⟩

private lemma layout {p : Path A B C} {T : Kernel A G} {S : Kernel C G} (f : Frame p T S) :
    Nonempty (Layout f) := by
  refine ⟨⟨fun v => ⟨_,
    without_expected_type AC.Transport.Link.tensor (fun j => (f.tape (v j)).pre),
    without_expected_type AC.Map.Link.tensor (fun j => (f.tape (v j)).post)⟩, ?_⟩⟩
  intro κ _ v j U u h
  exact Pair.of_mid
    (without_expected_type Transport.Link.rel_cyl (fun k => (f.tape (v k)).pre.fiber) j h.rel)
    (without_expected_type AddFun.Link.rel_cyl (fun k => (f.tape (v k)).post.fiber) j
      ((f.tape (v j)).post_cut u))

private lemma absorb [ArenaAPI] [A.Ntensor] (T : Kernel A G) (Q : A.Bundle)
    (hn : Q.Neutral) (hr : Q.rank = 1) (r : ℝ) : Absorbs T Q r := by
  intro ι _ a
  let g := a.iso (Arena.std _ a.w) rfl
  let x (i : ι) := T.tape (a.w i)
  let y (_ : ι) := Q
  let e := AC.Bundle.tensorTens x y
  refine ⟨⟨AC.Bundle.tensor y, AC.Bundle.Neutral.tensor (fun _ => hn),
    ?_, g.e.trans e, ?_⟩⟩
  · let := Fintype.ofFinite ι
    simp [AC.Bundle.rank_tensor, y, hr]
  · intro i U
    rw [← Iso.cut_eq_map, AC.Bundle.Iso.trans_fiber, Iso.trans_cut,
      g.map_cyl_cast i rfl]
    simpa only [cyl_top] using!
      map_tensorTens_cyl (X:=fun i => (x i).fiber) (Y:=fun i => (y i).fiber) i U ⊤

private lemma Nice.tens_top [A.Ntensor] {now : Prop} {X Y : A.Bundle} {u} (h : Nice now X u)
    (hn : Y.Neutral) : Nice now (X ⊗ᵦ Y) (u ⊗ₛ ⊤) :=
  ⟨h.good.tens Y.good_top, fun n => (h.clear n).tens hn.clear_top⟩

open Filter

private lemma ready [SpokesAPI] [Kernel.FocusAPI] [SectionAPI] [ArenaAPI]
    [A.Ambient] (T : Kernel A G) [T.Sound] : Ready T where
  neutral := T.neutral 1
  rank := by simp [T.rank]
  cost := T.cost_good
  kernel p hp := by
    obtain ⟨_,_,_,h⟩ := T.exists_good
    exact ⟨T.good_K _ hp,T.rank_K _ _, by rw [T.price_K _ hp, neg_neg], h.call_K _ hp.lsc⟩
  extend := by
    intro X ι _ now t v c p hp
    have hn := T.neutral 1
    have hg := v.target_nice c
    exact {
      reg := Sum.rec v.reg (fun _ => hp)
      good := (t.s.good_whisker v.good _).append (Spokes.good_last _ hg.good)
      clear n := (t.s.clear_whisker (v.clear n) hn).append (Spokes.clear_last _ (hg.clear n))
      coeff := v.coeff.tens_top hn
      tags := by
        intro x hx
        obtain ⟨y,hy,rfl⟩ := (Tags.mem_on t.P (fun x => x ⊗ₛ (⊤ : (T.tape 1).Cut)) x).mp hx
        exact (v.tags y hy).tens_top hn
      apart := v.apart.on (fun x => x ⊗ₛ (⊤ : (T.tape 1).Cut))
    }
  star := by
    intro X ι _ now t v
    refine ⟨t.s.good_opp v.good v.coeff.good v.reg, fun w => ?_⟩
    simp only [Test.press_zero, Test.opp]
    unfold scan
    split
    · rename_i n
      simp only [t.s.pressure_clear w (v.clear n) (v.coeff.clear n) v.reg]
      exact tendsto_const_nhds
    · exact t.s.pressure_late w v.good v.coeff.good v.reg
  valid := by
    intro κ _ a X k M P now h hr hM hP ha
    have hc := a.clear_spokes
    exact ⟨hr,a.spokes.good_whisker hc.good _,fun n => a.spokes.clear_whisker hc (h n),hM,hP,ha⟩

private lemma carries (p : Path A B C) : Carries p where
  neutral r h := r.pre.neutral (.of_forall h)
  ui h hr := AC.UI.of_neutral (.of_forall h) (tendsto_const_nhds.congr fun i => (hr i).symm)

public theorem fill [SectionAPI] [ArenaAPI] [VolumeAPI] [Hardening.API]
    [SpokesAPI] [Kernel.FocusAPI] [CoreAPI] [KernelCrossAPI] :
    Upgrade := by
  refine ⟨Index, ultra, free, ?_⟩
  intro G A B C _ _ _ _ _ _ P _ j surj lift T S _ _ cost linked
  let p : Path A B C := { P := P, j := j, surj := surj, lift := lift }
  choose y a b hb using linked
  let f : Frame p T S := { cost := cost, tape := fun w => ⟨y w,a w,b w⟩, K := hb }
  obtain ⟨l⟩ := layout f
  have c := carries p
  obtain ⟨d,hd⟩ := f.exists_done l c (ready T) (ready S)
  obtain ⟨t⟩ := twinned T
  obtain ⟨s⟩ := f.silks l c t
  refine ⟨d.Q, hd.neutral, hd.rank, fun r hr => ?_⟩
  have h : Absorbs S d.Q r := absorb S d.Q hd.neutral hd.rank r
  exact ⟨⟨h.silks hd.neutral hd.rank hr s⟩, _, hd.pressure h hr⟩

end OAI.NumberTheory.BSD.C09.Mask
