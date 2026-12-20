module
public import OAI.NumberTheory.EllipticRank.FQ.Kiln.FastPi

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Forge
open FQ Gems OAI.NumberTheory.RankCircuits NSA Growth Flow Press Engine
set_option synthInstance.maxSize 4096

variable {z : Input}

theorem Flash.supply {I : Obj} [Testable I] {a : I → z.sig.Wire}
    {U : ∀ i, (H z).Zone (a i)} (ha : Legal a) (h : Legal U) : Flash U :=
  let ⟨E,l,e⟩ := (ambient z).present h
  ⟨E,local_wide ha l,congrFun e.symm⟩

abbrev hotCompiler (z : Input) : Low.Hot (H z) where
  Fast _ _ U := Flash U
  mono h _ := h
  pull _ hg h := Flash.pull h hg
  piece _ hp e f := Flash.piece hp (fun i h => (e i h).1) (fun i h => (f i h).1)
  split := Flash.split
  sparse ha := by
    rintro ⟨_,s,k⟩
    have := s.legal ha
    rw [← funext k]
    apply plot_iff_legal.mp
    exact Plot.app (Plot.app ((ambient z).legal_zone _) (plot_iff_legal.mpr ha))
      (plot_iff_legal.mpr this)
  bot ha := Flash.supply ha (by legal)
  prod _ _ _ hg ha hb := by
    rintro ⟨_,s,k⟩ ⟨_,t,l⟩
    exact ⟨_,Wide.pair ((local_frame ha).pull hg) ((local_frame hb).pull hg) s t,
      fun i => by rw [Lab.zone_pair,k,l]⟩
  imageKer _ _ _ hg ha hb hf := by
    rintro ⟨_,s,k⟩
    have a := (local_frame ha).pull hg
    have b := (local_frame hb).pull hg
    have l := hf.isBoxed.pull hg
    exact ⟨⟨_,Wide.map a b s l,fun i => by rw [Lab.zone_map,k]⟩,
      ⟨_,Wide.ker a b s l,fun i => by rw [Lab.zone_ker,k]⟩⟩
  pi _ _ hg hD ha _ h :=
    let l := framePi hg hD ha
    Flash.pi l (h _ l.d.index_internal _ l.d.boxed_slot)
  window _ _ _ _ hg ha hu :=
    let ⟨_,s,k⟩ := hu
    Lab.window _ hg ha s k
  supply := Flash.supply
  reset h := h
  roll g _ _ _ hg ha ht := by
    obtain ⟨d,hd,e⟩ := Motor.clock_lift ht
    have l : IsInternal (fun i => (d (g i)).val) :=
      (Legal.internal (f := fun p => (d p).val) (by legal)).comp hg
    rintro ⟨_,s,k⟩ ⟨_,u,v⟩
    have a := (local_frame ha).pull hg
    refine ⟨⟨_,Wide.run a s l, fun i => ?_⟩,
      ⟨_,Wide.pre a s u l, fun i => ?_⟩⟩
    · rw [Lab.zone_run,k,Motor.roll_eq_push]
      exact Tick.push_congr _ _ _ (e _).symm
    · rw [Lab.zone_pre,k,v,Motor.pre_eq_pull]
      exact Tick.pull_congr _ _ _ _ (e _).symm
