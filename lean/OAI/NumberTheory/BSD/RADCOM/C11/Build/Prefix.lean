module
public import OAI.NumberTheory.BSD.RADCOM.C11.Build.Agree
import OAI.NumberTheory.BSD.RADCOM.C11.Build.PrefixTools
import OAI.NumberTheory.BSD.RADCOM.C11.World.Symmetry
import OAI.NumberTheory.BSD.RADCOM.C03.Slope.CohLaw
import OAI.NumberTheory.BSD.RADCOM.Cat.UP.LinkCut

/-!
# Prefix transfer

We need to know that a simultaneous H/V optimizer that is witnessed
in the blank pack is visible. The stage optimizers need not coincide
or be witnessed, but they both approximate that cut, and with a
witnessed representative this gives visibility by stage PrefixDistance.
-/

public section
namespace OAI.NumberTheory.BSD.RADCOM.C11.Build.Route.Pair
open Sheet Diag Filter

variable [UPTheory]
  {W T D D' : Coh} [W.Here] [T.Here] [D.Here] [D'.Here]
  [D.G.Linear KB] [D'.G.Linear KB] [D'.G.Linear ℂ]
  {ι : Type 1} {U : Ultrafilter ι} {u : Ultrafilter ℕ}
variable {β : Beta} {G : QGroup} {F : W.Strong T}
  {L : Joint U T D} {M : Joint u D D'}
  {b : Route β G F L M}
variable {N : Joint (jointU u U) T D'}
  {ν : Coh.Limit.Flatten Prod.mk (fun _ => T) (fun _ => L) M N}
variable {I : Type} [Fintype I] [DecidableEq I] [Nonempty I]
  (c : b.Pair I) (s : b.Landing ν)
variable (m : I → WaveMode G (ℕ × ι) PProbe)

theorem stage_out (i) {x} (hx : (c.dv m i).Reg x) :
    (b.r i).Out (c.a i) x :=
  (b.sim i).agrees.wit (c.a i) (fun _ => .blank) (fun _ => trivial) hx

theorem VR_switch (p : I → PProbe) {xs x}
    (h : c.VR (fun j => .H (p j)) xs x) :
    c.VR (fun j => .V (p j) 1) xs x := by
  have he {Ω : Type 1} (l : Ultrafilter Ω) :
      WaveCfg.probes l PProbe.translate (G := G) (fun j => .V (p j) 1) = p :=
    funext fun j => by simp
  have hs i : c.dv (fun j => .V (p j) 1) i = c.dv (fun j => .H (p j)) i := by
    exact congrArg (fun q => ((b.w i).words.chart q).D (c.a i)) (he U)
  unfold VR
  rw [funext hs, DV, he]
  exact h

variable [FreeUl u] [Pack.Theory.{1}] [FlatTheory.{0,1,1}] [FreeUl U] [FreeUl (jointU u U)]

theorem out_between {as' a bs' d x}
    (ha : c.VR m as' a) (hd : c.VR m bs' d) (hle : as' ≤ bs')
    (ho : s.r.Out c.A x) (hx : x ∈ Set.Icc a d) :
    ∃ xs, c.k.Cut xs x ∧
      ∀ᶠ i in u, xs i ∈ Set.Icc (as' i) (bs' i) ∧ (b.r i).Out (c.a i) (xs i) := by
  have hn i := (b.sim i).valid.ampPack_blank (c.a i)
  obtain ⟨xs, cut, hw⟩ :=
    ((c.pack s (fun _ => .blank)).nl_wit_iff (.of_forall hn)).mp ho
  have h := (ha.rep.sup cut).inf hd.rep
  rw [sup_eq_right.mpr hx.1, inf_eq_left.mpr hx.2] at h
  refine ⟨_, h, ?_⟩
  filter_upwards [hw, ha.ev, hd.ev] with i hi h₁ h₂
  exact ⟨⟨le_inf le_sup_left (hle i), inf_le_right⟩,
    (hn i).inf ((hn i).sup (c.stage_out m i h₁) hi) (c.stage_out m i h₂)⟩

variable [Deg.CompareLimit]

theorem prefixCall (p : I → PProbe) :
    let f : I → WaveMode G (ℕ × ι) PProbe := fun j => .H (p j)
    let g : I → WaveMode G (ℕ × ι) PProbe := fun j => .V (p j) 1
    (c.DV f).PrefixCall (s.r.horizontal c.A f) (s.r.horizontal c.A g)
      (s.r.Out c.A) := by
  intro f g
  constructor
  intro a d ha hd le S H V t hf hg x hx hy ho
  refine Deg.call_of_visible c.A.total (c.DV f) (s.r.horizontal c.A f) c.visible
    (c.comparison s f).2 ha hd le (c.DV_le f hd) (c.bundle s f).bundle_tgt.good hx ?_
  obtain ⟨aa, dd, hae, h₁, h₂⟩ := c.recover_pair f ha hd le
  have hp := (c.recovering s f h₁).lo_onSeg (c.recovering s f h₂) (.of_forall hae) hf hx
  have hq := (c.recovering s g (c.VR_switch p h₁)).lo_onSeg
    (c.recovering s g (c.VR_switch p h₂)) (.of_forall hae) hg hy
  obtain ⟨xs, cut, hw⟩ := c.out_between s f h₁ h₂ hae ho hx.1.2
  apply hp.visible hq cut b.atTop
  filter_upwards [h₁.ev, h₂.ev, hw, h₂.rep.host] with i ha hd hi hh
  intro ε hε
  obtain ⟨z, hz, hv, hb⟩ :=
    (b.sim i).prefixes.prefixDistance p (c.a i) ha hd (hae i) t (xs i) hi.1 hi.2 ε hε
  exact ⟨z, hz.2.trans hh, hv, hb⟩

end OAI.NumberTheory.BSD.RADCOM.C11.Build.Route.Pair
