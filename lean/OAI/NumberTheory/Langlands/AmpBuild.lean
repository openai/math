module

public import OAI.CategoryTheory.Langlands.AmpSolo
public import OAI.NumberTheory.Langlands.PortholeRealization
public import OAI.NumberTheory.Langlands.WireSys.FullAmp
import OAI.NumberTheory.Langlands.Independent
import OAI.NumberTheory.Langlands.WireSys.Emb.Factor
import OAI.NumberTheory.Langlands.WireSys.Amplifier.AmpControl
import OAI.NumberTheory.Langlands.WireSys.Preamp
import OAI.NumberTheory.Langlands.Stock.AmpSound

/-! # Construct a stock by full amplification -/

public section

namespace OAI.NumberTheory.Langlands

open CategoryTheory.Langlands

variable [HasRealizations.{0}] [RankQuotients.{0}]

theorem Stock.ampBuild {N : Ac.{0}} [Tensor N] [QLinear N]
    {S : Store} {B : ChartBook S}
    (P : WireSys N) [P.Independent] (K : PackOn B N) (s : K.Small P.mass) :
    ∃ (w : Stock N S) (A : P.Amplifier K w.sys),
      A.Full ∧ A.Dances (.id S) w.ctrl.storage ∧ w.port.W = 1 ∧ w.F.SubquotDense := by
  obtain ⟨C, _, _, F, p, e, -, -, he, -⟩ := P.exists_porthole
  have := (e.inv he).independent
  have quiet : p.ten.Quiet := fun _ _ _ x g => p.ten.wl_push_cyl_le p.interchange g x
  obtain ⟨Q, A, a⟩ := p.sys.full_amp K (fun i => (e.mass_eq _).symm.trans (s i))
  obtain ⟨D, _, _, G, q, f, u, d, hf, -⟩ := Q.exists_porthole
  have b : (A.post f).Full := by
    intro X x
    obtain ⟨x, rfl⟩ := hf x
    obtain ⟨i, y, rfl⟩ := a x
    exact ⟨i, y, A.post_close ..⟩
  have := d.qLinear
  exact ⟨⟨_, G, q, b.controller quiet⟩, (A.post f).pre e, b.pre (fun x => he x),
    (b.controller_dances quiet).pre e, u, d⟩

theorem ampSolo : AmpSolo where
  full := WireSys.full_amp
  stock P _ _ K s c := by
    obtain ⟨w, A, a, g, u, d⟩ := Stock.ampBuild P K s
    exact ⟨w, A, w.sound_amp A a c u d, a, g⟩

end OAI.NumberTheory.Langlands
