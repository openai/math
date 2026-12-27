module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Height
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Jewel
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Windows.Parts
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Transfer.Crown
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Windfall.Gauge.API
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Transfer.Launch
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Transfer.Broadcast


public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.OpenPort

open _root_.CategoryTheory CategoryTheory Invariant BSD.P3.Vol BSD.P5.Windows

theorem long_upgrade_low (B : Basin) :
    ∃ p : ∀ (d : Port) (n : ℤ), Panorama B d n, ∀ Y : Primary, Y.Low →
      Bonus InkCat.rank
        (fun i : Ports Y × ℤ => i.1.val.T)
        (fun i => |(i.2 : ℝ)|)
        (fun i => (p i.1.val i.2).vista i.1.entry) :=
  by
    obtain ⟨p, licensed⟩ := BSD.P5.Transfer.licensed B
    refine ⟨p, ?_⟩
    intro Y low
    obtain ⟨l⟩ := licensed Y
    obtain ⟨_, a⟩ := BSD.P5.Windfall.Gauge.makes B.toContext Y low
    obtain ⟨σ⟩ := BSD.P5.Transfer.strategy a
    exact l.bonus σ

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.OpenPort
