module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.Tower
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.FlagBan.Map
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Depth.Growth

/-!
# Emitting on flags
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Filter
open scoped ENNReal Topology

namespace BSD.P3.Vol.FlagBan

open Probe Probe.RAb

open Depth

variable {P : Probe} [P.Saturated]
  {X Z : EntCat (FlagBan ℂ P)} {f : X ⟶ Z}
  {p : X.ι → ℝ} {q : Z.ι → ℝ}
  {g : stage ((entU ℂ P).obj X) ⟶ stage ((entU ℂ P).obj Z)}
  {k : stage ((entQ ℂ P).obj X) ⟶ stage ((entQ ℂ P).obj Z)}

/-- If emitting at p,q both on the originals and on subquotients,
Taylor coefficients (thus in particular values) inherit the flag cost estimate. -/
theorem emit_ocost (hf : EDecays f.mat p q)
    (hg : Emits ((entU ℂ P).map f).mat p q g.series)
    (hk : Emits ((entQ ℂ P).map f).mat p q k.series)
    (z r : ℂ) (m : ℕ) (t : ℝ) :
    ocost (((Entire.center z r).map k).series m) t ≤
      ocost (((Entire.center z r).map g).series m) (t-1) := by
  let o : stage X ⟶ stage Z := hf.operator
  have ho : Emits f.mat p q o.series := hf.emits
  have orig (n : ℕ) : g.series n = (o.series n).hom := by
    apply (hg.coeff n).unique
    exact fun y => (ho.coeff n y).map ((U ℂ P).mapAddHom) ((U_preserves.{0} ℂ P).continuous ..)
  have quot (n : ℕ) : k.series n = (o.series n).minor := by
    apply (hk.coeff n).unique
    exact fun y => (ho.coeff n y).map ((Q ℂ P).mapAddHom) ((Q_preserves.{0} ℂ P).continuous ..)
  have I : ((Entire.center z r).map g).series m = (((Entire.center z r).map o).series m).hom := by
    apply (g.isEntire.hasSum_center z r m).unique
    simp_rw [orig]
    exact (o.isEntire.hasSum_center z r m).map ((U ℂ P).mapAddHom) ((U_preserves.{0} ℂ P).continuous ..)
  have II : ((Entire.center z r).map k).series m = (((Entire.center z r).map o).series m).minor := by
    apply (k.isEntire.hasSum_center z r m).unique
    simp_rw [quot]
    exact (o.isEntire.hasSum_center z r m).map ((Q ℂ P).mapAddHom) ((Q_preserves.{0} ℂ P).continuous ..)
  rw [I, II]
  exact ocost_minor_le ..

end BSD.P3.Vol.FlagBan

end OAI.NumberTheory.BirchSwinnertonDyer
