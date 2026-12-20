module
public import OAI.NumberTheory.BSD.RADCOM.C10.Slots.Focus
public import OAI.NumberTheory.BSD.RADCOM.Cat.Length.MapDefs
public import OAI.NumberTheory.BSD.RADCOM.C10.PP.Law
import OAI.NumberTheory.BSD.RADCOM.Cat.Length.Map
import OAI.NumberTheory.BSD.RADCOM.Cat.Maps.TensorComp
import OAI.NumberTheory.BSD.RADCOM.C10.Collage.Table
import OAI.NumberTheory.BSD.RADCOM.C10.Geo.Basic
import OAI.NumberTheory.BSD.RADCOM.C10.PP.Ranks
import OAI.NumberTheory.BSD.RADCOM.C10.Stage.Lift
import OAI.NumberTheory.BSD.RADCOM.Pressure.Pens

/-!
# Pixel readings

With any old display, length. For modes focused relative to that
display, also pressure and clamped pressure. At original display
take prices.

Also: on the intermediate display, computation of readings for the
lift of terms to that display with amplifier.
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.C10
open Sheet Diag OAI.NumberTheory.HeckeWeil.AR Cfg

variable {κ : Type} [UPTheory] {U : Ultrafilter κ}
    {W V D : Coh} [W.Here] [V.Strict] {G : QGroup}
    {F : W.Strong V} {L : Joint U V D} {ρ : CoreAction W G}
    {s : Kit} {Φ : s.N.Map D.G} [Φ.PP] [Φ.Sym]
    {ext : Φ.Link → Pack F L} {N : Rig F L ρ}
    {Ω : Samples} {g : SiteGeo Ω} {t : Telescope g} {C : Type} [Fintype C]

omit [UPTheory] in
theorem field_legal (g : SiteGeo Ω) (ω : C → Ω) :
    (g.P.repeat C).Legal ((g.allWord C).cov 0 ω) :=
  (g.allWord C).cov_legal (g.allWord C).zero_mem_dom ω

omit [UPTheory] in
private theorem cancel (a b r : ℝ) (h : 0 < r) : a*b = (a*r) * (b/r) := by
  rw [mul_assoc, mul_div_cancel₀ _ h.ne']

namespace Pixel
variable (b : Pixel G F L Φ t C)
variable {g' : SiteGeo Ω} (e : g'.Ext t.gazer) (y : Φ.Link)

omit [Φ.PP] [Φ.Sym] in
abbrev view : Ctx (g'.P.repeat C) :=
  b.d.restrict (e.pe.repeat C)

/-- Pixel yield for any sub-display. -/
def beam : Term s (g'.P.repeat C) y.src → D.G.Cut :=
  (b.view e).deliver b.e y b.f

theorem beam_host (T) : b.beam e y T ≤ (b.e.tgt * y.tgt).full :=
  (b.e*y).cut_le_full _

theorem yield_host (T) : b.yield y T ≤ (b.e.tgt * y.tgt).full :=
  b.beam_host t.step y T

namespace Lit
variable {b} {lens : Lens ext N}

theorem table (hb : b.Lit lens) :
    (b.view e).toDesk.Table s b.e.src b.f :=
  lens.table (hb.glow 0)

theorem view_weighs (hb : b.Lit lens) :
    (b.view e).Weighs ((g'.allWord C).cov 0 b.sample) := by
  rw [← e.allWord_cov_eq]
  exact hb.weighs.restrict (e.free.repeat C)

variable {ι : Type} [Fintype ι] {c : C → Cfg G κ} {x : QCol C}
variable {r : ℝ} (hr : 0 < r)

theorem beam_len [Φ.LengthPreserving] [s.PPRank] (hb : b.Lit lens) (T) :
    len (b.beam e y T) = b.mass r * (siteStage g' C y.src r hr).runρ T b.sample := by
  have ht := hb.table e
  rw [beam, Ctx.deliver, (b.e * y).len_cut (ht.read_le T), ht.len_read,
    (hb.view_weighs e).len_eval (field_legal ..), ht.len_core]
  exact cancel _ _ _ hr

theorem beam_P (hb : b.Lit lens)
    (hf : ∃ u, t.Focus U e b.d c b.sample x u)
    {p : Pens ι (Term s (g'.P.repeat C) y.src)} (hp : p.Nonneg) (w) :
    (b.δ ext y c).P (p.map (b.beam e y)) w =
      b.mass r * (siteStage g' C y.src r hr).runW x p w b.sample := by
  obtain ⟨_, hf⟩ := hf
  refine (lens.pressure _ b.d y (hb.glow c) hb.weighs (field_legal ..)
    hf.probe hf.pins hf.fresh hp w).trans ?_
  rw [e.allWord_cov_eq, hf.cross]
  exact cancel _ _ _ hr

theorem beam_clamped [Φ.LengthPreserving] [s.PPRank] (hb : b.Lit lens)
    (hf : ∃ u, t.Focus U e b.d c b.sample x u)
    {p : Pens ι (Term s (g'.P.repeat C) y.src)} (hp : p.Nonneg)
    (w) {m} (hm : 0 ≤ m) (T) :
    (b.δ ext y c).clamped (p.map (b.beam e y)) w (b.beam e y T) (b.beam e y T) m =
      b.mass r * (siteStage g' C y.src r hr).runPay x p w m T b.sample := by
  have hp' := (hp.push hm T).push hm T
  rw [Deg.clamped, ← Pens.map_push, ← Pens.map_push, hb.beam_P e y hr hf hp',
    hb.beam_len e y hr, Stage.runPay, mul_sub, mul_left_comm m]

theorem yield_len [Φ.LengthPreserving] [s.PPRank] (hb : b.Lit lens) (T) :
    len (b.yield y T) = b.mass r * (siteStage g C y.src r hr).runρ T b.sample :=
  hb.beam_len t.step y hr T

theorem yield_P (hb : b.Lit lens)
    {p : Pens ι (Term s (g.P.repeat C) y.src)} (hp : p.Nonneg) (c : C → Cfg G κ) (w) :
    (b.δ ext y c).P (p.map (b.yield y)) w =
      b.mass r * (siteStage g C y.src r hr).runW (probe U c) p w b.sample :=
  hb.beam_P t.step y hr (t.focus U ..) hp w

theorem yield_price (hb : b.Lit lens) {T a}
    (h : (siteStage g C y.src r hr).hit x T b.sample a) :
    (b.pack (allH x) * ext y).Price (b.yield y T) (b.mass r * a) := by
  obtain ⟨_, hf⟩ := t.focus (G := G) U b.d (allH x) b.sample
  rw [mass, mul_assoc, mul_comm r a]
  apply lens.price (t.step.pe.repeat C) b.d y (hb.glow (allH x))
    (Telescope.glow_h b.d x) hb.weighs (field_legal ..) hf.probe hf.pins hf.fresh
  rw [t.step.allWord_cov_eq, hf.cross, probe_allH]
  exact h

end Lit
end Pixel

namespace Telescope

variable (t) (C)
variable {r : ℝ} (y l : Φ.Link) (hr : 0 < r) (hl : 0 < l.src.rk)

/-- The intermediate geometry and amplifier make an extension
of the original word stage. -/
def advance (y l : Φ.Link) (hr : 0 < r) (hl : 0 < l.src.rk) :
    (siteStage g C y.src r hr).Ext
      (siteStage t.first.new C (y*l).src (r * l.src.rk) (mul_pos hr hl)) :=
  ⟨t.first.step.allWord C, .tensor (siteStage g C y.src r hr).toScale l.src hl⟩

omit [UPTheory] [Φ.PP] in
theorem advance_lift (T : Term s (g.P.repeat C) y.src) :
    (t.advance C y l hr hl).lift T =
      (T.lift (t.first.step.pe.repeat C)).amp l.src :=
  Term.fat_tensor _ _

end Telescope
namespace Pixel

variable {lens : Lens ext N} {b : Pixel G F L Φ t C}

theorem beam_lift (b : Pixel G F L Φ t C)
    (y : Φ.Link) (T : Term s (g.P.repeat C) y.src) :
    b.beam t.second.step y (T.lift (t.first.step.pe.repeat C)) =
      b.yield y T := rfl

theorem Lit.beam_advance [Φ.Total] (hb : b.Lit lens)
    {r : ℝ} (y l : Φ.Link) (hr : 0 < r) (hl : 0 < l.src.rk)
    (T : Term s (g.P.repeat C) y.src) :
    b.beam t.second.step (y*l) ((t.advance C y l hr hl).lift T) =
      b.yield y T * l.tgt.full := by
  rw [Telescope.advance_lift, ← beam_lift]
  unfold beam Ctx.deliver
  let T' := T.lift (t.first.step.pe.repeat C)
  let c := b.view t.second.step
  change (b.e * (y*l)).cut (c.read b.f (T'.amp l.src)) = _
  have ht := hb.table t.second.step
  rw [ht.read_amp, ← mul_assoc, Map.Link.cut_mul _ l (ht.read_le T') le_rfl, l.cut_full]

/-- Compute ticket pay by a clamped pressure. -/
theorem Lit.advance_pay [Φ.Total] [Φ.LengthPreserving] [s.PPRank] (hb : b.Lit lens)
    {r : ℝ} (y l : Φ.Link) (hr : 0 < r) (hl : 0 < l.src.rk)
    {ι : Type} [Fintype ι] {p : Pens ι (Term s (g.P.repeat C) y.src)} (hp : p.Nonneg)
    (x : QCol C) (w) {m} (hm : 0 ≤ m)
    (Z : Term s (t.first.new.P.repeat C) (y.src * l.src)) :
    let R := siteStage t.first.new C (y*l).src (r * l.src.rk) (mul_pos hr hl)
    let u := b.beam t.second.step (y*l) Z
    (b.δ ext (y*l) (allH x)).clamped
        ((p.map (b.yield y)).map (· * l.tgt.full)) w u u m =
      l.src.rk * (b.mass r * R.runPay x (p.map (t.advance C y l hr hl).lift) w m Z b.sample) := by
  have he : (p.map (b.yield y)).map (· * l.tgt.full) =
      (p.map (t.advance C y l hr hl).lift).map (b.beam t.second.step (y*l)) := by
    rw [Pens.map_map, Pens.map_map]
    exact congrArg _ (funext fun T => (hb.beam_advance y l hr hl T).symm)
  have hm' : b.mass (r * l.src.rk) = l.src.rk * b.mass r := by
    rw [mass, ← mul_assoc, mul_comm, mass]
  dsimp only
  rw [he, hb.beam_clamped _ _ (mul_pos hr hl) (t.bright U b.d x _) (hp.map _) w hm,
    hm', mul_assoc]

end Pixel
end OAI.NumberTheory.BSD.RADCOM.C10
