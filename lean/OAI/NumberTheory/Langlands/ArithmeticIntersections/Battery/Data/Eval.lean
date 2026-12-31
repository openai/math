module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Battery.Data.Active
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Battery.Generate
public import OAI.NumberTheory.Langlands.PP.IsoMore
import OAI.NumberTheory.Langlands.TensorPP.PPBasic
import OAI.NumberTheory.Langlands.RankPP.RankIso
import OAI.CategoryTheory.Langlands.TensorUnitCoherence

/-!
# Trials from individual batteries

Given a wire system on the passive category, each battery evaluates to a
wire system on the active category. If the original system is independent,
the kernels and images of passive arrows still give cuts independent of
everywhere-disjoint cuts in these evaluations.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Battery.Data

open CategoryTheory.Langlands

open scoped Ac

variable {C : Ac.{0}} [Tensor C] {X Y Z : C} {ι : Type}
variable (d : Data ι X Y Z) (S : WireSys C) (i : ι)
variable {L M N : d.D}

/-- Comparing the whisker on either side of battery evaluation. -/
def compare (L N : d.D) :
    IsoA (d.eval i L ⊗ₒ d.base N) (d.eval i (L ⊗ₒ N)) :=
  tAssoc (d.B i) (d.base L) (d.base N)

theorem comp_nat (a : Mor L M) (N : d.D) :
    (d.eval i).map a ▷ₐ d.base N ≫ₐ (d.compare i M N).hom =
      (d.compare i L N).hom ≫ₐ (d.eval i).map (a ▷ₐ N) := by
  have h : (d.eval i).map (a ▷ₐ N) = (d.act i).wr (d.ev i a) (d.base N) :=
    d.ev_wr i a N
  rw [h]
  exact (Active.assoc_spectate_wr (d.B i) (d.ev i a) (d.base N)).symm

def evPP : PP d.D :=
  S.toPP.pull (d.eval i)

def ec (N : d.D) (p : S.pred (d.eval i L)) : S.pred (d.eval i (L ⊗ₒ N)) :=
  S.map (d.compare i L N).hom (S.ten.cyl (d.base N) p)

theorem ec_map (N) (a : Mor L M) (p : S.pred (d.eval i L)) :
    d.ec S i N (S.map ((d.eval i).map a) p) =
      S.map ((d.eval i).map (a ▷ₐ N)) (d.ec S i N p) := by
  unfold ec
  rw [TensorPP.cyl_map]
  exact S.map_hom_map _ _ (d.comp_nat i a N) _

theorem ec_pre (N) (a : Mor L M) (p : S.pred (d.eval i M)) :
    d.ec S i N (S.pre ((d.eval i).map a) p) =
      S.pre ((d.eval i).map (a ▷ₐ N)) (d.ec S i N p) := by
  unfold ec
  rw [TensorPP.cyl_pre]
  exact S.map_hom_pre _ _ (d.comp_nat i a N) _

def cylOver (N) : (d.evPP S i).Over (tRight N) (d.evPP S i) where
  app := d.ec S i N
  app_top {L} := by
    change d.ec S i N (L := L) ⊤ = ⊤
    rw [ec, TensorPP.cyl_top, S.toPP.map_hom_top]
  app_bot {L} := by
    change d.ec S i N (L := L) ⊥ = ⊥
    rw [ec, TensorPP.cyl_bot, S.toPP.map_bot]
  app_sup {L} p q := by
    change S.pred (d.eval i L) at p q
    change d.ec S i N (p ⊔ q) = d.ec S i N p ⊔ d.ec S i N q
    unfold ec
    rw [TensorPP.cyl_sup, S.toPP.map_sup]
  app_inf {L} p q := by
    change S.pred (d.eval i L) at p q
    change d.ec S i N (p ⊓ q) = d.ec S i N p ⊓ d.ec S i N q
    unfold ec
    rw [TensorPP.cyl_inf, S.toPP.map_hom_inf]
  app_map := d.ec_map S i N
  app_pre := d.ec_pre S i N

private theorem rk_iso {U V : C} (e : IsoA U V) (p : S.pred U) :
    rk (S.map e.hom p) = rk p := by
  change rk (S.rankIso e p) = _
  rw [RankHom.rk_apply, RankPP.rankIso_scale, one_mul]

theorem rk_ec (N) (p : S.pred (d.eval i L)) :
    rk (d.ec S i N p) = rk p * S.mass (d.base N) := by
  rw [ec, rk_iso, S.rk_cyl]

variable (hpos : 0 < S.mass (d.B i))

include hpos in
theorem norm_mass (L : d.D) :
    S.mass (d.eval i L) / S.mass (d.B i) = S.mass (d.base L) := by
  change S.mass (d.B i ⊗ₒ d.base L) / _ = _
  rw [S.mass_tensor, mul_div_cancel_left₀ _ hpos.ne']

def cuts : (d.evPP S i).Closed := ⊥

def length : (d.cuts S i).raw.Length where
  val {L} p := S.len (X := d.eval i L) p.val / S.mass (d.B i)
  bot {L} := by
    change rk (⊥ : S.pred (d.eval i L)) / _ = 0
    rw [RankPP.rk_bot, zero_div]
  add f p := by
    rw [← add_div]
    exact congrArg (· / S.mass (d.B i)) (S.len.add ((d.eval i).map f) p.val)

/-- Evaluation wire system with right cylinders, on generated cuts only.
Positive battery mass needed to normalize. -/
def wire (hpos : 0 < S.mass (d.B i)) : WireSys d.D where
  toPP := (d.cuts S i).pp
  len := d.length S i
  strict := by
    intro L p q h
    exact div_lt_div_of_pos_right (S.strict (X := d.eval i L) h) hpos
  ten := tensorGen (d.cylOver S i)
  len_unit := (d.norm_mass S i hpos _).trans S.mass_unit
  len_cyl N L p := by
    let q : S.pred (d.eval i L) := p.val
    change rk (d.ec S i N q) / _ = rk q / _ * (S.mass (d.eval i N) / _)
    rw [rk_ec, d.norm_mass S i hpos, div_mul_eq_mul_div]

@[simp] theorem mass_wire (L) :
    (d.wire S i hpos).mass L = S.mass (d.base L) :=
  d.norm_mass S i hpos L

def see (p : (d.wire S i hpos).pred L) : S.pred (d.eval i L) := p.val

theorem rk_wire (p : (d.wire S i hpos).pred L) :
    rk p = rk (d.see S i hpos p) / S.mass (d.B i) := rfl

theorem rk_image_wire (a : Mor L M) :
    rk ((d.wire S i hpos).map a ⊤) =
      rk (S.map ((d.eval i).map a) ⊤) / S.mass (d.B i) := rfl

variable {U V : C}

local notation "W" => d.wire S i hpos

theorem rk_old_image (a : Mor U V) :
    rk ((W).map (d.incl.map a) ⊤) = rk (S.map a ⊤) := by
  have hc := S.ten.lcyl_map (d.B i) a ⊤
  rw [TensorPP.lcyl_top] at hc
  change rk (S.map (d.B i ◁ₐ a) ⊤) / _ = _
  rw [← hc, TensorPP.lcyl, rk_iso, S.rk_cyl, mul_div_cancel_right₀ _ hpos.ne']

theorem rk_old_ker (a : Mor U V) :
    rk ((W).pre (d.incl.map a) ⊥) = rk (S.pre a ⊥) := by
  have hc := S.ten.lcyl_pre (d.B i) a ⊥
  rw [TensorPP.lcyl_bot] at hc
  change rk (S.pre (d.B i ◁ₐ a) ⊥) / _ = _
  rw [← hc, TensorPP.lcyl, rk_iso, S.rk_cyl, mul_div_cancel_right₀ _ hpos.ne']

def link (L : d.D) (U : C) : IsoA (d.eval i L ⊗ₒ U) (d.eval i (L ⊗ₒ d.incl U)) :=
  d.compare i L (d.incl U)

theorem link_nat (L : d.D) (a : Mor U V) :
    d.eval i L ◁ₐ a ≫ₐ (d.link i L V).hom =
      (d.link i L U).hom ≫ₐ (d.eval i).map (L ◁ₐ d.incl.map a) := by
  have e : L ◁ₐ d.incl.map a = d.incl.map (d.base L ◁ₐ a) :=
    d.tmul_old _ a
  rw [e]
  exact tAssoc_nat₃ _ _ a

/-- For a cut `q` at right which is passive (given by `r` under left cylinder),
the rectangle with `p` at left computes a rectangle of S. -/
theorem passive_rect [S.Independent] (p : (W).pred L) (q : (W).pred (d.incl U)) (r : S.pred U)
    (h : d.see S i hpos ((W).ten.lcyl L q) =
      S.map (d.link i L U).hom (S.ten.lcyl (d.eval i L) r)) :
    rk ((W).ten.rect p q) = rk p * rk r := by
  have h' : d.see S i hpos ((W).ten.rect p q) =
      S.map (d.link i L U).hom (S.ten.rect (d.see S i hpos p) r) := by
    rw [TensorPP.rect, TensorPP.rect, S.toPP.map_hom_inf, ← h]
    rfl
  rw [rk_wire, h', rk_iso, S.rk_rect, rk_wire, div_mul_eq_mul_div]

theorem even_old_image [S.Independent] (p : (W).pred L) (a : Mor U V) :
    rk ((W).ten.rect p ((W).map (d.incl.map a) ⊤)) =
      rk p * rk ((W).map (d.incl.map a) ⊤) := by
  rw [rk_old_image]
  apply d.passive_rect S i hpos
  rw [TensorPP.lcyl_map, TensorPP.lcyl_top, TensorPP.lcyl_map, TensorPP.lcyl_top,
    S.toPP.map_hom_map _ _ (d.link_nat i L a), S.toPP.map_hom_top]
  rfl

theorem even_old_ker [S.Independent] (p : (W).pred L) (a : Mor U V) :
    rk ((W).ten.rect p ((W).pre (d.incl.map a) ⊥)) =
      rk p * rk ((W).pre (d.incl.map a) ⊥) := by
  rw [rk_old_ker]
  apply d.passive_rect S i hpos
  rw [TensorPP.lcyl_pre, TensorPP.lcyl_bot, TensorPP.lcyl_pre, TensorPP.lcyl_bot,
    S.toPP.map_hom_pre _ _ (d.link_nat i L a), S.toPP.map_bot]
  rfl

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Battery.Data
