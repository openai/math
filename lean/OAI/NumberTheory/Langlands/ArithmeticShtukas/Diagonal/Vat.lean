module

public import OAI.NumberTheory.Langlands.WireSys.FlagSpec
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Diagonal.Plate
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Diagonal.Skyline
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Diagonal.Quiet
public import OAI.NumberTheory.Langlands.Wires.DivDown

/-!
# Plate development bath: passive specialization in the active port of a sky
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Diagonal

open scoped Ac _root_.Topology
open Filter

open Stage

variable [Serre.Available.{0}] [Brew] [Wires.ExtensionKit.{0,0}]
  {K : Ac.{0}} [Tensor K] {S : Store.{0}} {G H : Stock K S}
  {B : ChartBook S} {σ : SpoolData K}
  (M : PackOn B K) (s : Stage σ S)
  (P Q : WireSys K) (O : Orchestra σ G H)
  {d t : ℝ}

/-- Setup for developing plates across widths. -/
structure Vat where
  g : Console M P G
  h : Console M Q H
  res : P.Spec Q
  inc : Q.Emb P
  laws : O.Laws (g.tie h res inc)
  tie : (g.tie h res inc).Laws
  p : s.Score O.motif
  k : Sky s G H
  covered : p.Covered (g.tie h res inc) k
  sings : O.Sings k.w p.base

namespace Vat

abbrev port (ht : 0 < t) : WireSys K := ((s.D.R.port ht).pull s.root).sys

variable {M s P Q O} (v : Vat M s P Q O)
    {X Y : K}

abbrev ζ := v.g.tie v.h v.res v.inc

def shade (ht : 0 < t) : P.Spec (port s ht) :=
  (v.k.w.sp ht).comp v.g.amp.base.spec

def lit (ht : 0 < t) : Q.Emb (port s ht) :=
  (v.k.w.hor ht).comp v.h.amp.base

def residue : P.Spec P := v.inc.spec.comp v.res

def drop (t : ℝ) (p : P.pred X) := v.k.w.cut t (v.g.amp.base p)

theorem res_base (p : P.pred X) :
    v.ζ.res.sb (v.g.amp.base p) = v.h.amp.base (v.res.sp p) :=
  WireSys.Amplifier.liftSpec_base (h := v.g.full) ..

theorem inc_base (p : Q.pred X) :
    v.ζ.inc.sb (v.h.amp.base p) = v.g.amp.base (v.inc p) :=
  WireSys.Amplifier.liftEmb_base (h := v.h.full) ..

theorem clear {p : P.pred X} {q} (h : v.g.amp.base p = v.ζ.inc.sb q) :
    p = v.inc (v.res.sp p) := by
  apply v.g.amp.base.injective
  rw [← v.inc_base, ← v.res_base,h,v.tie.res_inc]

theorem drop_eq (ht : 0 < t) (p : P.pred X) :
    v.drop t p = (v.shade ht).sp p :=
  v.k.w.cut_eq ht _

theorem drop_inc (ht : 0 < t) (p : Q.pred X) :
    v.drop t (v.inc p) = v.lit ht p := by
  unfold drop
  rw [← v.inc_base]
  exact (v.covered.laws.weather.horizontal ht _).symm

theorem shade_inc (ht : 0 < t) (p : Q.pred X) :
    (v.shade ht).sp (v.inc p) = v.lit ht p :=
  (v.drop_eq ht _).symm.trans (v.drop_inc ht p)


theorem quiet (t) (p : P.pred X) : s.D.R.SupportsSb ⊥ (v.drop t p) :=
  v.covered.laws.support ⊥ t (Key.quiet_base v.g p)

theorem down (h : d ≤ t) (p : P.pred X) :
    (s.D.W.down h (s.root X)).push (v.drop t p) = v.drop d p :=
  v.covered.laws.weather.down h _

def err (p : P.pred X) (d : ℝ) := dist (v.drop d (v.residue.sp p)) (v.drop d p)

theorem err_short (p : P.pred X) : Tendsto (fun d => v.err p d / d) (𝓝[>] 0) (𝓝 0) := by
  apply (v.covered.laws.weather.short (v.g.amp.base p)).congr
  intro d
  unfold err drop
  rw [v.res_base,v.inc_base, dist_comm]
  rfl

-- Width comparison from an endpoint size and a shadow error.
omit [Serre.Available] [Brew] [Wires.ExtensionKit] in
private theorem dominate {X : s.D.N} (ht : 0 < t) (a b : ∀ d, Sb (s.D.W.eval d X))
    (ha : ∀ {d} (h : d ≤ t), (s.D.W.down h X).push (a t) = a d)
    (r : ℝ) (hb : ∀ {d}, 0 < d → (len s.D.C).sb (b d) / d = r)
    (e : ℝ → ℝ) (he : ∀ d, dist (b d) (a d) ≤ e d)
    (heu : Tendsto (fun d => e d / d) (𝓝[>] 0) (𝓝 0)) :
    r ≤ (len s.D.C).sb (a t) / t := by
  rw [← sub_zero r]
  apply le_of_tendsto (tendsto_const_nhds.sub heu)
  filter_upwards [self_mem_nhdsWithin, (eventually_lt_nhds ht).filter_mono nhdsWithin_le_nhds]
    with d hd h
  have hm := s.D.W.sb_div_down_le (a t) hd h.le
  rw [ha] at hm
  refine le_trans ?_ hm
  rw [← hb hd, sub_le_comm, ← sub_div]
  apply div_le_div_of_nonneg_right _ (le_of_lt hd)
  exact le_trans (le_trans (le_abs_self _) (abs_rk_sub_le_rdist (b d) (a d))) (he d)

theorem map_dom (ht : 0 < t) (f : Mor X Y) (p : P.pred X) :
    rk (Q.map f (v.res.sp p)) ≤ rk ((port s ht).map f ((v.shade ht).sp p)) := by
  let u d := (s.D.W.eval d).map (s.root.map f)
  rw [← v.drop_eq ht]
  refine dominate ht (fun d => (u d).push (v.drop d p))
    (fun d => (u d).push (v.drop d (v.inc (v.res.sp p)))) ?_ _ ?_
      (v.err p) (fun d => (u d).dist_push_le ..) (v.err_short p)
  · intro d h
    unfold u
    rw [← Mor.seq_push,s.D.W.down_nat, Mor.seq_push,v.down]
  · intro d hd
    rw [v.drop_inc hd]
    have hm := (v.lit hd).rk_app (Q.map f (v.res.sp p))
    rw [(v.lit hd).app_map] at hm
    exact hm

theorem sup_dom (ht : 0 < t) (p q : P.pred X) :
    rk (v.res.sp p ⊔ v.res.sp q) ≤ rk ((v.shade ht).sp p ⊔ (v.shade ht).sp q) := by
  -- use division on shadow errors
  have h := dominate ht (fun d => v.drop d p ⊔ v.drop d q)
    (fun d => v.drop d (v.inc (v.res.sp p)) ⊔ v.drop d (v.inc (v.res.sp q)))
  rw [← v.drop_eq ht, ← v.drop_eq ht]
  refine h ?_ _ ?_ (fun d => v.err p d + v.err q d) ?_ ?_
  · intro d hd
    rw [Mor.push_sup,v.down,v.down]
  · intro d hd
    rw [v.drop_inc hd,v.drop_inc hd, ← (v.lit hd).app_sup]
    exact (v.lit hd).rk_app _
  · intro d
    exact le_trans (le_add_of_nonneg_right (rdist_nonneg ..))
      (rdist_sup_add_rdist_inf ..)
  · simpa only [add_zero,add_div] using (v.err_short p).add (v.err_short q)

theorem cyl_sup [P.Independent] [Q.Independent] (ht : 0 < t)
    (p : P.pred X) (q : P.pred Y) :
    (v.shade ht).sp (P.ten.cyl Y p ⊔ P.ten.lcyl X q) =
      (v.shade ht).sp (P.ten.cyl Y p) ⊔ (v.shade ht).sp (P.ten.lcyl X q) := by
  symm
  apply eq_of_le_of_rk_ge ((v.shade ht).le_sp_sup ..)
  rw [(v.shade ht).rk_sp]
  refine le_trans ?_ (v.sup_dom ht _ _)
  let a := P.ten.cyl Y p
  let b := P.ten.lcyl X q
  have e : v.res.sp (a ⊓ b) = v.res.sp a ⊓ v.res.sp b := by
    simpa only [a,b,TensorPP.rect,v.res.sp_cyl,v.res.sp_lcyl] using v.res.sp_rect p q
  have s := rk_sup_add_rk_inf (v.res.sp a) (v.res.sp b)
  rw [← e,v.res.rk_sp,v.res.rk_sp,v.res.rk_sp] at s
  exact (add_right_cancel ((rk_sup_add_rk_inf a b).trans s.symm)).le

omit [Serre.Available] [Brew] in
theorem port_cyl (ht : 0 < t) (p : (port s ht).pred X) (Y) :
    (port s ht).ten.cyl Y p = s.D.R.cyl (s.root Y) p := by
  change ((s.D.R.port ht).ten.pull s.root).cyl Y p = _
  rw [TensorPP.pull_cyl]
  change ((s.D.W.eval t).map (aid _)).push _ = _
  rw [AF.map_aid, Mor.aid_push]
  rfl

omit [Serre.Available] [Brew] in
theorem port_lcyl (ht : 0 < t) (p : (port s ht).pred X) (Y) :
    (port s ht).ten.lcyl Y p = (s.D.R.port ht).ten.lcyl (s.root Y) p := by
  change ((s.D.R.port ht).ten.pull s.root).lcyl Y p = _
  rw [TensorPP.pull_lcyl]
  change ((s.D.W.eval t).map (aid _)).push _ = _
  rw [AF.map_aid, Mor.aid_push]

omit [Serre.Available] [Brew] in
theorem port_rank (ht : 0 < t) (p : (port s ht).pred X) :
    rk p = (len s.D.C).sb p / t := rfl

omit [Serre.Available] [Brew] in
theorem port_size (ht : 0 < t) (p : (port s ht).pred X) :
    (len s.D.C).sb p = t * rk p := by rw [port_rank,mul_div_cancel₀ _ ht.ne']

end Vat

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Diagonal
