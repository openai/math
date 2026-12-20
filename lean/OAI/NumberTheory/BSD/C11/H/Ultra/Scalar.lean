module

public import OAI.NumberTheory.BSD.C09.Relax.Defs
public import OAI.NumberTheory.BSD.Cat.Ultra.Limit
public import OAI.NumberTheory.BSD.C11.H.Ultra.Page
import OAI.NumberTheory.BSD.Cat.CutProd
import OAI.NumberTheory.BSD.Cat.Exact
import OAI.NumberTheory.BSD.C09.Chart.PiSheet

/-!
# Preservation of column validity along scalar relaxation

The scalar relaxation inequality is an upper bound on the degrees of
representatives. It's a lower bound too for suitable representatives
(recovery). We make a little additive upper/lower calculus in extended
degrees, including ⊥, to handle regularity of various derived cuts without
casework.

In particular a product degree formula is preserved along relaxation:
`RLim.Relax.prod_extd`. ≥ by recovering factors, ≤ by the splitting
inequality with projection and fiber. Degrees of graphs are bounded by the
source top by the same splitting inequality; so when they attain this
bound at stages they still do at limit (top is recovered).

`ColumnChart.Relax` is relaxation on all pages. Such limits are again
column charts.
-/

@[expose] public section
noncomputable section

open Filter
open scoped Topology

namespace OAI.NumberTheory.BSD.RLim

open HeckeWeil.AR

variable {I : Type*} {L : I → Type*} {M : Type*}
  [∀ i, RankLat (L i)] [RankLat M]
  {U : Ultrafilter I} {k : I → ℝ}
  {r : RLim U k L M} {D : ∀ i, Degree (L i)} {E : Degree M}
  (h : r.Relax D E)

namespace Bounds

def scale (c : ℝ) : WithBot ℝ → WithBot ℝ := WithBot.map (max c 0 * ·)

/-- Eventual strict upper bounds expressing limsup ≤ x, with scaling. -/
def Upper (U : Ultrafilter I) (k : I → ℝ) (f : I → WithBot ℝ) (x : WithBot ℝ) : Prop :=
  ∀ s : ℝ, x < ↑s → ∀ᶠ i in (U : Filter I), scale (k i) (f i) < ↑s

/-- Eventual lower bounds expressing liminf ≥ x, with scaling. -/
def Lower (U : Ultrafilter I) (k : I → ℝ) (f : I → WithBot ℝ) (x : WithBot ℝ) : Prop :=
  ∀ s : ℝ, ↑s < x → ∀ᶠ i in (U : Filter I), ↑s ≤ scale (k i) (f i)

lemma scale_add (c : ℝ) (x y) : scale c (x + y) = scale c x + scale c y := by
  cases x <;> cases y <;> simp only [scale, WithBot.bot_add, WithBot.add_bot,
    WithBot.map_bot, WithBot.map_coe, ← WithBot.coe_add, mul_add]

lemma scale_mono (c : ℝ) : Monotone (scale c) := by
  intro x y
  cases x <;> cases y <;> simp only [scale, WithBot.map_bot, WithBot.map_coe,
    WithBot.coe_le_coe, bot_le, le_bot_iff, WithBot.coe_ne_bot, imp_self]
  exact fun h => mul_le_mul_of_nonneg_left h (le_max_right ..)

variable {f g : I → WithBot ℝ} {x y : WithBot ℝ} {s : ℝ}

theorem Lower.le (a : Lower U k f x) (b : Upper U k g y)
    (h : ∀ᶠ i in (U : Filter I), f i ≤ g i) : x ≤ y := by
  by_contra! hy
  obtain ⟨s, hys, hsx⟩ := exists_between hy
  lift s to ℝ using hys.ne_bot
  obtain ⟨i,hfg,hf,hg⟩ := (h.and ((a s hsx).and (b s hys))).exists
  exact hg.not_ge (hf.trans (scale_mono _ hfg))

private lemma splitUpper (h : x + y < ↑s) : ∃ t : ℝ, x < ↑t ∧ y < ↑(s-t) := by
  cases y with
  | bot =>
    obtain ⟨t, ht⟩ := exists_gt x
    lift t to ℝ using ht.ne_bot
    exact ⟨t, ht, WithBot.bot_lt_coe _⟩
  | coe y =>
    have hx : x < ↑(s-y) := by
      cases x with
      | bot => exact WithBot.bot_lt_coe _
      | coe x =>
        rw [← WithBot.coe_add, WithBot.coe_lt_coe] at h
        exact WithBot.coe_lt_coe.mpr (lt_sub_iff_add_lt.mpr h)
    obtain ⟨t, hxt, ht⟩ := exists_between hx
    lift t to ℝ using hxt.ne_bot
    exact ⟨t, hxt, WithBot.coe_lt_coe.mpr
      (lt_sub_comm.mp (WithBot.coe_lt_coe.mp ht))⟩

private lemma splitLower (h : ↑s < x + y) : ∃ t : ℝ, ↑t < x ∧ ↑(s-t) < y := by
  obtain ⟨hx,hy⟩ := WithBot.add_ne_bot.mp h.ne_bot
  lift x to ℝ using hx
  lift y to ℝ using hy
  rw [← WithBot.coe_add, WithBot.coe_lt_coe] at h
  obtain ⟨t, ht, htx⟩ := exists_between (sub_lt_iff_lt_add.mpr h)
  exact ⟨t, WithBot.coe_lt_coe.mpr htx, WithBot.coe_lt_coe.mpr (sub_lt_comm.mp ht)⟩

theorem Upper.add (a : Upper U k f x) (b : Upper U k g y) :
    Upper U k (fun i => f i + g i) (x + y) := by
  intro s hs
  obtain ⟨t, hx, hy⟩ := splitUpper hs
  filter_upwards [a _ hx, b _ hy] with i hf hg
  rw [scale_add, ← add_sub_cancel t s, WithBot.coe_add]
  exact (add_le_add hf.le le_rfl).trans_lt (WithBot.add_lt_add_left hf.ne_bot hg)

theorem Lower.add (a : Lower U k f x) (b : Lower U k g y) :
    Lower U k (fun i => f i + g i) (x + y) := by
  intro s hs
  obtain ⟨t, hx, hy⟩ := splitLower hs
  filter_upwards [a _ hx, b _ hy] with i hf hg
  rw [scale_add, ← add_sub_cancel t s, WithBot.coe_add]
  exact add_le_add hf hg

lemma extd (D : Degree M) (x : M) {c : ℝ} (hc : 0 ≤ c) :
    ↑s ≤ scale c (D.extd x) ↔ D.reg x ∧ s ≤ c * D.d x := by
  by_cases hx : D.reg x
  · rw [D.extd_eq hx, scale, WithBot.map_coe, WithBot.coe_le_coe,
      max_eq_left hc, and_iff_right hx]
  · simp [D.extd_not hx, scale, hx]

end Bounds

open Bounds

lemma Rec.lower_extd {x : ∀ i, L i} (hx : r.Rec D E x) :
    Lower U k (fun i => (D i).extd (x i)) (E.extd (r.lim x)) := by
  rw [E.extd_eq hx.reg]
  intro s hs
  filter_upwards [r.nonneg, hx.pays s (WithBot.coe_lt_coe.mp hs)] with i hi hi'
  exact (Bounds.extd _ _ hi).mpr hi'

namespace Relax

include h

lemma lower_extd (y : M) :
    ∃ x, r.lim x = y ∧
      Lower U k (fun i => (D i).extd (x i)) (E.extd y) := by
  by_cases hy : E.reg y
  · obtain ⟨x, rfl, hx⟩ := h.recover hy
    exact ⟨x, rfl, hx.lower_extd⟩
  · rw [E.extd_not hy]
    exact ⟨_, r.lim_rep y, fun _ hs => (not_lt_bot hs).elim⟩

lemma upper_extd (x : ∀ i, L i) :
    Upper U k (fun i => (D i).extd (x i)) (E.extd (r.lim x)) := by
  intro s hs
  by_contra! bad
  refine hs.not_ge (h.upper fun t ht => ?_)
  filter_upwards [r.nonneg, bad] with i hi hi'
  exact (Bounds.extd _ _ hi).mp ((WithBot.coe_lt_coe.mpr ht).le.trans hi')

end Relax
end OAI.NumberTheory.BSD.RLim

namespace OAI.NumberTheory.BSD
open ShaFiniteness ShaFiniteness.Stage ShaFiniteness.Stage.Obj

/-! ## Upper estimate from additivity on product cuts -/

namespace Degree

section
variable {C : Stage} [C.Full] {X Y : C.Obj}
  {D : Degree X.Cut} {E : Degree Y.Cut} {F : Degree (X ×ₒ Y).Cut}
  (hp : ∀ a b, F.extd (Cut.prod a b) = D.extd a + E.extd b)
include hp

-- As in Chart.split_fst.
lemma extd_le_of_prod (c) :
    F.extd c ≤ D.extd ((fst ..).map c) + E.extd ((inr ..).comap c) := by
  have l : c ⊓ Cut.prod ⊥ ⊤ = Cut.prod ⊥ ((inr ..).comap c) := by
    ext ⟨a,b⟩
    by_cases ha : a = 0 <;> simp [ha]
  have r : c ⊔ Cut.prod ⊥ ⊤ = ((fst ..).map c).prod ⊤ := by
    rw [sup_comm, Cut.prod, Hom.comap_top, inf_top_eq, Cut.prod, Hom.comap_top,
      inf_top_eq, ← Hom.comap_sup_map, bot_sup_eq]
  have h := F.supermod_extd c (Cut.prod ⊥ ⊤)
  rw [l, r, hp, hp, hp, extd_bot, zero_add, zero_add, ← add_assoc] at h
  rw [add_comm]
  exact WithBot.le_of_add_le_add_right (by simp) h

lemma extd_graph_le_of_prod (f : X ⟶ₒ Y) : F.extd f.graph ≤ D.extd ⊤ := by
  rw [show f.graph = f.graphOn ⊤ by ext; simp]
  have h : (inr ..).comap (f.graphOn ⊤) = ⊥ := by ext; simp [eq_comm]
  simpa only [Hom.fst_map_graphOn, h, extd_bot, add_zero] using extd_le_of_prod hp (f.graphOn ⊤)

end

end Degree

/-! ## Products, graphs and isos along transport -/

variable {I : Type*} {C : I → Stage} {A : Stage}
  [∀ i, (C i).Full] [A.Full]
  {U : Ultrafilter I} {k : I → ℝ}
  {P : Transport C A} [P.Exact] {h : P.Ultra U k}
  {X Y : ∀ i, (C i).Obj} {x y : A.Obj}
  {l : P.Link X x} {m : P.Link Y y}

namespace RLim.Relax
open Bounds

variable {D : ∀ i, Degree (X i).Cut} {D' : Degree x.Cut}
  {E : ∀ i, Degree (Y i).Cut} {E' : Degree y.Cut}
  (hD : (l.rLim h).Relax D D') (hE : (m.rLim h).Relax E E')
include hD

lemma lower_rel (a : x.Cut) :
    ∃ b, l.relCut b a ∧ Lower U k (fun i => (D i).extd (b i)) (D'.extd a) :=
  hD.lower_extd a

lemma upper_rel {a : x.Cut} {b} (hr : l.relCut b a) :
    Upper U k (fun i => (D i).extd (b i)) (D'.extd a) := by
  rw [← hr.eq]
  exact hD.upper_extd b

lemma pull {f : ∀ i, Y i ≅ₒ X i} {g : y ≅ₒ x}
    (hr : m.relIso l f g) :
    (m.rLim h).Relax (fun i => (D i).pull (f i)) (D'.pull g) := by
  have recAux (a : ∀ i, (Y i).Cut) (b : y.Cut)
      (ha : Degree.Recovers U k D D' (fun i => (f i).cut (a i)) (g.cut b)) :
      Degree.Recovers U k (fun i => (D i).pull (f i)) (D'.pull g) a b :=
    ⟨ha.eventually_reg, ha.reg, ha.tendsto⟩
  refine ⟨hD.closed.pull g, ?_, ?_, ?_⟩
  · apply recAux
    simpa [Rec, lim_top] using hD.rec_top
  · intro a t ha
    have hrel : (l.rLim h).lim (fun i => (f i).cut (a i)) =
        g.cut ((m.rLim h).lim a) := by
      simp only [Iso.cut_eq_map]
      exact hr.hom.map (m.rel_cut a)
    rw [Degree.extd_pull, ← hrel]
    exact hD.upper ha
  · intro b hb
    rw [Degree.reg_pull] at hb
    obtain ⟨a, ha, he⟩ := hD.recover hb
    have hrel : (m.rLim h).lim (fun i => (f i).symm.cut (a i)) =
        g.symm.cut (g.cut b) := by
      simp only [Iso.cut_eq_map]
      exact hr.symm.hom.map (show l.relCut a (g.cut b) from ha)
    rw [Iso.symm_cut_cut] at hrel
    refine ⟨_, hrel, recAux _ _ ?_⟩
    simpa only [Iso.cut_symm_cut, hrel, Rec, ha] using he

include hE

private lemma iso_le {f : ∀ i, X i ≅ₒ Y i} {g : x ≅ₒ y}
    (hr : l.relIso m f g)
    (he : ∀ᶠ i in (U : Filter I), ∀ a, (E i).extd ((f i).cut a) = (D i).extd a)
    (a : x.Cut) :
    D'.extd a ≤ E'.extd (g.cut a) := by
  obtain ⟨b, hb, hd⟩ := hD.lower_rel a
  rw [Iso.cut_eq_map]
  exact hd.le (hE.upper_rel (hr.hom.map hb)) (he.mono fun i hi =>
    by rw [← Iso.cut_eq_map, hi])

lemma iso_extd {f : ∀ i, X i ≅ₒ Y i} {g : x ≅ₒ y}
    (hr : l.relIso m f g)
    (he : ∀ᶠ i in (U : Filter I), ∀ a, (E i).extd ((f i).cut a) = (D i).extd a)
    (a : x.Cut) :
    E'.extd (g.cut a) = D'.extd a := by
  refine le_antisymm ?_ (iso_le hD hE hr he _)
  have hb : ∀ᶠ i in (U : Filter I), ∀ b, (D i).extd ((f i).symm.cut b) = (E i).extd b :=
    he.mono fun i hi b => by rw [← hi, Iso.cut_symm_cut]
  simpa using iso_le hE hD hr.symm hb (g.cut a)

section
variable {F : ∀ i, Degree ((X i) ×ₒ (Y i)).Cut} {F' : Degree (x ×ₒ y).Cut}
  (hF : ((l.prod m).rLim h).Relax F F')
  (hp : ∀ᶠ i in (U : Filter I), ∀ a b, (F i).extd (Cut.prod a b) = (D i).extd a + (E i).extd b)
include hF hp

lemma prod_extd (u : x.Cut) (v : y.Cut) :
    F'.extd (u.prod v) = D'.extd u + E'.extd v := by
  apply le_antisymm
  · obtain ⟨c, hc, hf⟩ := hF.lower_rel (u.prod v)
    have hd := hD.upper_rel ((l.rel_fst m).map hc)
    have he := hE.upper_rel ((l.rel_inr m).comap hc)
    rw [fst_map_prod] at hd
    rw [Cut.inr_comap_prod] at he
    exact hf.le (hd.add he) (hp.mono fun i hi => Degree.extd_le_of_prod hi _)
  · obtain ⟨a, ha, hd⟩ := hD.lower_rel u
    obtain ⟨b, hb, he⟩ := hE.lower_rel v
    exact (hd.add he).le (hF.upper_rel (ha.prod hb)) (hp.mono fun i hi => (hi _ _).ge)

lemma graph_extd {f : ∀ i, X i ⟶ₒ Y i} {g : x ⟶ₒ y}
    (hr : l.relHom m f g)
    (he : ∀ᶠ i in (U : Filter I), (F i).extd (f i).graph = (D i).extd ⊤) :
    F'.extd g.graph = D'.extd ⊤ := by
  refine le_antisymm (Degree.extd_graph_le_of_prod (hD.prod_extd hE hF hp) _) ?_
  have htop := hD.rec_top.lower_extd
  rw [lim_top] at htop
  exact htop.le (hF.upper_rel hr.graph) (he.mono fun i hi => hi.ge)

end

lemma prod_extd_iso
    {Z : ∀ i, (C i).Obj} {z : A.Obj} {j : P.Link Z z}
    {F : ∀ i, Degree (Z i).Cut} {F' : Degree z.Cut}
    {f : ∀ i, Z i ≅ₒ X i ×ₒ Y i} {g : z ≅ₒ x ×ₒ y}
    (hF : (j.rLim h).Relax F F')
    (hr : j.relIso (l.prod m) f g)
    (hp : ∀ᶠ i in (U : Filter I), ∀ a b,
      (F i).extd ((f i).symm.cut (Cut.prod a b)) = (D i).extd a + (E i).extd b)
    (u : x.Cut) (v : y.Cut) :
    F'.extd (g.symm.cut (u.prod v)) = D'.extd u + E'.extd v :=
  hD.prod_extd hE (hF.pull hr.symm) hp u v

end RLim.Relax

/-! ## Scalar column relaxation -/

namespace ColumnChart

/-- Relaxation of a column chart. The output is an assignment of degrees;
we will conclude it is a column chart. -/
def Relax (l : P.Link X x) (h : P.Ultra U k)
    (D : ∀ i, ColumnChart (X i)) (d : ∀ s : Sheet x, Degree s.obj.Cut) : Prop :=
  ∀ p : Page X x, ((l.page p).rLim h).Relax (fun i => (D i).d (p.hi i)) (d p.lo)

namespace Relax

variable {D : ∀ i, ColumnChart (X i)}

section
variable {d : ∀ s : Sheet x, Degree s.obj.Cut} (hd : Relax l h D d)
include hd

lemma pair (p q : Page X x) :
    (((l.page p).prod (l.page q)).rLim h).Relax
      (fun i => (D i).d ((p.hi i).pair (q.hi i))) (d (p.lo.pair q.lo)) := by
  have g := hd (p.pair q)
  rw [l.page_pair] at g
  exact g

lemma valid : IsColumnChart d where
  add s t :=
    let p := s.page X
    let q := t.page X
    (hd p).prod_extd (hd q) (hd.pair p q)
      (.of_forall fun i => (D i).valid.add (p.hi i) (q.hi i))
  diag s :=
    let p := s.page X
    (hd p).graph_extd (hd p) (hd.pair p p)
      (.of_forall fun i => (D i).valid.add (p.hi i) (p.hi i))
      (l.page p).rel_id
      (.of_forall fun i => (D i).valid.diag (p.hi i))
  perm s t e :=
    let p := s.page X
    let q := t.page X
    (hd p).iso_extd (hd q) (l.rel_page_perm p q e)
      (.of_forall fun i => (D i).valid.perm (p.hi i) (q.hi i) e)

end

variable {D' : ColumnChart x}
variable (hd : Relax l h D D'.d)
include hd

lemma base :
    (l.rLim h).Relax (fun i => (D i).base) D'.base := by
  have w := hd (.one X x)
  rw [l.page_one] at w
  exact w

lemma closed : D'.Closed :=
  fun s => (hd (s.page X)).closed

lemma integral {f : ∀ i, X i ⟶ₒ X i} {g : x ⟶ₒ x}
    (hr : l.relHom l f g) (hf : ∀ i, (D i).Integral (f i)) :
    D'.Integral g := by
  rw [integral_iff]
  have hh := hd.pair (.one X x) (.one X x)
  rw [l.page_one] at hh
  exact hd.base.graph_extd hd.base hh
    (.of_forall fun i => (D i).valid.add (.one _) (.one _))
    hr (.of_forall fun i => ((D i).integral_iff (f i)).mp (hf i))

lemma follows {E : ∀ i, ColumnChart (Y i)} {E' : ColumnChart y}
    (he : Relax m h E E'.d)
    {f : ∀ i, X i ≅ₒ Y i} {g : x ≅ₒ y}
    (hr : l.relIso m f g) (hf : ∀ i, (D i).Follows (E i) (f i)) :
    D'.Follows E' g := by
  intro s
  let p := s.page X
  have hr' := he (p.along f g)
  rw [hr.page_along] at hr'
  have hz : (fun i => (E i).d ((p.along f g).hi i)) =
      (fun i => (D i).d (p.hi i)) :=
    funext fun i => hf i (p.hi i)
  rw [hz] at hr'
  exact hr'.unique (hd p)

end Relax
end ColumnChart
end OAI.NumberTheory.BSD
