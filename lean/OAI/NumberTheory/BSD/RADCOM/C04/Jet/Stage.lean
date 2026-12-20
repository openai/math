module
public import OAI.NumberTheory.BSD.RADCOM.C04.Jet.Expense
public import OAI.NumberTheory.BSD.RADCOM.C04.Jet.Costs

/-!
# Stage and motifs for the unary pricing argument
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Jet

open First OAI.NumberTheory.HeckeWeil.AR C04.FA Tape Set Filter Topology
open scoped ENNReal

namespace Bargain

variable {E : Curve} {k : ℕ} {C D a w : ℝ} {c : C04.FA.Color E k}

structure Stage {E : Curve} {k : ℕ} (C D a : ℝ) (_ : C04.FA.Color E k) (w : ℝ) where
  Ω : Type
  U : Ultrafilter Ω
  T : Ω → First
  ι : Type
  [fin : Fintype ι]
  [dec : DecidableEq ι]
  p : ∀ n, Page (T n) E ι
  i : ι
  ρ : ℝ
  setup : Setup U p i C ρ a
  X : World U T (fun n => (p n).dim) w
  ceil : Ceiling E C D

attribute [instance] Stage.fin Stage.dec

abbrev Label (E : Curve) (k : ℕ) := ↥(fieldLabels E k)

/-- Unary motif: box, vertical stencil and test for thickness/axis age. -/
structure Motif (E : Curve) (k : ℕ) where
  B : Box
  P : Label E k
  test : ℝ → ℝ → Prop
  down {u v y} : v ≤ u → test u y → test v y

def bare (B : Box) : Motif E k := ⟨B, 0, fun _ _ => True, fun _ _ => trivial⟩

namespace Motif

variable {ι : Type} (M : Motif E k)

def film (i : ι) : Event ι := {x | M.test x.1 (x.2 i)}

lemma desc (i : ι) : Page.Desc (M.film i) := fun _ _ _ => M.down

lemma reads (i : ι) : ReadsOnly (M.film i) ↑({i} : Finset ι) := by
  intro u y z h
  exact show M.test u (y i) → M.test u (z i) by rw [h (show i ∈ _ by simp)]; exact id


variable {T : First} [Fintype ι] [DecidableEq ι]

def cut (p : Page T E ι) (i : ι) (c : C04.FA.Color E k) (v : ℝ) : p.L v :=
  p.event v M.B (colorsOver T c) (fun _ _ => M.P) (M.film i)

end Motif

lemma rational {T : First} (h : E.packetField k ≤ T.K) (P : Label E k) :
    (P : E.Point KB) ∈ E.rational T.K :=
  E.rational_mono h P.2

lemma named {T : First} {ι : Type} (h : E.packetField k ≤ T.K) (P : Label E k) :
    Named T (fun _ (_ : ι) => (P : E.Point KB)) :=
  fun _ _ => rational h P

namespace Stage

variable (G : Stage C D a c w)

abbrev arena := G.X.arena G.ρ

def cut (v : ℝ) (M : Motif E k) (n : G.Ω) : (G.p n).L v :=
  M.cut (G.p n) G.i c v

def run (M : Motif E k) : G.X.L := G.X.cone.lim (G.cut w M)

def bill (v : ℝ) (M : Motif E k) : ℝ≥0∞ := fee G.U G.T (G.cut v M)

def amt (v : ℝ) (M : Motif E k) : ℝ := (G.bill v M).toReal

def scale : ℝ := G.arena.portion E k

lemma cost_run (M) : G.X.cost (G.run M) = G.bill w M := G.X.cost_lim _

lemma rho_nonneg : 0 ≤ G.ρ := by
  obtain ⟨n,hn⟩ := G.setup.rho.exists
  exact hn ▸ (G.p n).rho_nonneg

lemma scale_nonneg : 0 ≤ G.scale :=
  div_nonneg G.rho_nonneg (Nat.cast_nonneg _)

lemma scale_le : G.scale ≤ G.ρ :=
  div_le_self G.rho_nonneg (by exact_mod_cast Fintype.card_pos)

include G in
lemma pos : 0 < a := by
  obtain ⟨n,hn,h⟩ := (G.setup.page.and G.setup.span).exists
  exact h ▸ hn.pos G.i

structure Here (n : G.Ω) : Prop where
  page : (G.p n).Valid
  sub : E.packetField k ≤ (G.T n).K
  span : (G.p n).span G.i = a
  scale : (G.p n).scale (colorsOver _ c) = G.scale
  price : (G.T n).Price C

lemma base : ∀ᶠ n in G.U, (G.T n).Valid ∧ G.Here n := by
  filter_upwards [G.setup.valid, G.setup.page, G.setup.sub k, G.setup.span, G.setup.rho,
    G.setup.price] with n t p s ha hr hc
  refine ⟨t,p,s,ha,?_,hc⟩
  rw [(G.p n).scale_colorsOver s, hr, scale, Arena.portion, Fintype.card_eq_nat_card,
    IsGalois.card_aut_eq_finrank]
  rfl

lemma run_len {M} {f : ℝ} (hf : ∀ᶠ n in G.U, len (G.cut w M n) = f) :
    len (G.run M) = f :=
  tendsto_nhds_unique (G.X.cone.tendsto_len' _) (tendsto_const_nhds.congr' (hf.mono fun _ => Eq.symm))


variable {M : Motif E k} {v : ℝ} {B : Box}

lemma cut_bare (n) [(G.T n).Valid] (hv : B.mass ≤ v) :
    G.cut v (bare B) n = (G.p n).packet v B (colorsOver _ c) :=
  (G.p n).event_univ' hv _ _

lemma len_bare (hw : B.mass ≤ w) : len (G.run (bare B)) = G.scale * B.mass := by
  apply G.run_len
  filter_upwards [G.base] with n ⟨_,h⟩
  rw [G.cut_bare n hw, (G.p n).packet_len hw, h.scale]

variable [JetRowThm]

lemma tendsto_len (hw : M.B.mass ≤ w) (hv : M.B.mass ≤ v) :
    Tendsto (fun n => len (G.cut v M n)) G.U (𝓝 (len (G.run M))) := by
  refine (G.X.cone.tendsto_len' _).congr' ?_
  filter_upwards [G.base] with n ⟨_,h⟩
  unfold cut Motif.cut
  let hp := fun _ : G.ι => rational h.sub M.P
  rw [h.page.len_desc hw _ hp (M.desc _), h.page.len_desc hv _ hp (M.desc _)]

lemma inside (M) (hw : M.B.mass ≤ w) : G.run M ≤ G.run (bare M.B) := by
  apply G.X.cone.mono
  filter_upwards [G.base] with n ⟨_,h⟩
  rw [G.cut_bare n hw]
  exact h.page.event_inside hw _ (named h.sub M.P) (M.desc _)


lemma len_cap (M) (hw : M.B.mass ≤ w) : len (G.run M) ≤ G.scale * M.B.mass :=
  (len_mono (G.inside _ hw)).trans_eq (G.len_bare hw)

end Stage

def std (D a : ℝ) (B : Box) (P : Label E k) (v : ℝ) :=
  boxRate D k B v + B.avgNu * Jet.rate E a P a

lemma std_nonneg (hc : Ceiling E C D) (ha : 0 ≤ a)
    (B) (P : Label E k) {v} (hv : 0 ≤ v) :
    0 ≤ std D a B P v :=
  add_nonneg (boxRate_nonneg hc.pos.le _ _ hv)
    (mul_nonneg B.avgNu_pos.le (rate_nonneg _ ha le_rfl))

namespace Stage

variable [JetRowThm] (G : Stage C D a c w) {v : ℝ}

lemma bill_std (M) (hw : M.B.mass ≤ w) (hv : M.B.mass ≤ v) :
    G.bill v M ≤ ENNReal.ofReal (len (G.run M) * std D a M.B M.P v) := by
  apply fee_le_of_tendsto (ENNReal.tendsto_ofReal ((G.tendsto_len hw hv).mul_const _))
  filter_upwards [G.base] with n ⟨_,h⟩
  simpa only [cut, Motif.cut, std, Finset.sum_singleton, h.span] using
    h.page.expense_full G.ceil h.price h.sub c hv (fun _ => rational h.sub M.P)
      (M.desc _) (M.reads G.i)


lemma bill_finite (M) (hw : M.B.mass ≤ w) (hv : M.B.mass ≤ v) : G.bill v M ≠ ⊤ :=
  ne_top_of_le_ne_top ENNReal.ofReal_ne_top (G.bill_std M hw hv)

lemma std_bound (M) (hw : M.B.mass ≤ w) (hv : M.B.mass ≤ v) :
    G.amt v M ≤ len (G.run M) * std D a M.B M.P v :=
  ENNReal.toReal_le_of_le_ofReal
    (mul_nonneg (len_nonneg _) (std_nonneg G.ceil G.pos.le _ _ (M.B.mass_nonneg.trans hv)))
    (G.bill_std M hw hv)

lemma bare_bound (B : Box) (hw : B.mass ≤ w) :
    G.amt w (bare B) ≤ len (G.run (bare B)) * boxRate D k B w := by
  have h0 := boxRate_nonneg G.ceil.pos.le k B (B.mass_nonneg.trans hw)
  apply ENNReal.toReal_le_of_le_ofReal (mul_nonneg (len_nonneg _) h0)
  apply fee_le_of_tendsto (ENNReal.tendsto_ofReal
    ((G.tendsto_len (M := bare B) hw hw).mul_const _))
  filter_upwards [G.base] with n ⟨_,h⟩
  let M : Motif E k := bare B
  have := h.page.expense_full G.ceil h.price h.sub c hw (fun _ => rational h.sub M.P)
    (M.desc G.i) (I := ∅) (fun _ _ _ _ _ => trivial)
  simp only [Finset.sum_empty, mul_zero, add_zero] at this
  exact this

end Stage
end Bargain

end OAI.NumberTheory.BSD.RADCOM.Jet
