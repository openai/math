module
public import OAI.NumberTheory.BSD.C09.Relax.Defs
public import OAI.NumberTheory.BSD.C05.Energy.PD
public import OAI.NumberTheory.BSD.C05.Energy.Limit.Select
public import OAI.NumberTheory.BSD.C05.Energy.Limit.Fee
public import OAI.NumberTheory.BSD.Prob.Energy.Defs

@[expose] public noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.BSD.Paints

open HeckeWeil.AR Filter Topology

namespace MatrixDegree

variable {P : Paint} {ι : Type*} {U : Ultrafilter ι}
    {L : ι → Type*} {K : Type*} [∀ i, RankLat (L i)] [RankLat K]
    (R : RLim U 1 L K) (D : ∀ i, MatrixDegree P (L i)) (E : MatrixDegree P K)

/-- Exact recovery of a regular cut. -/
structure Rec (a : ∀ i, L i) (x : K) : Prop where
  lim : R.lim a = x
  reg : E.reg x
  eventually_reg : ∀ᶠ i in (U : Filter ι), (D i).reg (a i)
  d : Tendsto (fun i => (D i).d (a i)) U (𝓝 (E.d x))

lemma rec_bot : Rec R D E ⊥ ⊥ :=
  ⟨R.lim_bot, E.reg_bot, .of_forall fun i => (D i).reg_bot, by simp⟩

structure RankLimit : Prop where
  closed : E.Closed
  rusc : E.RUSC
  bdd : ∃ C : P.Swatch, ∀ᶠ i in (U : Filter ι), ∀ x, (D i).reg x → (D i).d x ≤ C
  reg_of_tendsto {a : ∀ i, L i} {t}
      (ha : ∀ᶠ i in (U : Filter ι), (D i).reg (a i))
      (ht : Tendsto (fun i => (D i).d (a i)) U (𝓝 t)) : E.reg (R.lim a)
  cap {a : ∀ i, L i} (ha : ∀ᶠ i in (U : Filter ι), (D i).reg (a i))
      (hr : E.reg (R.lim a)) : Paint.Cap (fun i => (D i).d (a i)) U (E.d (R.lim a))
  recover {x} : E.reg x → ∃ a, Rec R D E a x
  rec_top : Rec R D E ⊤ ⊤

section
variable {R D E} {a b : ∀ i, L i} {x y : K} {T : ι → P.Swatch} {X : P.Swatch}

namespace Rec
variable (h : Rec R D E a x)
include h

lemma congr (he : ∀ᶠ i in (U : Filter ι), a i = b i) :
    Rec R D E b x where
  lim := (R.lim_congr he).symm.trans h.lim
  reg := h.reg
  eventually_reg := (he.and h.eventually_reg).mono fun _ ⟨e,r⟩ => e ▸ r
  d := h.d.congr' (he.mono fun _ => congrArg _)

lemma len : Tendsto (fun i => len (a i)) U (𝓝 (len x)) := by
  simpa [h.lim] using R.tendsto_len a

lemma le (g : Rec R D E b y) (hab : ∀ᶠ i in (U : Filter ι), a i ≤ b i) :
    x ≤ y :=
  h.lim ▸ g.lim ▸ R.lim_mono hab

lemma d_view (hT : Tendsto T U (𝓝 X)) (hp : ∀ᶠ i in (U : Filter ι), 0 ≤ T i) :
    Tendsto (fun i => ((D i).view (T i)).d (a i)) U (𝓝 ((E.view X).d x)) := by
  rw [E.d_view (P.isClosed_nonneg.mem_of_tendsto hT hp)]
  exact (P.tendsto_dot hT h.d).congr' (hp.mono fun i hi => ((D i).d_view hi _).symm)

lemma view_moving (hT : Tendsto T U (𝓝 X)) (hp : ∀ᶠ i in (U : Filter ι), 0 ≤ T i) :
    R.Rec (fun i => (D i).view (T i)) (E.view X) a := by
  unfold RLim.Rec
  rw [h.lim]
  exact ⟨h.eventually_reg, h.reg, by simpa using h.d_view hT hp⟩

lemma view (hx : 0 ≤ X) : R.Rec (fun i => (D i).view X) (E.view X) a :=
  h.view_moving tendsto_const_nhds (.of_forall fun _ => hx)

end Rec

namespace RankLimit

variable (h : RankLimit R D E)
include h

lemma limit {t : P.Swatch}
    (ha : ∀ᶠ i in (U : Filter ι), (D i).reg (a i))
    (ht : Tendsto (fun i => (D i).d (a i)) U (𝓝 t)) :
    E.reg (R.lim a) ∧ t ≤ E.d (R.lim a) :=
  ⟨h.reg_of_tendsto ha ht, (h.cap ha (h.reg_of_tendsto ha ht)).limit_le ht
    (.of_forall fun _ => le_rfl)⟩

lemma of_rec {F : MatrixDegree P K} (ha : Rec R D F a x) : E.reg x ∧ F.d x ≤ E.d x :=
  by simpa only [ha.lim] using h.limit ha.eventually_reg ha.d

lemma unique {F : MatrixDegree P K} (g : RankLimit R D F) : E = F := by
  have p x hx := g.of_rec (h.recover (x := x) hx).choose_spec
  have q x hx := h.of_rec (g.recover (x := x) hx).choose_spec
  exact E.ext F (fun _ => ⟨fun hx => (p _ hx).1, fun hx => (q _ hx).1⟩)
    (fun _ hx => (p _ hx).2.antisymm (q _ (p _ hx).1).2)

lemma recover_all (hx : E.reg x) : ∃ a, Rec R D E a x ∧ ∀ i, (D i).reg (a i) := by
  classical
  obtain ⟨a, ha⟩ := h.recover hx
  refine ⟨fun i => if (D i).reg (a i) then a i else ⊥,
    ha.congr (ha.eventually_reg.mono fun _ hr => (ite_eq_left hr).symm), fun i => ?_⟩
  dsimp only
  split
  · assumption
  · exact (D i).reg_bot

lemma sort (ha : Rec R D E a x) (hb : Rec R D E b y) (hxy : x ≤ y) :
    Rec R D E (a ⊓ b) x ∧ Rec R D E (a ⊔ b) y := by
  have ev := ha.eventually_reg.and hb.eventually_reg
  have ilo : R.lim (a ⊓ b) = x :=
    (R.lim_inf a b).trans (by rw [ha.lim, hb.lim, inf_eq_left.mpr hxy])
  have ihi : R.lim (a ⊔ b) = y :=
    (R.lim_sup a b).trans (by rw [ha.lim, hb.lim, sup_eq_right.mpr hxy])
  have elo := ev.mono fun i h => (D i).reg_inf h.1 h.2
  have ehi := ev.mono fun i h => (D i).reg_sup h.1 h.2
  have lo := h.cap (a := a ⊓ b) elo (ilo.symm ▸ ha.reg)
  have hi := h.cap (a := a ⊔ b) ehi (ihi.symm ▸ hb.reg)
  rw [ilo] at lo
  rw [ihi] at hi
  have d := lo.tendsto_pair hi (ha.d.add hb.d)
    (ev.mono fun i h => (D i).supermod h.1 h.2)
  exact ⟨⟨ilo, ha.reg, elo, d.1⟩, ihi, hb.reg, ehi, d.2⟩

lemma clamp (ha : Rec R D E a x) (hb : Rec R D E b y)
    {c : ∀ i, L i} {z : K} (hc : Rec R D E c z) (hxz : x ≤ z) (hzy : z ≤ y) :
    Rec R D E ((a ⊔ c) ⊓ b) z :=
  (h.sort (h.sort ha hc hxz).2 hb hzy).1

lemma recover_between (ha : Rec R D E a x) (hb : Rec R D E b y)
    (hab : ∀ᶠ i in (U : Filter ι), a i ≤ b i) {z : K} (hz : E.reg z)
    (hxz : x ≤ z) (hzy : z ≤ y) :
    ∃ c, Rec R D E c z ∧ ∀ᶠ i in (U : Filter ι), a i ≤ c i ∧ c i ≤ b i := by
  obtain ⟨c,hc⟩ := h.recover hz
  exact ⟨_, h.clamp ha hb hc hxz hzy,
    hab.mono fun _ hi => ⟨le_inf le_sup_left hi, inf_le_right⟩⟩

section Monotone
variable {J : Type*} [Preorder J] (z : J → K)

lemma canSelect (hz : ∀ j, E.reg (z j)) (hm : Monotone z) :
    CanSelect (fun j a => Rec R D E a (z j)) :=
  ⟨fun j => h.recover (hz j), fun hij ha hb => h.sort ha hb (hm hij)⟩

lemma canSelect_all (hz : ∀ j, E.reg (z j)) (hm : Monotone z) :
    CanSelect (fun j a => Rec R D E a (z j) ∧ ∀ i, (D i).reg (a i)) where
  any j := h.recover_all (hz j)
  sort hij ha hb :=
    let p := h.sort ha.1 hb.1 (hm hij)
    ⟨⟨p.1, fun i => (D i).reg_inf (ha.2 i) (hb.2 i)⟩,
      p.2, fun i => (D i).reg_sup (ha.2 i) (hb.2 i)⟩

variable [_root_.Finite J]

lemma recover_monotone (hz : ∀ j, E.reg (z j)) (hm : Monotone z) :
    ∃ a, (∀ j, Rec R D E (a j) (z j)) ∧ Monotone a ∧ ∀ j i, (D i).reg (a j i) := by
  obtain ⟨a,ha,m⟩ := (h.canSelect_all z hz hm).select
  exact ⟨a, fun j => (ha j).1, m, fun j => (ha j).2⟩

lemma recover_monotone_pair (hz : ∀ j, E.reg (z j)) (hm : Monotone z)
    {j k : J} (hjk : j < k) (hj : z j = ⊥) (hk : z k = ⊤) :
    ∃ a, (∀ j, Rec R D E (a j) (z j)) ∧ Monotone a ∧ (∀ j i, (D i).reg (a j i)) ∧
      a j = ⊥ ∧ a k = ⊤ := by
  obtain ⟨a,ha,m,e⟩ := (h.canSelect_all z hz hm).select_pair hjk
    ⟨hj.symm ▸ rec_bot R D E, fun i => (D i).reg_bot⟩
    ⟨hk.symm ▸ h.rec_top, fun i => (D i).reg_top⟩
    bot_le
  exact ⟨a, fun j => (ha j).1, m, fun j => (ha j).2, e⟩

end Monotone

/-! ### Positive definite views -/

lemma compact_pd (ha : ∀ᶠ i in (U : Filter ι), (D i).reg (a i))
    (hx : P.PD X) (ht : Tendsto T U (𝓝 X)) {r : ℝ}
    (hb : ∀ᶠ i in (U : Filter ι), r ≤ T i ⬝ₘ (D i).d (a i)) :
    E.reg (R.lim a) ∧ ∃ Y, Y ≤ E.d (R.lim a) ∧
      Tendsto (fun i => (D i).d (a i)) U (𝓝 Y) := by
  obtain ⟨B,b⟩ := h.bdd
  obtain ⟨Y, hy⟩ := hx.ultra_compact ht ((ha.and b).mono fun _ k => k.2 _ k.1) hb
  exact ⟨(h.limit ha hy).1, Y, (h.limit ha hy).2, hy⟩

lemma reg_of_trace (ha : ∀ᶠ i in (U : Filter ι), (D i).reg (a i)) {r : ℝ}
    (hb : ∀ᶠ i in (U : Filter ι), r ≤ (D i).d (a i) ⬝ₘ 1) :
    E.reg (R.lim a) :=
  (h.compact_pd ha P.pd_one tendsto_const_nhds
    (hb.mono fun _ k => k.trans_eq (P.dot_comm ..))).1

lemma reg_of_ge (ha : ∀ᶠ i in (U : Filter ι), (D i).reg (a i)) {B : P.Swatch}
    (hb : ∀ᶠ i in (U : Filter ι), B ≤ (D i).d (a i)) :
    E.reg (R.lim a) :=
  h.reg_of_trace ha (hb.mono fun _ => P.dot_one_mono)

lemma limit_lower (ha : ∀ᶠ i in (U : Filter ι), (D i).reg (a i))
    {b : ι → P.Swatch} {B} (ht : Tendsto b U (𝓝 B))
    (hb : ∀ᶠ i in (U : Filter ι), b i ≤ (D i).d (a i)) :
    E.reg (R.lim a) ∧ B ≤ E.d (R.lim a) := by
  have r : E.reg (R.lim a) :=
    h.reg_of_ge ha ((hb.and (ht.eventually_swatch_ge zero_lt_one)).mono fun _ k =>
      (sub_le_iff_le_add.mpr k.2).trans k.1)
  exact ⟨r, (h.cap ha r).limit_le ht hb⟩

lemma view_lt (ha : ∀ᶠ i in (U : Filter ι), (D i).reg (a i)) (hr : E.reg (R.lim a))
    (ht : Tendsto T U (𝓝 X)) (hp : ∀ᶠ i in (U : Filter ι), 0 ≤ T i)
    {r : ℝ} (hb : (E.view X).d (R.lim a) < r) :
    ∀ᶠ i in (U : Filter ι), ((D i).view (T i)).d (a i) < r := by
  rw [E.d_view (P.isClosed_nonneg.mem_of_tendsto ht hp)] at hb
  filter_upwards [(h.cap ha hr).dot_lt ht hp hb, hp] with i k hi
  rwa [(D i).d_view hi]

lemma rec_of_pd (ha : ∀ᶠ i in (U : Filter ι), (D i).reg (a i))
    (hx : P.PD X) (ht : Tendsto T U (𝓝 X))
    (hb : ∀ r, r < X ⬝ₘ E.d (R.lim a) → ∀ᶠ i in (U : Filter ι), r ≤ T i ⬝ₘ (D i).d (a i)) :
    Rec R D E a (R.lim a) := by
  obtain ⟨r,hr⟩ := exists_lt (X ⬝ₘ E.d (R.lim a))
  have reg := (h.compact_pd ha hx ht (hb r hr)).1
  exact ⟨rfl, reg, ha, (h.cap ha reg).tendsto_pd hx ht hb⟩

lemma rec_of_view_moving (hx : P.PD X) (ht : Tendsto T U (𝓝 X))
    (ha : R.Rec (fun i => (D i).view (T i)) (E.view X) a) :
    Rec R D E a (R.lim a) := by
  apply h.rec_of_pd ha.eventually_reg hx ht
  rw [← E.d_view hx.nonneg]
  intro r hr
  filter_upwards [ha.tendsto.eventually (le_mem_nhds hr), ht.eventually hx.eventually] with i k hi
  rw [← (D i).d_view hi.nonneg]
  simpa using k

lemma rec_of_view (hx : P.PD X)
    (ha : R.Rec (fun i => (D i).view X) (E.view X) a) :
    Rec R D E a (R.lim a) :=
  h.rec_of_view_moving hx tendsto_const_nhds ha

lemma view_relax_moving (hx : P.PD X) (ht : Tendsto T U (𝓝 X)) :
    R.Relax (fun i => (D i).view (T i)) (E.view X) := by
  have hp : ∀ᶠ i in (U : Filter ι), 0 ≤ T i :=
    (ht.eventually hx.eventually).mono fun _ k => k.nonneg
  refine ⟨h.closed.view hx, h.rec_top.view_moving ht hp, ?_, ?_⟩
  · intro a t ha
    have hr : E.reg (R.lim a) := by
      obtain ⟨r,hr⟩ := exists_lt t
      refine (h.compact_pd ha.eventually_reg hx ht (r := r) ?_).1
      filter_upwards [ha r hr, hp] with i k hi
      rw [← (D i).d_view hi]
      simpa using k.2
    rw [Degree.coe_le_extd]
    refine ⟨hr, ?_⟩
    by_contra! k
    obtain ⟨r,h₁,h₂⟩ := exists_between k
    obtain ⟨i,lt,-,ge⟩ :=
      ((h.view_lt ha.eventually_reg hr ht hp h₁).and (ha r h₂)).exists
    exact lt.not_ge (by simpa using ge)
  · intro y hy
    obtain ⟨a,ha⟩ := h.recover hy
    exact ⟨a, ha.lim, ha.view_moving ht hp⟩

lemma view_relax (hx : P.PD X) :
    R.Relax (fun i => (D i).view X) (E.view X) :=
  h.view_relax_moving hx tendsto_const_nhds

lemma eq_of_relax {F : MatrixDegree P K}
    (g : ∀ X, P.PD X → R.Relax (fun i => (D i).view X) (F.view X)) :
    E = F :=
  E.ext_view_pd F fun X hx => (h.view_relax hx).unique (g X hx)

end RankLimit
end

/-! ## Matrix limits -/

structure IsLimit : Prop extends RankLimit R D E where
  finite_view {X} : 0 ≤ X → (E.view X).Finite
  eventually_finite_view : ∀ᶠ i in (U : Filter ι), ∀ X, 0 ≤ X → ((D i).view X).Finite
  bdd_energy (B : ℝ) : ∃ C, ∀ᶠ i in (U : Filter ι),
    ∀ X, 0 ≤ X → ‖X‖ ≤ B → ((D i).view X).energy ≤ C
  drift_energy {T : ι → P.Swatch} {X} (ht : Tendsto T U (𝓝 X))
      (hp : ∀ᶠ i in (U : Filter ι), 0 ≤ T i) :
    Tendsto (fun i => ((D i).view (T i)).energy - ((D i).view X).energy) U (𝓝 0)
  tendsto_call_fee {T : ι → P.Swatch} {X} (ht : Tendsto T U (𝓝 X))
      (hp : ∀ᶠ i in (U : Filter ι), 0 ≤ T i)
      {J : Type} [Fintype J] {V : ∀ i, J → L i} {W : J → K}
      (hv : ∀ j, Rec R D E (fun i => V i j) (W j)) (α : J → ℝ)
      {s : ι → ℝ} {t} (hs : Tendsto s U (𝓝 t)) :
    Tendsto (fun i => (((D i).view (T i)).fee (V i) α).call (s i)) U
      (𝓝 (((E.view X).fee W α).call t))
  tendsto_callBetween {a b : ∀ i, L i} {x y}
      (ha : Rec R D E a x) (hb : Rec R D E b y)
      (hab : ∀ᶠ i in (U : Filter ι), a i ≤ b i)
      {T : ι → P.Swatch} {X} (ht : Tendsto T U (𝓝 X))
      (hp : ∀ᶠ i in (U : Filter ι), 0 ≤ T i)
      {s : ι → ℝ} {t} (hs : Tendsto s U (𝓝 t)) :
    Tendsto (fun i => ((D i).view (T i)).callBetween (a i) (b i) (s i)) U
      (𝓝 ((E.view X).callBetween x y t))

def relax : MatrixDegree P K :=
  haveI : Nonempty (MatrixDegree P K) := ⟨0⟩
  Classical.epsilon (IsLimit R D)

variable {R D E}

lemma isLimit_relax (h : ∃ E, IsLimit R D E) : IsLimit R D (relax R D) :=
  Classical.epsilon_spec h

namespace IsLimit
variable (h : IsLimit R D E) {T : ι → P.Swatch} {X : P.Swatch}
    {s : ι → ℝ} {t : ℝ} {a b : ∀ i, L i} {x y : K}
include h

lemma unique {F : MatrixDegree P K} (g : IsLimit R D F) : E = F :=
  h.toRankLimit.unique g.toRankLimit

lemma relax_eq : relax R D = E :=
  (isLimit_relax ⟨_, h⟩).unique h

lemma tendsto_call (ht : Tendsto T U (𝓝 X)) (hp : ∀ᶠ i in (U : Filter ι), 0 ≤ T i)
    (hs : Tendsto s U (𝓝 t)) :
    Tendsto (fun i => ((D i).view (T i)).call (s i)) U (𝓝 ((E.view X).call t)) :=
  h.tendsto_callBetween (rec_bot ..) h.rec_top (.of_forall fun _ => bot_le) ht hp hs

lemma tendsto_putBetween (ha : Rec R D E a x) (hb : Rec R D E b y)
    (hab : ∀ᶠ i in (U : Filter ι), a i ≤ b i)
    (ht : Tendsto T U (𝓝 X)) (hp : ∀ᶠ i in (U : Filter ι), 0 ≤ T i)
    (hs : Tendsto s U (𝓝 t)) :
    Tendsto (fun i => ((D i).view (T i)).putBetween (a i) (b i) (s i)) U
      (𝓝 ((E.view X).putBetween x y t)) :=
  ((h.tendsto_callBetween ha hb hab ht hp hs).sub ((hb.d_view ht hp).sub (ha.d_view ht hp))).add
    (hs.mul (hb.len.sub ha.len))

lemma tendsto_put (ht : Tendsto T U (𝓝 X)) (hp : ∀ᶠ i in (U : Filter ι), 0 ≤ T i)
    (hs : Tendsto s U (𝓝 t)) :
    Tendsto (fun i => ((D i).view (T i)).put (s i)) U (𝓝 ((E.view X).put t)) :=
  h.tendsto_putBetween (rec_bot ..) h.rec_top (.of_forall fun _ => bot_le) ht hp hs

lemma tendsto_energy (ht : Tendsto T U (𝓝 X)) (hp : ∀ᶠ i in (U : Filter ι), 0 ≤ T i)
    {r : ℝ} (hr : Tendsto (fun i => ((D i).view X).energy) U (𝓝 r)) :
    Tendsto (fun i => ((D i).view (T i)).energy) U (𝓝 r) := by
  simpa using (h.drift_energy ht hp).add hr

lemma eventually_finite (hp : ∀ᶠ i in (U : Filter ι), 0 ≤ T i) :
    ∀ᶠ i in (U : Filter ι), ((D i).view (T i)).Finite :=
  (h.eventually_finite_view.and hp).mono fun _ k => k.1 _ k.2

end IsLimit

/-! ### Fees -/

lemma _root_.OAI.NumberTheory.BSD.RLim.tendsto_receipt (R : RLim U 1 L K)
    {J : Type*} [Fintype J] {V : ∀ i, J → L i} {W : J → K}
    (hv : ∀ j, R.lim (fun i => V i j) = W j) (α : J → ℝ)
    {a : ∀ i, L i} {x} (ha : R.lim a = x) :
    Tendsto (fun i => Degree.receipt (V i) α (a i)) U (𝓝 (Degree.receipt W α x)) := by
  unfold Degree.receipt
  refine tendsto_finsetSum _ fun j _ => tendsto_const_nhds.mul ?_
  simpa [R.lim_inf, ha, hv] using R.tendsto_len (fun i => a i ⊓ V i j)

variable {T : ι → P.Swatch} {X : P.Swatch}

lemma Rec.d_view_fee {a : ∀ i, L i} {x} (h : Rec R D E a x)
    (ht : Tendsto T U (𝓝 X)) (hp : ∀ᶠ i in (U : Filter ι), 0 ≤ T i)
    {J : Type*} [Fintype J] {V : ∀ i, J → L i} {W : J → K}
    (hv : ∀ j, R.lim (fun i => V i j) = W j) (α : J → ℝ) :
    Tendsto (fun i => (((D i).view (T i)).fee (V i) α).d (a i)) U
      (𝓝 (((E.view X).fee W α).d x)) := by
  rw [Degree.d_fee_eq _ _ _ h.reg]
  refine ((h.d_view ht hp).add (R.tendsto_receipt hv α h.lim)).congr' ?_
  filter_upwards [h.eventually_reg] with i hi
  rw [Degree.d_fee_eq _ _ _ hi]

lemma IsLimit.tendsto_put_fee (h : IsLimit R D E)
    (ht : Tendsto T U (𝓝 X)) (hp : ∀ᶠ i in (U : Filter ι), 0 ≤ T i)
    {J : Type} [Fintype J] {V : ∀ i, J → L i} {W : J → K}
    (hv : ∀ j, Rec R D E (fun i => V i j) (W j)) (α : J → ℝ)
    {s : ι → ℝ} {t} (hs : Tendsto s U (𝓝 t)) :
    Tendsto (fun i => (((D i).view (T i)).fee (V i) α).put (s i)) U
      (𝓝 (((E.view X).fee W α).put t)) := by
  simp only [Degree.put_eq]
  exact ((h.tendsto_call_fee ht hp hv α hs).sub
    (h.rec_top.d_view_fee ht hp (fun j => (hv j).lim) α)).add (hs.mul h.rec_top.len)

end MatrixDegree
end OAI.NumberTheory.BSD.Paints
