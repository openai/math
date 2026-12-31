module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Mitten.Let
public import OAI.NumberTheory.Langlands.LatticeModifications.Custodian.Register.Fiscal
import OAI.NumberTheory.Langlands.LatticeModifications.Pillar.Exchange

/-!
# Warming plates, before and after quotient
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Mitten
open Filter LatticeModifications Custodian Epic Mirror
open scoped Ac


open Pillar (Cash)
open scoped Topology

variable {I : Type} {U : UFrame I} {g : I → Gear}
  {X Y Z : Wire g} {S : Type*}
  {L : Shelves g}
  {p : Register U g S X} {q : Register U g S Y} {r : Register U g S Z}
  {a b c : S → ℝ} {f : Pair X Y Z} {δ w : ℝ}

/-- Honors at three specified plates. -/
def Heat (L : Shelves g) (μ ν : Cash U) (f : Pair X Y Z)
    (A : Plate g X) (B : Plate g Y) (C : Plate g Z)
    (δ w : ℝ) : Prop :=
  ∀ (F : Wire g) (T : Plate g (pair Y F)) (x : Move Y),
    (∀ᶠ i in U.f, Tenant (L i) (F i) (T i) (x i)) →
    ν.max δ (fun i => gap ((g i).c.wr (B i) (F i)) (T i)) →
    μ.min w (Earn f x A C)

section
variable {μ ν : Cash U}
  {A A' : Plate g X} {B B' : Plate g Y} {C C' : Plate g Z}

lemma cash_max_triangle {f g h : I → ℝ} {x y z : ℝ}
    (a : μ.max x f) (b : μ.max y g) (l : x + y ≤ z)
    (p : ∀ᶠ i in U.f, h i ≤ f i + g i) : μ.max z h := by
  rw [μ.max_iff] at a b ⊢
  refine (μ.exch_le p).trans ?_
  rw [μ.exch_add]
  refine (add_le_add a b).trans ?_
  rw [← U.std_add]
  exact U.std_le.mpr l

lemma cash_min_triangle {f g h : I → ℝ} {x y z : ℝ}
    (a : μ.min x f) (b : μ.max y g) (l : z + y ≤ x)
    (p : ∀ᶠ i in U.f, f i ≤ h i + g i) : μ.min z h := by
  rw [μ.min_iff] at a ⊢
  rw [μ.max_iff] at b
  have r : U.std z + U.std y ≤ μ.exch h + μ.exch g := by
    rw [← U.std_add, ← μ.exch_add]
    refine le_trans ?_ (a.trans (μ.exch_le p))
    exact U.std_le.mpr l
  exact le_of_add_le_add_right (r.trans (by gcongr))

lemma cash_min_of_eps {f : I → ℝ} {x : ℝ}
    (h : ∀ ε : ℝ, 0 < ε → μ.min (x-ε) f) : μ.min x f := by
  intro ε he
  have p := h (ε/2) (by positivity) (ε/2) (by positivity)
  change ∀ᶠ i in U.f, x ≤ f i / μ.unit i + ε
  filter_upwards [p] with i hi
  linarith

lemma cash_max_mono {f g : I → ℝ} {x : ℝ}
    (h : μ.max x f) (p : ∀ᶠ i in U.f, g i ≤ f i) : μ.max x g :=
  μ.max_iff.mpr ((μ.exch_le p).trans (μ.max_iff.mp h))

lemma cash_min_mono {f g : I → ℝ} {x : ℝ}
    (h : μ.min x f) (p : ∀ᶠ i in U.f, f i ≤ g i) : μ.min x g :=
  μ.min_iff.mpr ((μ.min_iff.mp h).trans (μ.exch_le p))

lemma cash_max_of_pays {f : I → ℝ} {x : ℝ}
    (h : μ.pays f x) : μ.max x f :=
  μ.max_iff.mpr (μ.pays_iff.mp h).le

lemma fee_triangle {g : Gear} {X Y Z : g.N}
    {x : Spigot Y} (hr : g.c.rank x.carrier = 1)
    (f : Mor (X ⊗ₒ Y) Z)
    (A A' : g.c.Cut X) (C C' : g.c.Cut Z) :
    g.c.fee x A f C ≤ g.c.fee x A' f C' + (gap A A' + gap C' C) := by
  let m := g.c.ev.map (Palet.plug x.val f)
  let a := fun a => m.push (g.c.wr a x.carrier)
  let c := fun c : g.c.Cut Z => g.c.wr c x.carrier
  have wa : gap (a A) (a A') ≤ gap A A' := by
    refine (m.gap_push ..).trans ?_
    rw [gap_wr, hr, mul_one]
  have wc : gap (c C') (c C) = gap C' C := by
    dsimp [c]
    rw [gap_wr, hr, mul_one]
  have ef u v : g.c.fee x u f v = gap (a u) (c v) := (gap_eq (a u) (c v)).symm
  rw [ef, ef]
  linarith [gap_triangle (a A) (a A') (c C), gap_triangle (a A') (c C') (c C)]


lemma Heat.transfer (h : Heat L μ ν f A B C δ w)
    {s t : ℝ}
    (ha : μ.max s (fun i => gap (A i) (A' i)))
    (hb : ν.max 0 (fun i => gap (B i) (B' i)))
    (hc : μ.max t (fun i => gap (C' i) (C i)))
    {w' : ℝ} (hle : w' + (s + t) ≤ w) :
    Heat L μ ν f A' B' C' δ w' := by
  intro F T x hx hT
  have earn := h F T x hx (by
    refine cash_max_triangle hb hT (by simp) ?_
    filter_upwards [hx] with i hi
    refine (gap_triangle _ ((g i).c.wr (B' i) (F i)) _).trans ?_
    rw [gap_wr, hi.rank, mul_one])
  have hr : μ.max (s+t) (fun i => gap (A i) (A' i) + gap (C' i) (C i)) :=
    cash_max_triangle ha hc le_rfl (Eventually.of_forall fun _ => le_rfl)
  refine cash_min_triangle earn hr hle ?_
  filter_upwards [hx] with i hi
  exact fee_triangle hi.dives.rank _ _ _ _ _
end

/-- Dependent choice retaining total witnesses. -/
lemma pick {P : I → Sort*} (d : ∀ i, P i) {f : Filter I} {R : ∀ i, P i → Prop}
    (h : ∀ᶠ i in f, ∃ x, R i x) : ∃ y : ∀ i, P i, ∀ᶠ i in f, R i (y i) := by
  classical
  exact ⟨fun i => if e : ∃ x, R i x then e.choose else d i,
    h.mono fun i e => by dsimp; rw [dite_eq_left e]; exact e.choose_spec⟩

variable {s t v : ℝ} {f₀ : Pair p.amb q.amb r.amb}
  {A : Plate g X} {B : Plate g Y} {C : Plate g Z}

theorem pre_heat_iff [SemiRotorKit.{0,0}]
    (hf : p.Blend q r f f₀) (hp : p.Fiscal s) (hq : q.Fiscal t)
    (hl : ∀ᶠ i in U.f, Stock (L i)) :
    Heat L p.money q.money f₀ (p.pre A) (q.pre B) (r.pre C) δ w ↔
    Heat L p.money q.money f A B C δ w := by
  have earn : ∀ᶠ i in U.f, ∀ x,
      (g i).c.fee x (p.pre A i) (f₀ i) (r.pre C i) =
        (g i).c.fee (Palet.jet x (q.send i)) (A i) (f i) (C i) := by
    filter_upwards [hf.square, hp.post_pre A] with i hi hA
    intro x
    exact ((g i).c.fee_quotient _ hi ..).trans (by rw [hA])
  constructor

  · intro h F T x hx short
    have hr : Light U F := hx.mono fun _ hi => hi.rank
    let T₀ := (q.wr F).pre T
    obtain ⟨y,hy⟩ : ∃ y : Move q.amb, ∀ᶠ i in U.f, Tenant (L i) (F i) (T₀ i) (y i) := by
      apply pick (fun _ => ⟨tUnit _, 0⟩)
      filter_upwards [hl, hx] with i hi hi'
      exact Shop.issue hi.ready hi'.rank ((L i).comap (q.send i ▷ₐ F i) hi'.sal)
    have b := h F T₀ y hy (cash_max_mono short (Eventually.of_forall fun i => by
      change gap ((q.pre B).wr F i) _ ≤ _
      rw [← Register.pre_wr]
      exact Mor.gap_pull ..))
    refine cash_min_mono b ?_
    filter_upwards [hx,hy,earn,(hq.wr hr).post_pre T,hl] with i xi yi ei ti li
    have j := tenant_jet (q.send i) yi
    change (g i).c.map (q.send i ▷ₐ F i) (T₀ i) = _ at ti
    rw [ti] at j
    exact (ei _).le.trans (((star_tenant li xi).beats _ j.dives).le ..)
  · intro h F T x hx short
    have b := h F ((q.wr F).post T) (fun i => Palet.jet (x i) (q.send i))
      (hx.mono fun i hi => tenant_jet (q.send i) hi)
      (cash_max_mono short (by
        filter_upwards [hq.post_pre B] with i hi
        change gap ((g i).c.wr (B i) (F i)) _ ≤ _
        rw [← hi, ← Palet.map_wr]
        exact Mor.gap_push ..))
    exact cash_min_mono b (earn.mono fun i hi => (hi _).symm.le)

lemma cash_pays_of_par {μ ν : Cash U} (par : μ.unit =ᶠ[U.f] ν.unit)
    {f : I → ℝ} {x : ℝ} (h : ν.pays f x) : μ.pays f x :=
  Tendsto.congr' (par.mono fun i hi => by simp [hi]) h

/-- Peak certificate at three canonical ambient prices suffices. -/
theorem honors_iff [SemiRotorKit.{0,0}]
    (hf : p.Blend q r f f₀) (hp : p.Fiscal s) (hq : q.Fiscal t) (hr : r.Fiscal v)
    (hl : ∀ᶠ i in U.f, Stock (L i)) (par : p.money.unit =ᶠ[U.f] r.money.unit)
    (ha : p.Full a A) (hb : q.Full b B) (hc : r.Full c C) :
    p.Honors q r L f a b c δ w ↔
    Heat L p.money q.money f₀ (p.pre A) (q.pre B) (r.pre C) δ w := by
  rw [pre_heat_iff hf hp hq hl]
  constructor
  · intro h
    exact h _ _ _ ha hb hc
  · intro h _ _ _ ha' hb' hc'
    exact h.transfer
      (cash_max_of_pays (hp.spans ha' ha.pay))
      (cash_max_of_pays (hq.spans hb' hb.pay))
      (cash_max_of_pays (cash_pays_of_par par (hr.spans hc hc'.pay)))
      (by simp)

/-- Canonical ambient coupon representing a sticker. -/
def mark (p : Register U g S X) (L : Shelves g) (a : S → ℝ) : Plate g p.amb :=
  p.pre (p.sticker L a)

lemma mark_sal (p : Register U g S X) (L : Shelves g) (a : S → ℝ) (i : I) :
    (L i).sal (mark p L a i) :=
  (L i).comap (p.send i) (p.sticker_sal ..)



lemma gap_fee {p : Crate U g S X} {A A' : Plate g X}
    (h : p.Full a A) (k : p.Pays a A')
    (hp : p.Healthy) (ha : p.Room a)
    (hx : Tendsto (p.cost A') U.f (𝓝 t)) :
    p.Limit (fun i => gap (A i) (A' i)) (t - p.value a) := by
  -- As Crate.Full.gap
  have q : p.Full a (A ⊔ A') :=
    ⟨h.pays.sup k, fun _ ht => (h.spans _ ht).trans <|
      Crate.Below.of_eventually <| Eventually.of_forall fun _ => le_sup_left⟩
  have eq : (fun i => gap (A i) (A' i) / p.cash i) =
      fun i => p.cost A' i - p.cost (A ⊔ A') i := by
    ext i
    rw [gap_eq]
    simp only [Crate.cost, gap, top_inf_eq, Pi.sup_apply]
    ring
  unfold Crate.Limit
  rw [eq]
  exact hx.sub (q.limit hp ha)


section
variable {A : Plate g p.amb} {B : Plate g q.amb} {C : Plate g r.amb}
  [SemiRotorKit.{0,0}]

theorem heat_of_honors
    (hf : p.Blend q r f f₀) (hp : p.Fiscal s) (hq : q.Fiscal t) (hr : r.Fiscal v)
    (hl : ∀ᶠ i in U.f, Stock (L i)) (par : p.money.unit =ᶠ[U.f] r.money.unit)
    (ha : p.crate.Room a) (hb : q.crate.Room b) (hc : r.crate.Room c)
    (hA : p.crate.Pays a A) (hB : q.crate.Full b B) (hC : r.crate.Pays c C)
    {x : ℝ} (hx : Tendsto (p.crate.cost A) U.f (𝓝 x))
    (h : p.Honors q r L f a b c δ w)
    {w' : ℝ} (hle : w' + (x - p.crate.value a) ≤ w) :
    Heat L p.money q.money f₀ A B C δ w' := by
  obtain ⟨A',ha'⟩ := hp.exists_full ha
  obtain ⟨B',hb'⟩ := hq.exists_full hb
  obtain ⟨C',hc'⟩ := hr.exists_full hc
  have h' := (honors_iff hf hp hq hr hl par ha' hb' hc').mp h
  exact h'.transfer
    (cash_max_of_pays (gap_fee ha' hA hp.special.healthy ha hx))
    (cash_max_of_pays (hB.spans _ hb'.pay))
    (cash_max_of_pays (cash_pays_of_par par (Crate.Full.spans hc' _ hC)))
    (by simpa using hle)


theorem honors_of_heat
    (hf : p.Blend q r f f₀) (hp : p.Fiscal s) (hq : q.Fiscal t)
    (hl : ∀ᶠ i in U.f, Stock (L i)) (par : p.money.unit =ᶠ[U.f] r.money.unit)
    (hA : p.crate.Pays a A) (hB : q.crate.Pays b B) (hC : r.crate.Full c C)
    (h : Heat L p.money q.money f₀ A B C δ w) :
    p.Honors q r L f a b c δ w := by
  intro _ _ _ ha hb hc
  exact (pre_heat_iff hf hp hq hl).mp (h.transfer
    (cash_max_of_pays (Crate.Full.spans ha _ hA))
    (cash_max_of_pays (Crate.Full.spans hb _ hB))
    (cash_max_of_pays (cash_pays_of_par par (hC.spans _ hc.pay)))
    (by simp))

end

lemma heat_of_eps {μ ν : Cash U}
    (h : ∀ ε : ℝ, 0 < ε → Heat L μ ν f A B C δ (w-ε)) :
    Heat L μ ν f A B C δ w := by
  intro _ _ _ hx hT
  exact cash_min_of_eps fun ε he => h ε he _ _ _ hx hT

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Mitten
