module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.CloseCone
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcDominance
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.DSS.FirstLPBounds
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.DSS.FirstLPLinear
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.DSS.Additional
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSymAlgebra
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Red.Sheath.Solid
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Gauge.SobFourierGauge
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcXLemmas

/-!
# Echo fields: norms, jets and periodicity

Companion to Cone. Estimates for punctured-space fields:

* `Sup`, `Jet`, `Full`: uniform estimates, radial derivatives, periodicity
  (`Echo`), relation to Sobolev bounds.
* Elementary Sobolev operations. `DSS.rpd` is a partial scaled by radius.
* `Scaled`: Sobolev with derivatives charged at a frequency p. Multiplication
  by a `Full p` field via Leibniz. Useful for high norms (integer orders) in
  residual estimates where absolute Sobolev loss would be unaffordable.
* Frequency cuts.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Close

set_option autoImplicit false

open scoped Accelerate FastAdditive FastGear

public section
noncomputable section

open scoped Dominance StableAttractors.Price

attribute [local instance] Run.curr

section

variable [Run]

namespace H

variable {E G : Type}
  [Gear E] [AddCommGroup E] [Module ℝ E] [Gear.Lawful E]
  [Gear G] [AddCommGroup G] [Module ℝ G] [Gear.Lawful G]
  {s : ℝ} {r : ℋ ℝ} {f : ℋ E} {g : ℋ G} {v : ℋ (E × G)}

theorem prod (hf : H s f r) (hg : H s g r) : H s (f, g) r :=
  .of_test fun _ he =>
    ((hf.test he).and (hg.test he)).mono fun h => h.1.prod h.2

theorem fst (h : H s v r) : H s v.1 r :=
  .of_test fun _ he => (h.test he).mono fun h => h.fst

theorem snd (h : H s v r) : H s v.2 r :=
  .of_test fun _ he => (h.test he).mono fun h => h.snd

theorem of_ub {b : ℋ ℝ} (hp : Ev (Gear.Periodic per f))
    (hu : Ev (Gear.Ub s f b)) (hb : N.g.Dom b r) :
    H s f r :=
  .of_bd ((hu.and hp).mono fun h => h.1.bd h.2) (by
    have : Ev (0 ≤ (per : ℝ)) := .all (Nat.cast_nonneg _)
    dominance only [N_per, hb, this])

end H

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {f : ℋ (X 4 → E)} {r : ℋ ℝ}

theorem H.echo {s : ℝ} (hf : H s f r) : Ev (Echo f) :=
  hf.has.mono fun h => ⟨h.1, h.2.per⟩

end

open DSS (rpd)
open Filter Topology

/-! ## Echo calculus and jet costs -/

namespace Echo

variable [Trial]

theorem pair {E F : Type} [Zero E] [Zero F] {f : X 4 → E} {g : X 4 → F}
    (hf : Echo f) (hg : Echo g) : Echo (fun x => (f x, g x)) :=
  ⟨Prod.ext hf.1 hg.1, fun x => Prod.ext (hf.2 x) (hg.2 x)⟩

theorem post {E F : Type} [Zero E] [Zero F] {f : X 4 → E}
    (hf : Echo f) (g : E → F) (hg : g 0 = 0) : Echo (fun x => g (f x)) :=
  ⟨(congrArg _ hf.1).trans hg, fun x => congrArg _ (hf.2 x)⟩

theorem add {E : Type} [AddZeroClass E] {f g : X 4 → E}
    (hf : Echo f) (hg : Echo g) : Echo (f+g) :=
  (hf.pair hg).post (fun z => z.1 + z.2) (add_zero _)

theorem sub {E : Type} [AddGroup E] {f g : X 4 → E}
    (hf : Echo f) (hg : Echo g) : Echo (f-g) :=
  (hf.pair hg).post (fun z => z.1 - z.2) (sub_self _)

theorem rpd {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : X 4 → E}
    (hf : Echo f) (hc : COn 1 f {0}ᶜ) (i : Fin 4) : Echo (rpd i f) :=
  ⟨DSS.rpd_zero .., hf.2.rpd hc _⟩

end Echo

section

variable [Run]
variable {E G Z : Type}
  [NormedAddCommGroup E]
  [NormedAddCommGroup G]
  [NormedAddCommGroup Z]
  {n k : ℕ∞} {p q r s : ℋ ℝ}
  {f f' : ℋ (X 4 → E)} {g : ℋ (X 4 → G)}

theorem Sup.mono (hf : Sup f r) (h : N.g.Dom r s) : Sup f s :=
  fun x hx => (hf x hx).trans h

theorem Sup.add (hf : Sup f r) (hg : Sup f' r) : Sup (f+f') r :=
  fun x hx => (hf x hx).add (hg x hx)

theorem Sup.sub (hf : Sup f r) (hg : Sup f' r) : Sup (f-f') r :=
  fun x hx => (hf x hx).sub (hg x hx)

theorem Sup.congr (hf : Sup f r) (h : Ev (f = f')) : Sup f' r :=
  fun x hx => (hf x hx).congr (h.mono fun h => congrFun h x)

theorem Sup.bound (hf : Sup f r) :
    ∃ b : ℋ ℝ, N.g.Dom b r ∧ Ev (0 ≤ b ∧ ∀ x, x ≠ 0 → ‖f x‖ ≤ b) := by
  obtain ⟨c, hc, h⟩ := Gauge.Dom.uniform (x := f) (a := fun _ => r) (p := fun x => x ≠ 0) hf
  refine ⟨c * |r|, by dominance only [hc], h.mono fun h => ?_⟩
  exact ⟨mul_nonneg (zero_le_one.trans h.1) (abs_nonneg _), h.2⟩

variable [NormedSpace ℝ E] [NormedSpace ℝ G] [NormedSpace ℝ Z]

theorem Sup.clm (hf : Sup f r) (T : E →L[ℝ] G) : Sup (fun x => T (f x)) r :=
  fun x hx => (hf x hx).clm _

theorem Sup.bilin (hf : Sup f r) (hg : Sup g s) (B : E →L[ℝ] G →L[ℝ] Z) :
    Sup (fun x => B (f x) (g x)) (r*s) :=
  fun x hx => (hf x hx).bilinear (hg x hx) _

namespace Jet

theorem mono (hf : Jet n p f r) (h : N.g.Dom r s) : Jet n p f s :=
  fun x hx => (hf x hx).mono h

theorem scale (hf : Jet n p f r) (h : N.g.Dom p q) : Jet n q f r :=
  fun x hx => (hf x hx).cost fun _ => h.mul_right _

theorem lower (hf : Jet n p f r) (h : k ≤ n) : Jet k p f r :=
  fun x hx => (hf x hx).lower h

theorem of_fin (h : ∀ i : ℕ, i ≤ n → Jet i p f r) : Jet n p f r :=
  fun x hx => .of_fin fun i hi => h i hi x hx

theorem sup (hf : Jet n p f r) : Sup f r :=
  fun x hx => (hf x hx).val

theorem reg {i : ℕ} (hf : Jet n p f r) (hi : i ≤ n) :
    Ev (COn i f {0}ᶜ) :=
  Ev.forall_imp.mpr fun x hx => (hf x hx).uc i hi

theorem congr (hf : Jet n p f r) (h : Ev (f = f')) : Jet n p f' r :=
  fun x hx => (hf x hx).congr (h.mono fun h => h ▸ .rfl)

theorem punct (hf : Jet n p f r) (h : Ev (∀ x, x ≠ 0 → f x = f' x)) :
    Jet n p f' r := by
  intro x hx
  apply (hf x hx).congr
  evt [h, hx]
  exact (eventually_ne_nhds hx).mono fun y hy => (h y hy).symm

theorem add (hf : Jet n p f r) (hg : Jet n p f' r) : Jet n p (f+f') r :=
  fun x hx => (hf x hx).add (hg x hx)

theorem sub (hf : Jet n p f r) (hg : Jet n p f' r) : Jet n p (f-f') r :=
  fun x hx => (hf x hx).sub (hg x hx)

theorem pair (hf : Jet n p f r) (hg : Jet n p g r) : Jet n p (fun x => (f x, g x)) r :=
  fun x hx => (hf x hx).prodMk (hg x hx)

theorem clm (hf : Jet n p f r) (T : E →L[ℝ] G) : Jet n p (fun x => T (f x)) r :=
  fun x hx => (hf x hx).clm _

theorem bilin (hf : Jet n p f r) (hg : Jet n p g s) (B : E →L[ℝ] G →L[ℝ] Z) :
    Jet n p (fun x => B (f x) (g x)) (r*s) :=
  fun x hx => (hf x hx).bilinear (hg x hx) _

theorem pi {ι : Type} [Fintype ι] {v : ℋ (X 4 → ι → E)}
    (h : ∀ i, Jet n p (fun x => v x i) r) : Jet n p v r :=
  fun x hx => .pi fun i => h i x hx

end Jet

omit [Run] in
theorem len_fact {x : ℋ (X 4)} (hx : Ev (x ≠ 0)) : Ev (0 < len x) :=
  hx.mono fun h => len_pos.mpr h

theorem len_sym (hp : Ev (1 ≤ p)) {x : ℋ (X 4)} (hx : Ev (x ≠ 0)) :
    N.g.Sym k len x (fun _ => p / len x) (len x) :=
  ((N.g.sym_lenX hx).lower le_top).cost fun _ => by dominance only [hp, len_fact hx]

theorem Jet.rpd (hf : Jet n p f r) (hp : Ev (1 ≤ p)) (i : Fin 4)
    (h : k+1 ≤ n) : Jet k p (rpd i f) (r*p) := by
  intro x hx
  apply ((len_sym hp hx).smul ((hf x hx).pd i h)).mono
  dominance only [len_fact hx]

namespace Full

theorem zero : Full p (fun _ => (0 : E)) r :=
  ⟨.all ⟨rfl, fun _ => rfl⟩, fun _ _ => .zero⟩

theorem mono (hf : Full p f r) (h : N.g.Dom r s) : Full p f s :=
  ⟨hf.echo, hf.jet.mono h⟩

theorem scale (hf : Full p f r) (h : N.g.Dom p q) : Full q f r :=
  ⟨hf.echo, hf.jet.scale h⟩

theorem sup (hf : Full p f r) : Sup f r := hf.jet.sup

theorem congr (hf : Full p f r) (h : Ev (f = f')) : Full p f' r :=
  ⟨(h.and hf.echo).mono fun ⟨h, hf⟩ => h ▸ hf, hf.jet.congr h⟩

theorem reg (hf : Full p f r) (i : ℕ) : Ev (COn i f {0}ᶜ) :=
  hf.jet.reg le_top

theorem add (hf : Full p f r) (hg : Full p f' r) : Full p (f+f') r :=
  ⟨(hf.echo.and hg.echo).mono fun h => h.1.add h.2, hf.jet.add hg.jet⟩

theorem sub (hf : Full p f r) (hg : Full p f' r) : Full p (f-f') r :=
  ⟨(hf.echo.and hg.echo).mono fun h => h.1.sub h.2, hf.jet.sub hg.jet⟩

theorem pair (hf : Full p f r) (hg : Full p g r) : Full p (fun x => (f x, g x)) r :=
  ⟨(hf.echo.and hg.echo).mono fun h => h.1.pair h.2, hf.jet.pair hg.jet⟩

theorem clm (hf : Full p f r) (T : E →L[ℝ] G) : Full p (fun x => T (f x)) r :=
  ⟨hf.echo.mono fun h => h.post T T.map_zero, hf.jet.clm _⟩

theorem bilin (hf : Full p f r) (hg : Full p g s) (B : E →L[ℝ] G →L[ℝ] Z) :
    Full p (fun x => B (f x) (g x)) (r*s) :=
  ⟨(hf.echo.and hg.echo).mono
    (fun h => (h.1.pair h.2).post (fun z => B z.1 z.2) (B _).map_zero), hf.jet.bilin hg.jet _⟩

theorem rpd (hf : Full p f r) (hp : Ev (1 ≤ p)) (i : Fin 4) :
    Full p (rpd i f) (r*p) :=
  ⟨(hf.echo.and (hf.reg 1)).mono fun h => h.1.rpd h.2 _, hf.jet.rpd hp _ le_top⟩

theorem pi {ι : Type} [Fintype ι] {v : ℋ (X 4 → ι → E)}
    (h : ∀ i, Full p (fun x => v x i) r) : Full p v r := by
  refine ⟨?_, .pi fun i => (h i).jet⟩
  have he : Ev (∀ i, Echo (fun x => v x i)) := Ev.forall_finite.mpr fun i => (h i).echo
  evt [he]
  exact ⟨funext fun i => (he i).1, fun x => funext fun i => (he i).2 x⟩

end Full

/-! ## Jet embeddings -/

open Red.Sheath (Solid solid_of_ub)

-- Trade frequency cost p in Jet for a crude single bound through order i.

private theorem Jet.solid (hf : Jet n p f r) (hp : Ev (1 ≤ p))
    (i : ℕ) (hi : i ≤ n) :
    Solid N.g i f (r * p^(i : ℝ)) := by
  intro x hx
  have h := (hf x hx).lower hi
  refine ⟨h.uc, fun w hw _ => (h.bound w hw).trans ?_⟩
  simp only [List.map_const', List.prod_replicate]
  have : (w.length : ℝ) ≤ i := by exact_mod_cast hw
  dominance only [hp, len_fact hx, this]

/-- Exchange of order for scale (typical use q ≪ p). -/
theorem Jet.retune (h : ∀ i : ℕ, i ≤ n → Jet i q f (r * (p/q)^i)) :
    Jet n p f r := by
  intro x hx
  refine ⟨fun i hi => (h i hi x hx).uc i le_rfl, fun w hw _ =>
    ((h _ hw x hx).bound w le_rfl).trans ?_⟩
  simp only [List.map_const', List.prod_replicate]
  dominance only [len_fact hx]

variable [FiniteDimensional ℝ E] [FiniteDimensional ℝ G] [FiniteDimensional ℝ Z]
  {t u : ℝ}

/-- Integer-order Sobolev estimate from pointwise estimates. -/
theorem Jet.high (hf : Jet n p f r) (hp : Ev (1 ≤ p)) (he : Ev (Echo f))
    (i : ℕ) (hi : i ≤ n) :
    H i f (r * p^(i : ℝ)) := by
  obtain ⟨b, hb, hf⟩ := (hf.solid hp i hi).ubDom
  exact H.of_ub (he.mono fun h => funext h.2)
    ((he.and hf).mono fun h => ⟨h.1.1, h.2⟩) hb

namespace H

theorem dss (hf : H t f r) :
    Ev (f 0 = 0 ∧ DSS.Bd per t f (Gear.norm per t f)) :=
  hf.has.mono fun h => ⟨h.1, h.2.bd⟩

theorem of_dss (h : Ev (f 0 = 0 ∧ DSS.Bd per t f s))
    (hs : N.g.Dom s r) : H t f r :=
  .of_bd (h.mono fun h => ⟨⟨h.1, h.2.has⟩, h.2.le⟩) hs

private theorem solid (hf : H t f r) {i : ℕ} (ht : 2 + i < t) :
    Solid N.g i f r :=
  fun x hx =>
    (solid_of_ub (n := i) (by norm_num; exact ht)
      (hf.dss.mono fun h => h.2.ub per_pos) x hx).mono hf.norm

theorem sup (hf : H t f r) (ht : 2 < t) : Sup f r :=
  fun x hx => (hf.solid (i := 0) (by simpa) x hx).val

end H

/-- Sobolev embedding into the pointwise derivative estimates. -/
theorem jet_of_h (ht : 2 < t)
    (h : ∀ i : ℕ, i ≤ n → H (t+i) f (r * p^(i : ℝ))) :
    Jet n p f r := by
  refine Jet.retune (q := 1) fun i hi x hx => ?_
  simpa only [div_one, one_div, Real.rpow_natCast] using
    (h i hi).solid (add_lt_add_left ht _) x hx

/-- All-order Sobolev regularity yields a full field at unit scale. -/
theorem full_one (hf : ∀ t, H t f r) : Full 1 f r := by
  refine ⟨(hf 0).echo, jet_of_h (t := 3) priced fun i _ => ?_⟩
  simpa using hf (3+i)

theorem Full.high (hf : Full p f r) (hp : Ev (1 ≤ p)) (ht : 0 ≤ t) :
    H t f (r * p^t) := by
  have h := fun i => hf.jet.high hp hf.echo i le_top
  obtain ⟨i, hi⟩ := exists_nat_ge t
  apply H.between (h 0) (h i) (hp.mono fun h => one_pos.trans_le h) _ hi
  simpa

theorem Full.slow (hf : Full 1 f r) (t : ℝ) : H t f r := by
  simpa using (hf.high (.all le_rfl) (le_max_right t 0)).lower (le_max_left t 0)

theorem Full.has (hf : Full p f r) (t : ℝ) : Ev (Gear.Has per t f) := by
  obtain ⟨i, hi⟩ := exists_nat_ge t
  exact (hf.echo.and (hf.reg i)).mono fun h =>
    ⟨h.1.1, (DSS.has_of_cOn h.1.2 h.2).lower hi⟩

/-! ## Products and derivatives -/

theorem H.map (hf : H t f r) {L : ℋ (E →L[ℝ] G)} (h : N.g.Dom L s) :
    H t (fun x => L (f x)) (r*s) := by
  apply H.of_dss (hf.dss.mono fun h => ⟨by rw [h.1, L.map_zero], h.2.clm _⟩)
  dominance only [hf.norm, h]

theorem H.clm (hf : H t f r) (L : E →L[ℝ] G) :
    H t (fun x => L (f x)) r := by simpa using hf.map (.const L)

theorem H.pair (hf : H t f r) (hg : H t g r) :
    H t (fun x => (f x, g x)) r := by
  apply ((hf.clm (.inl ℝ E G)).add (hg.clm (.inr ℝ E G))).congr
  exact .all (funext fun x => Prod.ext (add_zero _) (zero_add _))

theorem H.pi {ι : Type} [Fintype ι] {v : ℋ (X 4 → ι → E)}
    (h : ∀ i, H t (fun x => v x i) r) : H t v r := by
  classical
  have hj : H t (∑ i, fun x => (Pi.single i (v x i) : ι → E)) r := by
    refine H.sum_fixed _ (fun i _ => ?_)
    exact (h i).clm (.single ℝ (fun _ => E) i)
  apply hj.congr
  refine .all ?_
  intro; ext x i
  simp

theorem H.rpd (hf : H t f r) (hc : Ev (COn 1 f {0}ᶜ)) (i : Fin 4) :
    H (t-1) (rpd i f) r := by
  obtain ⟨C, _, hC⟩ := DSS.bd_rpd 4 E t
  apply H.of_dss ((hf.dss.and hc).mono fun h => ⟨DSS.rpd_zero .., hC h.1.2 h.2 i⟩)
  dominance only [hf.norm]

theorem H.of_rpd (hf : H t f r) (hc : Ev (COn 1 f {0}ᶜ))
    (hd : ∀ i, H t (DSS.rpd i f) r) :
    H (t+1) f r := by
  obtain ⟨C, _, hC⟩ := DSS.bd_of_rpd 4 E t
  obtain ⟨b, _, hb, h⟩ := take_loss
    (fun b => f 0 = 0 ∧ DSS.Bd per (t+1) f (C * (b * |r|))) (by
      intro e he
      have h : Ev (∀ i, Gear.Bd per t (DSS.rpd i f) (powN e * |r|)) :=
        Ev.forall_finite.mpr fun i => (hd i).test he
      evt [hf.test he, hc, h] with hf hc h
      exact ⟨hf.has.1, hC ⟨hf.has.2, hf.le⟩ hc fun i => ⟨(h i).has.2, (h i).le⟩⟩)
  exact .of_dss h (by dominance only [hb])

theorem H.bilin {a b : ℝ} (hf : H a f r) (hg : H b g s)
    (B : E →L[ℝ] G →L[ℝ] Z) (ha : t ≤ a) (hb : t ≤ b)
    (hab : 0 ≤ a+b) (ht : 2 < a+b-t) :
    H t (fun x => B (f x) (g x)) (r*s) := by
  obtain ⟨C, _, hC⟩ := DSS.bd_bilin 4 a b t ha hb hab (by norm_num; exact ht) B
  apply H.of_dss ((hf.dss.and hg.dss).mono fun h =>
    ⟨by rw [h.2.1, (B _).map_zero], hC h.1.2 h.2.2.has.per (h.2.2.ub per_pos)⟩)
  dominance only [hf.norm, hg.norm]

theorem H.slow (hf : H t f r) (hg : Full 1 g s)
    (B : E →L[ℝ] G →L[ℝ] Z) :
    H t (fun x => B (f x) (g x)) (r*s) := by
  apply hf.bilin (hg.slow (|t| + 3)) _ le_rfl
  all_goals linarith only [le_abs_self t, neg_le_abs t, abs_nonneg t]

theorem H.tame {a b : ℋ ℝ} (hf : H t f r) (hg : H t g s)
    (ha : Sup f a) (hb : Sup g b) (B : E →L[ℝ] G →L[ℝ] Z) (ht : 0 < t) :
    H t (fun x => B (f x) (g x)) (max |a*s| |r*b|) := by
  obtain ⟨C, _, hC⟩ := DSS.bd_bilin_tame 4 t ht B
  obtain ⟨u, hu, ha⟩ := ha.bound
  obtain ⟨v, hv, hb⟩ := hb.bound
  refine H.of_dss (s := C * (u * Gear.norm per t g + v * Gear.norm per t f)) ?_ ?_
  · evt [hf.dss, hg.dss, ha, hb] with hf hg ha hb
    exact ⟨by rw [hg.1, (B _).map_zero], hC hf.2 hg.2 ha.1 hb.1 ha.2 hb.2⟩
  · dominance only [hf.norm, hg.norm, hu, hv]

/-- Multiplier estimate from first derivative control. -/
theorem H.lip (hf : H t f r) (hg : Jet 1 p g s) (he : Ev (Echo g))
    (B : E →L[ℝ] G →L[ℝ] Z) (hp : Ev (1 ≤ p)) (ht : |t| ≤ 1) :
    H t (fun x => B (f x) (g x)) (r * s * p^|t|) := by
  obtain ⟨C, _, hC⟩ := DSS.bd_bilin_lip 4 t ht B
  obtain ⟨a, ha, hga⟩ := hg.sup.bound
  obtain ⟨b, hb, hgb⟩ := (hg.solid hp 1 le_rfl).jetDom
  refine H.of_dss (s := C * a^(1-|t|) * b^|t| * Gear.norm per t f) ?_ ?_
  · evt [hf.dss, he, hga, hgb] with hf he hga hgb
    exact ⟨by rw [he.1, (B _).map_zero], hC hf.2 he.2 hgb hga.1 hga.2⟩
  · have h0 : Ev (0 ≤ a) := hga.mono And.left
    have h1 : Ev (0 ≤ b) := hgb.mono fun h => h.nonneg
    have hlo := abs_nonneg t
    -- Abstract away the absolute value to simplify exponent automation.
    generalize |t| = θ at hlo ht ⊢
    dominance only [hf.norm, hp, h0, h1, ha, hb, ht, hlo]

theorem H.sup_mul (hf : H 0 f r) (hg : Sup g s) (hc : Ev (Gear.Has per 4 g))
    (B : E →L[ℝ] G →L[ℝ] Z) :
    H 0 (fun x => B (f x) (g x)) (r*s) := by
  obtain ⟨C, _, hC⟩ := DSS.bd_bilin_lip 4 0 priced B
  simp only [abs_zero, sub_zero, Real.rpow_one, Real.rpow_zero, mul_one] at hC
  obtain ⟨D, _, hD⟩ := DSS.ub_embed 4 G 4 1 priced
  obtain ⟨v, hv, hg⟩ := hg.bound
  refine H.of_dss (s := C * v * Gear.norm per 0 f) ?_ ?_
  · evt [hf.dss, hg, hc] with hf hg hc
    exact ⟨by rw [hc.1, (B _).map_zero],
      hC hf.2 hc.2.per (hD (hc.2.bd.ub per_pos)) hg.1 hg.2⟩
  · dominance only [hf.norm, hv]

/-! ## Scaled product estimate -/

/-- Scaled Sobolev budget, intended for nonnegative orders. -/
structure Scaled (t : ℝ) (p : ℋ ℝ) (f : ℋ (X 4 → E)) (r : ℋ ℝ) : Prop where
  ge : Ev (1 ≤ p)
  lo : H 0 f r
  hi : H t f (r * p^t)

theorem Full.scaled (hf : Full p f r) (hp : Ev (1 ≤ p)) (ht : 0 ≤ t) :
    Scaled t p f r :=
  ⟨hp, by simpa using hf.high hp (le_refl 0), hf.high hp ht⟩

namespace Scaled

theorem mono (hf : Scaled t p f r) (h : N.g.Dom r s) : Scaled t p f s :=
  ⟨hf.ge, hf.lo.mono h, hf.hi.mono (h.mul_right _)⟩

theorem lower (hf : Scaled t p f r) (hu : 0 ≤ u) (ht : u ≤ t) : Scaled u p f r :=
  ⟨hf.ge, hf.lo, H.between (s := 0) (by simpa using hf.lo)
    hf.hi (hf.ge.mono fun h => one_pos.trans_le h) hu ht⟩

theorem congr (hf : Scaled t p f r) (h : Ev (f = f')) : Scaled t p f' r :=
  ⟨hf.ge, hf.lo.congr h, hf.hi.congr h⟩

theorem add (hf : Scaled t p f r) (hg : Scaled t p f' r) : Scaled t p (f+f') r :=
  ⟨hf.ge, hf.lo.add hg.lo, hf.hi.add hg.hi⟩

theorem sub (hf : Scaled t p f r) (hg : Scaled t p f' r) : Scaled t p (f-f') r :=
  ⟨hf.ge, hf.lo.sub hg.lo, hf.hi.sub hg.hi⟩

theorem derivative (hf : Scaled (t+1) p f r) (hc : Ev (COn 1 f {0}ᶜ))
    (ht : 0 ≤ t) (i : Fin 4) :
    Scaled t p (rpd i f) (r*p) := by
  refine ⟨hf.ge, ?_, ?_⟩
  · simpa using (hf.lower zero_le_one (by linarith only [ht])).hi.rpd hc i
  · apply (hf.hi.rpd hc i).weaken (by rw [add_sub_cancel_right])
    dominance only [hf.ge]

end Scaled

omit [Run] [FiniteDimensional ℝ E] [FiniteDimensional ℝ G] [FiniteDimensional ℝ Z] in
theorem rpd_bilin {v : X 4 → E} {w : X 4 → G} (hv : COn 1 v {0}ᶜ) (hw : COn 1 w {0}ᶜ)
    (B : E →L[ℝ] G →L[ℝ] Z) (i : Fin 4) :
    rpd i (fun x => B (v x) (w x)) =
      (fun x => B (rpd i v x) (w x)) + (fun x => B (v x) (rpd i w x)) := by
  funext x
  by_cases hx : x = 0
  · simp [hx, DSS.rpd_zero]
  unfold rpd
  rw [pd_bilinear B i (hv _ hx).diff1 (hw _ hx).diff1]
  simp [smul_add]

namespace Scaled

private theorem bilin_of_smooth (B : E →L[ℝ] G →L[ℝ] Z)
    (j : ℕ) (hf : Scaled j p f r) (hc : Ev (COn ⊤ f {0}ᶜ))
    (hg : Full p g s) :
    Scaled j p (fun x => B (f x) (g x)) (r*s) := by
  induction j generalizing f g r s with
  | zero =>
    have h := hf.lo.sup_mul hg.sup (hg.has 4) B
    exact ⟨hf.ge, h, by simpa⟩
  | succ j ih =>
    rw [Nat.cast_succ] at hf ⊢
    have hj := hf.lower (Nat.cast_nonneg j) (le_add_of_nonneg_right zero_le_one)
    have h := ih hj hc hg
    have hc1 : Ev (COn 1 f {0}ᶜ) := hc.mono fun h x hx => (h x hx).lower le_top
    refine ⟨hf.ge, h.lo, H.of_rpd ?_ ?_ ?_⟩
    · exact h.hi.mono (by dominance only [hf.ge])
    · evt [hc1, hg.reg 1] with hv hw
      intro x hx
      exact (B.contDiff.contDiffAt.comp x (hv x hx)).clm_apply (hw x hx)
    · intro i
      have hcd : Ev (COn ⊤ (rpd i f) {0}ᶜ) :=
        hc.mono fun h x hx => (contDiffAt_len hx).smul ((h x hx).pd i le_top)
      have h1 := ih (hf.derivative hc1 (Nat.cast_nonneg j) i) hcd hg
      have h2 := ih hj hc (hg.rpd hf.ge i)
      apply H.congr (H.add (h1.hi.mono ?_) (h2.hi.mono ?_))
      · exact (hc1.and (hg.reg 1)).mono fun h => (rpd_bilin h.1 h.2 B i).symm
      all_goals dominance only [hf.ge]

private theorem approx (hf : Scaled t p f r) (ht : 0 ≤ t) :
    ∃ v : ℋ (X 4 → E), Scaled t p v r ∧ Ev (COn ⊤ v {0}ᶜ) ∧ H t (v-f) (r / p^3) := by
  have h : Ev (∃ v, COn ⊤ v {0}ᶜ ∧ Gear.Bd per t (v-f) (Gear.norm per 0 f / p^3)) := by
    evt [hf.ge, hf.hi.has] with hp hf
    have hp0 := one_pos.trans_le hp
    rcases (Gear.norm_nonneg per 0 f).eq_or_lt with hz | hz
    · have he := ((hf.lower ht).2.hnorm_eq_zero per_pos hf.1).mp hz.symm
      refine ⟨0, fun _ _ => contDiffAt_const, ?_⟩
      rw [← hz, zero_div, he, sub_self]
      exact Gear.bd_zero ..
    · obtain ⟨v, hv, _, hc, h⟩ := hf.2.approx (div_pos hz (pow_pos hp0 3))
      exact ⟨v, hc, ⟨by simpa [hf.1], h.has⟩, h.le⟩
  obtain ⟨v, hv⟩ := Ev.exists_iff.mp h
  have hv' : H t (v-f) (r / p^3) :=
    .of_bd (hv.mono And.right) (by dominance only [hf.lo.norm])
  have hh : Scaled t p (v-f) r :=
    ⟨hf.ge, hv'.weaken ht (by dominance only [hf.ge]),
      hv'.mono (by dominance only [hf.ge, ht])⟩
  exact ⟨v, (hh.add hf).congr (.all (sub_add_cancel ..)), hv.mono And.left, hv'⟩

/-- Product of a scaled Sobolev field and a full field at the same frequency.
The error of regularization can use a cruder bound losing three derivatives. -/
theorem bilin (hf : Scaled t p f r) (hg : Full p g s)
    (B : E →L[ℝ] G →L[ℝ] Z) (ht : ∃ i : ℕ, t = i) :
    Scaled t p (fun x => B (f x) (g x)) (r*s) := by
  refine ⟨hf.ge, hf.lo.sup_mul hg.sup (hg.has 4) _, ?_⟩
  obtain ⟨i, rfl⟩ := ht
  have hi : (0 : ℝ) ≤ i := Nat.cast_nonneg i
  obtain ⟨v, hv, hc, he⟩ := hf.approx hi
  have hg' := hg.high hf.ge (add_nonneg hi (by norm_num : (0 : ℝ) ≤ 3))
  have herr := he.bilin hg' B le_rfl (by linarith only [hi]) (by linarith only [hi])
    (by linarith only [hi])
  apply ((bilin_of_smooth B i hv hc hg).hi.sub (herr.mono ?_)).congr
  · exact .all (funext fun x => by simp)
  · dominance only [hf.ge]

end Scaled

end

variable [Run] {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {f : ℋ (X 4 → E)} {r : ℋ ℝ}

/-! ## Frequency cuts -/

open DSS (low dy level)

omit [Run] in
private theorem ready10 : DSS.Ready 4 0 10 := by unfold DSS.Ready; norm_num

omit [Run] in
theorem has_low {k : ℕ} {v : X 4 → E} (h : Gear.Has k 10 v)
    {p : ℝ} (hp : 1 ≤ p) (t : ℝ) :
    Gear.Has k t (low p v) :=
  ⟨DSS.op_zero .., h.2.low ready10 hp t⟩

namespace H
variable {t u : ℝ} {p : ℋ ℝ}

private theorem shift (hf : H t f r) (h : Ev (Gear.Has per 10 f))
    (A : ℋ ((X 4 → E) → X 4 → E)) (C : ℝ)
    (cost : Ev (DSS.PassCost 10 t u A (C * p^(u-t))))
    (hz : Ev (f 0 = 0 → A f 0 = 0)) :
    H u (A f) (r * p^(u-t)) := by
  suffices hb : Ev (Gear.Bd per u (A f) (C * p^(u-t) * Gear.norm per t f)) from
    .of_bd hb (by dominance only [hf.norm])
  evt [cost, h, hf.has, hz] with c h hf hz
  exact and_assoc.mpr ⟨hz hf.1, c.bd h.2 hf.2.bd⟩

theorem low (hf : H t f r) (h : Ev (Gear.Has per 10 f))
    (hp : Ev (1 ≤ p)) (htu : t ≤ u) :
    H u (low p f) (r * p^(u-t)) := by
  obtain ⟨C, _, lo, _⟩ := DSS.uniform_pass E ready10 t u
  exact hf.shift h _ C (hp.mono (lo htu p)) (.all fun _ => DSS.op_zero ..)

theorem high (hf : H t f r) (h : Ev (Gear.Has per 10 f))
    (hp : Ev (1 ≤ p)) (htu : u ≤ t) :
    H u (f - DSS.low p f) (r * p^(u-t)) := by
  obtain ⟨C, _, _, hi, _⟩ := DSS.uniform_pass E ready10 t u
  refine hf.shift h (fun f => f - DSS.low p f) C (hp.mono (hi htu p)) ?_
  evt []
  exact fun e => sub_eq_zero.mpr (e.trans (DSS.op_zero ..).symm)

theorem dy (hf : H t f r) (h : Ev (Gear.Has per 10 f))
    (i : ℋ ℕ) (u : ℝ) :
    H u (DSS.dy i f) (r * level i ^ (u-t)) := by
  obtain ⟨C, _, _, _, l⟩ := DSS.uniform_pass E ready10 t u
  exact hf.shift h _ C (.all (l i)) (.all fun _ => DSS.op_zero ..)

end H

variable [Cut]

omit [Run] in
theorem U_ge [Trial] : 1 ≤ U := DSS.level_one _

omit [Run] in
theorem U_le [Trial] : U ≤ powN Uexp :=
  DSS.index_le (Real.one_le_rpow one_lt_freq.le (by price only [beta_info]))

theorem U_mag : N.Mag Uexp U := by
  have h : Ev (1 ≤ U) := .all U_ge
  have hp : Ev (0 < U) := h.mono fun h => one_pos.trans_le h
  have h₁ : Ev (U ≤ powN Uexp) := .all U_le
  have h₂ : Ev (powN Uexp < U * 2) := .all (DSS.index_large _)
  have hf : Ev (0 < freq) := .all freq_pos
  dominance only [N_eq, hf, hp, h₁, h₂]

theorem U_facts : Ev (0 < U) ∧ N.Mag Uexp U :=
  ⟨.all (one_pos.trans_le U_ge), U_mag⟩

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Close
