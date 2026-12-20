module

public import OAI.NumberTheory.BSD.RADCOM.C10.Qry.Trial
public import OAI.NumberTheory.BSD.RADCOM.C10.Qry.Presentation
import OAI.NumberTheory.BSD.RADCOM.C10.Rec.Star
import OAI.NumberTheory.BSD.RADCOM.C10.PP.InstallJoint
import OAI.NumberTheory.BSD.RADCOM.Cat.Length.Map

/-!
# Inner query sequences

Uniformity by arbitrary diagonal,
pressure/difference formulas,
and rank-preservation on inner index for H pulses.
All the Seq rules apart from witnesses.
-/

public section
namespace OAI.NumberTheory.BSD.RADCOM.C10
open Sheet OAI.NumberTheory.HeckeWeil.AR Filter Topology

lemma NW.total_of_all {p : NW × ℕ → Prop} (Uj : Ultrafilter ℕ)
    (h : ∀ j : NW → ℕ, ∀ᶠ i in (NW.ul : Filter NW), p (i, j i)) :
    ∀ᶠ ij in (NW.total Uj : Filter _), p ij := by
  classical
  let j i := Classical.epsilon fun k => ¬p (i,k)
  rw [NW.total, fubiniOn.eventually]
  filter_upwards [h j] with i hi
  refine .of_forall fun k => by_contra fun hk => ?_
  exact Classical.epsilon_spec (p := fun k => ¬p (i,k)) ⟨k,hk⟩ hi

lemma NW.tendsto_total_of_all {α : Type*} {f : NW × ℕ → α} (Uj : Ultrafilter ℕ)
    {l : Filter α} (h : ∀ j : NW → ℕ, Tendsto (fun i => f (i,j i)) NW.ul l) :
    Tendsto f (NW.total Uj) l :=
  tendsto_iff_forall_eventually_mem.mpr (fun _ hs => NW.total_of_all Uj fun j => h j hs)

namespace Room
variable {G : QGroup} {I₀ I : Type}

/-- Diagonal pulses of a configuration. -/
@[expose] noncomputable def pulseSeq (q : Cfg G NW) (j : NW → ℕ) : Signal where
  val i := q.pulse i (j i)
  norm_bdd := by
    simp only [Cfg.q_pulse]
    exact q.actual_bdd
  offset_bdd := by
    obtain ⟨c,h⟩ := q.pulse_offset_bdd 0
    exact ⟨c, fun _ => h _ _ (Nat.cast_nonneg _)⟩

lemma pulseSeq_q (q : Cfg G NW) (j : NW → ℕ) :
    (pulseSeq q j).q = q.value NW.ul := by
  apply tendsto_nhds_unique (pulseSeq q j).tendsto_q
  simpa only [pulseSeq, Cfg.q_pulse] using q.tendsto NW.ul

lemma pulseSeq_zero (q : Cfg G NW) (h : q.value NW.ul = 0) (j : NW → ℕ) :
    pulseSeq q j = 0 :=
  Signal.ext (funext fun i => show q.pulse i (j i) = 0 by
    rw [← Pulse.q_eq_zero, Cfg.q_pulse, q.actual_eq_zero NW.ul]
    exact h)

lemma sigCol_pulseSeq [Finite I] (q : I → Cfg G NW) (j : NW → ℕ) :
    sigCol (fun k => pulseSeq (q k) j) = Cfg.probe NW.ul q :=
  QMat.ext fun _ _ => pulseSeq_q ..

section
variable [Fintype I] [Fintype I₀] {q : I → Cfg G NW} {x : QCol I₀} {e : I₀ ↪ I}

lemma probe_pull (hq : Cfg.probe NW.ul q = (QMat.select e).adj * x) :
    QMat.select e * Cfg.probe NW.ul q = x := by
  rw [hq, ← QMat.mul_assoc, QMat.select_mul_adj e.injective, QMat.one_mul]

lemma probe_value (hq : Cfg.probe NW.ul q = (QMat.select e).adj * x) (k) :
    (q (e k)).value NW.ul = x k () := by
  rw [← probe_pull hq, QMat.select_mul_apply]
  rfl

lemma probe_support (hq : Cfg.probe NW.ul q = (QMat.select e).adj * x)
    (j : NW → ℕ) (k) (hk : k ∉ Set.range e) : pulseSeq (q k) j = 0 := by
  classical
  have hne (i) : e i ≠ k := fun h => hk ⟨_,h⟩
  apply pulseSeq_zero
  change Cfg.probe NW.ul q k () = 0
  rw [hq, QMat.mul_apply]
  simp [QMat.adj_apply, QMat.select_apply, hne]

end

variable {W : Coh} [W.Core] {a : ℕ} (r : Room W G a)
    [UPTheory] [r.Good]

theorem toLen (Uj : Ultrafilter ℕ) (d : Desk) (q : d.I → Cfg G NW) :
    Tendsto (fun ij => len (r.zCut d q ij)) (NW.total Uj)
      (𝓝 (len (d.core r.limit))) :=
  NW.tendsto_total_of_all Uj fun j => r.tendsto_len_zone d (fun k => pulseSeq (q k) j)

omit [UPTheory] [r.Good] in
theorem toDev [r.Moments] (Uj : Ultrafilter ℕ) (d : Desk) (hd : d.P.base.PosDef)
      (q : d.I → Cfg G NW)
      {y : NW → W.N.Ob} (hy : UP.Fits NW.ul y) :
    Tendsto (fun ij => (r.zDeg d q ij (y ij.1)).slope.dev 0)
      (NW.total Uj) (𝓝 0) :=
  NW.tendsto_total_of_all Uj fun j =>
    Moments.testD_dev (r := r) d hd (fun k => pulseSeq (q k) j) hy

section
variable (Uj : Ultrafilter ℕ) [FreeUl Uj] [Fintype I] {q : I → Cfg G NW}
    (hq : ∀ k, (q k).IsH) (i : NW) (t : I ↪ ℕ) (A : Atom I)
include hq

/-- An H query has negligible atom rank loss on the inner index. -/
lemma tendsto_query_H :
    Tendsto (fun j : ℕ => len (r.query i t A (fun k => (q k).pulse i j))) Uj
      (𝓝 (len ((r.kit i).atom t A))) := by
  refine tendsto_order.2 ⟨?_, fun b hb => .of_forall fun j => ?_⟩
  · intro b hb
    obtain ⟨C,hC⟩ := (Set.finite_range (fun k => ‖(q k).actual i‖)).bddAbove
    obtain ⟨K,h⟩ := r.query_loss i t A C (sub_pos.mpr hb)
    have hst : ∀ᶠ j in (Uj : Filter ℕ), K ≤ ((j : ℕ) : ℝ) :=
      FreeUl.le_atTop Uj (tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop K))
    filter_upwards [hst] with j hj
    apply (sub_lt_sub_iff_left (len ((r.kit i).atom t A))).mp
    apply h
    · intro k
      rw [Cfg.q_pulse]
      exact hC ⟨k,rfl⟩
    · intro k
      rw [Cfg.pulse_eq_of_isH _ NW.ul (hq k)]
      intro hk
      rw [Pulse.offset_make (fun h => hk (by rw [h, Pulse.make_zero]))]
      exact hj
  · have he := W.νη.len_cut (W.νη.dom_all _) ((r.kit i).atom_le t A)
    exact lt_of_le_of_lt ((len_mono (r.query_le ..)).trans_eq he) hb

end

theorem toLen_H (Uj : Ultrafilter ℕ) [FreeUl Uj] (d : Desk)
      {q : d.I → Cfg G NW} (hq : ∀ k, (q k).IsH) (i : NW) :
    Tendsto (fun j => len (r.zCut d q (i,j))) Uj
      (𝓝 (len (d.core (r.kit i)))) := by
  rw [d.core_eq]
  exact r.tendsto_query_H Uj hq i _ _

variable [r.limit.PPLaw]

theorem toPressure [r.Moments] [r.limit.PPRank] [r.limit.RawPress] [r.limit.PPLL]
      (Uj : Ultrafilter ℕ)
      {I₀ I : Type} [Fintype I₀] [Fintype I]
      {P₀ : Pins I₀} {P : Pins I} {c : Ctx P} {X} (hx : P.Legal X) (hc : c.Weighs X)
      {q : c.I → Cfg G NW} {x : QCol I}
      (hq : Cfg.probe NW.ul q = (QMat.select c.incl.anc).adj * x)
      {e : PinEmb P₀ P} (he : Function.Surjective e.pin) (hz : QMat.select e.anc * x = 0)
      {Y : r.limit.N.Ob} {y : NW → W.N.Ob}
      (hy : UP.Fits NW.ul y) (hY : UP.ob NW.ul y = Y)
      {ι : Type} [Fintype ι] {p : Pens ι (Term r.limit P₀ Y)}
      (hp : p.Nonneg) (t : ℝ)
      {us : ι → NW → W.N.Cut}
      (hu : ∀ k, r.RepCut c.toDesk y (us k) ((p.tgt k).eval (c.restrict e))) :
    Tendsto (fun ij => (r.zDeg c.toDesk q ij (y ij.1)).P (realPens p.w us ij.1) t)
      (NW.total Uj) (𝓝 (len (c.core r.limit) *
        r.limit.W (X.select e.anc) (QMat.select e.anc * (X.mat * x)) p t)) := by
  refine NW.tendsto_total_of_all Uj ?_
  intro j
  let σ k := pulseSeq (q k) j
  have hf : e.Fresh (σ ∘ c.incl.anc) := by
    refine ⟨he, fun k => pulseSeq_zero _ ?_ _⟩
    rw [probe_value hq, ← QMat.select_mul_apply, hz]
    rfl
  have hs : sigCol (σ ∘ c.incl.anc) = x := by
    rw [sigCol_comp, sigCol_pulseSeq, probe_pull hq]
  rw [← hs, ← Kit.R_eq_W hx hf hp]
  apply r.testD_pressure hx hc σ (probe_support hq j) ⟨hy,hY⟩ (p := p.map (·.lift e)) hp t
  intro k
  change r.RepCut _ _ _ (((p.tgt k).lift e).eval c)
  rw [Term.eval_lift]
  exact hu k

variable [Fintype I] {ι : Type} [Fintype ι] {P : Pins I}
    {c : Ctx P} {Y : r.limit.N.Ob}

omit [r.limit.PPLaw] in
private lemma trial_push (c : Ctx P) (v : Ind I) (p : Pens ι (Term r.limit P Y))
    (lo : ι → ℝ) (V : r.limit.N.Cut) (ℓ : ℝ) :
    r.limit.trial (c.board r.limit) Y v 0 ((r.limit.query P v 0).eval c)
      ((p.map (·.eval c)).push ℓ V) (Sum.elim lo 0) =
      (r.limit.star v 0 p lo).eval c ⊓
      ((c.board r.limit).id * (Y.id * r.limit.project v 0 0 ℓ)).comap
        (V * (r.limit.window v 0 0 ℓ).full) := by
  rw [Kit.trial, Kit.eval_star, Kit.eval_session, ← mul_assoc]
  apply eq_of_forall_le_iff
  intro S
  rw [le_inf_iff, le_meets_iff, le_meets_iff, Sum.forall, ← and_assoc]
  refine and_congr Iff.rfl ?_
  rw [Unique.forall_iff]
  change S ≤ (_ * r.limit.project v 0 0 (0+ℓ)).comap
      (V * (r.limit.window v 0 0 (0+ℓ)).full) ↔ _
  rw [zero_add]

private lemma tendsto_push {X} (hc : c.Weighs X) {σ : c.I → Signal}
    (hσ : ∀ k ∉ Set.range c.incl.anc, σ k = 0) {y} (hy : UP.RepOb y Y)
    {v : Ind I} (hv : v.ask = σ ∘ c.incl.anc)
    {t ℓ : ℝ} (hb : v.b = r.limit.M X v.col + t)
    {p : Pens ι (Term r.limit P Y)} {lo : ι → ℝ}
    (fit : Fits (Sum.elim lo 0) (Sum.elim p.w (fun _ : Unit => ℓ)) v.h)
    {us : ι → NW → W.N.Cut}
    (hu : ∀ k, r.RepCut c.toDesk y (us k) ((p.tgt k).eval c))
    {w V} (hw : r.RepCut c.toDesk y w V) :
    Tendsto (fun i => (r.testD c.toDesk i (ask σ i) (y i)).P
      ((realPens p.w us i).push ℓ (W.νη.cut (w i))) t) NW.ul
      (𝓝 (len ((r.limit.star v 0 p lo).eval c ⊓
        ((c.board r.limit).id * (Y.id * r.limit.project v 0 0 ℓ)).comap
          (V * (r.limit.window v 0 0 ℓ).full)))) := by
  rw [← r.trial_push]
  refine (r.pressure_trial hc hσ hy hv hb fit (us := Sum.elim us (fun _ => w))
    (by rintro (k|k); exact hu k; exact hw) 0).congr fun i => ?_
  congr 2
  exact Pens.ext rfl (funext (by rintro (_|_) <;> rfl))

theorem toStar {I : Type} [Fintype I] {P : Pins I}
      (x : QCol I) {Y : r.limit.N.Ob} {m : ℝ} (hm : 0 ≤ m)
      {ι : Type} [Fintype ι] {p : Pens ι (Term r.limit P Y)} (hp : p.Nonneg)
      {ℓ t : ℝ} (hℓ : 0 < ℓ) (ht : ℓ < t) :
    ∃ (L : r.limit.N.Ob) (Z : Term r.limit P (Y * L)), L.rk = ℓ ∧
      ∀ (Uj : Ultrafilter ℕ) [FreeUl Uj]
        {c : Ctx P} {X}, P.Legal X → c.Weighs X → r.limit.M X x = m →
        ∀ {q : c.I → Cfg G NW},
        Cfg.probe NW.ul q = (QMat.select c.incl.anc).adj * x →
        (∀ k i (j : ℕ), (q k).pulse i j = .make (Cfg.probe NW.ul q k ()) 0) →
        ∀ {y : NW → W.N.Ob}, UP.Fits NW.ul y → UP.ob NW.ul y = Y →
        ∀ {us : ι → NW → W.N.Cut},
        (∀ k, r.RepCut c.toDesk y (us k) ((p.tgt k).eval c)) →
        ∀ {v : NW → W.N.Cut} {V}, r.RepCut c.toDesk y v V →
        Tendsto (fun ij =>
          let D := r.zDeg c.toDesk q ij (y ij.1)
          let p' := realPens p.w us ij.1
          D.P (p'.push ℓ (W.νη.cut (v ij.1))) t - D.P (p'.push ℓ ⊥) t)
          (NW.total Uj) (𝓝 (len (Z.eval c ⊓ V * L.full))) := by
  let v : Ind I :=
    ⟨fun k => Signal.const (.make (x k ()) 0), m+t, max _ (ℓ+p.mass),
      add_nonneg hm (hℓ.trans ht).le, le_max_left _ _⟩
  obtain ⟨lo, fit⟩ := Fits.pack_extra (h := v.h) hp hℓ.le (le_max_right _ _)
  refine ⟨_, r.limit.starImage v 0 p lo 0 ℓ, ?_, ?_⟩
  · rw [r.limit.rk_window v 0 hℓ.le, sub_zero]
    change ℓ - 0 ≤ m+t
    linarith
  intro Uj _ c X _ hc hx q hq hpulse y hy hY us hu w V hw
  refine NW.tendsto_total_of_all Uj fun j => ?_
  let σ k := pulseSeq (q k) j
  have hv : v.ask = σ ∘ c.incl.anc := by
    apply funext; intro k
    apply Signal.ext
    apply funext; intro i
    change Pulse.make (x k ()) 0 = (q (c.incl.anc k)).pulse i (j i)
    rw [hpulse, Cfg.probe_apply, probe_value hq]
  have hb : v.b = r.limit.M X v.col + t := by
    rw [Ind.col_eq, hv, sigCol_comp, sigCol_pulseSeq, probe_pull hq, hx]
  have hbot : r.RepCut c.toDesk y (fun _ => ⊥) ⊥ :=
    ⟨.of_forall fun _ => bot_le, UP.cut_bot ..⟩
  have h₁ := r.tendsto_push hc (probe_support hq j) ⟨hy,hY⟩ hv hb fit hu hw
  have h₂ := r.tendsto_push hc (probe_support hq j) ⟨hy,hY⟩ hv hb fit hu hbot
  rw [W.νη.cut_bot, Rectangle.bot_mul] at h₂
  rw [Kit.len_starImage_inf _ _ _ _ _ _ _ (Kit.project_on ..)]
  exact h₁.sub h₂

end Room
end OAI.NumberTheory.BSD.RADCOM.C10
