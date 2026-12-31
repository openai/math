module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.Folio.Admissible
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.Folio.Glass
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.Folio.Regular
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.Folio.Slices
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.SlopesIn
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.Slope
import OAI.NumberTheory.Langlands.Score.ScoreAffine

/-!
# Modelable flags are admissible

Via screening cuts both ways, then rounding HN.
-/

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.Folio

open Arith Filter
open scoped Ac _root_.Topology NNReal

variable {R : Arith}

private theorem caught [Compatible R] (a b c : R.Bundle)
    (ha : a.BoundedSlopes) (hc : c.BoundedSlopes)
    {f : Mor a.obj b.obj} {g : Mor b.obj c.obj}
    (hf : (a.map b f).range = ⊤) (hg : g.Monic) :
    b.BoundedSlopes := by
  rw [Bundle.boundedSlopes_iff_bounded] at ha hc ⊢
  obtain ⟨s,_,ha,_⟩ := ha
  obtain ⟨_,t,_,hc⟩ := hc
  refine ⟨s,t,fun u => ?_,fun u => ?_⟩
  · apply le_trans _ (a.map_hn b f u)
    apply le_trans _ ((a.map b f).push_mono (ha u))
    by_cases h : u ≤ s <;> simp [Score.ge_constant,h,hf]
  · have hu := hc u
    rw [Score.ge_constant] at hu ⊢
    split
    · exact le_top
    rw [ite_eq_right (by assumption)] at hu
    apply (Bundle.monic_map_iff b c g |>.mpr hg).push_le_push.mp
    apply le_trans (b.map_hn c g u)
    rwa [Mor.push_bot]

private structure Screen (x : R.Bundle) (U : x.Cut) : Prop where
  onto : ∃ a : R.Bundle, ∃ f : Mor a.obj x.obj,
    a.BoundedSlopes ∧ (a.map x f).range = U
  out : ∃ b : R.Bundle, ∃ g : Mor x.obj b.obj,
    b.BoundedSlopes ∧ (x.map b g).ker = U

variable {x : R.Bundle}

private theorem rat {U} (h : Screen x U) : x.Rational U := by
  obtain ⟨_,_,_,rfl⟩ := h.onto
  exact Bundle.rational_range ..

private theorem covers {U} (h : Screen x U) :
    ∃ a : R.Bundle, ∃ f : Mor a.obj (rat h).subbundle.obj,
      a.BoundedSlopes ∧ (a.map (rat h).subbundle f).range = ⊤ := by
  obtain ⟨a,f,ha,e⟩ := h.onto
  have l : f.range ≤ x.sat U := (rat h).le_sat_iff.mpr (by
    rw [Bundle.fiber_range a x, e])
  refine ⟨a, (x.sat U).lift f l, ha, ?_⟩
  apply U.incl_monic.push_injective
  erw [Mor.push_top, Sb.range_incl, ← Mor.range_seq, ← (rat h).subbundle_map,
    ← Bundle.map_seq,Sb.lift_incl]
  exact e

private theorem inserts {U} (h : Screen x U) :
    ∃ b : R.Bundle, ∃ g : Mor (x.sat U).quot b.obj,
      b.BoundedSlopes ∧ g.Monic := by
  obtain ⟨b,g,hb,rfl⟩ := h.out
  rw [Bundle.sat_ker]
  exact ⟨b,_,hb,g.quotKerIsoRange.hom_monic.seq g.range.incl_monic⟩

private theorem shelter [Compatible R] {U V} (h : Screen x U) (k : Screen x V) :
    Sheltered R (shard x U V) := by
  let m := (x.sat V).incl ≫ₐ (x.sat U).proj
  obtain ⟨a,f,ha,hf⟩ := covers k
  obtain ⟨b,g,hb,hg⟩ := inserts h
  have mono := m.range.incl_monic.seq hg
  have : IsBundle m.range.obj := IsBundle.of_monic mono
  let c := Bundle.of m.range.obj
  refine ⟨c,caught a c b ha hb (f := f ≫ₐ m.factor) ?_ mono,⟨.refl _⟩⟩
  erw [Bundle.map_seq _ (rat k).subbundle, Mor.range_seq,hf,Mor.push_top]
  exact ((rat k).subbundle.epic_map c m.factor_epic).range

variable [Compatible R] {y : R.Bundle}

private theorem hn_screen (hx : x.BoundedSlopes) (t : ℝ) :
    Screen x (x.hn.ge t) := by
  have h := apt hx
  have r := h.rational t
  refine ⟨⟨_, _, h.sub t, (congrArg Mor.range r.subbundle_map).trans (Sb.range_incl _)⟩,
    ⟨_, _, h.quotient t, (congrArg Mor.ker r.quotBundle_map).trans (Sb.ker_proj _)⟩⟩

private theorem Screen.carry {U} (h : Screen x U)
    (i : IsoA x.gen y.gen) {D E}
    (hd : x.Budget y i.hom D) (he : y.Budget x i.inv E) :
    Screen y (i.hom.push U) := by
  have : SlideHN R := slideReady
  constructor
  · obtain ⟨a,f,ha,hf⟩ := h.onto
    have ht : (a.twist (-D)).Integral y (a.map x f ≫ₐ i.hom) := by
      rw [← Bundle.budget_zero, Bundle.budget_twist_left, sub_neg_eq_add]
      exact (Bundle.integral_map _ _ f).budget.seq hd
    obtain ⟨g,hg⟩ := ht
    refine ⟨_,g,twist_bounds ha _,?_⟩
    rw [hg,Mor.range_seq,hf]
  · obtain ⟨b,g,hb,hg⟩ := h.out
    obtain ⟨f,hf⟩ := he.seq (Bundle.integral_map _ b g).budget
    refine ⟨_,f,twist_bounds hb _,?_⟩
    rw [hf,Mor.ker_seq,hg,i.push_eq_pull]

/-! From screening cuts to admissibility by rounding -/

variable {F : Badge x}

private theorem fences (hb : F.Bounded) {d : ℝ} (hd : 0 < d) :
    ∃ l u : ℤ, l ≤ u ∧ F.ge (l*d) = ⊤ ∧ F.ge (u*d) = ⊥ := by
  obtain ⟨a,b,ha,hb⟩ := hb
  obtain ⟨l,hl⟩ := exists_int_lt (a / d)
  obtain ⟨u,hu⟩ := exists_int_gt (max (l : ℝ) (b / d))
  refine ⟨l,u,by exact_mod_cast ((le_max_left _ _).trans hu.le),top_unique ?_,bot_unique ?_⟩
  · simpa [Score.ge_constant, ((lt_div_iff₀ hd).mp hl).le] using ha (l*d)
  · have e := (div_lt_iff₀ hd).mp (lt_of_le_of_lt (le_max_right _ _) hu)
    simpa [Score.ge_constant, not_le.mpr e] using hb (u*d)

private theorem stair_score (F : Badge x) {d : ℝ} (hd : 0 < d) :
    ∃ G : Badge x, Near (.refl _) G F d ∧ ∀ t, G.ge t = F.ge (⌈t/d⌉*d) := by
  let r := fun t : ℝ => (⌈t/d⌉ : ℝ)*d
  have le' (t : ℝ) : t ≤ r t := (div_le_iff₀ hd).mp (Int.le_ceil _)
  have sub (t : ℝ) : r t - d < t :=
    sub_lt_iff_lt_add.mpr ((mul_lt_mul_of_pos_right (Int.ceil_lt_add_one (t/d)) hd).trans_eq
      (by rw [add_mul,div_mul_cancel₀ _ hd.ne',one_mul]))
  have below (t) : r (t-d) ≤ t :=
    (sub_lt_sub_iff_right d |>.mp (sub _)).le
  have mono : Monotone r :=
    fun _ _ h => mul_le_mul_of_nonneg_right (Int.cast_le.mpr
      (Int.ceil_mono (div_le_div_of_nonneg_right h hd.le))) hd.le
  have cont (t) : ∃ s < t, r t ≤ r s := by
    obtain ⟨s,a,b⟩ := exists_between (sub t)
    refine ⟨s,b,mul_le_mul_of_nonneg_right (Int.cast_le.mpr ?_) hd.le⟩
    rw [← show ⌈t/d⌉ - 1 < ⌈s/d⌉ ↔ ⌈t/d⌉ ≤ ⌈s/d⌉ by omega, Int.lt_ceil, Int.cast_sub, Int.cast_one, lt_div_iff₀ hd,
      sub_mul, one_mul]
    exact a
  let G : Badge x :=
    { ge := fun t => F.ge (r t)
      ge_eq := fun t => by
        refine le_antisymm (le_iInf₂ fun s h => F.ge_antitone (mono h.le)) ?_
        obtain ⟨s,h,le⟩ := cont t
        exact iInf₂_le_of_le s h (F.ge_antitone le)
      iSup_ge_eq_top := top_unique (by
        rw [← F.iSup_ge_eq_top]
        exact iSup_le fun t => le_iSup_of_le (t-d) (F.ge_antitone (below t)))
      iInf_ge_eq_bot := bot_unique (by
        rw [← F.iInf_ge_eq_bot]
        exact le_iInf fun t => iInf_le_of_le t (F.ge_antitone (le' t))) }
  refine ⟨G, ⟨fun t => ?_, fun t => ?_⟩, fun _ => rfl⟩
  · erw [Mor.aid_push]
    exact F.ge_antitone ((sub_le_self t hd.le).trans (le' t))
  · erw [Mor.aid_push]
    exact F.ge_antitone (below t)

private theorem Screen.admissible (hb : F.Bounded) (h : ∀ t, Screen x (F.ge t)) :
    Admissible F := by
  intro d hd
  obtain ⟨l,u,lu,hl,hu⟩ := fences hb hd
  obtain ⟨G,hg,ge⟩ := stair_score F hd
  let cut (z : ℤ) := F.ge (z*d)
  have anti : Antitone cut := fun _ _ e =>
    F.ge_antitone (mul_le_mul_of_nonneg_right (Int.cast_le.mpr e) hd.le)
  change cut u = _ at hu
  change cut l = _ at hl
  refine ⟨G, (u-l).toNat, fun i => cut (u-i), ?_, hg⟩
  refine
    { bounded := hg.bounded hb
      rational := fun _ _ => rat (h _)
      bot := by rw [Nat.cast_zero, sub_zero, hu]
      top := by rw [show u - ↑(u-l).toNat = l by omega, hl]
      chain := fun i _ => anti (by omega)
      slices := fun _ _ => shelter (h _) (h _)
      covers := fun s => ?_ }
  rw [ge]
  generalize (⌈s/d⌉ : ℤ) = z
  rcases le_total z l with zl|lz
  · refine ⟨_,le_rfl,?_⟩
    rw [show u - ↑(u-l).toNat = l by omega]
    exact le_antisymm (by rw [hl]; exact le_top) (anti zl)
  rcases le_total u z with uz|zu
  · refine ⟨0,Nat.zero_le _,?_⟩
    rw [Nat.cast_zero, sub_zero]
    exact le_antisymm (anti uz) (by rw [hu]; exact bot_le)
  exact ⟨(u-z).toNat, by omega, congrArg cut (by omega)⟩

variable {W : Set R.Place}

private theorem step {m : Facsimile W x} {n e} (h : Models m n F e) :
    ∃ G, Admissible G ∧ Near (.refl _) G F e := by
  let i := (R.bound W).gen.iso m.iso
  let H := hue m.obj (shrink n)
  have he : Near i H (i.score H) 0 := Mor.scoreCost_iso rfl
  refine ⟨_, Screen.admissible
    (he.symm.bounded (bounded_hue h.bounded _)) ?_, by simpa [i] using! he.symm.trans h.near⟩
  intro t
  erw [i.ge_score]
  have cp : 0 < (shrink n : ℝ) := by unfold shrink; positivity
  obtain ⟨_,_,hp⟩ := m.iso.hom.property.effective
  obtain ⟨_,_,hq⟩ := m.iso.inv.property.effective
  have s : Screen m.obj (H.ge t) := by
    rw [Score.ge_scale _ cp]
    exact hn_screen h.bounded _
  exact s.carry i hp hq

/-- Modelability, used to construct the prices, does not enlarge the class
of admissible flags. Converse in this setting: `Schedule.covers`. -/
public theorem Modelable.admissible (h : Modelable W F) : Admissible F := by
  intro d hd
  obtain ⟨_,e,lim,ha⟩ := h
  obtain ⟨i,hi⟩ := (lim.eventually (gt_mem_nhds hd)).exists
  obtain ⟨_,adm,k⟩ := step (ha i)
  obtain ⟨_,_,_,hs,hg⟩ := adm (d-e i) (sub_pos.mpr hi)
  exact ⟨_,_,_,hs,by simpa using hg.trans k⟩

/-! ## Single-place approximation -/

private theorem Admissible.probeable (h : Admissible F) : Probeable F := by
  constructor
  · obtain ⟨G,_,_,hg,k⟩ := h 1 one_pos
    exact k.symm.bounded hg.bounded
  intro t d hd
  obtain ⟨G,_,_,hg,k⟩ := h (d/2) (half_pos hd)
  obtain ⟨p,a,b⟩ := hg.apt.probe (t-d/2) (t+d/2)
  refine ⟨p,?_⟩
  rw [a,b]
  constructor
  · refine ⟨by simpa using k.2 t,?_⟩
    rw [show t-d=t-d/2-d/2 by ring]
    simpa using k.1 (t-d/2)
  · refine ⟨?_, by simpa using k.1 (t+d/2)⟩
    have m := k.2 (t+d)
    rw [show t+d-d/2=t+d/2 by ring] at m
    simpa using m

public theorem Admissible.flag_bounded (h : Admissible F) : F.Bounded :=
  h.probeable.bounded

/-- Approximate even with model changes sandwiched at a single place of choice.
Using the same coefficient for a finite family only requires intersecting
finitely many "eventually" conditions. -/
public theorem Admissible.approx_place [Complete R] (h : Admissible F)
    (v : R.Place) {e : ℝ} (he : 0 < e) :
    ∀ᶠ n in atTop, ∃ (z : Frame x.gen) (b c : ℝ),
      z.bundle.Budget x (aid _) (v.twist b) ∧
      x.Budget z.bundle (aid _) (v.twist c) ∧
      z.bundle.BoundedSlopes ∧
      Near (.refl _) (hue z.bundle (shrink n)) F e := by
  have : SlideHN R := slideReady
  obtain ⟨t,l,k⟩ := h.probeable.span_hues span v (half_pos he)
  filter_upwards [l.eventually (gt_mem_nhds (half_lt_self he))] with n hn
  obtain ⟨z,b,c,hz,gz,hb,m⟩ := k n
  exact ⟨z,b,c,hz,gz,hb,m.mono hn.le⟩

/-! ## Passing to summands -/

variable {G : Badge y}

private theorem Probeable.retract (hg : Probeable G)
    (i : Mor x.gen y.gen) (p : Mor y.gen x.gen)
    (hi : x.Integral y i) (hp : y.Integral x p)
    (eq : i ≫ₐ p = aid _)
    (a : i.ScoreCost F G 0) (b : p.ScoreCost G F 0) :
    Probeable F := by
  have A t : i.push (F.ge t) ≤ G.ge t := by simpa using a t
  have B t : p.push (G.ge t) ≤ F.ge t := by simpa using b t
  have P t : p.push (G.ge t) = F.ge t := by
    apply le_antisymm (B t)
    have m := p.push_mono (A t)
    rwa [← Mor.seq_push,eq,Mor.aid_push] at m
  have I t : i.pull (G.ge t) = F.ge t := by
    refine le_antisymm ?_ (Mor.push_le_iff.mp (A t))
    have m := i.pull_mono (Mor.push_le_iff.mp (B t))
    rwa [← Mor.seq_pull,eq,Mor.aid_pull] at m
  constructor
  · obtain ⟨s,t,h₁,h₂⟩ := hg.bounded
    refine ⟨s,t,fun u => ?_,fun u => ?_⟩
    · by_cases k : u ≤ s
      · have e : G.ge u = ⊤ := top_unique (by simpa [Score.ge_constant,k] using h₁ u)
        rw [← I,e,Mor.pull_top]; exact le_top
      · simp [Score.ge_constant,k]
    · by_cases k : u ≤ t
      · simp [Score.ge_constant,k]
      · have e : G.ge u = ⊥ := bot_unique (by simpa [Score.ge_constant,k] using h₂ u)
        rw [← P,e,Mor.push_bot]; exact bot_le
  intro t d hd
  obtain ⟨q,⟨l,r⟩,s,u⟩ := hg.cut t hd
  refine ⟨⟨_,_,_,_,q.clean.seq hp, hi.seq q.tested, q.lower,q.higher⟩,?_,?_⟩
  · change _ ≤ (q.inc ≫ₐ p).range ∧ _
    rw [Mor.range_seq, ← P, ← P]
    exact ⟨p.push_mono l,p.push_mono r⟩
  · change _ ≤ (i ≫ₐ q.pj).ker ∧ _
    rw [Mor.ker_seq, ← I, ← I]
    exact ⟨i.pull_mono s,i.pull_mono u⟩

/-- If a modelable flag splits, the summands are modelable too. -/
public theorem glass_summand [Complete R] {I : Type} [Finite I]
    {z : I → R.B} (P : BiproData z) (H : ∀ i, Badge (z i))
    {v} (hv : Suitable W v)
    (h : Modelable W (glass P H)) (j : I) : Modelable W (H j) := by
  have : SlideHN R := slideReady
  refine Probeable.modelable (h.admissible.probeable.retract _ _ ?_ ?_ ?_
    (glass_incl P H j) (glass_proj P H j)) span hv
  · exact Bundle.integral_map ..
  · exact Bundle.integral_map ..
  · rw [← R.gen.map_seq,P.diag,R.gen.map_aid]
    rfl

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.Folio
