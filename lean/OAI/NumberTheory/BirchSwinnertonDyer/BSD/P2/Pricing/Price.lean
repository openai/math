module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.ProbeCore
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Extremal


@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory
open BSD Probe

namespace BSD.P2.Pricing

universe u

variable {C : Type u} [SmallCategory C] (K : Kit C)

inductive Recovery : C → List C → Prop
  | done {U} : K.quiet U → Recovery U []
  | step {U V vs} (a : U ⟶ V) : Recovery (K.fiber a) vs → Recovery U (V :: vs)

namespace Recovery

variable {K} {U V X : C} {us vs : List C}

lemma nil (h : Recovery K U []) : K.quiet U := by cases h; assumption

lemma cons (h : Recovery K U (V :: vs)) :
    ∃ a : U ⟶ V, Recovery K (K.fiber a) vs := by
  cases h with
  | step a h => exact ⟨a, h⟩

lemma identity : Recovery K U [U] :=
  .step (𝟙 U) (.done (K.quiet_unitFiber U))

def Reflects (K : Kit C) (a : X ⟶ U) : Prop :=
  ∀ ⦃W⦄ (b : W ⟶ X), K.silent (b ≫ a) → K.silent b

/-- Prepend a recovered observation; continue once it's publicly known. -/
private lemma bind (h : Recovery K U us) (a : X ⟶ U)
    (k : ∀ ⦃Z⦄ (g : Z ⟶ X), Reflects K g → K.silent (g ≫ a) → Recovery K Z vs) :
    Recovery K X (us ++ vs) := by
  induction h generalizing X with
  | done hu =>
    exact k (𝟙 X) (fun _ b hb => by simpa using hb) (K.silent_tgt _ hu)
  | step f _ ih =>
    refine .step (a ≫ f) ?_
    let i := K.ι (a ≫ f)
    let l := K.lift f (i ≫ a) (by simpa [i] using K.silent_fiber (a ≫ f))
    refine ih l ?_
    intro Z g hg hs
    apply k (g ≫ i)
    · intro W b hb
      apply hg
      exact (K.silent_comp_ι_iff (a ≫ f) _).mp (by simpa [i] using hb)
    · simpa [l] using K.silent_post (K.ι f) hs

lemma pre (h : Recovery K U us) (a : X ⟶ U) (ha : Reflects K a) :
    Recovery K X us := by
  rw [← List.append_nil us]
  refine h.bind a ?_
  intro Z g hg hs
  exact .done (hg (𝟙 Z) (by simpa using ha g hs))

lemma iso (e : X ≅ U) : Recovery K X [U] :=
  identity.pre e.hom fun _ _ h => by simpa using K.silent_post e.inv h

lemma substitute (h : Recovery K U us) (d : C → List C)
    (hd : ∀ V, Recovery K V (d V)) : Recovery K U (us.flatMap d) := by
  induction h with
  | done hu => exact .done hu
  | step a _ ih =>
    refine (hd _).bind a ?_
    intro Z g hg hs
    exact ih.pre (K.lift a g hs) fun _ b hb =>
      hg b (by simpa using K.silent_post (K.ι a) hb)

end Recovery

/-- Interleave, optionally pairing off two disclosures. -/
inductive Interleave : List C → List C → List C → Prop
  | nil : Interleave [] [] []
  | left {us vs ws} (u) : Interleave us vs ws → Interleave (u::us) vs (u::ws)
  | right {us vs ws} (v) : Interleave us vs ws → Interleave us (v::vs) (v::ws)
  | pair {us vs ws} (u v) :
      Interleave us vs ws → Interleave (u::us) (v::vs) ((K.prod u v)::ws)

namespace Recovery

variable {K} {U V X : C} {us vs ws : List C}

/-- Given a joint recovery task, interleave recoveries of two jointly
determining observations. A step passes to the fiber of whichever
disclosure(s) are made public. -/
private lemma interleave_aux (hu : Recovery K U us) (hv : Recovery K V vs)
    (mix : Interleave K us vs ws)
    (a : X ⟶ U) (b : X ⟶ V)
    (joint : ∀ ⦃W⦄ (g : W ⟶ X), K.silent (g ≫ a) → K.silent (g ≫ b) → K.silent g) :
    Recovery K X ws := by
  induction mix generalizing U V X with
  | nil => exact .done (joint _ (K.silent_tgt _ hu.nil) (K.silent_tgt _ hv.nil))
  | left u _ ih =>
    obtain ⟨f, hf⟩ := hu.cons
    let d := a ≫ f
    have h : K.silent ((K.ι d ≫ a) ≫ f) := by rw [Category.assoc]; exact K.silent_fiber d
    refine .step d (ih hf hv (K.lift _ _ h) (K.ι d ≫ b) ?_)
    intro W g ha hb
    exact (K.silent_comp_ι_iff d _).mp
      (joint _ (by simpa using K.silent_post (K.ι f) ha) (by simpa using hb))
  | right v _ ih =>
    obtain ⟨f, hf⟩ := hv.cons
    let d := b ≫ f
    have h : K.silent ((K.ι d ≫ b) ≫ f) := by rw [Category.assoc]; exact K.silent_fiber d
    refine .step d (ih hu hf (K.ι d ≫ a) (K.lift _ _ h) ?_)
    intro W g ha hb
    exact (K.silent_comp_ι_iff d _).mp
      (joint _ (by simpa using ha) (by simpa using K.silent_post (K.ι f) hb))
  | pair u v _ ih =>
    obtain ⟨f, hf⟩ := hu.cons
    obtain ⟨l, hl⟩ := hv.cons
    let d := K.pair (a ≫ f) (b ≫ l)
    have h : K.silent ((K.ι d ≫ a) ≫ f) := by
      simpa [d] using K.silent_post K.fst (K.silent_fiber d)
    have k : K.silent ((K.ι d ≫ b) ≫ l) := by
      simpa [d] using K.silent_post K.snd (K.silent_fiber d)
    refine .step d (ih hf hl (K.lift _ _ h) (K.lift _ _ k) ?_)
    intro W g ha hb
    exact (K.silent_comp_ι_iff d _).mp
      (joint _ (by simpa using K.silent_post (K.ι f) ha)
        (by simpa using K.silent_post (K.ι l) hb))

lemma interleave (hu : Recovery K U us) (hv : Recovery K V vs)
    (mix : Interleave K us vs ws) : Recovery K (K.prod U V) ws :=
  hu.interleave_aux hv mix K.fst K.snd (fun _ g ha hb => by
    have he : K.pair (g ≫ K.fst) (g ≫ K.snd) = g :=
      K.prod_ext (K.pair_fst ..) (K.pair_snd ..)
    rw [← he]
    exact K.silent_pair ha hb)

end Recovery

lemma Interleave.append (us vs : List C) :
    Interleave K us vs (us ++ vs) := by
  induction us with
  | nil =>
    induction vs with
    | nil => exact .nil
    | cons _ _ ih => exact .right _ ih
  | cons _ _ ih => exact .left _ ih

def total (p : C → ℝ) (us : List C) : ℝ := (us.map p).sum

section
omit [SmallCategory C]

@[simp] lemma total_nil (p : C → ℝ) : total p [] = 0 := by simp [total]
@[simp] lemma total_cons (p : C → ℝ) (u us) :
    total p (u::us) = p u + total p us := by simp [total]
@[simp] lemma total_append (p : C → ℝ) (us vs) :
    total p (us ++ vs) = total p us + total p vs := by simp [total]

private lemma total_cont (us : List C) : Continuous (fun p => total p us) := by
  induction us with
  | nil => simpa only [total_nil] using continuous_const
  | cons u _ ih => simp only [total_cons]; exact (continuous_apply u).add ih

end

structure Market where
  sells : ℝ → List C → Prop
  gratis (u) : sells 0 [u]
  sim {c us} : sells c us → ∀ d : C → List C, (∀ u, Recovery K u (d u)) → sells c (us.flatMap d)
  mix {c d us vs ws} : sells c us → sells d vs → Interleave K us vs ws → sells (c+d) ws

namespace Market
variable {K} {M : Market K} {p : C → ℝ}

def Feasible (M : Market K) (p : C → ℝ) : Prop :=
  ∀ ⦃c us⦄, M.sells c us → c ≤ total p us

lemma Feasible.nonneg (hp : M.Feasible p) (u : C) : 0 ≤ p u := by
  simpa using hp (M.gratis u)

private lemma min_feasible (hp : M.Feasible p) :
    ∃ q, q ≤ p ∧ Minimal (M.Feasible) q := by
  let S := {q | q ≤ p ∧ M.Feasible q}
  have hsub : S ⊆ Set.Icc 0 p := fun _ h => ⟨h.2.nonneg, h.1⟩
  have hclosed : IsClosed S := by
    apply isClosed_Iic.inter
    change IsClosed {q | M.Feasible q}
    unfold Feasible
    simp only [_root_.Set.ofPred_forall]
    exact isClosed_iInter fun _ =>
      isClosed_iInter fun us => isClosed_iInter fun _ =>
        isClosed_le continuous_const (total_cont us)
  obtain ⟨q, ⟨le, hq⟩, min⟩ := exists_pareto_min
    (isCompact_Icc.of_isClosed_subset hclosed hsub) ⟨p, le_rfl, hp⟩
  exact ⟨q, le, hq, fun _ hr le' => (min _ ⟨le'.trans le, hr⟩ le').ge⟩

open Classical

/-- Any single-coordinate decrease causes a recovery violation. -/
private lemma violation (hp : Minimal (M.Feasible) p) (u : C) (r : ℝ) (hr : r < p u) :
    ∃ c us, M.sells c us ∧
      total (Function.update p u r) us < c ∧ 0 < us.count u := by
  have h : ¬ M.Feasible (Function.update p u r) := by
    intro hf
    have le : Function.update p u r ≤ p := by
      intro x
      by_cases e : x = u
      · simpa [e] using hr.le
      · rw [Function.update_of_ne e]
    exact hr.not_ge (by simpa using hp.2 hf le u)
  unfold Feasible at h
  push Not at h
  obtain ⟨c, us, hi, hlt⟩ := h
  refine ⟨c, us, hi, hlt, List.count_pos_iff.mpr ?_⟩
  by_contra hnot
  have hm : us.map (Function.update p u r) = us.map p := by
    apply List.map_congr_left
    intro x hx
    exact Function.update_of_ne (fun e : x = u => hnot (e ▸ hx)) _ _
  exact hlt.not_ge (by simp only [total, hm]; exact hp.1 hi)

private lemma min_le_total (hp : Minimal (M.Feasible) p)
    {u us} (hu : Recovery K u us) : p u ≤ total p us := by
  by_contra! hlt
  obtain ⟨_, vs, hi, h, _⟩ := violation hp _ _ hlt
  let d := Function.update (fun v => [v]) u us
  have hd v : Recovery K v (d v) := by
    by_cases e : v = u
    · simpa [d, e] using hu
    · simpa [d, e] using (Recovery.identity (K := K) (U := v))
  have hd' v : Function.update p u (total p us) v = total p (d v) := by
    by_cases e : v = u <;> simp [d, e]
  have e (vs : List C) :
      total (Function.update p u (total p us)) vs = total p (vs.flatMap d) := by
    induction vs with
    | nil => simp
    | cons _ _ ih => simp [hd', ih]
  rw [e] at h
  exact h.not_ge (hp.1 (M.sim hi d hd))

private lemma matched (u v : C) (r s : ℝ) (h : p (K.prod u v) = r + s)
    (us vs : List C) (hc : us.count u = vs.count v) :
    ∃ ws, Interleave K us vs ws ∧
      total p ws = total (Function.update p u r) us + total (Function.update p v s) vs := by
  induction us generalizing vs with
  | nil =>
    induction vs with
    | nil => exact ⟨[], .nil, by simp⟩
    | cons y vs ih =>
      have hy : y ≠ v := by rintro rfl; simp at hc
      obtain ⟨_, hi, ht⟩ := ih (by simpa [hy] using hc)
      exact ⟨_, .right y hi, by simp [hy, ht]⟩
  | cons x us ih =>
    by_cases hx : x = u
    · subst x
      induction vs with
      | nil => simp at hc
      | cons y vs ih' =>
        by_cases hy : y = v
        · subst y
          obtain ⟨_, hi, ht⟩ := ih vs (by simpa using hc)
          refine ⟨_, .pair u v hi, ?_⟩
          simp only [total_cons, Function.update_self, h, ht]
          ac_rfl
        · obtain ⟨_, hi, ht⟩ := ih' (by simpa [hy] using hc)
          refine ⟨_, .right y hi, ?_⟩
          simp only [total_cons, Function.update_of_ne hy, ht]
          ac_rfl
    · obtain ⟨_, hi, ht⟩ := ih vs (by simpa [hx] using hc)
      exact ⟨_, .left x hi, by simp [hx, ht, add_assoc]⟩

private lemma repeated {c us} (hi : M.sells c us)
    (ht : total p us < c) (u : C) (n : ℕ) (hn : 0 < n) :
    ∃ d vs, M.sells d vs ∧ total p vs < d ∧
      vs.count u = us.count u * n := by
  change 1 ≤ n at hn
  induction n, hn using Nat.le_induction with
  | base => exact ⟨_, _, hi, ht, by simp⟩
  | succ _ _ ih =>
    obtain ⟨_, _, hi', ht', hc⟩ := ih
    exact ⟨_, _, M.mix hi' hi (.append K ..), by simpa using add_lt_add ht' ht,
      by rw [List.count_append, hc, Nat.mul_succ]⟩

private lemma min_prod (hp : Minimal (M.Feasible) p) (u v : C) :
    p (K.prod u v) = p u + p v := by
  apply le_antisymm
  · simpa using min_le_total hp
      ((Recovery.identity (U := u)).interleave (Recovery.identity (U := v)) (.append ..))
  by_contra! hlt
  obtain ⟨r, h1, h2⟩ := exists_between (sub_lt_iff_lt_add.mpr hlt)
  let s := p (K.prod u v) - r
  have hs : s < p v := sub_lt_comm.mp h1
  obtain ⟨_, _, hi, ht, hc⟩ := violation hp _ _ h2
  obtain ⟨_, _, hi', ht', hc'⟩ := violation hp _ _ hs
  obtain ⟨_, us, hi, ht, hu⟩ := repeated hi ht u _ hc'
  obtain ⟨_, vs, hi', ht', hv⟩ := repeated hi' ht' v _ hc
  obtain ⟨_, hm, hw⟩ := matched (K := K) (p := p) u v r s
    (by simp [s]) us vs (by rw [hu, hv, mul_comm])
  have hb := hp.1 (M.mix hi hi' hm)
  rw [hw] at hb
  exact (add_lt_add ht ht').not_ge hb

/-- Feasible prices dominate feasible probe dimensions. -/
theorem exists_realDim (hp : M.Feasible p) :
    ∃ h : K.RealDim, h.δ ≤ p ∧ Minimal M.Feasible h.δ := by
  obtain ⟨q, le, hq⟩ := min_feasible hp
  refine ⟨{ δ := q
            nonneg := hq.1.nonneg
            iso := ?_
            quiet := ?_
            prod := min_prod hq
            fiber := ?_ }, le, hq⟩
  · intro X Y e
    exact le_antisymm
      (by simpa using min_le_total hq (.iso e))
      (by simpa using min_le_total hq (.iso e.symm))
  · intro X h
    exact le_antisymm (by simpa using min_le_total hq (.done h)) (hq.1.nonneg _)
  · intro X Y a
    simpa using min_le_total hq (.step a .identity)

end Market

/-! Specialization to pure recovery. -/

/-- Inputs are formed from atomic assignments by independent products. -/
inductive Input (atom : C → ℝ → Prop) : C → ℝ → Prop
  | unit : Input atom K.term 0
  | basic {U c} : atom U c → Input atom U c
  | pair {U V c d} :
      Input atom U c → Input atom V d → Input atom (K.prod U V) (c+d)

def Feasible (atom : C → ℝ → Prop) (p : C → ℝ) : Prop :=
  ∀ ⦃U c us⦄, Input K atom U c → Recovery K U us → c ≤ total p us

def pureMarket (atom : C → ℝ → Prop) : Market K where
  sells c us := ∃ U, Input K atom U c ∧ Recovery K U us
  gratis U := ⟨_,.unit, Recovery.identity.pre (K.nonempty_hom _ U).some
      fun _ _ _ => K.silent_tgt _ K.quiet_term⟩
  sim := fun ⟨_,hi,hr⟩ d hd => ⟨_,hi,hr.substitute d hd⟩
  mix := fun ⟨_,hi,hr⟩ ⟨_,hj,hs⟩ mix => ⟨_,hi.pair hj,hr.interleave hs mix⟩

variable {K} {atom : C → ℝ → Prop} {p : C → ℝ}

lemma Feasible.lower (hp : Feasible K atom p) {U c} (ha : atom U c) :
    c ≤ p U := by simpa using hp (.basic ha) .identity

/-- Feasible prices dominate feasible probe dimensions. -/
theorem exists_realDim (hp : Feasible K atom p) :
    ∃ h : K.RealDim, h.δ ≤ p ∧ Feasible K atom h.δ := by
  have h : (pureMarket K atom).Feasible p := fun _ _ ⟨_,hi,hr⟩ => hp hi hr
  obtain ⟨D,le,hD⟩ := Market.exists_realDim h
  exact ⟨D,le, fun _ _ _ hi hr => hD.1 ⟨_,hi,hr⟩⟩

end BSD.P2.Pricing

end OAI.NumberTheory.BirchSwinnertonDyer
