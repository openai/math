module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Compiler.API
public import OAI.NumberTheory.Langlands.BlochKato.TP.Compiler.Stock.Fund
public import OAI.NumberTheory.Langlands.BlochKato.TP.Compiler.Stock.Rush

import OAI.NumberTheory.Langlands.BlochKato.TP.Compiler.Layout.RunVat
import OAI.NumberTheory.Langlands.BlochKato.TP.Compiler.Stock.Produce

/-!
# Funding solutions

Produces solutions of all binomial equations, with powered certificates
on any fixed finite set of requested letters (at sufficiently fine mesh).
-/

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Compiler.Layout
open Stock MPoly Binomial MvPolynomial Spec Filter

variable {ι T σ R : Type} [CommRing R] {n : ℕ}
  {p : Layout ι T σ n} {B : T → Box ι} {D : ℝ}

private abbrev Writer (p : Layout ι T σ n) (g : Speed) (r : Reactor ι R g.N) (D : ℝ) :=
  ∀ k, Vat r D (wide (p.read k))

variable {g : Speed} {r : Reactor ι R g.N}

/-- Equations may require splitting; if this letter is a tail,
we ask for funded residuals for that split. -/
private def Ready (v : Writer p g r D) (k : σ) : Letter → Prop
  | .code f a => Integral f → 0 ≤ a →
      Funded g r ((v k).write f a)
        (env (wide (p.read k)) ((a:ℝ) • cost f))
  | .tail f l a d _ => Integral f → Integral l → 0 < a →
      ∃ y : Fin (d+1) → R,
        (v k).write (f+l) a =
          ∑ i, (v k).write f (a*front i) * (v k).write l (a*back i) * y i ∧
        ∀ i, Funded g r (y i)
          (env (wide (p.read k)) (tailRate f l a, tailWidth f l a d))
  | .correction .. => True

private lemma ready [Finite ι] (p : Layout ι T σ n) (hD : 0 ≤ D) (k : σ) (l : Letter) :
    ∀ᶠ g in rush, ∀ {R : Type} [CommRing R] {r : Reactor ι R g.N}
      (v : Writer p g r D), Ready v k l := by
  cases l with
  | code f a =>
    by_cases h : Integral f ∧ 0 ≤ a
    · filter_upwards [principal hD (wide (p.read k)) h.1 h.2]
      exact fun _ hg _ _ r v _ _ => hg r (v k)
    · exact Eventually.of_forall (fun _ _ _ _ _ hf ha => (h ⟨hf,ha⟩).elim)
  | tail f l a d =>
    by_cases h : Integral f ∧ Integral l ∧ 0 < a
    · filter_upwards [residual hD (wide (p.read k)) h.1 h.2.1 h.2.2 d]
      exact fun _ hg _ _ r v _ _ _ => hg r (v k)
    · exact Eventually.of_forall (fun _ _ _ _ _ hf hl ha => (h ⟨hf,hl,ha⟩).elim)
  | correction => exact Eventually.of_forall (fun _ _ _ _ _ => trivial)

private noncomputable def fee (p : Layout ι T σ n) (k : σ) (l : Letter) : Box ι :=
  envelope (p.read k) l.fee.1 (fun i => l.fee.2 i)

private lemma tail (v : Writer p g r D) (k : σ) (f l : Film) (a : ℚ) (d : ℕ) :
    ∃ y : Fin (d+1) → R, (Integral f → Integral l → 0 < a → 1 ≤ d →
      (v k).write (f+l) a =
        ∑ i, (v k).write f (a*front i) * (v k).write l (a*back i) * y i) ∧
      (∀ i, Ready v k (.tail f l a d i) →
        Funded g r (y i) (fee p k (.tail f l a d i))) := by
  by_cases h : Integral f ∧ Integral l ∧ 0 < a ∧ 1 ≤ d
  · obtain ⟨hf,hl,ha,hd⟩ := h
    by_cases hr : Ready v k (.tail f l a d 0)
    · obtain ⟨y,hy,hf⟩ := hr hf hl ha
      refine ⟨y, fun _ _ _ _ => hy, fun i _ => (hf i).mono ?_⟩
      simp [env_wide, tailWidth, fee, Letter.fee, max_eq_left ha.le, widthVec_apply]
    · obtain ⟨y,-,hy⟩ := (v k).split _ _ hf hl _ ha _ hd
      exact ⟨y, fun _ _ _ _ => hy, fun _ h => (hr h).elim⟩
  · exact ⟨0, fun a b c d => (h ⟨a,b,c,d⟩).elim, fun _ _ => funded_zero ..⟩

variable {z : T → R}

private def Written (z : T → R) (v : Writer p g r D) (u : T → R) : Prop :=
  (∀ t, p.Direct t → u t = z t) ∧
  ∀ k f a, Integral f → 0 ≤ a → need f ≤ n →
    u ((p.contact k).letter (.code f a)) = (v k).write f a

private def Links (z : T → R) (v : Writer p g r D) (k : σ) :=
  (∀ c : K, IsIntegral ℤ c → c ≠ 0 → ∀ a : ℚ, 0 ≤ a →
        r.Twin ((v k).write (C c) a) (z ((p.contact k).scalar c a))) ∧
  (∀ j : Fin n, ∀ a : ℚ, 0 ≤ a →
        r.Twin ((v k).write (X j.val) a) (z ((p.contact k).marker j a)))

private lemma edit (hp : p.Valid B) {v : Writer p g r D} {k : σ}
    (hv : Links z v k) (e : Edit) (he : e.Valid) (hn : e.support ≤ n) :
    ∃ x y, r.Twin x y ∧ ∀ u, Written z v u →
      ((p.contact k).sides e).1.eval u = x ∧ ((p.contact k).sides e).2.eval u = y := by
  cases e with
  | one a =>
    exact ⟨_,_, (v k).one a he, fun u h => ⟨h.2 _ _ _ integral_one he
      (need_one.trans_le hn), Int.cast_one⟩⟩
  | product f l a =>
    obtain ⟨hf,hl,ha⟩ := he
    exact ⟨_,_, (v k).product f l hf hl _ ha, fun u h =>
      ⟨h.2 _ _ _ (hf.mul hl) ha ((need_mul ..).trans hn), congrArg₂ _
        (h.2 _ _ _ hf ha ((le_max_left ..).trans hn))
        (h.2 _ _ _ hl ha ((le_max_right ..).trans hn))⟩⟩
  | both f a b =>
    obtain ⟨hf,ha,hb⟩ := he
    exact ⟨_,_, (v k).both f hf _ _ ha hb, fun u h =>
      ⟨h.2 _ _ _ hf (add_nonneg ha hb) hn,
        congrArg₂ _ (h.2 _ _ _ hf ha hn) (h.2 _ _ _ hf hb hn)⟩⟩
  | scalar c a =>
    obtain ⟨hc,hnc,ha⟩ := he
    exact ⟨_,_, hv.1 c hc hnc _ ha, fun u h =>
      ⟨h.2 _ _ _ (integral_C hc) ha ((need_C _).trans_le hn),
        h.1 _ (hp.scalar k c hc hnc _ ha).1⟩⟩
  | marker j a =>
    let i : Fin n := ⟨j,hn⟩
    exact ⟨_,_, hv.2 i _ he, fun u h =>
      ⟨h.2 _ _ _ (integral_X _) he ((need_X _).trans_le hn),
        h.1 _ (hp.marker k i _ he).1⟩⟩

private lemma correction (hp : p.Valid B) {v : Writer p g r D} {k : σ}
    (hv : Links z v k) (e : Edit) :
    ∃ c : Bool → R, (∀ b, r.shift (c b) 0) ∧ c false * c true = 1 ∧
      ∀ u, Written z v u → e.Valid → e.support ≤ n →
        ((p.contact k).sides e).1.eval u = ((p.contact k).sides e).2.eval u * c false := by
  by_cases he : e.Valid ∧ e.support ≤ n
  · obtain ⟨_,_,⟨a,b,ha,hb,hab,eq⟩,h⟩ := edit hp hv e he.1 he.2
    refine ⟨fun b' => if b' then b else a, by rintro (_|_); exact ha; exact hb,
      hab, fun u hu _ _ => ?_⟩
    rw [(h u hu).1,(h u hu).2]
    exact eq
  · exact ⟨fun _ => 1, fun _ => r.laws.one, one_mul _, fun _ _ a b => (he ⟨a,b⟩).elim⟩

omit [CommRing R] in
private lemma assign (hp : p.Valid B) (z : T → R) (w : σ → Letter → R) :
    ∃ u : T → R, (∀ t, p.Direct t → u t = z t) ∧
      ∀ k (l : Letter), l.support ≤ n → u ((p.contact k).letter l) = w k l := by
  have aux (t) : ∃ x, (p.Direct t → x = z t) ∧
      ∀ k (l : Letter), l.support ≤ n → (p.contact k).letter l = t → x = w k l := by
    by_cases h : p.Direct t
    · exact ⟨z t, fun _ => rfl, fun k l hn eq => (h k l hn eq).elim⟩
    · unfold Direct at h
      push Not at h
      obtain ⟨k,l,hn,rfl⟩ := h
      refine ⟨w k l, fun h => (h k l hn rfl).elim, fun k' l' _ eq => ?_⟩
      exact congrArg₂ w (hp.unique _ _ _ _ eq).1.symm (hp.unique _ _ _ _ eq).2.symm
  choose u hu he using aux
  exact ⟨u,hu,fun k l hn => he _ k l hn rfl⟩

private lemma solve (hp : p.Valid B) {v : Writer p g r D}
    (hv : ∀ k, Links z v k) :
    ∃ u : T → R, (∀ t, p.Direct t → u t = z t) ∧
      (∀ k, (p.contact k).Solution n u) ∧
      ∀ k (l : Letter), l.support ≤ n → Ready v k l →
        Funded g r (u ((p.contact k).letter l)) (B ((p.contact k).letter l)) := by
  classical
  choose y hy fy using tail v
  choose c hc he hu using fun k => correction hp (hv k)
  let w (k : σ) : Letter → R
    | .code f a => if Integral f ∧ 0 ≤ a then (v k).write f a else 0
    | .tail f l a d i => y k f l a d i
    | .correction e b => c k e b
  obtain ⟨u,hz,hw⟩ := assign hp z w
  have wr : Written z v u := by
    refine ⟨hz, ?_⟩
    intro k f a hf ha hn
    rw [hw _ (.code f a) hn]
    exact ite_eq_left ⟨hf,ha⟩
  refine ⟨u,hz,fun k q h => ?_,?_⟩
  · cases h with
    | at_zero f hf hn =>
      rw [Word.eval_diff_zero,Contact.written,Word.eval,wr.2 _ _ _ hf le_rfl hn,
          (v k).at_zero f hf,Word.eval,Int.cast_one]
    | zero a ha =>
      rw [Contact.written,Word.eval,wr.2 _ _ _ integral_zero ha.le
          (need_zero.trans_le n.zero_le), (v k).zero a ha]
    | correction e hv hn =>
      rw [Word.eval_diff_zero,Word.eval,Contact.corr,Word.eval,hw _ (.correction e false) hn]
      exact hu k e u wr hv hn
    | inv e _ hn =>
      simp only [Word.eval_diff_zero,Contact.corr,Word.eval]
      rw [hw _ (.correction e false) hn,hw _ (.correction e true) hn,Int.cast_one]
      exact he k e
    | split f l a d hf hl ha hd hn hn' =>
      rw [Contact.eval_splitting_zero,
          wr.2 _ _ _ (hf.add hl) ha.le ((need_add ..).trans (max_le hn hn')), hy k f l a d hf hl ha hd]
      refine Finset.sum_congr rfl (fun i _ => ?_)
      rw [wr.2 _ _ _ hf (mul_nonneg ha.le (front_nonneg _)) hn,
          wr.2 _ _ _ hl (mul_nonneg ha.le (back_nonneg _)) hn', hw _ (.tail f l a d i) (max_le hn hn')]
  · intro k l hn hr
    rw [hw _ _ hn]
    refine Funded.mono ?_ (hp.fee k l hn)
    cases l with
    | code f a =>
      by_cases h : Integral f ∧ 0 ≤ a
      · simp only [w, ite_eq_left h]
        simpa [env_wide, cost, Letter.fee, max_eq_left h.2, widthVec_apply] using hr h.1 h.2
      · simp only [w, ite_eq_right h]
        exact funded_zero ..
    | tail => exact fy _ _ _ _ _ _ hr
    | correction e b =>
      have fee0 : fee p k (.correction e b) = 0 :=
        env_wide (p.read k) 0 |>.symm.trans (map_zero _)
      change Funded _ _ _ (fee p k _)
      rw [fee0]
      exact funded_small _ _ (hc k e b)

public theorem solutions [Finite ι] [Nonempty ι]
    (hp : p.Valid B) (hD : 0 ≤ D) (E : Set (Word T)) (V : Finset T) :
    ∀ᶠ g in rush, ∀ {R : Type} [CommRing R] (r : Reactor ι R g.N) (s : T → Stencil ι R),
      p.Stage r.shift s B E g.N D →
      ∃ u : T → R, (∀ t, p.Direct t → u t = (s t).total) ∧
        (∀ k, (p.contact k).Solution n u) ∧
        ∀ t ∈ V, ¬p.Direct t → Funded g r (u t) (B t) := by
  have ev (t : T) : ∀ᶠ g in rush, ¬p.Direct t →
      ∃ (k : σ) (l : Letter), l.support ≤ n ∧ (p.contact k).letter l = t ∧
        ∀ {R : Type} [CommRing R] {r : Reactor ι R g.N} (v : Writer p g r D), Ready v k l := by
    by_cases h : p.Direct t
    · exact Eventually.of_forall fun _ hh => (hh h).elim
    · unfold Direct at h
      push Not at h
      obtain ⟨k,l,hn,rfl⟩ := h
      exact (ready p hD k l).mono (fun g hr _ => ⟨k,l,hn,rfl,hr⟩)
  filter_upwards [(eventually_all_finset V).mpr (fun t _ => ev t)]
  intro g hg R _ r s hs
  choose v h using vat r hp hs
  obtain ⟨u,hz,hu,hf⟩ := solve (v := v) (z := fun t => (s t).total) hp h
  refine ⟨u,hz,hu,?_⟩
  intro t ht hdt
  obtain ⟨k,l,hn,rfl,hr⟩ := hg t ht hdt
  exact hf k l hn (hr v)

end OAI.NumberTheory.Langlands.BlochKato.TP.Compiler.Layout
