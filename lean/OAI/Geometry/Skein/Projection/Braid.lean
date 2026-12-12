import OAI.Geometry.Skein.Projection.StrandColors

/-!
The horizontal order and slopes of strands determine the crossing word of a braid projection.
-/

namespace OAI.Geometry.Skein.Projection.Braid

noncomputable section

open Projection Lee.Diagram
open Function Set Filter _root_.Topology

/-! ## Reading braid diagrams -/

abbrev strandInterval := Ioo (-1 : ℝ) 1

structure Crossing where
  x : ℝ
  gap : ℕ
  under : Bool

abbrev Crossing.code (c : Crossing) := (c.gap, c.under)

def precedes (u v : Crossing) : Prop := u.x < v.x

variable {ι : Type}
section
variable (p : ι → ℝ → TransversePlane)

abbrev strandAt (x : ℝ) (i : ι) := p i x

abbrev slopeY (x : ℝ) (i : ι) := deriv (fun t => (p i t).1) x

structure Tie (x : ℝ) (i j : ι) : Prop where
  ne : i ≠ j
  eq : (p i x).1 = (p j x).1

structure IsCrossing (c : Crossing) (i j : ι) : Prop where
  tie : Tie p c.x i j
  unique {a b} : Tie p c.x a b → a = i ∧ b = j ∨ a = j ∧ b = i
  slope_lt : slopeY p c.x j < slopeY p c.x i
  card_left : {k | (p k c.x).1 < (p i c.x).1}.ncard = c.gap
  under_eq : decide ((p i c.x).2 < (p j c.x).2) = c.under

structure Diagram (cs : List Crossing) : Prop where
  differentiable (i x) : x ∈ strandInterval → DifferentiableAt ℝ (p i) x
  injective (x) : x ∈ strandInterval → Injective (strandAt p x)
  sorted : cs.Pairwise precedes
  crossings : ∀ c ∈ cs, c.x ∈ strandInterval ∧ ∃ i j, IsCrossing p c i j
  complete (x) : x ∈ strandInterval → ∀ {i j}, Tie p x i j → ∃ c ∈ cs, c.x = x

/-- The fiber condition. -/
def HasStrands (S : OrientedCurve) : Prop :=
  ∀ x ∈ strandInterval, S.fiber x = range (strandAt p x)

end

inductive Realizes : {A B : OrientedBoundary} → Word A B → List (ℕ × Bool) → Prop
| nil (A) : Realizes (.nil A) []
| cross {n} (i : Position n) (e : Bool) (x y : Orientations (n+2))
    (h : y = x ∘ Permutation.swap i) {B} {w : Word ⟨_, y⟩ B} {l} :
    Realizes w l → Realizes (.cons (.cross i e x y h) w) ((i.val, e) :: l)

variable {A B C : OrientedBoundary} {w : Word A B} {v : Word A C}
  {l l' : List (ℕ × Bool)}

lemma Realizes.append {u : Word B C} (h : Realizes w l) (k : Realizes u l') :
    Realizes (w.cat u) (l ++ l') := by
  induction h with
  | nil => exact k
  | cross _ _ _ _ _ _ ih => exact .cross _ _ _ _ _ (ih k)

variable {S : OrientedCurve} {p : ι → ℝ → TransversePlane} {cs : List Crossing}
  (r : Diagram p cs) (s : HasStrands p S) {x a b : ℝ} {c : Crossing}

include r s

private lemma not_regular_at_crossing (h : c ∈ cs) : ¬ RegularFiber S c.x := by
  rintro ⟨A, pts, hp⟩
  obtain ⟨hx, i, j, t⟩ := r.crossings _ h
  have ex (k) : ∃ l, pts l = p k c.x := by
    change p k c.x ∈ range pts
    rw [← hp.range_eq_fiber, s _ hx]
    exact ⟨k, rfl⟩
  obtain ⟨u, hu⟩ := ex i
  obtain ⟨v, hv⟩ := ex j
  have eq : u = v := hp.strictMono_y.injective (by rw [hu, hv]; exact t.tie.eq)
  exact t.tie.ne (r.injective _ hx (hu.symm.trans (eq ▸ hv)))

private lemma card_strands (f : StrandGraphs S a x A) (hx : x ∈ strandInterval) :
    A.n = Nat.card ι := by
  obtain ⟨_, hne, h, j⟩ := StrandGraphs.exists_approach_filter f.ne
  obtain ⟨t, ⟨m, n⟩, d⟩ := (j.and (h (mem_nhdsWithin_of_mem_nhds (isOpen_Ioo.mem_nhds hx)))).exists
  have k := f.sorted _ m n
  have j : Injective (f.graph t) := fun _ _ e => k.strictMono_y.injective (congrArg Prod.fst e)
  have c := congrArg Set.ncard (k.range_eq_fiber.symm.trans (s _ d))
  rwa [ncard_range_of_injective j, ncard_range_of_injective (r.injective _ d), Nat.card_fin] at c

private lemma sorted_left (f : StrandGraphs S a x A) (ax : a < x)
    (hx : x ∈ strandInterval) (hf : Injective (f.graph x))
    {u v : Fin A.n} {i j : ι} (ei : f.graph x u = p i x) (ej : f.graph x v = p j x)
    (lt : u < v) :
    (p i x).1 ≤ (p j x).1 ∧ ((p i x).1 = (p j x).1 →
      slopeY p x j ≤ slopeY p x i) := by
  obtain ⟨l, _, h, k⟩ := StrandGraphs.exists_approach_filter ax.ne
  have n := h.trans nhdsWithin_le_nhds
  have ct (a) := (r.differentiable a x hx).continuousAt.tendsto.mono_left n
  have ev (a u) (e : f.graph x u = p a x) : ∀ᶠ t in l, f.graph t u = p a t := by
    have ef : ∀ᶠ t in l, ∀ v, f.graph t v = p a t → v = u := by
      refine eventually_all.mpr fun v => ?_
      by_cases d : v = u
      · exact .of_forall fun _ _ => d
      have g := ((f.continuousOn v _ right_mem_uIcc).mono_left h).sub (ct a)
      filter_upwards [g.eventually_ne (sub_ne_zero.mpr (e ▸ hf.ne d))]
        with t q using fun w => False.elim ((sub_ne_zero.mp q) w)
    filter_upwards [ef, k, n (isOpen_Ioo.mem_nhds hx)] with t w k ht
    have m : p a t ∈ range (f.graph t) := by
      rw [← (f.sorted t k.1 k.2).range_eq_fiber, s t ht]; exact ⟨a, rfl⟩
    obtain ⟨v, e⟩ := m
    exact w v e ▸ e
  have w : ∀ᶠ t in l, (p i t).1 ≤ (p j t).1 := by
    filter_upwards [ev i u ei, ev j v ej, k] with t ei ej k
    rw [←ei, ←ej]
    exact ((f.sorted _ k.1 k.2).strictMono_y lt).le
  refine ⟨le_of_tendsto_of_tendsto (continuous_fst.continuousAt.tendsto.comp (ct i))
      (continuous_fst.continuousAt.tendsto.comp (ct j)) w, fun eq => ?_⟩
  have d : l ≤ 𝓝[≠] x := le_inf n (le_principal_iff.mpr (k.mono fun _ a => a.2))
  have v (a) := (r.differentiable a x hx).fst.hasDerivAt.tendsto_slope.mono_left d
  apply le_of_tendsto_of_tendsto (v j) (v i)
  filter_upwards [w, k] with t w k
  have ht : t ≤ x := ((uIcc_of_lt ax).subset k.1).2
  rw [_root_.slope_def_field, _root_.slope_def_field, eq]
  exact div_le_div_of_nonpos_of_le (sub_nonpos.mpr ht) (sub_le_sub w le_rfl)

private lemma read_crossing {n} {g : Position n} {e : Bool} {d h : Orientations (n+2)}
    (F : SingularFiber S a x b ⟨_, d⟩ ⟨_, h⟩)
    (m : CrossingLimits g e F.left F.right) (hx : x ∈ strandInterval) :
    (⟨x, g.val, e⟩ : Crossing) ∈ cs := by
  have u (k : Fin (n+2)) : ∃ i, F.left.graph x k = p i x := by
    have hf := F.left.limit_mem k
    rw [s _ hx] at hf
    exact ⟨_, hf.choose_spec.symm⟩
  choose σ hσ using u
  have σinj : Injective σ := fun _ _ he => m.inj (by rw [hσ, hσ, he])
  have σsurj : Surjective σ := by
    intro i
    have : p i x ∈ range (F.left.graph x) := by rw [← m.fiber_eq_range,s _ hx]; exact ⟨i,rfl⟩
    obtain ⟨k, hk⟩ := this
    exact ⟨k, r.injective _ hx ((hσ k).symm.trans hk)⟩
  have tb : g.top < g.bot := Nat.lt_succ_self _
  have t : Tie p x (σ g.top) (σ g.bot) :=
    ⟨σinj.ne tb.ne, by rw [← hσ, ← hσ]; exact m.eq_y⟩
  obtain ⟨⟨tx, k, d'⟩, hc, hc'⟩ := r.complete _ hx t
  change tx = x at hc'; subst tx
  have w {a b} := sorted_left r s F.left F.lower hx m.inj (hσ a) (hσ b)
  have spot : IsCrossing p ⟨x, k, d'⟩ (σ g.top) (σ g.bot) := by
    obtain ⟨i, j, o⟩ := (r.crossings _ hc).2
    rcases o.unique t with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact o
    · exact (o.slope_lt.not_ge ((w tb).2 t.eq)).elim
  have P (a : Fin (n+2)) : (p (σ a) x).1 < (p (σ g.top) x).1 ↔ a < g.top := by
    rcases lt_trichotomy a g.top with lt | rfl | gt
    · refine iff_of_true ((w lt).1.lt_of_ne ?_) lt
      intro eq
      rcases spot.unique (a:=σ a) (b:=σ g.top) ⟨σinj.ne lt.ne,eq⟩ with h|h
      · exact lt.ne (σinj h.1)
      · exact (lt.trans tb).ne (σinj h.1)
    · exact iff_of_false (lt_irrefl _) (lt_irrefl _)
    · exact iff_of_false (not_lt.mpr (w gt).1) (not_lt.mpr gt.le)
  have ed : e = d' := by
    rw [← m.depth_order, hσ, hσ]
    exact spot.under_eq
  have hk : g.val = k :=
    calc
      _ = (Iio g.top).ncard := by rw [← Finset.coe_Iio,ncard_coe_finset,Fin.card_Iio]; rfl
      _ = _ := by
        refine Eq.trans ?_ spot.card_left
        refine ncard_congr (fun a _ => σ a) (fun a => (P a).mpr) (fun _ _ _ _ e => σinj e) ?_
        intro b hb
        obtain ⟨a, rfl⟩ := σsurj b
        exact ⟨a, (P a).mp hb, rfl⟩
  rwa [ed, hk]

omit s in
lemma Diagram.eq_of_x_eq {d} (hc : c ∈ cs) (hd : d ∈ cs) (e : c.x = d.x) : c = d :=
  List.Pairwise.forall_of_forall_of_flip (R := fun c d : Crossing => c.x = d.x → c = d)
    (fun _ _ _ => rfl)
    (r.sorted.imp (fun h e => False.elim (ne_of_lt h e)))
    (r.sorted.imp (fun h e => False.elim (ne_of_gt h e))) hc hd e

private lemma read_atom (m : ElementaryStrip S a b w) (sub : Ioo a b ⊆ strandInterval) :
    ∃ ds, (List.Pairwise precedes ds) ∧ (∀ c, c ∈ ds ↔ c ∈ cs ∧ c.x ∈ Ioo a b) ∧
      Realizes w (ds.map Crossing.code) := by
  cases m with
  | regularStrip f =>
    refine ⟨[], .nil, fun c => ⟨(fun h => by cases h), ?_⟩, .nil _⟩
    rintro ⟨hc, x⟩
    exact (not_regular_at_crossing r s hc ⟨_, _, f.sorted_on_Icc ⟨x.1.le, x.2.le⟩⟩).elim
  | @box _ x f step o =>
    have mx : x ∈ Ioo a b := ⟨f.lower, f.upper⟩
    have n := (card_strands r s f.left (sub mx)).trans (card_strands r s f.right (sub mx)).symm
    cases step with
    | cup => dsimp only at n; omega
    | cap => dsimp only at n; omega
    | cross g e =>
      have mem := read_crossing r s f o (sub mx)
      refine ⟨[⟨x, g.val, e⟩], by simp, fun c => ?_, .cross _ _ _ _ _ (.nil _)⟩
      rw [List.mem_singleton]
      refine ⟨fun eq => eq ▸ ⟨mem, mx⟩, ?_⟩
      rintro ⟨hc, hx⟩
      exact r.eq_of_x_eq hc mem (f.unique_singular ⟨hx.1.le, hx.2.le⟩
          (not_regular_at_crossing r s hc))

private lemma read_scan {t} (m : ReadsStates S zeroColor a b w t) (sub : Ioo a b ⊆ strandInterval) :
    ∃ ds, (List.Pairwise precedes ds) ∧ (∀ c, c ∈ ds ↔ c ∈ cs ∧ c.x ∈ Ioo a b) ∧
      Realizes w (ds.map Crossing.code) := by
  induction m with
  | box p => exact read_atom r s p sub
  | @chain A B D a x b _ _ _ _ p q ih ig =>
    have ax := p.ends.1
    have xb := q.ends.1
    obtain ⟨ds, de, dm, dh⟩ := ih (fun _ h => sub ⟨h.1, h.2.trans xb⟩)
    obtain ⟨es, ee, em, eh⟩ := ig (fun _ h => sub ⟨ax.trans h.1, h.2⟩)
    refine ⟨ds ++ es, List.pairwise_append.mpr ⟨de, ee, ?_⟩, fun c => ?_, ?_⟩
    · exact fun u hu v hv => ((dm _).mp hu).2.2.trans ((em _).mp hv).2.1
    · rw [List.mem_append, dm, em]
      refine ⟨?_, ?_⟩
      · rintro (⟨hc,h,k⟩ | ⟨hc,h,k⟩)
        · exact ⟨hc, h, k.trans xb⟩
        · exact ⟨hc, ax.trans h, k⟩
      · rintro ⟨hc, h, k⟩
        rcases lt_trichotomy c.x x with l | e | l
        · exact .inl ⟨hc, h, l⟩
        · exact (not_regular_at_crossing r s hc (e ▸ ⟨_, p.ends.2.2⟩)).elim
        · exact .inr ⟨hc, l, k⟩
    · rw [List.map_append]; exact dh.append eh

lemma Diagram.realizes (m : ReadsMovie S (-1) 1 w) : Realizes w (cs.map Crossing.code) := by
  let : Std.Antisymm precedes := ⟨fun _ _ h k => (not_lt_of_ge (le_of_lt h) k).elim⟩
  let : Std.Irrefl precedes := ⟨fun _ => lt_irrefl _⟩
  obtain ⟨ds, de, dm, dh⟩ := read_scan r s m (fun _ h => h)
  have e : ds = cs := de.eq_of_mem_iff r.sorted
    (fun _ => (dm _).trans ⟨And.left, fun h => ⟨h, (r.crossings _ h).1⟩⟩)
  rw [← e]; exact dh

end

end OAI.Geometry.Skein.Projection.Braid
