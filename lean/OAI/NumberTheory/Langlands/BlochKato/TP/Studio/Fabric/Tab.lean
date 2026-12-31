module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Fabric.Loom
import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.RouteOps
import Mathlib.Tactic.Abel

/-!
# Budgeting for inertia bounds

An additive calculus of certificates `F.Tab` for applying Loom Bounds.
Fees and reserves operate **above** rug (rug is charged once overall).
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Fabric

section
variable {G : Type*} [AddCommGroup G]

/-- Sign for Tab (`true` for hot/upper, `false` for cold/lower). -/
def polarity : Bool → G →+ G
  | true => AddMonoidHom.id G
  | false => -(AddMonoidHom.id G)

@[simp] theorem polarity_true (x : G) : polarity true x = x := rfl
@[simp] theorem polarity_false (x : G) : polarity false x = -x := rfl

@[simp] theorem polarity_single (hot : Bool) (i : ℕ) (x : G) :
    polarity hot (Finsupp.single i x) = Finsupp.single i (polarity hot x) := by
  cases hot <;> simp

@[simp] theorem polarity_apply (hot : Bool) (f : ℕ →₀ G) (i : ℕ) :
    polarity hot f i = polarity hot (f i) := by
  cases hot <;> simp

end

variable {R P S B : Type} [Ring R]
  [AddCommGroup P] [Lattice P] [IsOrderedAddMonoid P]
  [AddCommGroup S] [PartialOrder S] [IsOrderedAddMonoid S] [Turn S]
  [AddCommGroup B] [Lattice B] [IsOrderedAddMonoid B]
  {F : Fabric R (Twist P S)} {t : Bed P S B} {a : Roads S}

variable (F t a) in
/--
Budget certificate for a forest inertia bound, hot (upper) or cold (lower).
* `U` : region of interest (can take all axes); pay allowances within `U`.
* `K` : cuts; `d` : contribution to ending twist.
* `useAxes` contains all axes involved (route or pair fees).
* `pay` : axes consumed for lower bounds.
* `fee` : contributions to the inertia threshold, axis by axis. Can be negative.
  Accounts for all allowance, width and debit effects, including shifts to corners.
  Doesn't include rug or background width.
-/
def Tab (hot : Bool) (U : Set ℕ) (K : Set (Twist P S)) (d : Twist P S)
    (useAxes pay : Finset ℕ) (fee : ℕ →₀ B) : Prop :=
  ∃ (l : Route P S) (v : ℕ →₀ B), l.Legal a ∧ F.Deploy t l v ∧
    l.cuts = K ∧ l.used ⊆ useAxes ∧ l.pay = pay ∧
    ∀ e ∈ corners K d, ∃ σ, t.Pays U e.2 σ ∧
      (∀ r ∉ Pair.within useAxes, e.2 r = 0 ∧ σ r = 0) ∧
      Bills.total σ + v ≤ fee + polarity hot (t.shift e)

namespace Tab

variable {hot : Bool} {U : Set ℕ} {K : Set (Twist P S)} {d : Twist P S}
  {seen pay : Finset ℕ} {fee : ℕ →₀ B}

omit [IsOrderedAddMonoid B] in
theorem forest (h : F.Tab t a hot U K d seen pay fee) : Forest a K := by
  obtain ⟨_, _, hl, _, hc, _⟩ := h
  exact ⟨_, hl, hc⟩

omit [IsOrderedAddMonoid B] in
theorem pay_subset (h : F.Tab t a hot U K d seen pay fee) : pay ⊆ seen := by
  obtain ⟨l, _, _, _, _, hu, rfl, _⟩ := h
  exact l.pay_sub_used.trans hu

theorem mono (h : F.Tab t a hot U K d seen pay fee) {U' seen' fee'}
    (hs : U' ⊆ U) (hsee : seen ⊆ seen') (hf : fee ≤ fee') :
    F.Tab t a hot U' K d seen' pay fee' := by
  obtain ⟨l, v, hl, hv, hc, hu, hp, hcorner⟩ := h
  refine ⟨l, v, hl, hv, hc, hu.trans hsee, hp, fun e he => ?_⟩
  obtain ⟨σ, hσ, hvis, hfee⟩ := hcorner e he
  refine ⟨σ, hσ.subset hs, ?_, hfee.trans (add_le_add hf le_rfl)⟩
  exact fun r hr => hvis r fun hr' => hr ⟨hsee hr'.1, hsee hr'.2⟩

theorem raise (h : F.Tab t a hot U K d seen pay fee) {fee'} (hf : fee ≤ fee') :
    F.Tab t a hot U K d seen pay fee' :=
  h.mono Set.Subset.rfl Finset.Subset.rfl hf

private theorem union_corner {D : Type} [AddCommGroup D] {K L : Set D} {x y e : D}
    (he : e ∈ corners (K ∪ L) (x + y)) :
    ∃ u ∈ corners K x, ∃ w ∈ corners L y, u + w = e := by
  classical
  obtain ⟨s, hs, rfl⟩ := he
  refine ⟨_, ⟨s.filter (· ∈ K), ?_, rfl⟩, _, ⟨s.filter (· ∉ K), ?_, rfl⟩, ?_⟩
  · exact fun _ hz => (Finset.mem_filter.mp hz).2
  · intro z hz
    obtain ⟨hz, hz'⟩ := Finset.mem_filter.mp hz
    exact (hs hz).resolve_left hz'
  · rw [sub_add_sub_comm, Finset.sum_filter_add_sum_filter_not]

omit [IsOrderedAddMonoid B] in
private theorem append_deploy {l l' : Route P S} {v v'}
    (h : F.Deploy t l v) (h' : F.Deploy t l' v') :
    F.Deploy t (l.append l') (v + v') := by
  induction l generalizing v with
  | nil =>
    rw [show v = 0 from h, zero_add]
    exact h'
  | cons _ _ ih =>
    obtain ⟨u, w, hu, hw, rfl⟩ := h
    rw [add_assoc]
    exact Deploy.cons hu (ih hw)

/-- Add certificates touching in at most one axis `x`, consuming on the
first side axes unused by the second. -/
theorem add {K' d' seen' pay' fee'}
    (h : F.Tab t a hot U K d seen pay fee)
    (h' : F.Tab t a hot U K' d' seen' pay' fee')
    (x : ℕ) (hd : Disjoint pay seen') (hx : seen ∩ seen' ⊆ {x}) :
    F.Tab t a hot U (K ∪ K') (d + d') (seen ∪ seen') (pay ∪ pay') (fee + fee') := by
  obtain ⟨l, v, hl, hv, rfl, hu, rfl, hc⟩ := h
  obtain ⟨l', v', hl', hv', rfl, hu', rfl, hc'⟩ := h'
  refine ⟨_, _, hl.append hl' (hd.mono_right hu'), append_deploy hv hv',
    Route.cuts_append _ _, ?_, Route.pay_append _ _, fun e he => ?_⟩
  · rw [Route.used_append]
    exact Finset.union_subset_union hu hu'
  obtain ⟨m, hm, n, hn, rfl⟩ := union_corner he
  obtain ⟨σ, p, q, hfee⟩ := hc m hm
  obtain ⟨τ, p', q', hfee'⟩ := hc' n hn
  refine ⟨σ + τ, ⟨add_nonneg p.1 p'.1, ?_⟩, ?_, ?_⟩
  · intro r hr
    simp only [Prod.snd_add, Finsupp.add_apply]
    by_cases hj : r ∈ Pair.within seen
    · have hj' : r ∉ Pair.within seen' := by
        intro hb
        have hi := hx (Finset.mem_inter.mpr ⟨hj.1, hb.1⟩)
        have hj₂ := hx (Finset.mem_inter.mpr ⟨hj.2, hb.2⟩)
        exact r.ne ((Finset.mem_singleton.mp hi).trans (Finset.mem_singleton.mp hj₂).symm)
      rw [(q' r hj').1, (q' r hj').2, add_zero, add_zero]
      exact p.2 r hr
    · rw [(q r hj).1, (q r hj).2, zero_add, zero_add]
      exact p'.2 r hr
  · intro r hr
    obtain ⟨he, hσ⟩ := q r fun hr' => hr
      ⟨Finset.mem_union_left _ hr'.1, Finset.mem_union_left _ hr'.2⟩
    obtain ⟨he', hτ⟩ := q' r fun hr' => hr
      ⟨Finset.mem_union_right _ hr'.1, Finset.mem_union_right _ hr'.2⟩
    simp [he, he', hσ, hτ]
  · rw [map_add, map_add, map_add, add_add_add_comm, add_add_add_comm fee]
    exact add_le_add hfee hfee'

omit [IsOrderedAddMonoid B] in
/-- Translating by an arbitrary unary twist has an exact effect on the fee. -/
theorem translate (h : F.Tab t a hot U K d seen pay fee)
    (d₀ : Twist P S) (hd : d₀.2 = 0) :
    F.Tab t a hot U K (d₀ + d) seen pay (fee - polarity hot (t.shift d₀)) := by
  obtain ⟨l, v, hl, hv, hc, hu, hp, hcorner⟩ := h
  refine ⟨l, v, hl, hv, hc, hu, hp, fun e he => ?_⟩
  have he' := corners_add he (-d₀)
  rw [add_right_comm d₀, add_neg_cancel, zero_add] at he'
  obtain ⟨σ, hσ, hvis, hfee⟩ := hcorner _ he'
  simp only [Prod.snd_add, Prod.snd_neg, hd, neg_zero, add_zero] at hσ hvis
  refine ⟨σ, hσ, hvis, ?_⟩
  rw [sub_add_eq_add_sub, add_sub_assoc, sub_eq_add_neg]
  rwa [map_add, map_add, map_neg, map_neg] at hfee

theorem lower (h : F.Tab t a false U K d seen pay fee)
    (bounds : F.Bounds t a)
    (I : Finset ℕ) (hs : (I : Set ℕ) ⊆ U) (n : ℤ) (hn : n + pay.card ≤ I.card)
    (hfee : ∀ i ∈ I, t.rug i + fee i ≤ - t.b i) : (F.slot K d).AtLeast n := by
  obtain ⟨l, v, hl, hv, rfl, _, rfl, hcorner⟩ := h
  refine bounds.lower hl hv n (fun e he => ?_)
  obtain ⟨σ, hσ, _, c⟩ := hcorner e he
  refine ⟨I, σ, hn, hσ.subset hs, fun i hi => ?_⟩
  have cv : Bills.total σ i + v i ≤ fee i - t.shift e i :=
    by rw [sub_eq_add_neg]; exact c i
  unfold Bed.w Bed.due
  apply neg_le_neg_iff.mp
  rw [neg_neg]
  calc
    _ = t.rug i + (Bills.total σ i + v i) - v i := by abel
    _ ≤ t.rug i + (fee i - t.shift e i) - v i :=
      sub_le_sub (add_le_add le_rfl cv) le_rfl
    _ ≤ -t.b i - t.shift e i - v i := by
      rw [← add_sub_assoc]
      exact sub_le_sub (sub_le_sub (hfee i hi) le_rfl) le_rfl
    _ = _ := by abel

theorem upper (h : F.Tab t a true U K d seen pay fee)
    (bounds : F.Bounds t a)
    (I : Finset ℕ) (hs : (I : Set ℕ)ᶜ ⊆ U)
    (hfee : ∀ i ∉ I, t.rug i + fee i ≤ t.b i) :
    (F.slot K d).AtMost I.card := by
  obtain ⟨l, v, hl, hv, rfl, _, _, hcorner⟩ := h
  refine bounds.upper hl hv _ (fun e he => ?_)
  obtain ⟨σ, hσ, _, c⟩ := hcorner e he
  refine ⟨I, σ, le_rfl, hσ.subset hs, fun i hi => ?_⟩
  rw [le_sub_iff_add_le, Bed.w, Bed.due, add_assoc]
  exact (add_le_add le_rfl (show Bills.total σ i + v i ≤ fee i + t.shift e i from c i)).trans
    (by rw [← add_assoc]; exact add_le_add (hfee i hi) le_rfl)

theorem lower_add (h : F.Tab t a false U K d seen pay fee) (bounds : F.Bounds t a)
    (d₀ : Twist P S) (hd : d₀.2 = 0)
    (I : Finset ℕ) (hs : (I : Set ℕ) ⊆ U) (n : ℤ) (hn : n + pay.card ≤ I.card)
    (hfee : ∀ i ∈ I, t.rug i + fee i ≤ - t.w d₀ i) :
    (F.slot K (d₀ + d)).AtLeast n := by
  refine (h.translate d₀ hd).lower bounds I hs n hn fun i hi => ?_
  rw [polarity_false, sub_neg_eq_add, Finsupp.add_apply, ← add_assoc,
    ← le_sub_iff_add_le]
  simpa [Bed.w, sub_eq_add_neg, add_comm] using hfee i hi

theorem upper_add (h : F.Tab t a true U K d seen pay fee) (bounds : F.Bounds t a)
    (d₀ : Twist P S) (hd : d₀.2 = 0)
    (I : Finset ℕ) (hs : (I : Set ℕ)ᶜ ⊆ U)
    (hfee : ∀ i ∉ I, t.rug i + fee i ≤ t.w d₀ i) :
    (F.slot K (d₀ + d)).AtMost I.card := by
  refine (h.translate d₀ hd).upper bounds I hs fun i hi => ?_
  rw [polarity_true, Finsupp.sub_apply, ← add_sub_assoc, sub_le_iff_le_add]
  exact hfee i hi

end Tab

/-! ### Constructors -/

variable (t) in
/-- Accepting the fee bid on a single seam contribution. -/
def Bid (hot : Bool) (U : Set ℕ) (x y : ℕ) (s : S) (u v : B) : Prop :=
  ∃ a b : B, 0 ≤ a ∧ 0 ≤ b ∧
    (x ∈ U → y ∈ U → t.ask s (a, b) ∧ t.ask (turn s) (b, a)) ∧
    a ≤ u + polarity hot (t.mass s) ∧ b ≤ v + polarity hot (t.mass (turn s))

variable {hot : Bool} {U : Set ℕ} {x y : ℕ} {s : S} {u v : B}

omit [Lattice P] [IsOrderedAddMonoid P] [IsOrderedAddMonoid S] [IsOrderedAddMonoid B] in
theorem Bid.flip (h : Bid t hot U x y s u v) :
    Bid t hot U y x (turn s) v u := by
  obtain ⟨a, b, ha, hb, hask, hx, hy⟩ := h
  refine ⟨b, a, hb, ha, ?_, hy, by simpa⟩
  intro hy hx
  simpa using (hask hx hy).symm

omit [IsOrderedAddMonoid P] [IsOrderedAddMonoid S] [IsOrderedAddMonoid B] in
theorem Bid.zero (ok : t.OK) (hu : 0 ≤ u) (hv : 0 ≤ v) : Bid t hot U x y 0 u v :=
  ⟨0, 0, le_rfl, le_rfl, fun _ _ => ⟨ok.free, by rw [map_zero]; exact ok.free⟩,
    by simpa, by simpa⟩

omit [IsOrderedAddMonoid B] in
theorem Debit.trivial_zero {c : Twist P S} (hc : 0 ≤ c) : F.Debit t c 0 := by
  have crt : F.CRT 0 c := crt_zero_left hc
  have relay : F.Relay c 0 0 := ⟨crt.monic, crt.guard⟩
  exact ⟨0-0, 0-0, ⟨_, _, _, _, relay, relay, crt_zero_left le_rfl, rfl, rfl⟩, by simp⟩

namespace Tab

open Finsupp (single)

omit [IsOrderedAddMonoid P] [IsOrderedAddMonoid S] in
private theorem invoice_pair (ok : t.OK) (r : Pair) (h : Bid t hot U r.i r.j s u v) :
    ∃ σ, t.Pays U (stitch (P := P) r s).2 σ ∧
      (∀ r' ∉ Pair.within ({r.i, r.j} : Finset ℕ), (stitch (P := P) r s).2 r' = 0 ∧ σ r' = 0) ∧
      Bills.total σ ≤ single r.i u + single r.j v + polarity hot (t.shift (stitch r s)) := by
  obtain ⟨a, b, ha, hb, hask, hx, hy⟩ := h
  rw [stitch_snd]
  refine ⟨single r (a, b), ⟨Finsupp.single_nonneg.mpr ⟨ha, hb⟩, ?_⟩, ?_, ?_⟩
  · intro r' hr
    by_cases e : r = r'
    · subst r'
      rw [Finsupp.single_eq_same, Finsupp.single_eq_same]
      exact (hask hr.1 hr.2).1
    · rw [Finsupp.single_eq_of_ne (Ne.symm e), Finsupp.single_eq_of_ne (Ne.symm e)]
      exact ok.free
  · intro r' hr
    have ne : r ≠ r' := by rintro rfl; simp at hr
    simp [ne]
  · rw [Bills.total_single, Bed.shift_stitch, map_add, polarity_single, polarity_single,
      add_add_add_comm (single r.i u), ← Finsupp.single_add, ← Finsupp.single_add]
    exact add_le_add (Finsupp.single_le_single.mpr hx) (Finsupp.single_le_single.mpr hy)

omit [IsOrderedAddMonoid P] [IsOrderedAddMonoid S] in
private theorem invoice (ok : t.OK) (ne : x ≠ y) (h : Bid t hot U x y s u v) :
    ∃ σ, t.Pays U (seam (P := P) x y s).2 σ ∧
      (∀ r ∉ Pair.within ({x, y} : Finset ℕ), (seam (P := P) x y s).2 r = 0 ∧ σ r = 0) ∧
      Bills.total σ ≤ single x u + single y v + polarity hot (t.shift (seam x y s)) := by
  rcases lt_or_gt_of_ne ne with hxy | hxy
  · rw [seam_of_lt hxy]
    exact invoice_pair ok ⟨_, _, hxy⟩ h
  · rw [seam_of_gt hxy, Finset.pair_comm, add_comm (single x u)]
    exact invoice_pair ok ⟨_, _, hxy⟩ h.flip

omit [IsOrderedAddMonoid B] in
theorem nil (ok : t.OK) (seen : Finset ℕ := ∅) : F.Tab t a hot U ∅ 0 seen ∅ 0 := by
  refine ⟨.nil, 0, trivial, Deploy.nil, rfl, Finset.empty_subset _, rfl, ?_⟩
  simp only [corners_empty, Set.mem_singleton_iff, forall_eq]
  exact ⟨0, ⟨le_rfl, fun _ _ => ok.free⟩, by simp⟩

theorem free (ok : t.OK) (ne : x ≠ y) (h : Bid t hot U x y s u v) :
    F.Tab t a hot U ∅ (seam x y s) {x, y} ∅ (single x u + single y v) := by
  refine ⟨.nil, 0, trivial, Deploy.nil, rfl, Finset.empty_subset _, rfl, ?_⟩
  simp only [corners_empty, Set.mem_singleton_iff, forall_eq, add_zero]
  exact invoice ok ne h

private theorem corner_options {D : Type} [AddCommGroup D] {c d e : D}
    (he : e ∈ corners {c} d) : e = d ∨ e = d - c := by
  have hc : c ∉ (∅ : Set D) := Set.notMem_empty _
  rw [show ({c} : Set D) = insert c ∅ by simp, corners_insert hc, corners_empty, corners_empty] at he
  exact he

/-- Marking an axis pays for arbitrary budget on that axis. -/
theorem tag (al : F.Aligned t) (x : ℕ) {p : P} (hp : 0 ≤ p) (u : B) :
    F.Tab t a hot U {mark x p} 0 {x} {x} (single x u) := by
  let b₂ := u + polarity hot (-t.pole p)
  let b := - ((u ⊓ b₂) ⊓ 0)
  have hb : 0 ≤ b := neg_nonneg.mpr inf_le_right
  refine ⟨.cons (.tag x p) .nil, single x (-b), by simp [hp], ?_, by simp, by simp, by simp,
    fun e he => ?_⟩
  · exact ⟨_, _, Debit.tag al.covered al.ok x hp hb, Deploy.nil, (add_zero _).symm⟩
  · have h0 : e.2 = 0 := by rcases corner_options he with rfl | rfl <;> simp
    refine ⟨0, ?_, by simp [h0], ?_⟩
    · rw [h0]
      exact ⟨le_rfl, fun _ _ => al.ok.free⟩
    rw [map_zero, zero_add, show -b = (u ⊓ b₂) ⊓ 0 from neg_neg _]
    rcases corner_options he with rfl | rfl
    · rw [map_zero, map_zero, add_zero]
      exact Finsupp.single_le_single.mpr (inf_le_left.trans inf_le_left)
    · rw [zero_sub, map_neg, Bed.shift_mark, ← Finsupp.single_neg, polarity_single,
        ← Finsupp.single_add]
      exact Finsupp.single_le_single.mpr (inf_le_left.trans inf_le_right)

/--
Single seam cut (`y` pays). Use `s = c` (ending) or `s = 0` (plain);
in either case one of the bids is easy by `Bid.zero`.
-/
theorem edge (ok : t.OK) (ne : x ≠ y) {c : S} (hc : 0 ≤ c) (ha : a y x (turn c))
    (h : Bid t hot U x y s u v) (h' : Bid t hot U x y (s - c) u v) {p q : B}
    (hd : F.Debit t (seam x y c) (single x p + single y q)) :
    F.Tab t a hot U {seam x y c} (seam x y s) {x, y} {y}
      (single x (u+p) + single y (v+q)) := by
  refine ⟨.cons (.edge y x (turn c)) .nil, single x p + single y q, ?_, ?_,
    by simp [seam_turn], by simp [Finset.pair_comm], by simp, fun e he => ?_⟩
  · exact ⟨⟨ne.symm, turn_nonneg.mpr hc, ha⟩, by simp, trivial⟩
  · refine ⟨_, _, ?_, Deploy.nil, (add_zero _).symm⟩
    rwa [Job.val_edge, seam_turn]
  obtain ⟨s', rfl, hs'⟩ : ∃ s', e = seam x y s' ∧ Bid t hot U x y s' u v := by
    rcases corner_options he with rfl | rfl
    · exact ⟨_, rfl, h⟩
    · exact ⟨_, (map_sub ..).symm, h'⟩
  obtain ⟨σ, hσ, hvis, hfee⟩ := invoice ok ne hs'
  refine ⟨σ, hσ, hvis, (add_le_add hfee le_rfl).trans ?_⟩
  rw [Finsupp.single_add, Finsupp.single_add]
  exact le_of_eq (by abel)

end Tab

end OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Fabric
