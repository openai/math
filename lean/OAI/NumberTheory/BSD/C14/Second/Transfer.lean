module

public import OAI.NumberTheory.BSD.C04.Panel
import OAI.NumberTheory.BSD.C04.Panel.Stable
import OAI.NumberTheory.RankCircuits.Cash

noncomputable section
namespace OAI.NumberTheory.BSD.C14.Second
open HeckeWeil.AR

namespace Transfer

variable {L : Type*} [RankLat L]

/-! ### The diagram chase -/

/--
The kernel error `gap (D ⊓ f) v` bounds leakage out of `v ⊔ F` for a cut
in D landing in `f ⊔ E`, provided E lifts in F.
-/
lemma leak {D f v E F X : L} (lift : E ≤ f ⊔ D ⊓ F) (hD : X ≤ D)
    (h : X ≤ f ⊔ E) :
    gap X (v ⊔ F) ≤ gap (D ⊓ f) v := by
  have h' : X ≤ f ⊔ D ⊓ F := h.trans (sup_le le_sup_left lift)
  have h'' : X ≤ D ⊓ f ⊔ D ⊓ F :=
    (le_inf hD h').trans (inf_sup_le_assoc_of_le _ inf_le_left)
  exact (gap_mono (h''.trans (sup_le_sup le_rfl inf_le_right)) le_rfl).trans
    (gap_sup_right_le ..)

lemma transmit {D f v E₁ E₂ F₁ F₂ K : L}
    (lift₁ : E₁ ≤ f ⊔ D ⊓ F₁) (lift₂ : E₂ ≤ f ⊔ D ⊓ F₂)
    (liftK : K ≤ v ⊔ D ⊓ K)
    (bound : (v ⊔ F₁) ⊓ (v ⊔ F₂) ≤ v ⊔ K) :
    gap (f ⊔ E₁ ⊓ E₂) (f ⊔ K) ≤ (gap (D ⊓ f) v + gap (D ⊓ f) v) + gap (D ⊓ v) f := by
  let A := f ⊔ E₁ ⊓ E₂
  let X := D ⊓ A
  have OnD : X ≤ D := inf_le_left
  have source : A ≤ f ⊔ X := by
    have lead := lift₁.trans (sup_le_sup le_rfl inf_le_left)
    change A ≤ f ⊔ D ⊓ A
    rw [← sup_inf_assoc_of_le D (le_sup_left : f ≤ A)]
    exact le_inf (sup_le le_sup_left (inf_le_left.trans lead)) le_rfl
  calc
    _ ≤ gap X (f ⊔ K) := by
      refine (gap_mono_left source (f ⊔ K)).trans ?_
      simpa only [sup_left_idem] using gap_sup_left_le f X (f ⊔ K)
    _ ≤ _ := (gap_triangle _ (X ⊓ (v ⊔ K)) _).trans (add_le_add
      (by
        rw [gap_inf]
        have h₁ := leak (v := v) lift₁ OnD
          (inf_le_right.trans (sup_le_sup le_rfl inf_le_left))
        have h₂ := leak (v := v) lift₂ OnD
          (inf_le_right.trans (sup_le_sup le_rfl inf_le_right))
        refine (gap_anti_right X bound).trans ?_
        simpa only [inf_idem] using (gap_inf_le ..).trans (add_le_add h₁ h₂))
      (leak liftK (inf_le_left.trans OnD) inf_le_right))

variable {G : Type*}

@[expose] public section

/-- Auxiliary threshold fraction. -/
def t : ℝ := 1e-120

/-- Residual quotient fraction. -/
def r : ℝ := t - t^2

def d : ℝ := 1e-250

/-- Packet fraction per label in the twenty-site auxiliary span. -/
def s : ℝ := (1 - r) / 20

structure Bridge (V H : Panel L G) (D : L) : Prop where
  length : len D ≤ total L * (2 * t)
  toH (g : G) : V.pkt g (d * V.width) ⊓ H.pkt g (r * H.width) ≤ D
  toV (g : G) : H.pkt g (d * H.width) ⊓ V.pkt g (r * V.width) ≤ D
  touch (g : G) :
    total L * (s * t - 5 * t^2) ≤
      len (D ⊓ (V.pkt g (s * V.width) ⊓ H.pkt g (s * H.width)))

/-- Grid with packet side in a panel, spectator leaf (can include sector) on the other.
The packet side is what we shall transfer. -/
def grid (P : Panel L G) (a : ℝ) {ι : Type*} (g : ι → G) (f : ι → L) : L :=
  ⨆ i, P.pkt (g i) (a * P.width) ⊓ f i

end

variable {ι : Type*} {V H : Panel L G} {D x y : L} {S : Finset G}

lemma stable_grid (hc : H.Comm V) (a : ℝ) (g : ι → G) {f : ι → L}
    (hf : ∀ i, H.Stable (f i)) : H.Stable (grid V a g f) :=
  Panel.Stable.iSup fun _ => (hc _ _).inf (hf _)

lemma Bridge.symm (h : Bridge V H D) : Bridge H V D where
  length := h.length
  toH := h.toV
  toV := h.toH
  touch g := by rw [inf_comm (H.pkt ..)]; exact h.touch g

public lemma r_pos : 0 < r := by cash unfold [r, t]
public lemma s_pos : 0 < s := by cash unfold [s, r, t]
public lemma d_pos : 0 < d := by cash unfold [d]

/-! ### The twenty-site packet span, and quotienting it out -/

def fog (V : Panel L G) (S : Finset G) :=
  S.sup fun g => V.pkt g (s * V.width)

lemma sum_depth (V : Panel L G) (hs : S.card = 20) :
    ∑ _ ∈ S, max (s * V.width) 0 = (1 - r) * V.width := by
  rw [Finset.sum_const, hs, max_eq_left (mul_pos s_pos V.pos).le, nsmul_eq_mul]
  unfold s
  push_cast
  ring

variable [Infinite G]

lemma len_inf_fog (hs : S.card = 20) (hx : V.Stable x) :
    len (x ⊓ fog V S) = len x * (1 - r) := by
  rw [fog, hx.len_inf_span, sum_depth V hs, mul_div_cancel_right₀ _ V.pos.ne',
    min_eq_right (sub_le_self _ r_pos.le)]

lemma len_fog (V : Panel L G) (hs : S.card = 20) :
    len (fog V S) = total L * (1 - r) := by
  simpa using len_inf_fog hs V.stable_top

lemma len_sup_fog (hs : S.card = 20) (hx : V.Stable x) :
    len (fog V S ⊔ x) = len (fog V S) + len x * r := by
  rw [sup_comm]
  cash only [len_inf_fog hs hx, len_val x (fog V S)]

lemma sup_fog_gap (hs : S.card = 20) (hx : V.Stable x) (hy : V.Stable y) :
    gap (fog V S ⊔ x) (fog V S ⊔ y) = gap x y * r := by
  rw [gap_eq_sup, sup_sup_sup_comm, sup_idem, len_sup_fog hs (hx.sup hy),
    len_sup_fog hs hy, gap_eq_sup]
  ring

lemma sup_fog_inf (hs : S.card = 20) (hx : V.Stable x) (hy : V.Stable y) :
    (fog V S ⊔ x) ⊓ (fog V S ⊔ y) = fog V S ⊔ x ⊓ y := by
  symm
  refine eq_of_len_eq (le_inf (sup_le_sup le_rfl inf_le_left)
    (sup_le_sup le_rfl inf_le_right)) ?_
  have e := sup_fog_gap hs hx hy
  rw [gap_eq, gap_eq, len_sup_fog hs hx] at e
  rw [len_sup_fog hs (hx.inf hy)]
  cash only [e]

lemma add_fresh (hs : S.card = 20) (hx : V.Stable x) {g : G} (hg : g ∉ S) :
    x ≤ fog V S ⊔ x ⊓ V.pkt g (r * V.width) := by
  let p := V.pkt g (r * V.width)
  have disj : Disjoint (fog V S) p := by
    have h := (V.isCompl_span (fun _ => s * V.width) hg).disjoint
    rw [sum_depth V hs, show V.width - (1 - r) * V.width = r * V.width by ring] at h
    exact h
  have hp : len (x ⊓ p) = len x * r := by
    rw [hx.len_inf_pkt, max_eq_left (mul_pos r_pos V.pos).le,
      mul_div_cancel_right₀ _ V.pos.ne', min_eq_right]
    cash unfold [r, t]
  have eq : fog V S ⊔ x ⊓ p = fog V S ⊔ x := by
    apply eq_of_len_eq (sup_le_sup le_rfl inf_le_left)
    rw [len_sup_fog hs hx, ← hp, ← len_val,
      (disj.mono_right inf_le_right).eq_bot, len_bot, zero_add]
  rw [eq]
  exact le_sup_right

/-! ### Lifts -/

lemma grid_lift (hd : Bridge V H D) (hc : H.Comm V)
    (hs : S.card = 20) {g : ι → G} (hg : ∀ i, g i ∉ S)
    {f : ι → L} (hf : ∀ i, H.Stable (f i)) :
    grid V d g f ≤ fog H S ⊔ D ⊓ grid H r g f := by
  refine iSup_le fun i =>
    (add_fresh hs ((hc _ _).inf (hf i)) (hg i)).trans (sup_le_sup le_rfl (le_inf ?_ ?_))
  · exact (inf_le_inf inf_le_left le_rfl).trans (hd.toH _)
  · exact le_iSup_of_le i (le_inf inf_le_right (inf_le_left.trans inf_le_right))

lemma fresh_set (n : ℕ) (S : Finset G) :
    ∃ T : Finset G, T.card = n ∧ ∀ i ∈ T, i ∉ S := by
  obtain ⟨T, h, h'⟩ := (S.finite_toSet.infinite_compl).exists_subset_card_eq n
  exact ⟨T, h', fun _ hi => h hi⟩

lemma stable_lift (hd : Bridge V H D) (hc : H.Comm V) (hs : S.card = 20)
    (hx : V.Stable x) (hx' : H.Stable x) :
    x ≤ fog H S ⊔ D ⊓ x := by
  obtain ⟨n, hn⟩ := exists_nat_gt (1 / d)
  obtain ⟨T, ht, h⟩ := fresh_set n S
  have span : (T.sup fun i => V.pkt i (d * V.width)) = ⊤ := by
    apply V.span
    rw [Finset.sum_const, ht, nsmul_eq_mul, max_eq_left (mul_pos d_pos V.pos).le]
    cash only [hn, d_pos, V.pos]
  calc
    x = T.sup (fun i => x ⊓ V.pkt i (d * V.width)) := by
      rw [← hx.inf_span, span, inf_top_eq]
    _ ≤ _ := Finset.sup_le fun i hi =>
      (add_fresh hs (hx'.inf (hc _ _)) (h i hi)).trans (sup_le_sup le_rfl
        (le_inf ((inf_le_inf inf_le_right le_rfl).trans (hd.toH _))
          (inf_le_left.trans inf_le_left)))

/-! ### Kernel error -/

lemma kernel_length (hd : Bridge V H D) (hc : H.Comm V) (hs : S.card = 20) :
    len (D ⊓ fog H S) ≤ total L * (2 * t - r) := by
  have surj : D ⊔ fog H S = ⊤ := by
    rw [sup_comm]
    exact top_unique (by simpa using stable_lift hd hc hs V.stable_top H.stable_top)
  have eq := len_val D (fog H S)
  rw [surj, len_top, len_fog H hs] at eq
  cash only [eq, hd.length]

omit [Infinite G] in
lemma kernel_common (hd : Bridge V H D) (hs : S.card = 20) :
    total L * ((1 - r) * t - 100 * t^2) ≤ len ((D ⊓ fog H S) ⊓ fog V S) := by
  let z := fun g => D ⊓ (V.pkt g (s * V.width) ⊓ H.pkt g (s * H.width))
  calc
    _ = ∑ _ ∈ S, total L * (s * t - 5 * t^2) := by
      rw [Finset.sum_const, hs, nsmul_eq_mul]
      unfold s
      push_cast
      ring
    _ ≤ ∑ g ∈ S, len (z g) := Finset.sum_le_sum fun g _ => hd.touch g
    _ = len (S.sup z) := by
      symm
      refine V.len_sup_of_le (d := fun _ => s * V.width) ?_ (fun _ _ =>
        inf_le_right.trans inf_le_left)
      rw [sum_depth V hs]
      exact mul_le_of_le_one_left V.pos.le (sub_le_self _ r_pos.le)
    _ ≤ _ := len_mono (Finset.sup_le fun g hg =>
      le_inf (le_inf inf_le_left (inf_le_right.trans (inf_le_right.trans
        (Finset.le_sup (f := fun i => H.pkt i (s * H.width)) hg))))
        (inf_le_right.trans (inf_le_left.trans
          (Finset.le_sup (f := fun i => V.pkt i (s * V.width)) hg))))

lemma kernel_gap (hd : Bridge V H D) (hc : H.Comm V) (hs : S.card = 20) :
    gap (D ⊓ fog H S) (fog V S) ≤ total L * (102 * t^2) := by
  rw [gap_eq]
  cash only [kernel_common hd hs, kernel_length hd hc hs, total_nonneg L] unfold [r, t]

public theorem bound (hd : Bridge V H D) (hc : V.Comm H)
    {ι' : Type*} [Finite ι] [Finite ι'] (g : ι → G) (g' : ι' → G)
    {f : ι → L} {f' : ι' → L} (vf : ∀ i, V.Stable (f i)) (hf : ∀ i, H.Stable (f i))
    (vf' : ∀ i, V.Stable (f' i)) (hf' : ∀ i, H.Stable (f' i))
    {K : L} (vk : V.Stable K) (hk : H.Stable K)
    (hor : grid H r g f ⊓ grid H r g' f' ≤ K) :
    gap (grid V d g f ⊓ grid V d g' f') K ≤ total L * 1e-110 := by
  have finite := (Set.finite_range g).union (Set.finite_range g')
  obtain ⟨S, hs, fresh⟩ := fresh_set 20 finite.toFinset
  have m i : g i ∉ S := fun h => fresh _ h (finite.mem_toFinset.mpr (.inl ⟨_, rfl⟩))
  have m' i : g' i ∉ S := fun h => fresh _ h (finite.mem_toFinset.mpr (.inr ⟨_, rfl⟩))
  have bd := transmit (grid_lift hd hc.symm hs m hf) (grid_lift hd hc.symm hs m' hf')
    (stable_lift hd.symm hc hs hk vk) (by
      rw [sup_fog_inf hs (stable_grid hc _ _ vf) (stable_grid hc _ _ vf')]
      exact sup_le_sup le_rfl hor)
  rw [sup_fog_gap hs ((stable_grid hc.symm _ _ hf).inf (stable_grid hc.symm _ _ hf')) hk] at bd
  cash only [bd, kernel_gap hd hc.symm hs, kernel_gap hd.symm hc hs,
    total_nonneg L] unfold [r, t]

end Transfer
end OAI.NumberTheory.BSD.C14.Second
