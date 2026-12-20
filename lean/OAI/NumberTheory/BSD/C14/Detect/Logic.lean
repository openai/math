module

public import OAI.NumberTheory.BSD.C04.Panel
public import OAI.NumberTheory.BSD.Cat.Grid.RectDefs
public import OAI.NumberTheory.BSD.C14.Detect.Scales
public import OAI.NumberTheory.BSD.Dyad
import OAI.NumberTheory.RankCircuits.Cash

namespace OAI.NumberTheory.BSD.C14.Detect
open HeckeWeil.AR
variable {L ι : Type*}

section Eliminate
variable [Lattice L] [OrderBot L] [IsModularLattice L] [DecidableEq ι]
variable (s : Finset ι) (g : ι → L)

omit [IsModularLattice L] in
public theorem sup_split (i : ι) (hi : i ∈ s) :
    s.sup g = (s.erase i).sup g ⊔ g i := by
  nth_rw 1 [← Finset.insert_erase hi]
  rw [Finset.sup_insert, sup_comm]

/-- Isolate one component of a decomposition. -/
public theorem isolate (i : ι) (hi : i ∈ s) {x : L} (hx : x ≤ s.sup g) :
    x ≤ (s.erase i).sup g ⊔ g i ⊓ ((s.erase i).sup g ⊔ x) := by
  rw [sup_split s g i hi] at hx
  rw [← sup_inf_assoc_of_le (g i) le_sup_left]
  exact le_inf hx le_sup_right

public theorem via_parts' {x d : L} (hx : x ≤ s.sup g)
    (h : ∀ i ∈ s, g i ⊓ ((s.erase i).sup g ⊔ x) ≤ d) :
    x ≤ d := by
  let r (t : Finset ι) (i : ι) := if i ∈ t then g i ⊓ d else g i
  have claim (t : Finset ι) (ht : t ⊆ s) : x ≤ s.sup (r t) := by
    induction t using Finset.induction with
    | empty => simpa [r] using hx
    | @insert i t hni ih =>
        have hi : i ∈ s := ht (Finset.mem_insert_self ..)
        have hj := isolate s (r t) i hi (ih (Finset.subset_insert _ _ |>.trans ht))
        have le : (s.erase i).sup (r t) ≤ (s.erase i).sup g :=
          Finset.sup_mono_fun (fun j _ => by
            dsimp [r]; split
            · exact inf_le_left
            · exact le_rfl)
        rw [sup_split s _ i hi,
          Finset.sup_congr (f := r (insert i t)) (g := r t) rfl
            (fun j hj => by simp [r, (Finset.mem_erase.mp hj).1])]
        apply hj.trans
        apply sup_le_sup_left
        simp only [r, Finset.mem_insert_self, ite_true, hni, ite_false]
        apply le_inf inf_le_left
        exact (inf_le_inf_left _ (sup_le_sup_right le x)).trans (h i hi)
  exact (claim s (Finset.Subset.refl s)).trans (Finset.sup_le fun i hi => by simp [r, hi])

/-- Row elimination modulo an error cut (`d`). -/
public theorem via_parts {x d : L} (hx : x ≤ s.sup g)
    (hov : ∀ i ∈ s, g i ⊓ (s.erase i).sup g ≤ d)
    (h : ∀ i ∈ s, x ≤ (s.erase i).sup g ⊔ g i ⊓ d) :
    x ≤ d := by
  apply via_parts' s g hx
  intro i hi
  calc
    _ ≤ g i ⊓ ((s.erase i).sup g ⊔ g i ⊓ d) :=
      inf_le_inf_left _ (sup_le le_sup_left (h i hi))
    _ = g i ⊓ d ⊔ g i ⊓ (s.erase i).sup g := by
      rw [inf_comm, sup_comm _ (g i ⊓ d), sup_inf_assoc_of_le _ inf_le_left,
          inf_comm ((s.erase i).sup g)]
    _ ≤ d := sup_le inf_le_right (hov i hi)

end Eliminate

section Greedy
variable [RankLat L]

private theorem gap_meets (a b : ι → L) (s : Finset ι) :
    gap (s.inf a) (s.inf b) ≤ ∑ i ∈ s, gap (a i) (b i) := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | @insert i s hi ih =>
      rw [Finset.inf_insert, Finset.inf_insert, Finset.sum_insert hi]
      exact (gap_inf_le ..).trans (add_le_add le_rfl ih)

/-- Uniform-rectangle rank argument. `f t i u` is a rectangle indexed by
a site `u`, a test `i`, and a parameter `t` (hidden from the choice of sites).
At each `t`, one "very relevant" site would already guarantee gain over
the floor `d`, through the intersection of its rectangles. If joins within
each test don't see the parameter in their rank, we can achieve a uniform
gain with a uniformly small set of sites. -/
public theorem greedy {T G : Type*} [Finite G] (s : Finset ι) (o : T)
    (f : T → ι → G → L) (d : L)
    (hrk : ∀ t i, i ∈ s → ∀ a : Finset G, len (a.sup (f t i)) = len (a.sup (f o i)))
    {c : ℝ} (hc : 0 ≤ c)
    (hw : ∀ t, ∃ (u : G) (r : L), (∀ i ∈ s, r ≤ f t i u) ∧ 2*c ≤ gap r d) :
    ∃ a : Finset G, a.card * c ≤ s.card * len (⊤ : L) ∧
      ∀ t, c ≤ gap (s.inf fun i => a.sup (f t i)) d := by
  classical
  let := Fintype.ofFinite G
  let Y (a : Finset G) := ∑ i ∈ s, len (a.sup (f o i))
  let U (a : Finset G) := Y a - a.card * c
  obtain ⟨a, -, hm⟩ := Finset.univ.exists_max_image U Finset.univ_nonempty
  refine ⟨a, ?_, ?_⟩
  · have h0 : U ∅ = 0 := by simp [U, Y]
    have hnonneg : 0 ≤ U a := h0 ▸ hm ∅ (Finset.mem_univ _)
    refine (sub_nonneg.mp hnonneg).trans ?_
    simpa only [Y, nsmul_eq_mul] using
      s.sum_le_card_nsmul (fun i => len (a.sup (f o i))) (len (⊤ : L))
        (fun _ _ => len_mono le_top)
  intro t
  obtain ⟨u, r, hu, hg⟩ := hw t
  let b := insert u a
  let X (a : Finset G) := s.inf fun i => a.sup (f t i)
  have hr : r ≤ X b :=
    Finset.le_inf fun i hi => (hu i hi).trans (Finset.le_sup (Finset.mem_insert_self ..))
  have hd : gap (X b) (X a) ≤ Y b - Y a := by
    unfold Y
    rw [← Finset.sum_sub_distrib]
    refine (gap_meets ..).trans (Finset.sum_le_sum ?_)
    intro i hi
    rw [gap_of_ge (Finset.sup_mono (Finset.subset_insert u a)), hrk t i hi, hrk t i hi]
  have hmax := hm b (Finset.mem_univ _)
  have hb : (b.card : ℝ) ≤ a.card + 1 := by exact_mod_cast Finset.card_insert_le u a
  change c ≤ gap (X a) d
  cash -zeta only [hc,hg,gap_mono_left hr d,gap_triangle (X b) (X a) d,hd,hb,hmax] unfold [U]

end Greedy

/-- Pure lattice core for producing supported low-cost families.

`P x r` should express that family `x` is rational and price bounded by
`r` (sector mixing with rebate). `D t` is target support up to the floor
`d`. The `f t i u` are rectangle witnesses and `g t i` are the graph
packets. `p` is desired rank fraction gain over the floor. -/
public theorem supported_family [RankLat L] [DecidableEq ι]
    {T G : Type*} [Finite G]
    (s : Finset ι) (o : T)
    (P : (T → L) → ℝ → Prop) (f : T → ι → G → L) (g : T → ι → L)
    (d : L) (D : T → L)
    {p e : ℝ} (hp : 0 < p) (he : 0 ≤ e)
    (hv : 0 < len (⊤ : L))
    (hmono : ∀ {x r r'}, P x r → r ≤ r' → P x r')
    (hbot : P ⊥ 0)
    (htop : P ⊤ 0)
    (hinf : ∀ {x r y r'}, P x r → P y r' → P (x ⊓ y) (r+r'))
    (hsup : ∀ {x r y r'}, P x r → P y r' → P (x ⊔ y) (r+r'))
    (hd : P (fun _ => d) e)
    (hf : ∀ i ∈ s, ∀ u, P (fun t => f t i u) e)
    (hrk : ∀ t i, i ∈ s → ∀ a : Finset G, len (a.sup (f t i)) = len (a.sup (f o i)))
    (hw : ∀ t, ∃ (u : G) (r : L), (∀ i ∈ s, r ≤ f t i u) ∧
      2*(p * len (⊤ : L)) ≤ gap r d)
    (hD : ∀ t, d ≤ D t)
    (hspan : ∀ t, (⊤ : L) ≤ s.sup (g t))
    (hov : ∀ t i, i ∈ s → g t i ⊓ (s.erase i).sup (g t) ≤ D t)
    (hsupp : ∀ t i, i ∈ s → ∀ u, f t i u ≤ (s.erase i).sup (g t) ⊔ g t i ⊓ D t) :
    ∃ x : T → L, P x ((1+s.card^2/p)*e) ∧
      (∀ t, len d + p * len (⊤ : L) ≤ len (x t)) ∧ ∀ t, x t ≤ D t := by
  obtain ⟨a, ha, hr⟩ := greedy s o f d hrk (mul_nonneg hp.le hv.le) hw
  let y t := s.inf fun i => a.sup (f t i)
  refine ⟨fun t => y t ⊔ d, ?_, ?_, ?_⟩
  · have hx (i : ι) (hi : i ∈ s) (b : Finset G) :
        P (fun t => b.sup (f t i)) (b.card * e) := by
      classical
      induction b using Finset.induction with
      | empty => simp; exact hbot
      | @insert u b hu ih =>
          simp only [Finset.sup_insert, Finset.card_insert_of_notMem hu, Nat.cast_add,
            Nat.cast_one, add_mul, one_mul]
          rw [add_comm]
          exact hsup (hf i hi u) ih
    have hy (s' : Finset ι) (hs : s' ⊆ s) :
        P (fun t => s'.inf fun i => a.sup (f t i)) (s'.card * (a.card * e)) := by
      induction s' using Finset.induction with
      | empty => simp; exact htop
      | @insert i s' hi ih =>
          simp only [Finset.inf_insert, Finset.card_insert_of_notMem hi, Nat.cast_add,
            Nat.cast_one, add_mul, one_mul]
          rw [add_comm]
          exact hinf (hx i (hs (Finset.mem_insert_self ..)) _)
            (ih ((Finset.subset_insert ..).trans hs))
    refine hmono (hsup (hy s (Finset.Subset.refl _)) hd) ?_
    have ha' : (a.card : ℝ) ≤ s.card / p := by cash only [ha,hp,hv]
    calc
      _ ≤ s.card * ((s.card / p) * e) + e := by gcongr
      _ = _ := by ring
  · intro t
    have h : p * len (⊤ : L) ≤ gap (y t) d := hr t
    rw [gap_eq_sup] at h
    exact le_sub_iff_add_le'.mp h
  · intro t
    refine sup_le ?_ (hD t)
    apply via_parts s (g t) (le_top.trans (hspan t)) (hov t)
    intro i hi
    exact (Finset.inf_le hi).trans (Finset.sup_le (fun u _ => hsupp t i hi u))

end OAI.NumberTheory.BSD.C14.Detect

namespace OAI.NumberTheory.BSD.C14.Detect
open HeckeWeil.AR Filter

open RankCircuits.EC (Pt Grid grid)

private theorem sites (s : Sizes) (t p : Dyad) (n : ℕ) :
    ∃ u : Finset Dyad, u.card = n ∧
      ∀ b ∈ u, Set.InjOn (fun k : ℤ => k • (t+b) + p) (↑s.tests) := by
  let : NeZero s.M := ⟨s.M_pos.ne'⟩
  let f (b : Dyad) : Pt := (t+b : Dyad)
  have hf : Function.Injective f := Subtype.val_injective.comp (add_right_injective _)
  have hs : (grid s.M : Set Pt).Finite :=
    Set.finite_coe_iff.mp (inferInstanceAs (Finite (Grid s.M)))
  obtain ⟨u, hu, e⟩ := (hs.preimage hf.injOn).infinite_compl.exists_subset_card_eq n
  refine ⟨u, e, fun b hb i hi j hj heq => ?_⟩
  by_contra h
  obtain ⟨c,hc⟩ := s.sub_dvd_M hi hj h
  apply hu hb
  apply (Dyad.grid_iff_smul _ (t+b)).mpr
  replace heq : i • (t+b) = j • (t+b) := add_right_cancel heq
  rw [← natCast_zsmul, hc, mul_comm, mul_smul, sub_smul, heq, sub_self, smul_zero]

variable {L M P : Type*} [RankLat L] [RankLat M] [RankLat P]

private theorem gap_join {ι : Type*} (s : Finset ι) (f : ι → P) (x : P) :
    gap (s.sup f) x ≤ ∑ i ∈ s, gap (f i) x := by
  classical
  induction s using Finset.induction with
  | empty => simpa using (gap_of_le (bot_le (a := x))).le
  | insert i s h ih =>
      rw [Finset.sup_insert,Finset.sum_insert h]
      simpa using (gap_sup_le _ _ x x).trans (add_le_add le_rfl ih)

private theorem box_join_le (R : Rect L M P) {ι : Type*} (s : Finset ι)
    (x : L) (y : ι → M) (z : P) (h : ∀ i ∈ s, R.box x (y i) ≤ z) :
    R.box x (s.sup y) ≤ z := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert i s _ ih =>
      rw [Finset.sup_insert, R.box_sup_right]
      exact sup_le (h i (Finset.mem_insert_self ..))
        (ih (fun j hj => h j (Finset.mem_insert_of_mem hj)))

/-- Covering the product by boxes lying in graph packets. -/
public theorem cover (s : Sizes) (R : Rect L M P) (Y : Panel L Dyad) (V : Panel M Dyad)
    (t p : Dyad) {U : ℚ} (hy : Y.width = U) (hv : V.width = s.f)
    (z : P)
    (h : ∀ k ∈ s.tests, ∀ b : Dyad, ∀ e : ℚ, 0 < e → e < U → e < s.a →
      R.box (Y.pkt b e) (V.pkt (k • (t+b) + p) (↑(s.a-e))) ≤ z) :
    ⊤ ≤ z := by
  rw [← gap_eq_zero]
  refine le_antisymm ?_ (gap_nonneg _ _)
  let C := len (⊤ : P) * s.tests.card / V.width
  suffices he : ∀ᶠ n : ℕ in atTop, gap ⊤ z ≤ C * (Y.width / n) from
    mul_zero C ▸ le_of_tendsto_of_tendsto tendsto_const_nhds
      ((tendsto_const_div_atTop_nhds_zero_nat Y.width).const_mul C) he

  have ha : (0 : ℝ) < s.a := by exact_mod_cast s.a_pos
  have hc : s.tests.card * (s.a : ℝ) = V.width := by
    rw [hv]; exact_mod_cast s.card_mul_a
  filter_upwards [eventually_gt_atTop 1,
    (tendsto_const_div_atTop_nhds_zero_nat Y.width).eventually (gt_mem_nhds ha)]
    with n hn hsmall
  have hn' : (1 : ℝ) < n := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < n := zero_lt_one.trans hn'
  let e : ℚ := U / n
  have eq : (e : ℝ) = Y.width / n := by simp [e,hy]
  have e0 : (0 : ℝ) < e := eq.symm ▸ div_pos Y.pos hn0
  have eu : (e : ℝ) < Y.width := eq.symm ▸ div_lt_self Y.pos hn'
  have ea : (e : ℝ) < s.a := by rw [eq]; exact hsmall
  obtain ⟨u,hu,hi⟩ := sites s t p n
  let ys b := Y.pkt b e
  let vs b k := V.pkt ((k : ℤ) • (t+b) + p) (↑(s.a-e))
  have hspan : u.sup (R.left ∘ ys) = ⊤ := by
    rw [← map_finset_sup]
    have hsp : u.sup ys = ⊤ := Y.span (d := fun _ => e) (by
      rw [Finset.sum_const,max_eq_left e0.le,hu,nsmul_eq_mul,eq,mul_div_cancel₀ _ hn0.ne'])
    simp [hsp]
  rw [← hspan, ← eq]
  apply (gap_join ..).trans
  rw [show C * ↑e = ∑ _b ∈ u, C * ↑e / n by
    rw [Finset.sum_const,hu,nsmul_eq_mul,mul_div_cancel₀ _ hn0.ne']]
  refine Finset.sum_le_sum fun b hb => ?_
  have sub : R.box (ys b) (s.tests.sup (vs b)) ≤ z :=
    box_join_le _ _ _ _ _ (fun k hk =>
      h k hk b e (by exact_mod_cast e0)
        (by exact_mod_cast eu.trans_eq hy) (by exact_mod_cast ea))
  have len_v : len (s.tests.sup (vs b)) =
      len (⊤ : M) * (1 - s.tests.card * (e : ℝ) / V.width) := by
    unfold vs
    rw [V.law_image (hi b hb) (fun _ => _),Finset.sum_const,nsmul_eq_mul,
        Rat.cast_sub,max_eq_left (sub_nonneg.mpr ea.le),mul_sub,hc, sub_div,
        div_self V.pos.ne',min_eq_right]
    exact sub_le_self _ (div_nonneg (mul_nonneg (Nat.cast_nonneg _) e0.le) V.pos.le)
  have len_y : len (ys b) = len (⊤ : L) / n := by
    unfold ys
    rw [Y.len_pkt_of_mem _ ⟨e0.le, eu.le⟩, eq]
    field_simp [Y.pos.ne']
  refine (gap_anti_right _ sub).trans_eq ?_
  rw [Function.comp_apply, ← R.box_top_right, R.gap_box_right,
      gap_of_ge le_top,len_v,len_y]
  unfold C
  rw [R.len_top]
  ring

end OAI.NumberTheory.BSD.C14.Detect

/-!
## Combining the graphs with a separator

A pure lattice lemma stitching together the interpolation. Its inputs
separate into:

* the rectangle diagram for three factors,
* the packet geometry on the first two (`GraphTest`),
* the separation (on the last two),
* translation symmetry,
* price rules and bounds on leaves.

Its output will feed the peel lemma.
-/

namespace OAI.NumberTheory.BSD.C14.Detect

open HeckeWeil.AR

variable {Y V H Γ : Type*} [RankLat Y] [RankLat V] [RankLat H]
  [AddCommGroup Γ]

/-- At label `t` with shift `p`, we can test all the slopes.
`J` and `Q` are input and output unary packets, `U` the exceptional
packet. -/
@[expose] public def GraphTest (s : Sizes) (r : Rect Y V H)
    (J : Γ → Y) (Q : Γ → V) (t p : Γ) (U : Y) : Prop :=
  ∃ g : ℤ → H, ⊤ ≤ s.tests.sup g ∧
    (∀ k ∈ s.tests, g k ⊓ (s.tests.erase k).sup g ≤ r.left U) ∧
    (∀ k ∈ s.tests, ∀ u, g k ⊓ ((s.tests.erase k).sup g ⊔ r.left (J u)) ≤
      r.cross U (Q (k • (t+u) + p)))

variable {B D F : Type*} [RankLat B] [RankLat D] [RankLat F]

/-- Criterion for escaped mass (if two translates together send
mass outside the floor cut, so does one translate). -/
public theorem escape (v : Rect V B D) (X : Γ → B) (L : D) (t : Γ)
    {θ : ℝ} (hl : len L ≤ (θ + 0.0005) * len (⊤ : D))
    (hx : (θ + 0.001) * len (⊤ : B) ≤ len (X 0 ⊔ X t)) :
    ∃ p : Γ, 0.00025 * len (⊤ : D) ≤ gap (v.right (X p)) L := by
  have hlen : (θ + 0.001) * len (⊤ : D) ≤ len (v.right (X 0) ⊔ v.right (X t)) := by
    rw [← map_sup, v.len_top, v.len_right, mul_left_comm]
    exact mul_le_mul_of_nonneg_left hx (len_nonneg _)
  have hg := gap_sup_le (v.right (X 0)) (v.right (X t)) L L
  rw [sup_idem, gap_eq_sup] at hg
  have h' := hlen.trans (len_mono (le_sup_left (b := L)))
  by_contra! hc
  cash only [h',hl,hg,hc 0,hc t]

/-- Rank gain as a fraction. -/
@[expose] public def gain (x : ℝ) : ℝ := x * 0.000125

public theorem gain_pos {x : ℝ} (h : 0 < x) : 0 < gain x :=
  mul_pos h (by norm_num)

/-- Price overhead. -/
@[expose] public noncomputable def overhead (s : Sizes) (x : ℝ) : ℝ :=
  1 + s.tests.card^2 / gain x

/-- Interpolation. -/
public theorem interpolate [Finite Γ] (s : Sizes)
    (r : Rect Y V H) (v : Rect V B D) (h : Rect H B F) (d : Rect Y D F)
    (assoc : ∀ y a b, h.box (r.box y a) b = d.box y (v.box a b))
    (vol : 0 < len (⊤ : F))
    (J U : Γ → Y) (Q : Γ → V) (X : Γ → B) (L : D)
    {x e : ℝ} (hx : 0 < x) (he : 0 ≤ e)
    (graph : ∀ t p, GraphTest s r J Q t p (U t))
    (frac : ∀ u, len (J u) = x * len (⊤ : Y))
    (floor : ∀ w, v.box (Q w) (X w) ≤ L)
    (escape : ∃ p, 0.00025 * len (⊤ : D) ≤ gap (v.right (X p)) L)
    (shift : ∀ z, ∃ φ : F ≃o F, (∀ a, len (φ a) = len a) ∧
      ∀ y w, φ (d.box y (v.right (X w))) = d.box y (v.right (X (z+w))))
    (P : (Γ → F) → ℝ → Prop)
    (mono : ∀ {x r r'}, P x r → r ≤ r' → P x r')
    (bot : P ⊥ 0)
    (top : P ⊤ 0)
    (meet : ∀ {x r y r'}, P x r → P y r' → P (x ⊓ y) (r+r'))
    (join : ∀ {x r y r'}, P x r → P y r' → P (x ⊔ y) (r+r'))
    (base : P (fun _ => d.right L) e)
    (leaf : ∀ k ∈ s.tests, ∀ u w,
      P (fun t => d.box (J u) (v.right (X (k • t + w)))) e) :
    ∃ a : Γ → F, P a (overhead s x * e) ∧
      (∀ t, len (⊤ : Y) * len L + gain x * len (⊤ : F) ≤ len (a t)) ∧
      ∀ t, a t ≤ d.cross (U t) L := by
  obtain ⟨p,hp⟩ := escape
  choose g span overlap supp using fun t => graph t p
  have cylinder (y : Y) : h.left (r.left y) = d.left y := by
    simpa using assoc y ⊤ ⊤
  let f (t : Γ) (k : ℤ) (u : Γ) :=
    d.box (J u) (v.right (X (k • (t+u) + p)))
  rw [← d.len_right]
  apply supported_family s.tests (0:Γ) P f (fun t => h.left ∘ g t)
    (d.right L) _ (gain_pos hx) he vol mono bot top meet join base
  · intro k hk u
    simpa [f, smul_add, add_assoc] using leaf k hk u (k • u + p)
  · intro t k _ a
    obtain ⟨φ,lenφ,mapφ⟩ := shift (k • t)
    rw [← lenφ (a.sup (f 0 k)), map_finset_sup]
    congr 1
    exact Finset.sup_congr rfl (fun u _ => by
      simp [Function.comp_apply, f, mapφ, smul_add, add_assoc])
  · intro t
    refine ⟨-t, d.box (J (-t)) (v.right (X p)), fun k _ => by simp [f], ?_⟩
    rw [← d.cross_bot_left, d.gap_box_cross, gap_of_ge bot_le, d.len_bot_left, sub_zero]
    apply le_of_eq_of_le _ (mul_le_mul_of_nonneg_left hp (len_nonneg _))
    rw [frac, d.len_top, gain]; ring
  · exact fun _ => d.right_le_cross ..
  · intro t
    rw [← map_finset_sup, ← map_top h.left]
    exact h.left_mono (span _)
  · intro t k hk
    rw [← map_finset_sup, Function.comp_apply, ← map_inf]
    exact (h.left_mono (overlap t k hk)).trans
      ((cylinder _).le.trans (d.left_le_cross ..))
  · intro t k hk u
    rw [← map_finset_sup, Function.comp_apply]
    let w := k • (t+u) + p
    have eq : f t k u = h.box (r.left (J u)) (X w) := by
      simpa using (assoc (J u) ⊤ (X w)).symm
    rw [eq]
    apply le_trans (h.box_mono (isolate _ _ _ hk (le_top.trans (span t))) le_rfl)
    rw [h.box_sup_left]
    apply sup_le_sup (h.box_le_left ..)
    refine le_inf ((h.box_le_left ..).trans (h.left_mono inf_le_left)) ?_
    apply le_trans (h.box_mono (supp t k hk u) le_rfl)
    rw [Rect.cross, h.box_sup_left]
    apply sup_le
    · exact (h.box_le_left ..).trans ((cylinder _).le.trans (d.left_le_cross ..))
    · rw [← r.box_top_left, assoc, d.box_top_left]
      exact (d.right_mono (floor w)).trans (d.right_le_cross ..)

end OAI.NumberTheory.BSD.C14.Detect
