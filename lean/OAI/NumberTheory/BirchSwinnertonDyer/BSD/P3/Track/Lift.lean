module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Track.Stamp

/-!
Tracking runs. Geometry of the lifts approximating refined decreases,
including coordinated lifts for guard incidence tests.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Track

open P2 SharedCat Filter RefinedPole
open scoped Topology
variable {I : Type} {p : Nat.Primes}

/-- Approximations: tolerance tends to zero, mesh sufficiently fine. -/
def mesh : Filter (ℝ × ℕ) := (𝓝[>] (0 : ℝ)).curry atTop

instance : mesh.NeBot := by
  constructor
  intro h
  have h' : ∀ᶠ _ in mesh, False := by simp [h]
  obtain ⟨_, h''⟩ := (eventually_curry_iff.mp h').exists
  exact h''.exists.choose_spec

abbrev Run (p : Nat.Primes) (T : Type*) :=
  ∀ k : ℝ × ℕ, PhaseBlock p k.2 → T

theorem often {W : ℝ × ℕ → Prop}
    (h : ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, W (ε,n)) : ∀ᶠ k in mesh, W k := by
  change ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ᶠ n in atTop, W (ε,n)
  exact eventually_nhdsWithin_of_forall h

theorem small {ε : ℝ} (h : 0 < ε) : ∀ᶠ k in mesh, k.1 ≤ ε := by
  change ∀ᶠ d in 𝓝[>] (0 : ℝ), ∀ᶠ _ : ℕ in atTop, d ≤ ε
  filter_upwards [mem_nhdsWithin_of_mem_nhds (ge_mem_nhds h)] with _ hd
  exact Eventually.of_forall fun _ => hd

variable {b : ℝ}

def Follows (b : ℝ) (f : Duration p) (x : Run p Stamp) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ k in mesh, ∀ B, Close b B f (x k B) ε

variable {f g : Duration p} {x y : Run p Stamp}

theorem Follows.good (hx : Follows b f x) :
    ∀ᶠ k in mesh, ∀ B, Good p (mass f) (x k B) := by
  filter_upwards [hx 1 one_pos] with k hk B using Track.good (hk B)

theorem Follows.add (hx : Follows b f x) (hy : Follows b g y) :
    Follows b (f+g) (x+y) := by
  intro ε he
  filter_upwards [hx _ (half_pos he), hy _ (half_pos he)] with k h h' B
  exact ((h B).add (h' B)).mono (by rw [add_halves])

@[simp] theorem follows_zero : Follows b (0 : Duration p) 0 :=
  fun _ he => Eventually.of_forall fun _ _ => (Tracks.zero ..).mono he.le

theorem follows_of_small (h : ∀ᶠ k in mesh, ∀ B, Close b B f (x k B) k.1) :
    Follows b f x := by
  intro ε he
  filter_upwards [h, small he] with k hk h' B using (hk B).mono h'

theorem choose_mesh {T : Type*} [Nonempty T]
    {P : ∀ k : ℝ × ℕ, PhaseBlock p k.2 → T → Prop}
    (h : ∀ᶠ k in mesh, ∀ B, ∃ x, P k B x) :
    ∃ x : Run p T, ∀ᶠ k in mesh, ∀ B, P k B (x k B) := by
  classical
  refine ⟨fun k B => if hk : ∃ x, P k B x then hk.choose else Classical.ofNonempty, ?_⟩
  filter_upwards [h] with k hk B
  rw [_root_.dite_eq_left (hk B)]
  exact (hk B).choose_spec

open Phase

theorem exists_supported (b : ℝ) (hf : 0 ≤ f)
    {U : Set (Phase p)} (hU : IsOpen U) (hs : f.Supported U) :
    ∃ S : Run p (Cut Seam), Follows b f (fun k B => tab (S k B)) ∧
      ∀ᶠ k in mesh, ∀ B, ∀ x ∈ tsupport (S k B).val, ∀ r ∈ B.phases, x • r ∈ U := by
  have h : ∀ᶠ k in mesh, ∀ B : PhaseBlock p k.2, ∃ s : Cut Seam,
      Close b B f (tab s) k.1 ∧ ∀ x ∈ tsupport s.val, ∀ r ∈ B.phases, x • r ∈ U := by
    apply often
    intro ε he
    filter_upwards [Tracks.supported hf hU hs b he] with n hn B
    obtain ⟨s, hs', ht⟩ := hn B
    exact ⟨⟨s,hs'.nonneg⟩,hs',ht⟩
  obtain ⟨S,k⟩ := choose_mesh h
  exact ⟨S, follows_of_small (k.mono fun _ hk B => (hk B).1), k.mono fun _ hk B => (hk B).2⟩

theorem exists_follows (b : ℝ) (h : 0 ≤ f) : ∃ x, Follows b f x := by
  obtain ⟨S, hs, -⟩ := exists_supported b h isOpen_univ (by simp [Duration.Supported])
  exact ⟨_, hs⟩

theorem pair (P : ∀ {n}, PhaseBlock p n → Seam → Seam → Prop)
    (h : ∀ ε, 0 < ε → ∀ᶠ n in atTop, ∀ B : PhaseBlock p n,
      ∃ s t, Tracks b B f 0 s ε ∧ Tracks b B g 0 t ε ∧ P B s t) :
    ∃ S T : Run p (Cut Seam), Follows b f (fun k B => tab (S k B)) ∧
      Follows b g (fun k B => tab (T k B)) ∧
      ∀ᶠ k in mesh, ∀ B, P B (S k B).val (T k B).val := by
  have k : ∀ᶠ k in mesh, ∀ B : PhaseBlock p k.2,
      ∃ x : Cut Seam × Cut Seam, Close b B f (tab x.1) k.1 ∧ Close b B g (tab x.2) k.1 ∧
        P B x.1.val x.2.val := by
    refine often fun ε he => (h ε he).mono fun n hn B => ?_
    obtain ⟨s,t,hs,ht,hp⟩ := hn B
    exact ⟨(⟨s,hs.nonneg⟩,⟨t,ht.nonneg⟩),hs,ht,hp⟩
  obtain ⟨x,hx⟩ := choose_mesh k
  refine ⟨fun k B => (x k B).1, fun k B => (x k B).2, follows_of_small ?_,
    follows_of_small ?_, ?_⟩ <;> filter_upwards [hx] with k hk B
  exacts [(hk B).1, (hk B).2.1, (hk B).2.2]

variable [Finite I]

abbrev Branch (p : Nat.Primes) (I : Type) := Run p (Cut (Root I))

/-- Tuple stamp decrease at all free axes together. -/
def bundle (x : I → Stamp) : Cut (Root I) := ∑ i ∈ axes I, stamp i (x i)

theorem shape_bundle {x : I → Stamp} {a : I → ℝ} (ha : ∀ i, Good p (a i) (x i)) :
    shapeZ (bundle x).val = ∑ i ∈ axes I, bar i (a i) := by
  simp [bundle, cut_sum_val, map_sum, fun i => (ha i).eq]

def Lifts (b : ℝ) (q : Cut (Fine p I)) (X : Branch p I) : Prop :=
  ∃ x : I → Run p Stamp, (∀ i, Follows b (frond i q).val (x i)) ∧
    ∀ k B, X k B = sprout (trunk q) + bundle (fun i => x i k B)

variable {q u : Cut (Fine p I)} {X Y : Branch p I}

theorem Lifts.shape (hx : Lifts b q X) :
    ∀ᶠ k in mesh, ∀ B, shapeZ (X k B).val = Track.shape q.val := by
  obtain ⟨x,h,he⟩ := hx
  filter_upwards [eventually_all.mpr fun i => (h i).good] with k hk B
  rw [he, Nonneg.coe_add, map_add, shapeZ_sprout, shape_bundle (fun i => hk i B), trunk_bars]

theorem Lifts.add (hx : Lifts b q X) (hy : Lifts b u Y) :
    Lifts b (q + u) (X + Y) := by
  obtain ⟨x,hx,ex⟩ := hx
  obtain ⟨y,hy,ey⟩ := hy
  refine ⟨fun i => x i + y i, fun i => ?_, fun k B => ?_⟩
  · rw [map_add, Nonneg.coe_add]
    exact (hx i).add (hy i)
  · simp [ex, ey, bundle, Finset.sum_add_distrib]
    abel

theorem exists_lifts (b : ℝ) (q : Cut (Fine p I)) : ∃ X, Lifts b q X := by
  choose x hx using fun i => exists_follows b (frond i q).property
  exact ⟨_, x, hx, fun _ _ => rfl⟩

/-- A unary refined decrease by any tracking run for the local part. -/
theorem lift_unary (i : I) (q : Cut (RefinedPole p))
    (h : Follows b q.val.here x) :
    Lifts b (unaryCut i q)
      (fun k B => stamp i (pin (husk q) + x k B)) := by
  classical
  refine ⟨fun j => if j = i then x else 0, fun j => ?_, fun k B => ?_⟩
  · by_cases hj : j = i
    · simpa [hj] using h
    · simp [hj]
  · have ht : trunk (unaryCut i q) = unaryCut i (husk q) := Subtype.ext (by simp [husk])
    beta_reduce
    rw [ht, map_add, stamp_u, bundle, Finset.sum_eq_single_of_mem i (mem_axes i)]
    · simp
    · intro j _ hj; simp [hj]

theorem lift_leaf (i : I) (f : Cut (Duration p))
    (h : Follows b f.val x) :
    Lifts b (leaf i f) (fun k B => stamp i (x k B)) := by
  let q : Cut (RefinedPole p) := ⟨ofDuration f.val, map_nonneg _ f.property⟩
  have ht : husk q = 0 := rfl
  have h' := lift_unary i q h
  simp only [ht, map_zero, zero_add] at h'
  exact h'

theorem lift_zoom (p : Nat.Primes) (b) (a : Cut (Plain I)) :
    Lifts b (zoomCut p a) (fun _ _ => sprout a) := by
  let l (i : I) : Cut Pole := ⟨a.val.pole i, a.property.1 i⟩
  refine ⟨fun i _ _ => pin (oil p (l i)), fun i ε he => ?_, fun _ _ => ?_⟩
  · exact Eventually.of_forall fun _ _ => (close_oil (l i) ..).mono he.le
  · simp only [bundle, stamp_u, ← map_sum, ← map_add]
    congr 1
    symm; apply Subtype.ext
    refine Twist.ext (funext fun i => ?_) ?_
    · simp [zoom, cut_sum_val, Twist.pole_sum, Finset.sum_apply]
      rw [Finset.sum_eq_single_of_mem i (mem_axes i)]
      · rw [Twist.pole_unary_eq]
        exact awayPart_add_localPart ..
      · exact fun _ _ hj => Twist.pole_unary_ne _ _ hj.symm
    · simp [zoom, cut_sum_val, Twist.seam_sum]

theorem lift_seam (p : Nat.Primes) (b) (i j : I) (s : Cut Seam) :
    Lifts b (seamCut i j s : Cut (Fine p I)) (fun _ _ => seamCut (some i) (some j) s) := by
  have h := lift_zoom p b (seamCut i j s)
  have e : zoomCut p (seamCut i j s) = seamCut i j s := Subtype.ext (by simp [zoom])
  have e' : sprout (seamCut i j s) = seamCut (some i) (some j) s := Subtype.ext (Twist.extend_pair ..)
  rw [e,e'] at h
  exact h

/-- A guard relation that can be imposed in approximants. -/
def CanRule (b : ℝ) (q u g : Cut (Fine p I)) : Prop :=
  ∃ X Y G, Lifts b q X ∧ Lifts b u Y ∧ Lifts b g G ∧
    ∀ᶠ k in mesh, ∀ B, ∃ g' ≤ G k B, Rule (X k B) (Y k B) g'

omit [Finite I] in
theorem Rule.add {x y g : Cut (Plain I)} (h : Rule x y g) (a b : Cut (Plain I)) :
    Rule (x + a) (y + b) (g + a + b) := by
  cases h with
  | aug h a' b' =>
    rw [add_assoc _ a', add_assoc _ b']
    convert Rule.aug h (a'+a) (b'+b) using 1
    abel

open scoped Cut

theorem CanRule.add {x y g : Cut (Fine p I)} (h : CanRule b x y g) (a c e) :
    CanRule b (x+a) (y+c) (g+a+c+e) := by
  obtain ⟨X,Y,G,hx,hy,hg,h⟩ := h
  obtain ⟨A,ha⟩ := exists_lifts b a
  obtain ⟨C,hc⟩ := exists_lifts b c
  obtain ⟨E,he⟩ := exists_lifts b e
  refine ⟨_,_,_,hx.add ha, hy.add hc, ((hg.add ha).add hc).add he, ?_⟩
  filter_upwards [h] with k hk B
  obtain ⟨g',le,r⟩ := hk B
  exact ⟨_, (add_le_add_left (add_le_add_left le _) _).trans le_self_add, r.add _ _⟩

theorem CanRule.grow {x y g x' y' g' : Cut (Fine p I)}
    (h : CanRule b x y g) (hx : x ≤ x') (hy : y ≤ y')
    (hg : g.val + (x'.val - x.val) + (y'.val - y.val) ≤ g'.val) :
    CanRule b x' y' g' := by
  have he : g + Cut.diff hx + Cut.diff hy ≤ g' := hg
  simpa only [Cut.add_diff] using h.add (Cut.diff hx) (Cut.diff hy) (Cut.diff he)

theorem canRule_zoom (p : Nat.Primes) (b : ℝ) {x y g : Cut (Plain I)}
    (h : FrameRule (sprout x) (sprout y) (sprout g)) :
    CanRule b (zoomCut p x) (zoomCut p y) (zoomCut p g) :=
  ⟨_,_,_,lift_zoom p b x,lift_zoom p b y,lift_zoom p b g,
    Eventually.of_forall fun _ _ => ⟨_,le_rfl,Rule.of h⟩⟩

variable {i j : I} {s : Cut Seam} {u v : Cut (Duration p)}

theorem canRule_triangle (hb : 0 < b) (h : TriangleF u.val v.val s.val)
    (hij : i ≠ j) (hs : s.val.Compact) :
    CanRule b (leaf i u) (leaf j v) (seamCut i j s) := by
  obtain ⟨S,T,hS,hT,e⟩ := pair _ (h b hb)
  refine ⟨_,_,_,lift_leaf i u hS, lift_leaf j v hT, lift_seam p b i j s, ?_⟩
  filter_upwards [e, hS.good, hT.good] with k he h₁ h₂ B
  refine ⟨_, le_rfl, Rule.of ?_⟩
  rw [stamp_tab, stamp_tab, ← seamCut_rev none, ← seamCut_rev none (some j)]
  exact .triangle (by simp) (by simp) (by simp [hij]) (h₁ B).active.compact.transpose
    (h₂ B).active.compact.transpose hs (he B)

theorem canRule_side (hb : 0 < b) (h : SideF s.val u.val v.val)
    (hij : i ≠ j) (hs : s.val.Compact) :
    CanRule b (seamCut i j s) (leaf j u) (leaf i v) := by
  obtain ⟨S,T,hS,hT,e⟩ := pair _ (h b hb)
  refine ⟨_,_,_,lift_seam p b i j s, lift_leaf j u hS, lift_leaf i v hT, ?_⟩
  filter_upwards [e,hS.good,hT.good] with k he h₁ h₂ B
  refine ⟨_, le_rfl, Rule.of ?_⟩
  rw [stamp_tab, stamp_tab, ← seamCut_rev]
  exact .triangle (by simp [hij.symm]) (by simp) (by simp) hs.transpose
    (h₁ B).active.compact (h₂ B).active.compact (he B)

/-- Data witnessing a Chinese-remainder pair after the phase projector B. -/
structure Sep (b : ℝ) {n} (B : PhaseBlock p n) (i : I) (x y : Stamp) : Prop where
  xaw : Away p x.1
  yaw : Away p y.1
  ap : apart x.1.val y.1.val
  xc : x.2.val.Compact
  yc : y.2.val.Compact
  edge : ∃ q : Cut Pole, apart q.val (sector b B).val ∧
    Rule (stamp i (tab x.2)) (stamp i (tab y.2)) (unaryCut none q)

theorem lift_pair (hb : 0 ≤ b) (i : I) (u v : Cut (RefinedPole p)) (ha : apart u.val v.val) :
    ∃ x y : Run p Stamp, Lifts b (unaryCut i u) (fun k B => stamp i (x k B)) ∧
      Lifts b (unaryCut i v) (fun k B => stamp i (y k B)) ∧
      ∀ᶠ k in mesh, ∀ B, Sep b B i (x k B) (y k B) := by
  obtain ⟨haw,hlocal⟩ := (apart_iff _ _).mp ha
  obtain ⟨S,T,hS,hT,e⟩ := pair _ fun _ he => Tracks.disjoint_pair
    ((nonneg_iff _).mp u.property).2 ((nonneg_iff _).mp v.property).2 hlocal b he
  refine ⟨fun k B => pin (husk u) + tab (S k B), fun k B => pin (husk v) + tab (T k B),
    lift_unary i u hS, lift_unary i v hT, ?_⟩
  filter_upwards [e,hS.good,hT.good] with k he h₁ h₂ B
  obtain ⟨hap,G,hg,hsep⟩ := he B
  rw [pin_tab (husk u, S k B), pin_tab (husk v, T k B)]
  have hc : (S k B).val.Compact := (h₁ B).active.compact
  have hc' : (T k B).val.Compact := (h₂ B).active.compact
  rw [← sector_val hb] at hsep
  refine ⟨away_husk _, away_husk _, haw, hc, hc', ⟨⟨G,hg.nonneg⟩, hsep, Rule.of ?_⟩⟩
  rw [stamp_tab, stamp_tab]
  exact .costEdges (by simp) hc hc' hap ((Seam.costEdges_pole ..).mpr hg)

omit [Finite I] in
@[simp] theorem sprout_unary (i : I) (a) : sprout (unaryCut i a) = unaryCut (some i) a :=
  Subtype.ext (Twist.extend_unary ..)

omit [Finite I] in
@[simp] theorem sprout_seam (i j : I) (a) :
    sprout (seamCut i j a) = seamCut (some i) (some j) a :=
  Subtype.ext (Twist.extend_pair ..)

theorem canRule_plain (p : Nat.Primes) (b : ℝ) {x y g : Cut (Plain I)}
    (h : FrameRule x y g) :
    CanRule b (zoomCut p x) (zoomCut p y) (zoomCut p g) := by
  apply canRule_zoom
  cases h <;> simp only [sprout_unary, sprout_seam]
  case costPin h _ _ _ e => exact .costPin (by simp [h]) e
  case costEdges h _ _ _ _ _ _ _ => exact .costEdges (by simp [h]) ‹_› ‹_› ‹_› ‹_›
  case covers h _ _ _ _ _ => exact .covers (by simp [h]) ‹_› ‹_›
  case side h _ _ _ _ _ => exact .side (by simp [h]) ‹_› ‹_›
  case triangle h k l _ _ _ _ _ _ _ =>
    exact .triangle (by simp [h]) (by simp [k]) (by simp [l]) ‹_› ‹_› ‹_› ‹_›

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Track
