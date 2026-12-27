module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Timepiece.Reed.Project.Layout
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Timepiece.Reed.Project.Mass
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Rank

/-! Tube subobjects made from Gauss tests. -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open Filter Topology
namespace BSDSpec.Timepiece.Reed

namespace Project.Layout

open _root_.CategoryTheory CategoryTheory Limits BSD Common.Hodge SharedCat P3 Jump Marker
open scoped Classical

variable {p : Nat.Primes} {C : Type 1} [SmallCategory C] [Abelian C]
  [Length C] [Length.Complete C] {M : Type} {L : Levels}
  {W : Windows p (len : C → ℝ) L} {τ : Tuning} {S : Stack (Cp p) M W}

variable (P : Layout τ S) {ι : Type}

abbrev Spot (p : Nat.Primes) (ι : Type) := Jump.Gauss p ι

def trials (Q : Set (Challenge p ι)) : Set (Spot p ι) :=
  {g | ∃ q ∈ Q, g.q ≤ q}

lemma trials_mono : Monotone (trials (p := p) (ι := ι)) := by
  rintro _ _ h _ ⟨q, hq, le⟩; exact ⟨q, h hq, le⟩

def Batch (Q : Set (Challenge p ι)) :=
  {A : Finset (Spot p ι) // (A : Set _) ⊆ trials Q}

instance {Q : Set (Challenge p ι)} : Preorder (Batch Q) := by
  unfold Batch; infer_instance

instance {Q : Set (Challenge p ι)} : Nonempty (Batch Q) := ⟨⟨∅, by simp⟩⟩

instance {Q : Set (Challenge p ι)} : IsDirectedOrder (Batch Q) := by
  refine ⟨fun a b => ⟨⟨a.val ∪ b.val, ?_⟩, Finset.subset_union_left, Finset.subset_union_right⟩⟩
  rw [Finset.coe_union]
  exact Set.union_subset a.property b.property

section
variable [Finite ι]

/-- Picture of one batch of Gauss tests. -/
def plate (i) (a : ι → Ori) (F : Finset (Spot p ι)) :=
  S.raw i (F.image (score P.κ a))

/-- Tube, via all finite batches. -/
def tube (i) (a : ι → Ori) (Q) :=
  ⨅ F : Batch Q, P.plate i a F.val

lemma plate_anti (i) (a : ι → Ori) : Antitone (P.plate i a) :=
  fun _ _ h => P.tuned.laws.raw_anti i (Finset.image_subset_image h)

lemma tube_limit (i) (a : ι → Ori) (Q) :
    Tendsto (fun F : Batch Q => P.plate i a F.val) atTop (𝓝 (P.tube i a Q)) :=
  tendsto_atTop_iInf (fun _ _ h => P.plate_anti i a h)

variable {i j : L.Index} {a : ι → Ori} {Q Q' : Set (Challenge p ι)} {g : Spot p ι}

lemma plate_single (i) (a : ι → Ori) (g) : P.plate i a {g} = S.cut i (score P.κ a g) := by
  rw [plate, Finset.image_singleton, P.tuned.laws.raw_single]

lemma plate_short (h : j ≤ i) (same : j.m = i.m) (a : ι → Ori) (F) :
    (P.plate i a F).push (W.lower h) = P.plate j a F :=
  P.tuned.laws.raw_short h same _

lemma tube_le {F : Finset (Spot p ι)} (h : (F : Set _) ⊆ trials Q) :
    P.tube i a Q ≤ P.plate i a F :=
  iInf_le (fun G : Batch Q => P.plate i a G.val) ⟨F, h⟩

lemma tube_cut (h : g ∈ trials Q) : P.tube i a Q ≤ S.cut i (score P.κ a g) := by
  rw [← P.plate_single]
  exact P.tube_le (by simpa)

lemma tube_short (h : j ≤ i) (same : j.m = i.m) (a : ι → Ori) (Q) :
    (P.tube i a Q).push (W.lower h) = P.tube j a Q :=
  tendsto_nhds_unique
    (((continuous_push _).tendsto _).comp (P.tube_limit i a Q))
    ((P.tube_limit j a Q).congr (fun _ => (P.plate_short h same a _).symm))

lemma tube_lowering (h : j ≤ i) (a : ι → Ori) (Q) :
    (P.tube i a Q).push (W.lower h) ≤ P.tube j a Q :=
  le_iInf fun F =>
    (Subobject.push_mono _ (P.tube_le F.property)).trans (P.tuned.laws.raw_lower h _)

/-- Containment by testing where all durations are available. -/
lemma le_tube (z : ∀ i, Subobject (W.V i))
    (short : ∀ {j i} (h : j ≤ i), j.m = i.m → (z i).push (W.lower h) = z j)
    (hz : ∀ j, ∀ g ∈ trials Q, z j ≤ S.cut j (score P.κ a g)) :
    z i ≤ P.tube i a Q := by
  refine le_iInf fun F => le_iInf fun j => le_iInf fun h => le_iInf fun same => ?_
  rw [← short h same]
  apply Subobject.push_mono
  refine Finset.le_inf fun T hT => ?_
  obtain ⟨g, hg, rfl⟩ := Finset.mem_image.mp hT
  exact hz j g (F.property hg)

lemma tube_empty (i) (a : ι → Ori) : P.tube i a ∅ = ⊤ := by
  refine top_unique (le_iInf fun F => ?_)
  have e : F.val = ∅ := by simpa [trials] using F.property
  rw [plate, e, Finset.image_empty, P.tuned.laws.raw_empty]

lemma tube_mono (h : ∀ q ∈ Q, ∃ q' ∈ Q', q ≤ q') : P.tube i a Q' ≤ P.tube i a Q := by
  have : trials Q ⊆ trials Q' := by
    rintro g ⟨q, hq, l⟩
    obtain ⟨r, hr, e⟩ := h q hq
    exact ⟨r, hr, l.trans e⟩
  exact le_iInf fun F => P.tube_le (F.property.trans this)

lemma tube_anti (h : Q ⊆ Q') : P.tube i a Q' ≤ P.tube i a Q :=
  P.tube_mono fun q hq => ⟨q, h hq, le_rfl⟩

lemma tube_finite (i) (a : ι → Ori) (Q) :
    P.tube i a Q = ⨅ A, ⨅ (_ : A ⊆ Q), ⨅ (_ : A.Finite), P.tube i a A := by
  refine le_antisymm
    (le_iInf fun _ => le_iInf fun h => le_iInf fun _ => P.tube_anti h) (le_iInf fun F => ?_)
  choose q hq le using show ∀ g : F.val, ∃ q ∈ Q, g.val.q ≤ q from
    fun g => F.property g.property
  exact iInf_le_of_le (Set.range q) (iInf_le_of_le (Set.range_subset_iff.mpr hq)
    (iInf_le_of_le (Set.finite_range _) (P.tube_le (fun g hg =>
      ⟨_, Set.mem_range_self (⟨g, hg⟩ : F.val), le ⟨g, hg⟩⟩))))

lemma repl_tube (i) (a : ι → Ori) (Q) (u : Ori) (h : ∀ j, u.marker ≠ (a j).marker) (c J) :
    (P.tube i a Q).push ((P.ops i).repl u c J) ≤ P.tube i a Q := by
  refine le_iInf fun F => (Subobject.push_mono _ (P.tube_le F.property)).trans ?_
  refine P.tuned.laws.raw_stable i (P.κ u.marker) u.rev (.taylor J c) _ ?_
  intro T hT
  obtain ⟨g, _, rfl⟩ := Finset.mem_image.mp hT
  apply score_off
  rintro ⟨j, e⟩
  exact h j (P.injective e.symm)

lemma plate_union (i) (a : ι → Ori) (F G)
    (hi : ∀ g ∈ G, (score P.κ a g).cost ≤ i.dur) :
    P.plate i a F ⊓ P.plate i a G = P.plate i a (F ∪ G) := by
  unfold plate
  induction G using Finset.induction_on with
  | empty => simp [P.tuned.laws.raw_empty]
  | @insert g G _ ih =>
    have hg := hi g (Finset.mem_insert_self ..)
    rw [Finset.union_insert, Finset.image_insert, Finset.image_insert,
      P.tuned.laws.raw_insert i _ hg, P.tuned.laws.raw_insert i _ hg, inf_left_comm]
    rw [ih (fun x hx => hi x (Finset.mem_insert_of_mem hx))]

omit [Length.Complete C] in
lemma plate_high (i : L.Index) (a : ι → Ori) (G : Finset (Spot p ι)) :
    ∃ j, i ≤ j ∧ i.m = j.m ∧ ∀ g ∈ G, (score P.κ a g).cost ≤ j.dur := by
  obtain ⟨x, hx⟩ := (G.finite_toSet.image (fun g => (score P.κ a g).cost)).bddAbove
  let j := i.atDepth (max i.D x)
  exact ⟨j, ⟨le_rfl, le_max_left ..⟩, rfl, fun g hg =>
    (hx (Set.mem_image_of_mem _ hg)).trans ((le_max_right ..).trans j.D_le_dur)⟩

end

def bank (a : ι → Ori) (F : Finset (Spot p ι)) (k) :=
  cube p a k ⊓ gaussLat (fun s : F => s.val) k

variable {i : L.Index} {a : ι → Ori}

theorem bank_le (F) (k) : bank a F k ≤ cube p a k := inf_le_left

theorem mem_bank (F : Finset (Spot p ι)) (k f) : f ∈ bank a F k ↔
    f ∈ cube p a k ∧ ∀ s ∈ F, f ∈ s.lat k := by
  simp only [bank, Submodule.mem_inf, gaussLat, Submodule.mem_iInf, Subtype.forall]

theorem bank_union (F G : Finset (Spot p ι)) (k) : bank a (F ∪ G) k = bank a F k ⊓ bank a G k := by
  ext f
  simp only [Submodule.mem_inf, mem_bank, Finset.mem_union, or_imp, forall_and]
  tauto

def wt (_P : Layout τ S) (i : L.Index) := W.weight * (i.m : ℝ)

omit [Length.Complete C] in
lemma wt_nonneg (i) : 0 ≤ P.wt i := mul_nonneg W.weight_pos.le (Nat.cast_nonneg _)

def weight [Fintype ι] (i) (a : ι → Ori) (X : ℕ → Mlat p ι) :=
  limitMass τ.u a i.dur X * P.wt i

omit [Length.Complete C] in
lemma marks_inj (ha : Independent a) : Function.Injective (marks P.κ a) :=
  injective_marks P.injective ha

lemma size_plate [Fintype ι] (i) (ha : Independent a) (F) :
    size (P.plate i a F) = P.weight i a (bank a F) := by
  let g : F → Spot p ι := fun s => s.val
  rw [plate, P.tuned.laws.size_raw,
    ← limitMass_eq τ (P.marks_inj ha) (fun _ => P.width _) _ g]
  · simp only [weight, limitMass, bank, Jump.mass, ← inf_assoc, inf_idem]; exact mul_comm ..
  · ext T
    simp [g]

variable [Finite ι]

lemma cut_anti (ha : Independent a) {g g' : Spot p ι} (h : g.q ≤ g'.q) :
    S.cut i (score P.κ a g') ≤ S.cut i (score P.κ a g) := by
  let := Fintype.ofFinite ι
  have eq : bank a {g,g'} = bank a {g'} := by
    funext k; ext f
    simp only [mem_bank, Finset.mem_insert, Finset.mem_singleton, forall_eq, or_imp, forall_and]
    refine ⟨fun t => ⟨t.1,t.2.2⟩, fun t => ⟨t.1, fun x hx => ?_, t.2⟩⟩
    exact le_trans (WithTop.coe_le_coe.mpr (mul_le_mul_of_nonneg_left h.2 (Nat.cast_nonneg _)))
      (t.2 x (h.1 hx))
  have ee : P.plate i a {g,g'} = P.plate i a {g'} := by
    apply eq_of_le_of_size_eq (P.plate_anti i a (Finset.subset_insert ..))
    rw [P.size_plate i ha, P.size_plate i ha, eq]
  rw [← P.plate_single, ← P.plate_single, ← ee]
  exact P.plate_anti i a (by simp)

lemma tube_extend {β : Type} [Finite β] {b : β → Ori} (hb : Independent b)
    (e : ι → β) (he : Function.Injective e) (Q) :
    P.tube i b (Challenge.extend e '' Q) = P.tube i (b ∘ e) Q := by
  have mono : Monotone (Challenge.extend (p := p) e) :=
    fun _ _ h => ⟨fun _ hx => ⟨h.1 hx.1, hx.2⟩, h.2⟩
  apply le_antisymm
  · refine P.le_tube (fun j => P.tube j b (Challenge.extend e '' Q))
      (fun h same => P.tube_short h same _ _) ?_
    rintro j g ⟨q, hq, le⟩
    rw [← score_pad e b he (P.marks_inj hb)]
    exact P.tube_cut ⟨_, Set.mem_image_of_mem _ hq, by rw [pad_challenge e b he]; exact mono le⟩
  · refine P.le_tube (fun j => P.tube j (b ∘ e) Q) (fun h same => P.tube_short h same _ _) ?_
    rintro j g ⟨_, ⟨q, hq, rfl⟩, le⟩
    obtain ⟨g', h, hg⟩ := witness_pad e b he le
    refine le_trans ?_ (P.cut_anti hb hg)
    rw [score_pad e b he (P.marks_inj hb)]
    exact P.tube_cut ⟨q, hq, h⟩

lemma tube_single (ha : Independent a) (g : Spot p ι) :
    P.tube i a {g.q} = S.cut i (score P.κ a g) := by
  refine le_antisymm (P.tube_cut ⟨_, rfl, le_rfl⟩) ?_
  refine P.le_tube (fun j => S.cut j (score P.κ a g)) (P.tuned.cut _).onto ?_
  rintro j f ⟨_, rfl, h⟩
  exact P.cut_anti ha h

lemma tube_unit (ha : Independent a) (d) :
    P.tube i a {({x | ∀ t, ‖x t‖ ≤ 1}, d)} = W.tail i d := by
  obtain ⟨g, e, h⟩ := score_unit (p := p) (P.marks_inj ha) d
  rw [← e, P.tube_single ha, h, P.tuned.tail]

lemma tube_steep (ha : Independent a) (μ : M) (c : Center (Cp p)) (s : ℝ)
    (q : ℝ → Challenge p ι)
    (hq : ∀ r, 0 < r → ∃ g : Spot p ι,
      g.q = q r ∧ score P.κ a g = Stack.steep μ c r s) :
    P.tube i a (q '' Set.Ioi 0) = S.keys.jet i μ c.rev c.z s := by
  apply le_antisymm
  · refine ge_of_tendsto (P.tuned.laws.van_limit i μ c s) ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with r hr
    obtain ⟨g, e, he⟩ := hq r hr
    rw [← he]
    exact P.tube_cut ⟨q r, ⟨_, hr, rfl⟩, e.le⟩
  · refine P.le_tube (fun j => S.keys.jet j μ c.rev c.z s) ?_ ?_
    · intro j k h same
      exact tendsto_nhds_unique
        (((continuous_push _).tendsto _).comp (P.tuned.laws.van_limit k μ c s))
        ((P.tuned.laws.van_limit j μ c s).congr (fun _ => ((P.tuned.cut _).onto h same).symm))
    · rintro j f ⟨_, ⟨r,hr,rfl⟩, le⟩
      obtain ⟨g, e, he⟩ := hq r hr
      refine le_trans ?_ (P.cut_anti ha (le.trans e.ge))
      rw [he]
      exact P.tuned.laws.van_le j μ c r s

lemma tube_lower (ha : Independent a) (j) (c : Cp p) (hc : ‖c‖ ≤ 1) (s) :
    P.tube i a (lowerTests j c s) =
      S.keys.jet i (marks P.κ a j) (a j).rev c s := by
  refine P.tube_steep ha _ ⟨_,_,hc⟩ _ _ ?_
  intro r hr
  refine ⟨_, lower_spike_q a j c hc s r hr, ?_⟩
  rw [score_spike a j _ (P.marks_inj ha) _ (r*s) (by simp [lowerDisc])]
  simp [Stack.steep, max_eq_left hr.le, discBall, lowerDisc]

lemma tube_upper (ha : Independent a) (j) (s) :
    P.tube i a (upperTests p j s) =
      S.keys.jet i (marks P.κ a j) (!(a j).rev) 0 ((a j).aperture - s) := by
  refine P.tube_steep ha _ (.zero (!(a j).rev)) _ _ ?_
  intro r hr
  refine ⟨spike a j (upperDisc p r hr) (-r*s), ?_, ?_⟩
  · simp [spike_q, upper_region]
  · have eq : -r*s + (a j).aperture * (upperDisc p r hr).e =
        r*((a j).aperture - s) := by
      simp only [upperDisc]; ring
    rw [score_spike a j _ (P.marks_inj ha) _ _ eq]
    simp [Stack.steep, max_eq_left hr.le, discBall, upperDisc, Center.zero]

end Project.Layout
end BSDSpec.Timepiece.Reed

end OAI.NumberTheory.BirchSwinnertonDyer
