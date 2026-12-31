module

public import OAI.NumberTheory.Langlands.UFrame.Saturation
public import Mathlib.Order.Filter.CountableInter
public import Mathlib.Topology.Bases
public import OAI.NumberTheory.Langlands.PacketSat

/-!
# Countable diagonal principle
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet

open Filter

namespace SatAux

/-- Extend a countably complete filter along a relation with many requests.
A countable list should be simultaneously liftable almost everywhere. -/
def request {α β ι : Type*} (F : Filter α) (p : ι → α → β → Prop) :
    Filter (α × β) where
  sets := {s | ∃ d : Set ι, d.Countable ∧
    ∀ᶠ a in F, ∀ b, (∀ i ∈ d, p i a b) → (a,b) ∈ s}
  univ_sets := ⟨∅, Set.countable_empty, .of_forall fun _ _ _ => trivial⟩
  sets_of_superset := by
    rintro _ _ ⟨d,hd,h⟩ hst
    exact ⟨d,hd,h.mono fun _ ha b hb => hst (ha b hb)⟩
  inter_sets := by
    rintro _ _ ⟨d,hd,h⟩ ⟨e,he,h'⟩
    refine ⟨_, hd.union he, (h.and h').mono fun _ ha b hb =>
      ⟨ha.1 b fun i hi => hb i (.inl hi), ha.2 b fun i hi => hb i (.inr hi)⟩⟩

section
variable {α β ι : Type*} (F : Filter α) (p : ι → α → β → Prop)

theorem ev_request (i : ι) : ∀ᶠ x in request F p, p i x.1 x.2 :=
  ⟨{i}, Set.countable_singleton _, .of_forall fun _ _ hb => hb i rfl⟩

theorem of_base {q : α → Prop} (h : ∀ᶠ a in F, q a) :
    ∀ᶠ x in request F p, q x.1 :=
  ⟨∅, Set.countable_empty, h.mono fun _ ha _ _ => ha⟩

instance [CountableInterFilter F] : CountableInterFilter (request F p) where
  countable_sInter_mem := by
    intro s hs h
    have h' (t : s) := h t.val t.property
    choose d hd hm using h'
    have := hs.to_subtype
    refine ⟨_, Set.countable_iUnion hd, (eventually_countable_forall.mpr hm).mono fun a ha b hb =>
      Set.mem_sInter.mpr fun t ht => ha ⟨t,ht⟩ b fun i hi => hb i (Set.mem_iUnion_of_mem ⟨t,ht⟩ hi)⟩

theorem request_neBot [F.NeBot]
    (h : ∀ d : Set ι, d.Countable → ∀ᶠ a in F, ∃ b, ∀ i ∈ d, p i a b) :
    (request F p).NeBot := by
  constructor
  rw [Ne,← empty_mem_iff_bot]
  rintro ⟨d,hd,hd'⟩
  obtain ⟨a,ha,b,hb⟩ := (hd'.and (h d hd)).exists
  exact ha b hb
end

variable {I J : Type*} (F : Filter J) (U : UFrame I)

/-- Diagonal transfer filter. Saturation along U gives nontriviality. -/
def diagonal : Filter (I → J) :=
  map Prod.snd (request (⊤ : Filter Unit)
    (fun p : {p : J → I → Prop // ∀ᶠ j in F, ∀ᶠ i in U.f, p j i} =>
      fun _ d => ∀ᶠ i in U.f, p.val (d i) i))

instance : CountableInterFilter (diagonal F U) := by unfold diagonal; infer_instance

lemma ev_diagonal {p : J → I → Prop} (h : ∀ᶠ j in F, ∀ᶠ i in U.f, p j i) :
    ∀ᶠ d in diagonal F U, ∀ᶠ i in U.f, p (d i) i := by
  unfold diagonal
  rw [eventually_map]
  exact ⟨{⟨p,h⟩}, Set.countable_singleton _, .of_forall fun _ _ hd => hd ⟨p,h⟩ rfl⟩

instance [F.NeBot] [U.CI] : (diagonal F U).NeBot := by
  unfold diagonal
  apply NeBot.map
  apply request_neBot
  intro D hD
  have := hD.to_subtype
  have := F.nonempty_of_neBot
  refine Eventually.of_forall fun _ => ?_
  suffices ∃ d : I → J, ∀ p : D, ∀ᶠ i in U.f, p.val.val (d i) i by
    exact this.imp fun d hd p hp => hd ⟨p,hp⟩
  apply U.saturation (K := D) (X := fun _ => J) (P := fun i p j => p.val.val j i)
  intro s
  have h (p : D) := p.val.property
  obtain ⟨j,hj⟩ := (eventually_all_finset s |>.mpr fun p _ => h p).exists
  exact (eventually_all_finset s |>.mpr hj).mono fun _ hi => ⟨j,hi⟩


open Topology

lemma ev_tendsto {X : Type*} [TopologicalSpace X] [FirstCountableTopology X]
    {f : J → I → X} {g : J → X} {x : X}
    (hf : ∀ j, Tendsto (f j) U.f (𝓝 (g j))) (hg : Tendsto g F (𝓝 x)) :
    ∀ᶠ d in diagonal F U, Tendsto (fun i => f (d i) i) U.f (𝓝 x) := by
  obtain ⟨s, hs⟩ := (𝓝 x).exists_antitone_basis
  simp only [hs.toHasBasis.tendsto_right_iff, forall_true_left]
  refine eventually_countable_forall.mpr fun n =>
    ev_diagonal F U (p := fun j i => f j i ∈ s n) ?_
  have h : ∀ᶠ j in F, s n ∈ 𝓝 (g j) := hg.eventually (eventually_eventually_nhds.mpr (hs.mem n))
  exact h.mono fun j hj => hf j hj


/-! ## Application to playback -/

open Topology

/-- Closing countable data under binary operations. -/
lemma exists_closed {ι Ω : Type*} [Countable Ω]
    (μ : Ω → ι → ι → ι) {d : Set ι} (hd : d.Countable) :
    ∃ e : Set ι, e.Countable ∧ d ⊆ e ∧ ∀ o, ∀ x ∈ e, ∀ y ∈ e, μ o x y ∈ e := by
  let s : ℕ → Set ι := Nat.rec d fun _ s => s ∪ ⋃ o, Set.image2 (μ o) s s
  have mono : Monotone s := monotone_nat_of_le_succ fun _ => Set.subset_union_left
  have count (n) : (s n).Countable := by
    induction n with
    | zero => exact hd
    | succ n ih => exact ih.union (Set.countable_iUnion fun _ => ih.image2 ih _)
  refine ⟨⋃ n, s n, Set.countable_iUnion count, Set.subset_iUnion s 0, ?_⟩
  intro o x hx y hy
  obtain ⟨m,hm⟩ := Set.mem_iUnion.mp hx
  obtain ⟨n,hn⟩ := Set.mem_iUnion.mp hy
  apply Set.mem_iUnion.mpr
  exact ⟨max m n + 1, Or.inr (Set.mem_iUnion.mpr
    ⟨o,x,mono (le_max_left ..) hm,y,mono (le_max_right ..) hn,rfl⟩)⟩

variable {T : Space} {α ι : Type*}

abbrev play (F : Filter α) (f : ι → ZIdx → Cut T) (g : ι → α → Cut T) :
    Filter (α × Playback T) :=
  request F fun i d p => p.Plays (f i) (g i d)

lemma play_neBot (F : Filter α) [F.NeBot] [CountableInterFilter F]
    (f : ι → ZIdx → Cut T) (g : ι → α → Cut T)
    (b : ι) (fb : ∀ j, f b j = ⊥) (gb : ∀ a, g b a = ⊥)
    (μ : PlayOp → ι → ι → ι)
    (fμ : ∀ o x y j, f (μ o x y) j = o.eval (f x j) (f y j))
    (gμ : ∀ o x y a, g (μ o x y) a = o.eval (g x a) (g y a))
    (h : ∀ i, ∀ᶠ a in F, Tendsto (fun j => (f i j).rk) thinU.f (𝓝 (g i a).rk)) :
    (play F f g).NeBot := by
  apply request_neBot
  intro d hd
  obtain ⟨e,he,hd,cl⟩ := exists_closed μ (hd.insert b)
  filter_upwards [(eventually_countable_ball he).mpr fun i _ => h i] with a ha
  exact ⟨{
    Plays := fun F x => ∃ i ∈ e, f i = F ∧ g i a = x
    bot := ⟨b,hd (.inl rfl),funext fb,gb a⟩
    op := by
      rintro _ _ _ _ o ⟨x,hx,rfl,rfl⟩ ⟨y,hy,rfl,rfl⟩
      exact ⟨_,cl o x hx y hy, funext (fμ o x y), gμ ..⟩
    rk := by rintro _ _ ⟨i,hi,rfl,rfl⟩; exact ha i hi
    }, fun i hi => ⟨i,hd (.inr hi),rfl,rfl⟩⟩

end SatAux

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet
