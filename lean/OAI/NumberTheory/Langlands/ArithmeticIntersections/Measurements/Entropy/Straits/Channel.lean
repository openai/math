module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy.Straits.Gulf
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.PF.Samples.Pack
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Pi

/-!
# Stories packet bound

Apply ridge comparison and auction pricing with copies of each drawer.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy

variable {lens : Unit} [Observer lens]

namespace Straits

open Filter Meters Comparison Thin Horiz PF _root_.NumberField
open scoped Topology
open Real (log)

set_option autoImplicit false


variable {F : Forecast} {g : Show} {l : Filter ℕ} {N X : Type}

section

variable {b : Story.Box} (hb : b.Valid (schedule F) g.E l)
variable (s : ℕ) (d : Fin b.J → Bins) (j : Fin b.J) (π : X → b.c.letters)

def signal (hb : b.Valid (schedule F) g.E l) : Signal ((sweep b g s).req d j) X where
  A := b.c.letters
  π := π
  y := OKMod.rep
  box := grid_box b.c.F b.c.N
  w := (boxJob b j).sites g s
  origin := Job.zero_mem_sites ..
  off p x hx := by
    have h := job_valid j hb
    rw [h.roof_sites]
    exact (h.mark_off ((wedge s j hb p x).not.mp hx)).le

variable [Finite X]

lemma signal_wall (B : Samples N) (ap : Apt N) (t : ℝ) :
    (signal s d j π hb).wall B ap t =
      B.pull π ((boxJob b j).wallPack g s B ap _ t) := by
  funext p k
  simp only [Signal.wall, signal, Finset.prod_apply, Samples.pull,
    Job.wallPack, ← State.val_pull]
  rw [← wall_sites, State.pull_iSup, State.val_iSup_prod]
  simp only [Scene.pull_record]
  rw [← Finset.prod_attach]
  rfl

lemma signal_guard (B : Samples N) (ap : Apt N) (t : ℝ) :
    (signal s d j π hb).wall B ap t * (signal s d j π hb).record B ap t =
      B.pull π ((boxJob b j).guard g s B ap _ t) := by
  rw [signal_wall, Job.guard, B.pull_mul, Samples.record, B.pull_score]
  rfl

variable [VerticalSystem] [Nontrivial N]

lemma signal_eq (B : Samples N) (ap : Apt N) (t : ℝ) :
    (signal s d j π hb).wall B ap t * (signal s d j π hb).test B ap t =
      B.pull π (sharpPack g s B ap b j t) := by
  rw [signal_wall]
  funext p k
  simp only [sharpPack, Job.play, Samples.pull, State.val_sup, Probe.pull_mul,
    Pi.mul_apply]
  rfl

end


variable {x : Story} {s : ℕ}

abbrev Setups (x : Story) := ∀ i, Fin (x.box i).J → Bins

def req (g : Show) (d : Setups x) (i : x.BoxSlot s) : Request :=
  (sweep (x.box i.1) g s).req (d i.1) i.2.1

lemma caps (hx : x.Valid (schedule F) g.E l g.e) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ s in l, (∑ᶠ i, cap F (x.box i) g s) ≤
      scale s * (g.K / g.J * packetBill (schedule F) x + ε) := by
  let := Fintype.ofFinite x.O
  have h := tendsto_finsetSum Finset.univ fun i _ => cap_limit (hx.box i)
  unfold packetBill
  simp only [finsum_eq_sum_of_fintype]
  simp_rw [← Finset.sum_div, ← Finset.mul_sum] at h
  filter_upwards [h.eventually_le_const (lt_add_of_pos_right _ hε)] with s hs
  exact (div_le_iff₀' (scale_pos s)).mp hs

variable [VerticalSystem]

open _root_.OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy.Literal

lemma setup (ridge : RidgeLaw F) (hl : l ≤ atTop)
    (hx : x.Valid (schedule F) g.E l g.e) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ s in l, ∃ d : Setups x,
      ∀ (V : Desk.Venue), Pricing V → (∀ i, (x.box i).c.F ∈ V.fields) →
      ∃ Y : ∀ i : x.BoxSlot s, (req g d i).idx → Ridge.Report,
        Support V.B V.ap V.M g.E (req g d) Y ∧
        ∑ᶠ i, (req g d i).charge g.E.card (Y i) ≤
          scale s * (g.K / g.J * packetBill (schedule F) x + ε) := by
  filter_upwards [eventually_all.mpr fun i => (bins (hx.box i) ridge).filter_mono hl,
    caps hx hε] with s hd hc
  choose d good h using hd
  refine ⟨d,?_⟩
  intro V price hp
  let U := Set.range fun i => (sweep (x.box i) g s).P
  have hr (i : x.BoxSlot s) : (req g d i).Valid g.E := good i.1 i.2.1
  obtain ⟨f,m,a⟩ := price.fund _ _ hr _ (selection_special U) true
  choose p k using fun i => h i V price (hp i) _ (selection_special U)
    (stocked_special U _ ⟨i,rfl⟩) _ f m
  refine ⟨_, a (fun i => p i.1 i.2.1), le_trans ?_ hc⟩
  let := Fintype.ofFinite x.O
  let := fun c : Story.Copies => Fintype.ofFinite (c.index s)
  simp only [finsum_eq_sum_of_fintype, Fintype.sum_sigma, req,
    Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← Nat.card_eq_fintype_card]
  exact Finset.sum_le_sum (fun i _ => k i)



theorem packetBound (ridge : RidgeLaw F) (price : ∀ V, Pricing V) :
    PacketBound (schedule F) := by
  intro g x l _ hl hx ε hε
  filter_upwards [setup ridge hl hx hε] with s hd
  intro N _ B ap size M _ X _ _ π P Q Δ fee margin h f hf hr p hp τ hm
  obtain ⟨d,t⟩ := hd
  let V : Desk.Venue := ⟨N,size,ap,B,M,Set.range fun i => (x.box i).c.F⟩
  obtain ⟨Y,support,le⟩ := t V (price V) (fun i => ⟨i,rfl⟩)
  change Support B ap M _ _ _ at support
  let signal' : ∀ i : x.BoxSlot s, Signal (req g d i) X :=
    fun i => signal s (d i.1) i.2.1 (π i) (hx.box i.1)
  have eq (p : ℝ → B.Pack X) (t) :
      Thin.read B ap signal' p t = p t * requests g x s B ap π t :=
    congrArg _ (finprod_congr (fun i => signal_eq ..))

  have wall (t) : walls B ap signal' t = Box.walls g x s B ap π t :=
    finprod_congr fun i => signal_wall ..
  have hguard : extensions B ap signal' = Box.guards g x s B ap π := by
    funext t
    rw [extensions, walls, ← finprod_mul_distrib]
    · exact finprod_congr fun i => signal_guard ..
    all_goals exact Set.toFinite _
  have ht : Tolerates B ap signal' P Δ := .inr (by
    intro t ht
    rw [hguard, wall, ← B.mul_shift]
    exact fun p i => mul_le_mul_right (margin t ht p i) _)
  rw [← hguard] at h
  apply le_trans _ (add_le_add le_rfl le)
  apply support signal' P Q _ fee ht h f hf _ p hp g.z g.zpos τ
  · rwa [eq]
  · rwa [eq]

end Straits

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy
