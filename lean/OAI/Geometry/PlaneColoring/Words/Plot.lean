module
import Mathlib.Topology.Algebra.Group.Order
public import Mathlib.Topology.Algebra.Order.Field
public import Mathlib.Topology.Instances.Real.Lemmas
public import Mathlib.Tactic.Linarith

/-!
# Plots

A plot is a locally constant function on a dense open subset of ℝ. Here the argument
is an angle and the value is a word.
-/

@[expose] public section
noncomputable section

namespace OAI.Geometry.PlaneColoring.Words

open Set Filter _root_.Topology

def half (a : ℝ) (t : Bool) : Set ℝ := if t then Ioi a else Iio a

def germ (a : ℝ) (t : Bool) := 𝓝[half a t] a

lemma germ_false (a) : germ a false = 𝓝[<] a := rfl
lemma germ_true (a) : germ a true = 𝓝[>] a := rfl

instance (a t) : (germ a t).NeBot := by
  cases t
  · rw [germ_false]; infer_instance
  · rw [germ_true]; infer_instance

lemma germ_le {a t} : germ a t ≤ 𝓝 a := nhdsWithin_le_nhds

lemma map_add_germ (a b t) : map (· + b) (germ a t) = germ (a+b) t := by
  cases t
  · exact map_add_right_nhdsLT
  · exact map_add_right_nhdsGT

lemma map_neg_germ (a t) : map Neg.neg (germ a t) = germ (-a) (!t) := by
  cases t <;> simp [germ, half]

lemma eventually_eventually_germ {a t} {q : ℝ → Prop} (h : ∀ᶠ x in germ a t, q x) :
    ∀ᶠ x in germ a t, ∀ᶠ y in 𝓝 x, q y := by
  have ho : IsOpen (half a t) := by cases t <;> simp [half, isOpen_Iio, isOpen_Ioi]
  filter_upwards [eventually_eventually_nhdsWithin.mpr h, eventually_mem_nhdsWithin]
    with x hx hx'
  rwa [ho.nhdsWithin_eq hx'] at hx

structure Plot (α : Type*) where
  occ : ℝ → α → Prop
  unique {x u v} : occ x u → occ x v → u = v
  eventually {x u} : occ x u → ∀ᶠ y in 𝓝 x, occ y u
  dense : Dense {x | ∃ u, occ x u}

namespace Plot

variable {α β : Type*}

instance : CoeFun (Plot α) (fun _ => ℝ → α → Prop) := ⟨occ⟩

variable (P : Plot α) {a b : ℝ} {t : Bool} {u v : α}

/-- The left/right cluster. -/
def cl (a : ℝ) (t : Bool) : Set α := {u | ∃ᶠ x in germ a t, P x u}

lemma mem_cl_iff : u ∈ P.cl a t ↔ ∃ᶠ x in germ a t, P x u := Iff.rfl

lemma exists_of_mem_cl (h : u ∈ P.cl a t) : ∃ x, P x u := (P.mem_cl_iff.mp h).exists

lemma mem_cl (h : P a u) (t : Bool) : u ∈ P.cl a t :=
  P.mem_cl_iff.mpr (((P.eventually h).filter_mono germ_le).frequently)

lemma cl_singleton (h : P a u) (t : Bool) : P.cl a t = {u} := by
  apply Subset.antisymm ?_ (singleton_subset_iff.mpr (P.mem_cl h t))
  intro v hv
  obtain ⟨_, hv, hu⟩ := ((P.mem_cl_iff.mp hv).and_eventually
    ((P.eventually h).filter_mono germ_le)).exists
  exact P.unique hv hu

lemma frequently (a t) : ∃ᶠ x in germ a t, ∃ u, P x u := by
  cases t
  · exact (nhdsLT_basis a).frequently_iff.mpr fun i hi =>
      P.dense.inter_open_nonempty _ isOpen_Ioo (nonempty_Ioo.mpr hi)
  · exact (nhdsGT_basis a).frequently_iff.mpr fun i hi =>
      P.dense.inter_open_nonempty _ isOpen_Ioo (nonempty_Ioo.mpr hi)

def map (f : α → β) : Plot β where
  occ x v := ∃ u, P x u ∧ f u = v
  unique := by rintro x _ _ ⟨u, hu, rfl⟩ ⟨v, hv, rfl⟩; rw [P.unique hu hv]
  eventually := by
    rintro x _ ⟨u, hu, rfl⟩
    exact (P.eventually hu).mono fun _ h => ⟨_, h, rfl⟩
  dense := P.dense.mono (by rintro _ ⟨_, hu⟩; exact ⟨_, _, hu, rfl⟩)

section
variable [Finite α]

lemma nonempty_cl (a t) : (P.cl a t).Nonempty := frequently_exists.mp (P.frequently a t)

lemma eventually_mem_cl (a t) : ∀ᶠ x in germ a t, ∀ u, P x u → u ∈ P.cl a t := by
  rw [eventually_all]
  intro u
  by_cases h : u ∈ P.cl a t

  · exact Eventually.of_forall fun _ _ => h
  rw [P.mem_cl_iff, not_frequently] at h
  exact h.mono fun _ hu hu' => (hu hu').elim

lemma cl_subset_iff (s : Set α) :
    P.cl a t ⊆ s ↔ ∀ᶠ x in germ a t, ∀ u, P x u → u ∈ s := by
  refine ⟨fun h => (P.eventually_mem_cl a t).mono fun _ h' u hu => h (h' u hu), ?_⟩
  intro h u hu
  obtain ⟨_, hu, h'⟩ := ((P.mem_cl_iff.mp hu).and_eventually h).exists
  exact h' u hu

lemma eventually_cl_subset (a t) : ∀ᶠ x in germ a t, ∀ t', P.cl x t' ⊆ P.cl a t :=
  (eventually_eventually_germ (P.eventually_mem_cl a t)).mono fun _ h _ =>
    (P.cl_subset_iff _).mpr (h.filter_mono germ_le)

lemma cl_map (f : α → β) (a t) : (P.map f).cl a t = f '' P.cl a t := by
  ext v
  constructor
  · intro hv
    obtain ⟨_, ⟨u, hu, rfl⟩, h⟩ := (((P.map f).mem_cl_iff.mp hv).and_eventually
      (P.eventually_mem_cl a t)).exists
    exact ⟨_, h _ hu, rfl⟩
  · rintro ⟨u, hu, rfl⟩
    exact (P.mem_cl_iff.mp hu).mono fun _ h => ⟨_, h, rfl⟩

end

def reverse : Plot α where
  occ a u := P (-a) u
  unique := P.unique
  eventually h := continuous_neg.continuousAt.eventually (P.eventually h)
  dense := P.dense.preimage (isOpenMap_neg ℝ)

lemma cl_reverse (a t) : P.reverse.cl a t = P.cl (-a) (!t) := by
  ext w
  rw [mem_cl_iff, mem_cl_iff, ← map_neg_germ, frequently_map]
  rfl

lemma occ_right (hu : u ∈ P.cl a true) (hab : a < b) : ∃ x ∈ Ioo a b, P x u :=
  (nhdsGT_basis a).frequently_iff.mp hu b hab
lemma occ_left (hv : v ∈ P.cl b false) (hab : a < b) : ∃ x ∈ Ioo a b, P x v :=
  (nhdsLT_basis b).frequently_iff.mp hv a hab

section
variable [Finite α] (s : Set α)

/-- Exit rule. If a reading in `s` is followed by one outside `s`, there is a phase
strictly between the two with condition `s` holding firmly on the left and failing
for some sample on the right. Here we accept readings in the clusters at the two ends. -/
theorem exit (hab : a < b) (hu : u ∈ P.cl a true) (hv : v ∈ P.cl b false)
    (hs : u ∈ s) (hn : v ∉ s) :
    ∃ c ∈ Ioo a b, P.cl c false ⊆ s ∧ ¬ P.cl c true ⊆ s := by
  obtain ⟨x, hx, hx'⟩ := P.occ_right hu hab
  obtain ⟨y, hy, hy'⟩ := P.occ_left hv hx.2
  let bad := {z | x < z ∧ ∃ w, P z w ∧ w ∉ s}
  have hyb : y ∈ bad := ⟨hy.1, _, hy', hn⟩
  have hne : bad.Nonempty := ⟨_, hyb⟩
  have hbd : BddBelow bad := ⟨x, fun _ h => h.1.le⟩
  let c := sInf bad
  have hxc : x ≤ c := le_csInf hne fun _ h => h.1.le
  have hcy : c ≤ y := csInf_le hbd hyb
  have firm : P.cl c false ⊆ s := by
    rcases eq_or_lt_of_le hxc with eq | lt
    · rwa [← eq, P.cl_singleton hx', singleton_subset_iff]
    intro w hw
    obtain ⟨z, hz, hz'⟩ := P.occ_left hw lt
    by_contra h
    exact hz.2.not_ge (csInf_le hbd ⟨hz.1, _, hz', h⟩)
  refine ⟨c, ⟨hx.1.trans_le hxc, hcy.trans_lt hy.2⟩, firm, fun h => ?_⟩
  obtain ⟨d, cd, hd⟩ := (nhdsGT_basis c).eventually_iff.mp ((P.cl_subset_iff s).mp h)
  obtain ⟨z, hz, zd⟩ := (csInf_lt_iff hbd hne).mp cd
  have cz : c ≤ z := csInf_le hbd hz
  obtain ⟨w, hw, hn⟩ := hz.2
  apply hn
  rcases eq_or_lt_of_le cz with rfl | lt
  · exact firm (P.mem_cl hw _)
  · exact hd ⟨lt, zd⟩ w hw

theorem entry (hab : a < b) (hu : u ∈ P.cl a true) (hv : v ∈ P.cl b false)
    (hn : u ∉ s) (hs : v ∈ s) :
    ∃ c ∈ Ioo a b, P.cl c true ⊆ s ∧ ¬ P.cl c false ⊆ s := by
  obtain ⟨c, hc, h⟩ := P.reverse.exit s (neg_lt_neg hab)
    (by simpa [cl_reverse] using hv) (by simpa [cl_reverse] using hu) hs hn
  refine ⟨-c, ⟨by linarith [hc.2], by linarith [hc.1]⟩, ?_⟩
  simpa [cl_reverse] using h

/-- An exit followed by an entry, allowing both to occur at the same phase. Applied
to a word and its rotation, this supplies the ordered phases and firm sides used in
the twin and parity arguments. -/
theorem twin (s' : Set α) (hab : a < b) (hu : u ∈ P.cl a true) (hv : v ∈ P.cl b false)
    (hs : u ∈ s) (hs' : v ∈ s')
    (hd : ∀ x w, P x w → w ∈ s → w ∉ s') :
    ∃ c d, a < c ∧ c ≤ d ∧ d < b ∧
     (P.cl c false ⊆ s ∧ ¬ P.cl c true ⊆ s) ∧
     (P.cl d true ⊆ s' ∧ ¬ P.cl d false ⊆ s') := by
  obtain ⟨x, hx⟩ := P.exists_of_mem_cl hv
  obtain ⟨c, hc, h⟩ := P.exit s hab hu hv hs (fun h => hd x v hx h hs')

  by_cases ok : P.cl c true ⊆ s'
  · obtain ⟨w, hw⟩ := P.nonempty_cl c false
    obtain ⟨y, hy⟩ := P.exists_of_mem_cl hw
    exact ⟨c, c, hc.1, le_rfl, hc.2, h, ok, fun h' => hd y w hy (h.1 hw) (h' hw)⟩
  · obtain ⟨w, hw, hn⟩ := not_subset.mp ok
    obtain ⟨d, hd, hd'⟩ := P.entry s' hc.2 hw hv hn hs'
    exact ⟨c, d, hc.1, hd.1.le, hd.2, h, hd'⟩

end
end Plot
end OAI.Geometry.PlaneColoring.Words
