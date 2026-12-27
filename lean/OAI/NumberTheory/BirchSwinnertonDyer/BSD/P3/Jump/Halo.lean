module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Jump.PowerReduction
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Jump.Sun
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Jump.Fixed

/-! # Phase halos

Phase circle and the halos: span of slices in a set of bearings
with parameters arbitrarily small. A loose jump (step at one) holds
throughout an arc near any bearing.
Thus the separation argument applies.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open Filter Set _root_.CategoryTheory CategoryTheory

namespace BSD.P3.Jump
open SharedCat Common.Hodge Marker


open FM
attribute [-simp] End.one_def End.mul_def

variable {p : Nat.Primes}

open Phase Topology

variable {C : Type*} [Category* C] [Abelian C] [Length C] [Length.Complete C]

namespace Window

variable (W : Window p C)

def limbus (S : Set (Wheel p)) (ε : ℝ) :=
  W.span (aux seedOri) (fun d a => Small ε d a ∧ bearing p d ∈ S)

/-- Slice halo at a set of bearings (no envelope taken). -/
def halo (S) := ⨅ ε : Ioi (0:ℝ), W.limbus S ε

lemma limbus_mono (S) : Monotone (W.limbus S) := by
  intro ε ε' he
  refine W.span_mono _ ?_
  rintro d a ⟨⟨hd,h,ha,h'⟩,hs⟩
  exact ⟨⟨hd,h.trans he,ha,h'.trans (by gcongr)⟩,hs⟩

lemma limbus_union (S T ε) :
    W.limbus (S ∪ T) ε = W.limbus S ε ⊔ W.limbus T ε := by
  unfold limbus
  rw [← W.span_or]
  simp only [mem_union,and_or_left]

lemma halo_mono : Monotone W.halo :=
  fun _ _ h => iInf_mono fun _ => W.span_mono _ fun _ _ h' => ⟨h'.1,h h'.2⟩

lemma halo_le (S) {ε} (he : 0 < ε) : W.halo S ≤ W.limbus S ε :=
  iInf_le (fun e : Ioi (0:ℝ) => W.limbus S e) ⟨ε,he⟩


lemma limbus_tendsto (S) :
    Tendsto (fun ε : Ioi (0:ℝ) => W.limbus S ε) atBot (𝓝 (W.halo S)) :=
  tendsto_atBot_iInf (fun _ _ h => W.limbus_mono S h)

lemma halo_union (S T) : W.halo (S ∪ T) = W.halo S ⊔ W.halo T :=
  tendsto_nhds_unique (W.limbus_tendsto _) (by
    simp only [W.limbus_union]; exact (W.limbus_tendsto S).sup_nhds (W.limbus_tendsto T))

lemma halo_empty : W.halo ∅ = ⊥ :=
  bot_unique ((W.halo_le ∅ one_pos).trans (W.span_le _ fun _ _ h => h.2.elim))

lemma halo_univ (hp : (p : End W.room) = 0) : W.halo univ = ⊤ := by
  refine top_unique (le_iInf fun ε => ?_)
  simp [limbus,W.span_small hp seedOri ε.property]

lemma desk_halo (u S) : (W.desk u).Stable (W.halo S) :=
  fun _ ha => Sends.pres_inf fun _ => (W.span_stable _ (by simp) _).mem ha

lemma deck_halo {z : Ori} (ne : seedOri.marker ≠ z.marker) (S) :
    (W.deck z).Stable (W.halo S) :=
  fun _ ha => Sends.pres_inf fun _ => (W.span_stable _ (by simpa using ne.symm) _).mem ha


lemma halo_gain {s l r : ℝ} (hs : 0 < s) (hl : s < l) :
    W.halo (station p l r) ≤ W.span (aux seedOri) (Gain p s r) := by
  rcases lt_or_ge r l with hr | hr
  · simp [station, hr.not_ge, W.halo_empty]
  have hr0 := hs.trans_le (hl.le.trans hr)
  let ε := min s ((l-s) / (5*r))
  have he : 0 < ε := lt_min hs (div_pos (by linarith) (by positivity))
  refine (W.halo_le _ he).trans (W.span_mono _ ?_)
  rintro d a ⟨⟨hd,h,ha,h'⟩,q,⟨hq,hr⟩,e⟩
  obtain ⟨j,rfl⟩ := (bearing_eq hd ((hs.trans hl).trans_le hq)).mp e.symm
  have hj : 0 ≤ j := by
    by_contra! hn
    have := mul_le_of_le_one_left hd.le (zpow_le_one_of_nonpos₀ (prime_large p).le hn.le)
    exact hl.not_ge (hq.trans (this.trans (h.trans (min_le_left ..))))
  lift j to ℕ using hj
  rw [zpow_natCast] at hq hr
  refine ⟨ha.le,j,?_,hr⟩
  have : p^j * (5*a) ≤ l-s := calc
    _ ≤ p^j * (5*(ε*d)) := by gcongr
    _ = ε * (5*(p^j*d)) := by ring
    _ ≤ ε * (5*r) := by gcongr
    _ ≤ _ := (le_div_iff₀ (by positivity)).mp (min_le_right ..)
  linarith

end Window


lemma halo_step (C : Type*) [Category* C] [Abelian C] [Length C] [Length.Complete C]
    (p : Nat.Primes) {lo hi w cap q} (hq : 0 < q) (hl : lo < q) (hr : q < hi)
    (hw : w < q-cap) :
    ∃ S, bearing p q ∈ interior S ∧
      ∀ W : Window p C, W.D ≤ cap → W.Step (W.halo S) ⊥ 1 1 lo hi w := by
  obtain ⟨D,ne,hs,hR,hg,hc⟩ := Dial.narrow p seedOri hq
    (max_lt hl (lt_sub_iff_add_lt.mp hw)) hr
  obtain ⟨l,hsl,hlq⟩ := exists_between hs
  refine ⟨station p l D.R,interior_station (D.pos.trans hsl) ⟨hlq,hR⟩,fun W hW => ?_⟩
  obtain ⟨z,m⟩ := D.medium.exists
  obtain ⟨hlo,hww⟩ := max_lt_iff.mp hg
  exact m.step_one
    ⟨W.deck_halo ne _, ne, W.halo_gain D.pos hsl⟩ (W.deck_halo m.fresh _)
    hlo hc (by linarith)



open Sun

namespace Window
variable (W : Window p C)

def corona : Corona p W.room :=
  ⟨W.halo,W.halo_union,W.halo_empty⟩

lemma lights {cap} (h : W.D ≤ cap) (u) : Lights W.corona (W.fixed u) cap where
  stable S := le_trans (W.desk u).constant_ring (W.desk_halo _ _)
  stride hq hl hr hd := by
    obtain ⟨S,hS,hs⟩ := halo_step C p hq hl hr hd
    exact ⟨S,mem_interior_iff_mem_nhds.mp hS,hs W h u⟩

def any (R : Subring (End W.room)) : Subring (Unit → End W.room) :=
  R.comap (Pi.evalRingHom _ ())

lemma solar (R : Subring (End W.room))
    (h : ∀ᶠ u in wideMarkers, (W.desk u).ring ≤ R) :
    Solar (fun _ => W.corona) (W.any R) W.D := by
  intro m
  obtain ⟨u,hu,h⟩ := ((eventually_wide m).and h).exists
  exact ⟨_,fun _ => W.fixed u,hu,
    ⟨fun d => h ((W.desk u).low_mem d), fun {I} _ => h ((W.desk u).shift_mem I)⟩,
    fun _ => W.lights le_rfl _⟩

end Window

lemma Window.halo_disjoint (W : Window p C) {S T}
    (hs : IsClosed S) (ht : IsClosed T) (hd : Disjoint S T) :
    Disjoint (W.halo S) (W.halo T) := by
  have h := W.solar ⊤ (Eventually.of_forall fun _ => le_top)
  obtain ⟨a,-,ha⟩ := h.separate hs ht hd
  obtain ⟨-,hy,hn⟩ := ha ()
  refine disjoint_iff_inf_le.mpr (FM.le_iff.mpr fun {x} hx => ?_)
  obtain ⟨hx,hx'⟩ := FM.mem_inf.mp hx
  simp [(hy hx).symm.trans (hn hx')]

end BSD.P3.Jump

end OAI.NumberTheory.BirchSwinnertonDyer
