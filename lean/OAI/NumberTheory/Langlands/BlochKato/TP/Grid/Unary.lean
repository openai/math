module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Grid.Pad

/-!
# Unary meets modulo a gauge
-/

open OAI.NumberTheory.Langlands.BlochKato

variable {epochIndex : Unit} [epoch : TP.Epoch epochIndex]

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Grid

open Function Filter Studio
open scoped ENNReal

variable {P S : Type} [AddCommGroup P] [AddCommGroup S]
variable {I : ℕ → Type}
variable {X : World P S} {A : System X}

def snip (d : Plan P S I) (x : ℕ) (p : RowsOf I P) : Plan P S I :=
  fun n i ↦ d n i - mark x (p n i)

namespace Gauge

/-- Image in the quotient, expressed as a preimage. -/
def halo (u : Gauge A) (d e : Plan P S I) : Submodule X.T.target.R (A.ambient I) :=
  A.w e ⊔ u.val d

variable {u : Gauge A} {x y : ℕ} {d e : Plan P S I} {z : A.ambient I}

theorem mem_halo :
    z ∈ u.halo d e ↔ ∃ t ∈ A.w e, z - t ∈ u.val d := by
  constructor
  · intro h
    obtain ⟨t,ht,w,hw,rfl⟩ := Submodule.mem_sup.mp h
    exact ⟨t,ht,by simpa⟩
  rintro ⟨t,ht,h⟩
  exact Submodule.mem_sup.mpr ⟨t,ht,_,h,add_sub_cancel ..⟩

theorem halo_le (h : A.w e ≤ A.w d) (h' : u.val d ≤ A.w d) :
    u.halo d e ≤ A.w d := sup_le h h'

theorem halo_mono {f} (h : A.w e ≤ A.w f) : u.halo d e ≤ u.halo d f :=
  sup_le_sup h le_rfl

theorem w_halo : A.w e ≤ u.halo d e := le_sup_left

theorem val_halo : u.val d ≤ u.halo d e := le_sup_right

end Gauge

variable [Lattice P] [PartialOrder S] [Turn S]
variable {u : Gauge A} {x y : ℕ} {d e : Plan P S I} {z : A.ambient I}
variable {p q : RowsOf I P}

namespace Space

abbrev Two (s : Space P S) (d : Plan P S I) (x : ℕ) (p q : RowsOf I P) :=
  ∀ᶠ n in Scale.uf.f, ∀ i, Off (p n i) (q n i) ∧
    s.bed.pole (p n i + q n i) ≤ s.bed.w (d n i) x

theorem OK.cover_two [IsOrderedAddMonoid P] {s : Space P S} (ok : s.OK)
    {d : Twist P S} {p q : P} (h : Off p q) (hp : s.bed.pole (p + q) ≤ s.bed.w d x) :
    ∃ g, s.Critical x d g ∧ p ∈ g ∧ q ∈ g := by
  classical
  have hq := Apart.singleton h.right
  have ho : Off (whole {q}) p := by simpa [whole] using h.symm
  obtain ⟨g,hg,sub⟩ := ok.pad_grid (d := d) (x := x) (hq.insert ho)
    (by rw [← pole_whole, hq.whole_insert ho]; simpa [whole] using hp)
  exact ⟨g,hg,sub (by simp),sub (by simp)⟩

end Space

namespace System.OK

variable (ok : A.OK)
include ok

theorem snip_vanish (hd : X.s.Tall d)
    (hp : ∀ᶠ n in Scale.uf.f, ∀ i, X.s.bed.pole (p n i) = X.s.bed.w (d n i) x) :
    A.w (snip d x p) = ⊥ := by
  refine eq_bot_iff.mpr fun z hz ↦ X.T.ext ?_
  filter_upwards [mem_w.mp hz, X.pull hd, X.pull hp,
    X.T.rep_zero (X := fun n ↦ I n → (A.stage n).V)] with ω hz hd hp h
  rw [h]
  funext i
  exact ((ok.stage _).vanish ((hd i).cut (hp i).le) (i := x)
    (by rw [Space.w_cut,hp,sub_self])).le (hz i)

variable [IsOrderedAddMonoid P] [IsOrderedAddMonoid S]

theorem snip_pair (hd : X.s.Tall d) (h : X.s.Two d x p q) :
    A.w (snip d x p) ⊓ A.w (snip d x q) ≤ A.w (snip d x (p + q)) := by
  intro z hz
  rw [mem_w]
  filter_upwards [X.pull hd,X.pull h,mem_w.mp hz.1,mem_w.mp hz.2] with ω hd h hp hq i
  have ho := (h i).1
  have hn := (hd i).1
  rw [snip, Pi.add_apply, Pi.add_apply, map_add, ← sub_sub]
  exact (ok.stage _).sat hn.sub_mark ho.right (hp i) (Model.le_ker_of hn (.cut ho) (hq i))

end System.OK

namespace Gauge.RuleOn

variable [IsOrderedAddMonoid P] [IsOrderedAddMonoid S]
variable (hu : u.Rule)
include hu
variable (ok : A.OK)
include ok

theorem pair_split (hd : X.s.Good d) (h : X.s.Two d x p q)
    (hz : z ∈ u.val d) :
    ∃ w ∈ u.val d, w ∈ A.w (snip d x p) ∧ w - z ∈ A.w (snip d x q) := by
  classical
  obtain ⟨g,hg⟩ := choose_rows (h.mono fun _ h i ↦ ok.space.cover_two (h i).1 (h i).2)
  let C : Deck I I P := fun n i ↦ ⟨g n i, fun m ↦ if m = q n i then some i else none⟩
  have hc : X.s.Paths x x d d C := by
    filter_upwards [hg] with n hg i
    refine ⟨(hg i).1,fun m hm ↦ ?_⟩
    simp only [C, Card.pick]
    split <;> exact Space.link_par .refl (.refl ((hg i).1.1.nonneg m hm))
  obtain ⟨w,hw,e⟩ := hu.echo ok hd hd hc hz
  refine ⟨w,hw,?_,?_⟩
  · rw [System.mem_w]
    filter_upwards [X.pull hd.high,X.pull h,X.pull hg,e,System.mem_w.mp (hu.le hd hw)]
      with ω hd h hg e hw i
    by_cases eq : p _ i = q _ i
    · have t := (h i).1
      rw [Off, ← eq, inf_idem] at t
      simpa [snip,t] using hw i
    exact (ok.stage _).sat (hd i).1 (h i).1.left (hw i)
      (by simpa [Card.pick,C,eq] using e i _ (hg i).2.1)
  rw [System.mem_w]
  filter_upwards [X.pull hd.high,X.pull h,X.pull hg,e,
    System.mem_w.mp (hu.le hd ((u.val d).sub_mem hw hz)), X.T.rep_sub w z]
    with ω hd h hg e hw rep i
  apply (ok.stage _).sat (hd i).1 (h i).1.right (hw i)
  rw [rep]
  simpa [Card.pick,C] using e i _ (hg i).2.2

theorem unary_pair (hd : X.s.Good d) (h : X.s.Two d x p q)
    (hp : z ∈ u.halo d (snip d x p)) (hq : z ∈ u.halo d (snip d x q)) :
    z ∈ u.halo d (snip d x (p + q)) := by
  obtain ⟨a,ha,hza⟩ := mem_halo.mp hp
  obtain ⟨b,hb,hzb⟩ := mem_halo.mp hq
  have ht : b - a ∈ u.val d := by simpa using (u.val d).sub_mem hza hzb
  obtain ⟨w,hw,hw',hw''⟩ := hu.pair_split ok hd h ht
  refine mem_halo.mpr ⟨a + w, ok.snip_pair hd.high h ⟨Submodule.add_mem _ ha hw',?_⟩,
    by rw [← sub_sub]; exact Submodule.sub_mem _ hza hw⟩
  rw [show a + w = b + (w - (b - a)) by abel]
  exact Submodule.add_mem _ hb hw''

omit hu [IsOrderedAddMonoid P] [IsOrderedAddMonoid S] in
theorem halo_snip_exact (hd : X.s.Tall d)
    (hp : ∀ᶠ n in Scale.uf.f, ∀ i, X.s.bed.pole (p n i) = X.s.bed.w (d n i) x) :
    u.halo d (snip d x p) = u.val d := by
  rw [halo, ok.snip_vanish hd hp, bot_sup_eq]

end Gauge.RuleOn

end OAI.NumberTheory.Langlands.BlochKato.TP.Grid
