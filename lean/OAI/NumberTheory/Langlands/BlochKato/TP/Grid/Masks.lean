module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Grid.Pad

/-!
# Masks via two successive unary readings
-/

open OAI.NumberTheory.Langlands.BlochKato

variable {epochIndex : Unit} [epoch : TP.Epoch epochIndex]

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Grid

open Function Filter Studio
open scoped ENNReal

variable {P S : Type} [AddCommGroup P] [AddCommGroup S] [Lattice P] [PartialOrder S] [Turn S]
variable {I : ℕ → Type}
variable {X : World P S} {A : System X}

variable [IsOrderedAddMonoid P] [IsOrderedAddMonoid S]
variable {x : ℕ} {d : Plan P S I} {g : Mesh I P} {c : Plan P S (Expand g)}

namespace Space

variable {s : Space P S}

structure Lens (s : Space P S) (x : ℕ) (d : Plan P S I) {g : Mesh I P}
    (c : Plan P S (Expand g)) : Prop where
  good : s.Good c
  shuffle : s.Shuffle x x d c
  le : ∀ᶠ n in Scale.uf.f, ∀ j, c n j ≤ d n j.i

variable (ok : s.OK)
include ok

theorem OK.focus_mark {d : Twist P S} (hd : s.High d) {m : P}
    (hm : 0 ≤ m) (hp : s.bed.pole m ≤ s.bed.w d x) :
    ∃ c, s.Slice x d m c ∧ s.Link x x m c d ∧ c ≤ d := by
  obtain ⟨a,ha,eq⟩ := ok.fresh hm (sub_nonneg.mpr hp)
  have hn : 0 ≤ s.bed.pole m := by simpa using ok.bed.pole_mono hm
  refine ⟨d - mark x a,
    ⟨hd.cut (by rw [eq]; exact sub_le_self _ hn), by rw [w_cut, eq, sub_sub_cancel],
      fun _ ↦ w_cut_ne⟩,
    link_par .cut (Agree.cut ha).symm,
    sub_le_self _ (mark_nonneg.mpr ha.left)⟩

theorem OK.lens (hd : s.Good d) (hg : Nets g) (hp : s.Cheap x d g) :
    ∃ c : Plan P S (Expand g), s.Lens x d c := by
  obtain ⟨c, h⟩ := choose_rows (((hd.high.and hg).and hp).mono
    fun n ⟨⟨hd,hg⟩,hp⟩ (j : Expand g n) ↦ ok.focus_mark (hd j.i)
      ((hg _).nonneg _ j.mem) ((ok.price_le (hg _) j.mem).trans (hp _)))
  have hl : Local x x d c := h.mono fun _ h j ↦ (h j).2.1.around
  exact ⟨c, ok.slices_good hd (h.mono fun _ h j ↦ (h j).1) (hl.focus hd.axes) hp,
    ⟨h.mono fun _ h j ↦ (h j).2.1, h.mono fun _ h j ↦ (h j).1.width⟩,
    h.mono fun _ h j ↦ (h j).2.2⟩

end Space

namespace Gauge

variable {u v : Gauge A} {z : A.ambient I} {L : ℕ → ℤ → Prop}

omit [Lattice P] [IsOrderedAddMonoid P] [IsOrderedAddMonoid S] in
theorem Mult.out (hm : u.Mult v L) (hd : X.s.Good d)
    (k : RowsOf I ℤ) (hk : ∀ᶠ n in Scale.uf.f, ∀ i, L n (k n i)) (hz : z ∈ u.val d) :
    ∃ w ∈ v.val d, ∀ᶠ ω in X.T.env, ∀ i, X.T.rep w ω i = k _ i • X.T.rep z ω i := by
  obtain ⟨w, h⟩ := transfer_witness X.T
    (fun n z (w : I n → (A.stage n).V) ↦ ∀ i, w i = k n i • z i)
    (fun _ _ _ h c i ↦ by rw [Pi.smul_apply,h,smul_comm]; rfl) z
    (Eventually.of_forall fun _ ↦ ⟨_, fun _ ↦ rfl⟩)
  exact ⟨w, hm hd k hk hz h, h⟩

variable (ok : A.OK)
include ok

theorem focus_echo (hd : X.s.Good d) (hc : X.s.Lens x d c)
    {t : A.ambient (Expand g)}
    (hz : z ∈ A.w d) (ht : t ∈ A.w c) (h : A.Echo x c (scatter g) z t) :
    ∀ᶠ ω in X.T.env, ∀ j, X.T.rep z ω j.i - X.T.rep t ω j ∈
      (A.stage _).W (d _ j.i - mark x j.m) := by
  filter_upwards [X.pull hd.high, X.pull hc.good.high, X.pull hc.shuffle.links, X.pull hc.le,
    System.mem_w.mp hz, System.mem_w.mp ht, System.echo_scatter.mp h] with ω hd ht' l le hz ht h j
  have hd' := (hd j.i).1
  have ha := (l j).agree
  exact (ok.stage _).sat hd' ha.off.right
    (Submodule.sub_mem _ (hz _) ((ok.stage _).mono (ht' j).1 hd' (le j) (ht j)))
    (Model.ker_mono _ ha (by simpa using Submodule.neg_mem _ (h j)))

variable (hu : u.Rule)
include hu
variable (hv : v.Rule)
include hv

theorem focus (hd : X.s.Good d) (hg : Nets g) (hp : X.s.Cheap x d g) (hz : z ∈ u.val d) :
    ∃ (c : Plan P S (Expand g)), X.s.Lens x d c ∧
      ∃ t ∈ u.val c, ∀ r ∈ v.val c, ∃ w ∈ v.val d, ∀ᶠ ω in X.T.env, ∀ j (k : ℤ),
        X.T.rep w ω j.i - k • X.T.rep z ω j.i - (X.T.rep r ω j - k • X.T.rep t ω j) ∈
          (A.stage _).W (d _ j.i - mark x j.m) := by
  obtain ⟨c,hc⟩ := ok.space.lens hd hg hp
  obtain ⟨t,ht,et⟩ := hu.scatter_cells ok hd hc.good hc.shuffle hz
  refine ⟨c,hc,t,ht, fun r hr ↦ ?_⟩
  obtain ⟨w,hw,ew⟩ := hv.gather_cells ok hd hc.good hc.shuffle hg hp hr
  refine ⟨w,hw,?_⟩
  filter_upwards [focus_echo ok hd hc (hu.le hd hz) (hu.le hc.good ht) et,
    focus_echo ok hd hc (hv.le hd hw) (hv.le hc.good hr) ew] with ω et ew j k
  rw [sub_sub_sub_comm, ← smul_sub]
  exact Submodule.sub_mem _ (ew j) (zsmul_mem (et j) _)

theorem one_mask (hm : u.Mult v L) (hd : X.s.Good d) (hg : Nets g) (hp : X.s.Cheap x d g)
    (k : RowsOf I (P → ℤ)) (hk : ∀ᶠ n in Scale.uf.f, ∀ i, ∀ m ∈ g n i, L n (k n i m))
    (hz : z ∈ u.val d) :
    ∃ w ∈ v.val d, ∀ᶠ ω in X.T.env, ∀ i, ∀ m ∈ g _ i,
      X.T.rep w ω i - k _ i m • X.T.rep z ω i ∈ (A.stage _).W (d _ i - mark x m) := by
  obtain ⟨c,hc,t,ht,h⟩ := focus ok hu hv hd hg hp hz
  obtain ⟨r,hr,eq⟩ := hm.out hc.good (fun _ j ↦ k _ j.i j.m)
    (hk.mono fun _ hk j ↦ hk _ _ j.mem) ht
  obtain ⟨w,hw,e⟩ := h r hr
  refine ⟨w,hw,?_⟩
  filter_upwards [eq,e] with ω eq e i m hm
  simpa only [eq, sub_self, sub_zero] using e ⟨i,m,hm⟩ (k _ i m)

theorem two_masks (hm : u.Mult v L) : u.Masks v L := by
  intro I d hd x y hxy k hk z hz
  let g : Mesh I P := fun n i ↦ (k n i).hor
  obtain ⟨c,hc,t,ht,h⟩ := focus (g := g) ok hu hv hd
    (hk.mono fun _ hk i ↦ (hk i).1)
    (hk.mono fun _ hk i ↦ (hk i).2.2.1) hz
  let f : Mesh (Expand g) P := fun n j ↦ (k n j.i).ver
  have hp : X.s.Cheap y c f := by
    filter_upwards [hc.shuffle.links,hk] with n l hk j
    rw [(l j).width y hxy.symm]
    exact (hk _).2.2.2.1
  obtain ⟨r,hr,eq⟩ := one_mask ok hu hv hm hc.good
    (hk.mono fun _ hk _ ↦ (hk _).2.1) hp
    (fun n j ↦ (k n j.i).coeff j.m)
    (hk.mono fun _ hk j ↦ (hk _).2.2.2.2 _ j.mem) ht
  obtain ⟨w,hw,e⟩ := h r hr
  refine ⟨w,hw,?_⟩
  filter_upwards [X.pull hd.high, X.pull hc.good.high, X.pull hc.le, eq, e]
    with ω hd hc le eq e i a ha b hb
  let j : Expand g _ := ⟨i,a,ha⟩
  exact Submodule.mem_sup.mpr ⟨_, e j ((k _ i).coeff a b),
    _, (ok.stage _).cut_up (hc j).1 (hd i).1 (le j) (eq j b hb), sub_add_cancel ..⟩

end Gauge

end OAI.NumberTheory.Langlands.BlochKato.TP.Grid
