module

public import OAI.NumberTheory.Langlands.BLine.Box.Trunk

/-!
# Retreating from some vertices

Through a point in the trunk, box inside the old box but also
in a given open U containing the trunk. Vertices are present old vertices
(those in U) or in the trunk arbitrarily close to missing old vertices.
Use a separated box, as in the chambers.
-/

public noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Reel.Relative

open BLine Set Filter Topology

variable {K : Type} [NontriviallyNormedField K] [IsUltrametricDist K]
  {b : Box K} {U S : Set (BLine K)} {x : BLine K}

private def Clean (b : Box K) (x : BLine K) (U S : Set (BLine K)) (c : Box K) :=
  x ∈ c.set ∧ c.set ⊆ b.set ∧ ∀ y ∈ c.bd, y ∈ U → y ∈ S

private lemma trim {c d : Box K} (h : Clean b x U S c) {T}
    (hx : x ∈ T) (g : ∀ y ∈ frontier T, y ∈ U → y ∈ S)
    (e : d.set = c.set ∩ T) : Clean b x U S d := by
  refine ⟨e.symm ▸ ⟨h.1, hx⟩, e ▸ inter_subset_left.trans h.2.1, ?_⟩
  intro y hy
  have f : y ∈ frontier (c.set ∩ T) := by rw [← e, d.frontier_set]; exact hy
  rcases frontier_inter_subset _ _ f with a|a
  · exact h.2.2 y (show y ∈ (c.bd : Set _) from c.frontier_set ▸ a.1)
  · exact g y a.2

private def Cuts (b : Box K) (x : BLine K) (U S : Set (BLine K)) (y : BLine K) :=
  ∃ c, Clean b x U S c ∧ y ∉ c.set

variable {y : BLine K}

private lemma cut_open (h : Clean b x U S b) (d : Disk K)
    (g : d.g ∈ S) (hx : x ∉ d.opened) (hy : y ∈ d.opened) : Cuts b x U S y := by
  obtain ⟨c, e⟩ := b.exists_inter_opened_compl d ⟨x, h.1, hx⟩
  refine ⟨c, trim h hx ?_ e, by rw [e]; exact fun f => f.2 hy⟩
  rw [frontier_compl, d.frontier_opened]
  simpa using fun _ : d.g ∈ U => g

private lemma cut_closed (h : Clean b x U S b) (d : Disk K)
    (g : d.g ∈ S) (hx : x ∈ d.closed) (hy : y ∉ d.closed) : Cuts b x U S y := by
  obtain ⟨c, e⟩ := b.exists_inter d.box ⟨x, h.1, by simpa⟩
  rw [Disk.box_set] at e
  refine ⟨c, trim h hx ?_ e, by rw [e]; exact fun f => hy f.2⟩
  rw [d.frontier_closed]
  simpa using fun _ : d.g ∈ U => g

/-- Outside point on a residual branch at a present vertex. -/
private lemma cut_present (h : Clean b x U S b) (d : Disk K) (g : d.g ∈ S)
    (hx : x d.c ≠ d.r) (hy : y d.c = d.r) (diff : y ≠ d.g) : Cuts b x U S y := by
  have low : y.rad < d.r :=
    lt_of_not_ge (fun p => diff (eq_gauss p hy.le))
  obtain ⟨a, p⟩ := exists_eval_lt low
  let e := { d with c := a }
  have dist : dist a d.c = d.r := by
    rw [dist_of_lt (p.trans_eq hy.symm), hy]
  have eq : e.g = d.g := gauss_congr dist.le
  exact cut_open h e (eq ▸ g) (fun f => hx <|
    (eval_of_lt_dist ((show x a < d.r from f).trans_eq dist.symm)).trans dist) p

private def Plentiful (b : Box K) (S : Set (BLine K)) (v : BLine K) :=
  ∀ᶠ t in 𝓝 v, t ∈ b.trunk → t ∈ S

variable [IsAlgClosed K]

private lemma cut_hole (h : Clean b x U S b) (sep : b.Sep) (hx : x ∈ b.trunk)
    {d} (hd : d ∈ b.holes) (hy : y d.c = d.r)
    (p : Plentiful b S d.g) : Cuts b x U S y := by
  obtain ⟨_, hi⟩ := sep.inside d hd
  have ev : ∀ᶠ r in 𝓝 d.r, gauss d.c r ∈ b.trunk → gauss d.c r ∈ S :=
    (continuous_gauss _).continuousAt.eventually p
  obtain ⟨l, u, ⟨lo, up⟩, good⟩ := mem_nhds_iff_exists_Ioo_subset.mp ev
  obtain ⟨e, c, r, t⟩ := Disk.exists_between d.c d.pos.le
    (lt_min (lt_min up hi) (hx.2 d hd))
  rw [lt_min_iff, lt_min_iff] at t
  have trunk : e.g ∈ b.trunk := by
    constructor
    · rw [Disk.g_apply, c]
      exact max_lt (sep.inside d hd).1 t.1.2
    intro d' h'
    rw [Disk.g_apply, c]
    by_cases he : d' = d
    · subst d'; exact r.trans_le (le_max_right ..)
    rw [dist_comm]
    exact (sep.apart _ h' _ hd he).trans_le (le_max_left ..)
  refine cut_open h e ?_ ?_ ?_
  · unfold Disk.g at *
    rw [c] at trunk ⊢
    exact good ⟨lo.trans r, t.1.1⟩ trunk
  · show ¬ x e.c < e.r
    rw [c]; exact t.2.not_gt
  · show y e.c < e.r
    rw [c, hy]; exact r

private lemma cut_outer (h : Clean b x U S b) (sep : b.Sep) (hx : x ∈ b.trunk)
    (hy : y b.outer.c = b.outer.r) (p : Plentiful b S b.outer.g) : Cuts b x U S y := by
  let d := b.outer
  have ev : ∀ᶠ r in 𝓝 d.r, gauss d.c r ∈ b.trunk → gauss d.c r ∈ S :=
    (continuous_gauss _).continuousAt.eventually p
  have ev' : ∀ᶠ r in 𝓝 d.r, ∀ e ∈ b.holes, e.r < r :=
    (eventually_all_finset _).mpr (fun _ he => lt_mem_nhds (sep.inside _ he).2)
  obtain ⟨l, u, ⟨lo, up⟩, good⟩ := mem_nhds_iff_exists_Ioo_subset.mp (ev.and ev')
  have xx : 0 ≤ x d.c := le_trans x.rad_nonneg (rad_le ..)
  obtain ⟨e, c, r, t⟩ := Disk.exists_between d.c (xx.trans (le_max_left ..))
    (max_lt hx.1 lo)
  rw [max_lt_iff] at r
  obtain ⟨s, holes⟩ := good ⟨r.2, t.trans up⟩
  have trunk : e.g ∈ b.trunk := by
    constructor
    · show e.g d.c < d.r
      rw [← c, e.g_c]
      exact t
    · intro k hk
      rw [e.g_apply]
      exact (holes k hk).trans_le (le_max_right ..)
  refine cut_closed h e ?_ ?_ ?_
  · unfold Disk.g at trunk ⊢
    rw [c] at trunk ⊢
    exact s trunk
  · show x e.c ≤ e.r
    rw [c]; exact r.1.le
  · show ¬ y e.c ≤ e.r
    rw [c]
    exact not_le.mpr (t.trans_eq hy.symm)

theorem retreat (sep : b.Sep) (hx : x ∈ b.trunk)
    (op : IsOpen U) (through : b.trunk ⊆ U)
    (present : ∀ v ∈ b.bd, v ∈ U → v ∈ S)
    (missing : ∀ v ∈ b.bd, v ∉ U → ∀ᶠ t in 𝓝 v, t ∈ b.trunk → t ∈ S) :
    ∃ c : Box K, x ∈ c.set ∧ c.set ⊆ b.set ∧ c.set ⊆ U ∧ ∀ y ∈ c.bd, y ∈ S := by
  let I := {c : Box K // Clean b x U S c}
  have h : Clean b x U S b := ⟨b.trunk_subset hx, subset_rfl, present⟩
  have : Nonempty I := ⟨b, h⟩
  suffices ∃ i : I, b.set \ U ⊆ i.val.setᶜ by
    obtain ⟨⟨c, hc⟩, sub⟩ := this
    have u : c.set ⊆ U := fun _ f => by_contradiction fun n =>
      sub ⟨hc.2.1 f, n⟩ f
    exact ⟨c, hc.1, hc.2.1, u, fun y m => hc.2.2 y m (u (c.bd_subset m))⟩
  refine (b.isCompact.diff op).elim_directed_cover
    (fun i : I => i.val.setᶜ) (fun i => i.val.isCompact.isClosed.isOpen_compl) ?_ ?_
  · rintro t ⟨⟨out, in'⟩, n⟩
    suffices Cuts b x U S t from
      let ⟨c, hc, i⟩ := this
      mem_iUnion.mpr ⟨⟨c, hc⟩, i⟩
    rcases out.eq_or_lt with e|lt
    · have v := b.mem_bd.mpr (.inl rfl)
      by_cases f : b.outer.g ∈ U
      · exact cut_present h _ (present _ v f) hx.1.ne e (ne_of_mem_of_not_mem f n).symm
      exact cut_outer h sep hx e (missing _ v f)
    have nt : ¬ ∀ d ∈ b.holes, d.r < t d.c := fun hh => n (through ⟨lt, hh⟩)
    push Not at nt
    obtain ⟨d, m, k⟩ := nt
    have e := k.antisymm (in' _ m)
    have v := b.mem_bd.mpr (.inr ⟨d, m, rfl⟩)
    by_cases f : d.g ∈ U
    · exact cut_present h _ (present _ v f) (hx.2 _ m).ne' e (ne_of_mem_of_not_mem f n).symm
    exact cut_hole h sep hx m e (missing _ v f)
  · rintro ⟨c, hc⟩ ⟨d, hd⟩
    obtain ⟨e, m⟩ := c.exists_inter d ⟨x, hc.1, hd.1⟩
    refine ⟨⟨e, trim hc hd.1 ?_ m⟩,
      compl_subset_compl.mpr (m ▸ inter_subset_left),
      compl_subset_compl.mpr (m ▸ inter_subset_right)⟩
    rw [d.frontier_set]
    exact hd.2.2

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Reel.Relative
