module

public import OAI.NumberTheory.EllipticRank.Housing.DeclareACT

@[expose] public section
noncomputable section
open scoped Classical
set_option backward.isDefEq.respectTransparency false

namespace OAI.NumberTheory.EllipticRank.Housing

namespace Pack
open OAI.NumberTheory.EllipticRank Wind Apex ACT

variable {e : Env} {S : Stock e.d} (M : Pack e S) {U : Type} [Finite U] (h : U → ℝ)

theorem edge_iff (x y z d d') :
    (M.prob h).edge (x,d) y (z,d') ↔ d = d' ∧ M.out.edge x y z := by
  change (_ ∧ M.out.table _ _ _ ≠ _) ↔ _
  rw [Piece.table_ne]

private theorem group_aux {α β : Type} (f : α → Set β) {X : Set α} {a : α}
    (ha : a ∈ X) (hf : ∀ b ∈ X, f b ⊆ f a) : f a = ⋃ b ∈ X, f b :=
  Set.Subset.antisymm (Set.subset_biUnion_of_mem ha) (Set.iUnion₂_subset hf)

variable {k : M.K} {u : (M.A k).T}

theorem gx_eq {i j x} (d : U) (ha : x ∈ (M.A k).X i j) :
    (M.grp h).gx (x,d) = M.gx h k i j d := by
  refine group_aux (fun x => Canon.x (M.prob h) (x,d)) ha ?_
  rintro b hb ⟨y,z,d'⟩ he
  obtain ⟨hd,he⟩ := (M.edge_iff h ..).mp he
  exact (M.edge_iff h ..).mpr ⟨hd, k, (M.valid k).interchange_x i j hb ha
    ((M.out_iff_x ((M.valid k).inside_x i j hb)).mp he)⟩

theorem gy_eq {r i y} (ha : y ∈ (M.A k).Y r i u) :
    (M.grp h).gy y = M.gy h k r i u := by
  refine group_aux (fun y => Canon.y (M.prob h) y) ha ?_
  rintro b hb ⟨⟨x,d⟩,z,d'⟩ he
  obtain ⟨hd,he⟩ := (M.edge_iff h ..).mp he
  exact (M.edge_iff h ..).mpr ⟨hd, k, (M.valid k).interchange_y r i u hb ha
    ((M.out_iff_y ((M.valid k).inside_y r i u hb)).mp he)⟩

theorem gz_eq {r j z} (d : U) (ha : z ∈ (M.A k).Z r j) :
    (M.grp h).gz (z,d) = M.gz h k r j d := by
  refine group_aux (fun z => Canon.z (M.prob h) (z,d)) ha ?_
  rintro b hb ⟨⟨x,d'⟩,y⟩ he
  obtain ⟨hd,he⟩ := (M.edge_iff h ..).mp he
  exact (M.edge_iff h ..).mpr ⟨hd, k, (M.valid k).interchange_z r j hb ha
    ((M.out_iff_z ((M.valid k).inside_z r j hb)).mp he)⟩

abbrev J (k : M.K) (u : (M.A k).T) (U : Type) := (M.A k).Pairs u × U

variable (v : e.Valid) {j : M.J k u U} {p : Momentum e.d}
include v

theorem wide_x (hp : p ∈ (M.block h k u).bx j) :
    Frame.Wide e p ((M.A k).rx j.1.val) ((M.A k).tagH (h j.2)) := by
  have hn := hp none
  dsimp [block,Panel.C,Panel.width,actSpec] at hn
  exact {
    ball i := hp (some (.inl i))
    tags i := hp (some (.inr i))
    height := by housing v [hn]
    vert := by housing v [hn]
  }

theorem wide_z (hp : p ∈ (M.block h k u).bz (actSpec e) j) :
    Frame.Wide e p ((M.A k).rz j.1.val) ((M.A k).tagH (h j.2) + (M.A k).shift) := by
  have hn := hp none
  simp only [Block.wz,none_mem,↓reduceIte] at hn
  dsimp [block,Panel.C,Panel.D,Panel.width,actSpec] at hn
  refine {
    ball i := ?_
    tags i := ?_
    height := ?_
    vert := by housing v [hn]
  }
  · simpa only [Block.wz,tag_mem,↓reduceIte] using! hp (some (.inr i))
  · simpa only [Block.wz,ball_not_mem,↓reduceIte,block,Pi.add_apply,Panel.C,Panel.D,Panel.width,
      Panel.rz,j.1.prop,mul_left_comm] using! hp (some (.inl i))
  · rw [← sub_add_cancel (p none - 1) e.delta,sub_sub]
    housing v [hn]

theorem thin (hp : p ∈ (M.block h k u).by' (actSpec e)) :
    Frame.Thin e p ((M.A k).ry u) (M.A k).shift := by
  have hn := hp none
  simp only [Block.wy,none_mem,↓reduceIte] at hn
  dsimp [block,Panel.D,Panel.width,actSpec] at hn
  have ht (i) : |p (some (.inr i)) - (M.A k).shift i| ≤ e.eps * e.s ^ 50 := by
    have hi := hp (some (.inr i))
    simp only [Block.wy,tag_mem,↓reduceIte] at hi
    dsimp [block,Panel.D,Panel.width,actSpec] at hi
    housing v [hi]
  refine {
    ball i := ?_
    tags i := (ht i).trans (by housing v)
    height := by housing v [hn]
    vert := by housing v [hn]
    strict := ht
  }
  simpa only [Block.wy,ball_not_mem,↓reduceIte,block,Panel.D,Panel.width,
    Panel.ry,mul_left_comm] using! hp (some (.inl i))

/-- ACT single-block checks. For `rows` the radii have ratio t and
there are 7 special axes, giving required factor `(1+t)^8` with tolerance. -/
theorem block_valid (hf : Fits e S) (hh : ∀ d, |h d| ≤ 1)
    {N : ℝ} (hN : 1 ≤ N) (hcap : Nat.card U * N ≤ e.repeatCap)
    (k : M.K) (u : (M.A k).T) :
    (M.block h k u).Valid (actSpec e) N := by
  have ha := M.valid k
  refine {
    match_edge := ?_
    t_pos := ha.t_pos v
    t_le := ha.t_hi.trans (by dsimp [actSpec]; housing v)
    w_pos := ?_
    C_none := fun _ => rfl
    D_none := rfl
    w_none := rfl
    Rx_pos := Frame.radius_pos v (ha.z_pos v)
    Ry_pos := Frame.radius_pos v (mul_pos (ha.t_pos v) (ha.z_pos v))
    radius_x := ?_
    radius_y := ?_
    χ_y := fun _ hp => Panel.thin_chi _ v (M.thin h v hp) ha.shift_step
    vert_y := fun _ hp => (M.thin h v hp).height.trans (by dsimp [actSpec]; housing v)
    cover_x := ?_
    cover_y := ?_
    cover_z := ?_
    cols := ?_
    rows := ?_
    fx_cont := fun _ j => (ha.fx_cont j.1.val).comp continuous_ballast
    fy_cont := fun _ _ => (ha.fy_cont u).comp continuous_ballast
    fz_cont := fun _ j => (ha.fz_cont j.1.val).comp continuous_ballast
    score_eq := ?_
  }
  · intro i r j
    obtain ⟨x,hx⟩ := ha.x_nonempty v i j.1.val
    obtain ⟨y,hy⟩ := ha.y_nonempty v r i u
    obtain ⟨z,hz⟩ := ha.z_nonempty v r j.1.val
    dsimp only [block]
    rw [← M.gx_eq h _ hx, ← M.gy_eq h hy, ← M.gz_eq h _ hz]
    exact (Canon.valid _ _ _ _).mp ((M.edge_iff h ..).mpr
      ⟨rfl,k,ha.match_edge i r _ hx (by rw [j.1.prop]; exact hy) hz⟩)
  · rintro (_|i)
    · exact (valid_spec v).h_pos
    rcases i with i | i
    · exact mul_pos (by housing v) (ha.w_pos v i)
    · exact mul_pos (by housing v) v.eps_pos
  · intro j p hp
    exact (M.wide_x h v hp).radius_le v (ha.gx v _) (ha.tagH_bdd v (hh j.2))
  · intro p hp
    exact (M.thin h v hp).radius_le v (ha.gy v _) (ha.shift_coarse v)
  · intro i j p hp
    obtain ⟨x,hx,hp⟩ := ha.wide_x v hf (hh j.2) (M.wide_x h v hp) i
    exact ⟨(x,j.2), M.gx_eq h _ hx, hp⟩
  · intro r i p hp
    obtain ⟨y,hy,hp⟩ := ha.thin v hf (M.thin h v hp) r i
    exact ⟨y, M.gy_eq h hy, hp⟩
  · intro r j p hp
    obtain ⟨z,hz,hp⟩ := ha.wide_z v hf (hh j.2) (M.wide_z h v hp) r
    exact ⟨(z,j.2), M.gz_eq h _ hz, hp⟩
  · dsimp [actSpec, block]
    rw [Nat.card_prod, Nat.cast_mul]
    housing v [ha.cols u,hN,hcap] unfold [Env.repeatCap]
  · intro _
    rw [axes_card]
    dsimp [actSpec, block]
    rw [show Frame.radius e ((M.A k).t * (M.A k).z) / Frame.radius e (M.A k).z = (M.A k).t by
      apply (div_eq_iff (Frame.radius_pos v (ha.z_pos v)).ne').mpr
      unfold Frame.radius
      ring]
    rw [pow_succ' (M.A k).t,mul_div_cancel_right₀ _ (pow_ne_zero _ (ha.t_pos v).ne'),
      mul_assoc (_ * (_ : ℝ)),←pow_succ]
    exact ha.rows
  · intro i r j p _ q _ _
    have he := ha.score_eq j.1.val (ballast p) (ballast q)
    rw [j.1.prop] at he
    exact he

end Pack
end OAI.NumberTheory.EllipticRank.Housing
