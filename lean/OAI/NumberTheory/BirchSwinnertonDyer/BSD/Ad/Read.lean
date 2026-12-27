module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.World.Sky
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Listen
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Flag


@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad

open CAT H.Row Info Block _root_.Filter Filter Topology

theorem Ambient.shuffle_listen (a : Ambient)
    {X A : Type} [Finite X] [Nonempty X] (f : X → A)
    {b l u : ℝ} (hl : b ≤ l) (hu : l ≤ u)
    (r : ∀ i, Equiv.Perm (Pos (a.lam i))) :
    shuffle a.lam X r ◂ₛ (a.listen f b l u ⊗ₛ a.listen f b l u) =
      a.listen f b l u ⊗ₛ a.listen f b l u := by
  let e := join a.lam X X
  rw [← Core.perm_symm_perm e (a.listen f b l u ⊗ₛ _), ← a.listen_prod hl hu]
  apply (Core.isometry_perm e).injective
  rw [Core.perm_perm_symm, ← Core.perm_trans, ← Core.perm_trans]
  apply a.perm_listen hl hu
  intro i x y h
  have key p : f (weft _ _ i (e.symm i x) p) = f (weft _ _ i (e.symm i y) p) := by
    obtain ⟨⟨b,j⟩,rfl⟩ := (r i).symm.surjective p
    rw [← weft_shuffle, ← weft_shuffle]
    cases b
    · exact congrArg Prod.fst (congrFun h j)
    · exact congrArg Prod.snd (congrFun h j)
  exact funext fun j => Prod.ext (key (false,j)) (key (true,j))

namespace World
variable (S : World) {X Y A B : Type}
  [Finite X] [Nonempty X] [Finite Y] [Nonempty Y]

/-- Reading block state at site m of the stabilizing sequence. -/
def scan (f : X → A) (l u : ℝ) (m : ℕ) : Core S.e (S.fullReg X) :=
  S.a.listen f (S.k * -(m : ℝ)) (S.k * l) (S.k * u)

private theorem k_mono {l u : ℝ} (h : l ≤ u) : (S.k : ℝ) * l ≤ S.k * u :=
  mul_le_mul_of_nonneg_left h S.k_pos.le

private theorem scan_iid (f : X → A) {l u : ℝ} (h : l ≤ u) :
    (S.bare (S.scan f l u)).IID := by
  intro k
  rw [ten_bare,perm_bare]
  apply bare_congr
  filter_upwards [S.eventually_above l] with m hm
  exact S.a.shuffle_listen f hm (S.k_mono h) _

private theorem scan_exists (f : X → A) (l u : ℝ) :
    ∃ x : S.Sky X, l ≤ u → x.space = S.bare (S.scan f l u) := by
  by_cases h : l ≤ u
  · let c := S.a.codec f
    let z := ((S.pole c.hot u).merge
      ((S.rated_fullReg X).hot c) ((S.rated_fullReg X).cold c) (S.pole c.cold l)).spin c.key.symm
    have hz : z.val = S.bare (S.scan f l u) := by
      unfold z
      rw [Neb.val_spin,Neb.val_merge,val_pole,val_pole,mast_eq,mast_eq,ten_bare,perm_bare]
      rfl
    refine ⟨.mk z ?_ ?_, fun _ => hz⟩
    · rw [Neb.spin_par,Neb.merge_par]
      exact ⟨Axis.mem ..,Axis.mem ..⟩
    · rw [hz]
      exact scan_iid _ _ h
  · exact ⟨S.beacon X l, fun k => (h k).elim⟩


opaque blockKit : { f :
      (S : World) → {X A : Type} → [Finite X] → [Nonempty X] → (X → A) → ℝ → ℝ → S.Sky X //
    ∀ (S : World) {X A : Type} [Finite X] [Nonempty X] (g : X → A) (l u : ℝ),
      l ≤ u → (f S g l u).space = S.bare (S.scan g l u) } :=
  ⟨fun S _ _ _ _ f l u => (S.scan_exists f l u).choose,
   fun S _ _ _ _ f l u => (S.scan_exists f l u).choose_spec⟩

def blockRead (f : X → A) (l u : ℝ) : S.Sky X :=
  blockKit.val S f l u

theorem space_blockRead (f : X → A) {l u : ℝ} (h : l ≤ u) :
    (S.blockRead f l u).space = S.bare (S.scan f l u) :=
  blockKit.property S f l u h

theorem space_beacon (t : ℝ) :
    (S.beacon X t).space = S.bare (fun m => S.foot (S.fullReg X) m t) :=
  S.mast_eq _ _

variable {l u : ℝ}


theorem Sky.dist_space_bare {S : World} {x y : S.Sky X}
    {f g} (hx : x.space = S.bare f) (hy : y.space = S.bare g) :
    Tendsto (fun m => S.μ * dist (f m) (g m)) deep (𝓝 (dist x y)) := by
  have t := S.edist_bare f g
  rw [← hx, ← hy, isometry_space.edist_eq] at t
  simpa only [Function.comp_def, ← dist_edist, ENNReal.toReal_ofReal (mul_nonneg S.μ_pos.le dist_nonneg)] using
    (ENNReal.tendsto_toReal (edist_ne_top _ _)).comp t

private theorem scale {d r : ℝ} (h : d^2 = (S.k : ℝ)^2 * r/2) :
    (S.μ * d)^2 = r := by
  rw [mul_pow,h, μ,div_pow,Real.sq_sqrt (by norm_num)]
  have := S.k_pos
  field_simp

theorem dist_blockRead (f : X → A) {s t : ℝ} (h : l ≤ u) (k : s ≤ t) :
    dist (S.blockRead f l u) (S.blockRead f s t) ^ 2 =
      shannon f * (u-t)^2 + (bits X - shannon f) * (l-s)^2 := by
  refine tendsto_nhds_unique_of_eventuallyEq
    ((Sky.dist_space_bare (S.space_blockRead _ h) (S.space_blockRead _ k)).pow 2)
    tendsto_const_nhds ?_
  filter_upwards [S.eventually_above l,S.eventually_above u,
    S.eventually_above s,S.eventually_above t] with m hl hu hs ht
  apply scale
  rw [scan,scan,S.a.dist_listen f hl hu hs ht]
  ring

theorem dist_blockRead_determines {f : X → A} {g : X → B} (h : l ≤ u) (d : Determines f g) :
    dist (S.blockRead f l u) (S.blockRead g l u) ^ 2 =
      (shannon f - shannon g) * (u-l)^2 := by
  refine tendsto_nhds_unique_of_eventuallyEq
    ((Sky.dist_space_bare (S.space_blockRead _ h) (S.space_blockRead _ h)).pow 2)
    tendsto_const_nhds ?_
  filter_upwards [S.eventually_above l] with m hl
  apply scale
  rw [scan,scan,S.a.dist_listen_determines hl (S.k_mono h) d]
  ring

theorem blockRead_same (f : X → A) (t : ℝ) : S.blockRead f t t = S.beacon X t := by
  apply Sky.ext
  rw [S.space_blockRead _ le_rfl,space_beacon]
  apply bare_congr
  exact Eventually.of_forall fun _ => S.a.listen_same ..

theorem blockRead_id (h : l ≤ u) : S.blockRead (@id X) l u = S.beacon X u := by
  apply Sky.ext
  rw [S.space_blockRead _ h,space_beacon]
  apply bare_congr
  exact (S.eventually_above l).mono fun _ hm => S.a.listen_id hm (S.k_mono h)

theorem blockRead_const (a : A) (h : l ≤ u) :
    S.blockRead (fun _ : X => a) l u = S.beacon X l := by
  apply Sky.ext
  rw [S.space_blockRead _ h,space_beacon]
  apply bare_congr
  exact (S.eventually_above l).mono fun _ hm => S.a.listen_const hm (S.k_mono h) _

theorem blockRead_pre (f : X → A) (e : Y ≃ X) (h : l ≤ u) :
    S.blockRead (fun a => f (e a)) l u = e.symm ◂ₛ S.blockRead f l u := by
  apply Sky.ext
  rw [Sky.space_perm, S.space_blockRead _ h, S.space_blockRead _ h, perm_bare,← letters_symm]
  apply bare_congr
  exact (S.eventually_above l).mono fun _ hm => S.a.listen_pre hm (S.k_mono h) _ _

theorem blockRead_prod (f : X → A) (g : Y → B) (h : l ≤ u) :
    S.blockRead (Prod.map f g) l u = S.blockRead f l u ⊗ₛ S.blockRead g l u := by
  apply Sky.ext
  rw [Sky.space_ten, S.space_blockRead _ h, S.space_blockRead _ h, S.space_blockRead _ h,
    ten_bare, perm_bare]
  apply bare_congr
  exact (S.eventually_above l).mono fun _ hm => S.a.listen_prod hm (S.k_mono h) _ _

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.World
