module
public import OAI.NumberTheory.BSD.RADCOM.C04.Wall.RayFlat

/-!
# One-ray proof: growth
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.WallRep.OneRay
open Sheet Sheet.Arr Sheet.Ob

variable {J : Type} {C : Sheet} {W : WallRep C J} {D : WallDom}
  {A G H : HMat ℕ} {p q : Wall J} {ℓ : C.LocLen} {v : QRow ℕ}
  {T : Tower} {P : HMat ℕ → Prop} {m : MarkMap T C} {x y : T.A}
  {a c t : ℝ}

theorem Pencil.ker_x_le (K : Pencil W D G H)
    (loc : W.IsLocal D ℓ) (hA : D.Valid A) (sz : K.Sized ℓ A) :
    ℓ (K.x (A+H)).ker ≤ ℓ.obj (W.X A) := by
  have := K.top hA
  have := K.bot hA
  have t := K.row_on hA
  let i := (W.X (A+G)).inr (W.X (A+H))
  have ti : i :ₒ W.X (A+H) ⟶ W.X (A+G) ⊞ W.X (A+H) := ⟨rfl,rfl⟩
  have m : i.Mono := mono_inr ..
  have l : ℓ.Local (K.x (A+H)).src.full := by rw [this.1]; exact loc (K.right hA)
  have e : K.row A ⊚ i = K.x (A+H) := copair_inr (by wt) (by wt) (by wt)
  rw [← sz, ← ℓ.map_eq m l.ker (by wt)]
  apply ℓ.mono (K.row_loc loc hA).ker
  rwₒ [← e, ker_comp, map_comap]
  exact inf_le_right

variable [ℓ.Strict]

theorem Pencil.sized_pos (K : Pencil W D G H)
    (dc : D.Closed) (loc : W.IsLocal D ℓ)
    (cv : K.Cover) (hA : D.Valid A)
    (hg : Along D v G) (hh : Along D v H)
    (g : W.Profile D ℓ A v a c) (ha : 0 < a) (hc : 0 < c) :
    K.Sized ℓ A :=
  (K.sized_iff loc hA (profile_euler dc hg hh g ha.le)).mpr
    (cv hA ((profile_pos g dc loc hA).mpr ⟨ha,hc⟩))

variable [Nontrivial J]

theorem wallMono (g : W.GrowsAt D ℓ A p.v)
    (dc : D.Closed) (loc : W.IsLocal D ℓ) (l : W.Laws D) (cv : W.Cover D)
    (hA : D.Valid A) (hp : D.Step p) :
    (W.d p A).Mono := by
  obtain ⟨a,c,-,g⟩ := g.profile
  have := l.on hA hp
  by_cases z : (W.X A).full = ⊥
  · exact le_bot_iff.mp ((show (W.d p A).ker ≤ (W.X A).full by wt).trans z.le)
  obtain ⟨ha,hc⟩ := (profile_pos g dc loc hA).mp z
  apply ℓ.eq_bot ((loc hA).of_le (by wt))
  -- Approach thickness a from below.
  by_contra! h
  obtain ⟨r,lo,hi⟩ := exists_rat_btwn
    (max_lt ha (sub_lt_self _ (div_pos h hc)))
  obtain ⟨hr,lo⟩ := max_lt_iff.mp lo
  obtain ⟨j,hj⟩ := exists_ne p.j
  let q : Wall J := ⟨p.v,j,r⟩
  have hq : D.Step q := ⟨hp.ray, dc.rat (.cast _), hr.le⟩
  have alt : p.Alt q := ⟨rfl,hj.symm⟩
  let K := Pencil.wall dc l hp hq
  have b := dc.back hA hq
  have g' : W.Profile D ℓ (A - q.wt) p.v (a-r) c := g.sub dc hq.scalar
  have pos := sub_pos.mpr hi
  have le := K.ker_x_le loc b
    (K.sized_pos dc loc (Pencil.wall_cover cv alt) b
      (along hp) (along_alt hq alt) g' pos hc)
  rw [sub_add_cancel, g'.len dc, max_eq_left pos.le, mul_comm] at le
  exact ((lt_div_iff₀ hc).mp (sub_lt_comm.mp lo)).not_ge le

theorem Pencil.row_raise (K : Pencil W D G H)
    (dc : D.Closed) (loc : W.IsLocal D ℓ) (l : W.Laws D) (cv : W.Cover D)
    (hA : D.Valid A) (hp : D.Step p)
    (hg : Along D p.v G) (hh : Along D p.v H)
    (g : W.GrowsAt D ℓ A p.v) :
    ℓ (K.row A).ker ≤ ℓ (K.row (A + p.wt)).ker := by
  let i := W.d p (A+G) ⊞ W.d p (A+H)
  have m : i.Mono := (wallMono (hg.grows dc g) dc loc l cv (K.left hA) hp).plus
    (wallMono (hh.grows dc g) dc loc l cv (K.right hA) hp)
  have b := dc.step hA hp
  have ti := (l.on (K.left hA) hp).plus (l.on (K.right hA) hp)
  rw [add_right_comm A G p.wt, add_right_comm A H p.wt] at ti
  have e : K.row (A+p.wt) ⊚ i = W.d p (A+G+H) ⊚ K.row A := by
    have := K.top hA
    have := K.bot hA
    have := K.top b
    have := K.bot b
    have x := l.on (K.left hA) hp
    have y := l.on (K.right hA) hp
    rw [add_right_comm] at x y
    unfold row i
    rwₒ [copair_plus, comp_copair, neg_comp, comp_neg,
         add_right_comm A p.wt G, add_right_comm A p.wt H,
         K.ywall (K.left hA) hp, K.xwall (K.right hA) hp, add_right_comm A H G]
  change i :ₒ _ ⟶ _ at ti
  have := K.row_on hA
  have := K.row_on b
  have := l.on (K.right (K.left hA)) hp
  rw [← ℓ.map_eq m (K.row_loc loc hA).ker (by wt)]
  apply ℓ.mono (K.row_loc loc b).ker
  rwₒ [map_le_iff_le_comap, ← ker_comp, e, ker_comp]
  exact ker_le_comap ..

theorem Pencil.sized_growth (K : Pencil W D G H)
    (dc : D.Closed) (loc : W.IsLocal D ℓ) (l : W.Laws D) (cv : W.Cover D)
    (ck : K.Cover) (hA : D.Valid A) (hv : D.Ray v)
    (hg : Along D v G) (hh : Along D v H)
    (g : W.GrowsAt D ℓ A v) :
    K.Sized ℓ A := by
  obtain ⟨a,c,hc,pr⟩ := g.profile
  rcases hc.eq_or_lt with rfl | hc
  · exact K.sized_constant dc loc ck hA hg hh
      (fun t ht => by rw [pr _ ht, pr.len dc, zero_mul, zero_mul])
  rcases lt_or_ge 0 a with ha | ha
  · exact K.sized_pos dc loc ck hA hg hh pr ha hc
  rw [Sized, pr.len dc, max_eq_right ha, mul_zero]
  refine le_antisymm ?_ (ℓ.nonneg (K.row_loc loc hA).ker)
  -- Shift to tiny positive span.
  by_contra! h
  obtain ⟨r,lo,hi⟩ := exists_rat_btwn
    (show -a < ℓ (K.row A).ker / c - a by linarith [div_pos h hc])
  let p : Wall J := ⟨v, Classical.arbitrary _, r⟩
  have hp : D.Step p := ⟨hv, dc.rat (.cast _), (neg_nonneg.mpr ha).trans lo.le⟩
  have le := K.row_raise dc loc l cv hA hp hg hh g
  have pr' : W.Profile D ℓ (A+p.wt) v (a+r) c := pr.add dc hp.scalar
  have pos : 0 < a + r := by linarith
  rw [K.sized_pos dc loc ck (dc.step hA hp) hg hh pr' pos hc,
    pr'.len dc, max_eq_left pos.le] at le
  exact ((lt_div_iff₀' hc).mp (lt_sub_iff_add_lt'.mp hi)).not_ge le

theorem pullback (cv : W.Cover D)
    (dc : D.Closed) (loc : W.IsLocal D ℓ) (l : W.Laws D)
    (shape : W.GrowsAt D ℓ A p.v ∨ W.ConstantAt D ℓ A p.v)
    (hA : D.Valid A) (hp : D.Step p) (hq : D.Step q) (ha : p.Alt q) :
    IsPullback (W.d p A) (W.d q A) (W.d q (A + p.wt)) (W.d p (A + q.wt)) := by
  rcases shape with g|g
  · let K := Pencil.wall dc l hp hq
    exact (K.pb_iff loc hA).mpr
      ⟨(wallMono g dc loc l cv hA hp).pair_left _,
       K.sized_growth dc loc l cv (Pencil.wall_cover cv ha) hA hp.ray
         (along hp) (along_alt hq ha) g⟩
  · exact wall_constant dc loc l cv g hA hp hq ha

theorem split (prof : W.Profile D ℓ A p.v (p.t + q.t) c)
    (dc : D.Closed) (loc : W.IsLocal D ℓ) (l : W.Laws D) (cv : W.Cover D)
    (hA : D.Valid A) (hp : D.Step p) (hq : D.Step q) (ha : p.Alt q) :
    ((W.into p A).copair (W.into q A)).Iso := by
  let B := A - (p.wt + q.wt)
  have hB : D.Valid B := by
    unfold B; rw [← sub_sub]; exact dc.back (dc.back hA hp) hq
  have pr : W.Profile D ℓ B p.v 0 c := by
    simpa [B, Wall.wt, add_smul, ha.1] using
      prof.sub dc (dc.add hp.scalar hq.scalar)
  let K := Pencil.wall dc l hq hp
  have s := K.sized_growth dc loc l cv (Pencil.wall_cover cv ha.symm) hB hp.ray
    (along_alt hq ha) (along hp) (pr.growsAt dc loc hB hp.ray)
  have e := profile_euler dc (along_alt hq ha) (along hp) pr le_rfl
  have cov := (K.sized_iff loc hB e).mp s
  rw [into, into, show A - p.wt = B + q.wt by unfold B; abel,
    show A - q.wt = B + p.wt by unfold B; abel]
  let f := (K.y (B+q.wt)).copair (K.x (B+p.wt))
  have := K.top hB
  have := K.bot hB
  have t := (K.top hB).copair (K.bot hB)
  have epi : f.Epi := by
    unfold f; rwₒ [Epi, t.2, im_copair]
    exact cov
  refine ⟨ℓ.mono_of_le (f := f) (K.row_loc loc hB) ?_, epi⟩
  rw [ℓ.arr_of_epi epi]
  unfold f
  rw [t.1, t.2, ℓ.obj_plus (loc (K.left hB)) (loc (K.right hB)),
    ← e, pr.len dc]
  simp

end OAI.NumberTheory.BSD.RADCOM.WallRep.OneRay
