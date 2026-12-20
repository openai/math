module
public import OAI.NumberTheory.BSD.RADCOM.C05.Grid.Output
public import OAI.NumberTheory.BSD.RADCOM.C05.Grid.PadHom
public import OAI.NumberTheory.BSD.RADCOM.C05.Grid.Rigidity
public import OAI.NumberTheory.BSD.RADCOM.C05.Grid.Tail
public import OAI.NumberTheory.BSD.RADCOM.C05.Grid.SectionsHom

/-!
# One-point criterion for padding

A family of stable subgrids along padding levels.
If for each pair of levels there is one compatible split at points,
then all splits are compatible (use rigidity twice), and the submass
is independent of the level.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.C05.PadGrid

open Sheet
open scoped Classical

variable {T : Tower} {C : Sheet} [C.Tensor] {k : Kinds}

variable [C.Ab] [C.Rectangle] [C.Length] [C.Linear KB]

structure StableGrid (W : PadGrid T C) (s : Shape k) (p : Finset ℕ) (Y : PadGrid T C)
    (n : ℝ) (U : Finset ℕ → Face → HMat ℕ → C.Cut) : Prop extends W.Stable s false p Y U where
  level {a} : a ⊆ p → (W.grid a).StableGrid (s + k.coord a) false n (U a)

variable {W Y : PadGrid T C} {s : Shape k} {p a b : Finset ℕ}
  {F G : Face} {A B P : HMat ℕ} {m : ℝ}
  {U : Finset ℕ → Face → HMat ℕ → C.Cut}

omit [C.Ab] [C.Rectangle] in
theorem Good.soundSplit (g : W.Good s P p Y m)
    (d : s.Apart (k.coord p)) (y : Y.Tail k false p) :
    W.SoundSplit s false p Y where
  toSplit := g.toSplit
  apart := d
  typed ha := (g.good ha).typed
  tail := y.split
  tail_typed ha := (y.isGrid ha).typed

variable [HMat.RegionTheory] [T.BasicLaws] [C.Ranked]
  [C.Biexact] [C.ProductLength] [C.Compatible KB]

namespace Good

variable (g : W.Good s P p Y m)
  (d : s.Apart (k.coord p)) (y : Y.Tail k false p)
  (u : ∀ ⦃a⦄, a ⊆ p → ∃ n, (W.grid a).StableGrid (s + k.coord a) false n (U a))

include g d y u

section Move

variable (ha : a ⊆ p) (hb : b ⊆ p) (e : Disjoint a b)
  (hf : (s + k.coord a).Point F) (hg : (k.coord b).Point G)
  (va : (s + k.coord a).Valid false A) (vb : (k.coord b).Valid false B)
  (h : W.Match Y U a b F G A B)
include ha hb e hf hg va vb h

private theorem move_right {G' : Face} {B' : HMat ℕ}
    (hg' : (k.coord b).Node G') (vb' : (k.coord b).Valid false B') :
    W.Match Y U a b F G' A B' := by
  obtain ⟨_, l⟩ := u ha
  obtain ⟨_, r⟩ := u (Finset.union_subset ha hb)
  have z := (g.good (Finset.union_subset ha hb)).toIsGrid
  have t := y.isGrid hb
  have ab := d.padding ha hb e
  rw [k.coord_union e, ← add_assoc] at r z
  exact (g.left ha hb e hf va).toHom.map_eq_of_point
    (t.tensorLeft _) (z.freeze ab hf va) (t.stableGrid_tensorLeft (l.le hf.node va))
    (r.freeze ab hf va) hg vb h hg' vb'

omit y in
private theorem move_left {F' : Face} {A' : HMat ℕ}
    (hf' : (s + k.coord a).Node F') (va' : (s + k.coord a).Valid false A') :
    W.Match Y U a b F' G A' B := by
  obtain ⟨_, l⟩ := u ha
  obtain ⟨_, r⟩ := u (Finset.union_subset ha hb)
  have z := (g.good (Finset.union_subset ha hb)).toIsGrid
  have t := (g.good ha).toIsGrid
  have ab := (d.padding ha hb e).symm
  rw [k.coord_union e, ← add_assoc, add_comm _ (k.coord b)] at r z
  unfold Match at h ⊢
  rw [Finset.union_comm F, add_comm A] at h
  rw [Finset.union_comm F', add_comm A']
  exact (g.right ha hb e hg vb).toHom.map_eq_of_point
    (t.tensorRight _) (z.freeze ab hg vb) (l.tensorRight t.typed _)
    (r.freeze ab hg vb) hf va h hf' va'

end Move

private theorem stable
    (point : ∀ ⦃a b⦄, a ⊆ p → b ⊆ p → Disjoint a b → ∃ F G A B,
      (s + k.coord a).Point F ∧ (k.coord b).Point G ∧
      (s + k.coord a).Valid false A ∧ (k.coord b).Valid false B ∧
      W.Match Y U a b F G A B) :
    W.Stable s false p Y U where
  stable ha := (u ha).choose_spec.toStable
  match_eq j := by
    obtain ⟨_, _, _, _, hf, hg, va, vb, h⟩ := point j.ha j.hb j.disj
    rcases j.point with l | r
    · exact g.move_right d y u j.ha j.hb j.disj l hg j.hA vb
        (g.move_left d u j.ha j.hb j.disj hf hg va vb h j.hF j.hA) j.hG j.hB
    · exact g.move_left d u j.ha j.hb j.disj hf r va j.hB
        (g.move_right d y u j.ha j.hb j.disj hf hg va vb h j.hG j.hB) j.hF j.hA

/-- Matching criterion. -/
theorem stableGrid_of_match
    (point : ∀ ⦃a b⦄, a ⊆ p → b ⊆ p → Disjoint a b → ∃ F G A B,
      (s + k.coord a).Point F ∧ (k.coord b).Point G ∧
      (s + k.coord a).Valid false A ∧ (k.coord b).Valid false B ∧
      W.Match Y U a b F G A B) :
    ∃ n, W.StableGrid s p Y n U := by
  have v := g.stable d y u point
  have sub := (g.soundSplit d y).sub v
  have he := Finset.empty_subset p
  obtain ⟨n, ground⟩ := u he
  obtain ⟨F, hf, -⟩ := (s + k.coord ∅).exists_point
  have va := (s + k.coord ∅).valid_self false
  refine ⟨n, v, ?_⟩
  intro b hb
  obtain ⟨n', q⟩ := u (Finset.union_subset he hb)
  have qg := q.sub
  have e := Finset.disjoint_empty_left b
  rw [k.coord_union e, ← add_assoc] at qg
  have right := qg.freeze (d.padding he hb e) hf va
  have r := ((sub.left he hb e hf va).isGrid ((y.isGrid hb).tensorLeft _)
    right.typed).mass_unique right
  rw [mul_one, sub_grid, ground.sub.rk hf.node va] at r
  rw [mul_right_cancel₀ (hf.cap_pos _).ne' r]
  simpa only [Finset.empty_union] using q

end Good

end OAI.NumberTheory.BSD.RADCOM.C05.PadGrid

/-!
## Good grids under subobjects and quotients
-/

namespace OAI.NumberTheory.BSD.RADCOM.C05.Grid

open Sheet

variable {T : Tower} {C : Sheet} {k : Kinds}
variable [T.Laws] [C.Length] [C.Ab] [C.Linear KB] [C.Complete] [C.HonestMeets]
  [HMat.RegionTheory] [SectionsTheory]
variable {s : Shape k} {W V Z : Grid T C} {m n l : ℝ} {P : HMat ℕ}

namespace Good

private theorem share (g : W.Good s P m)
    (v : V.IsGrid s false n) (z : Z.IsGrid s false l) (e : m = n + l)
    (h : ∀ ⦃F A⦄, s.IsFace F → s.Valid false A → W.vol s F A ≤ V.vol s F A + Z.vol s F A) :
    V.Good s P n where
  toIsGrid := v
  full hf orth _ ha := by
    apply le_antisymm (v.vol_le hf ha)
    have a := h hf ha
    rw [g.full hf orth ha, e, add_mul] at a
    linarith [z.vol_le hf ha]
  cofinal hn c _ ha hp ε hε := by
    have hm : 0 < m := e ▸ add_pos_of_pos_of_nonneg hn z.mass_nonneg
    obtain ⟨B, hb, cap, eq, hr⟩ := g.cofinal hm c ha hp (ε * n / m) (by positivity)
    refine ⟨B, hb, cap, eq, ?_⟩
    rw [ratio, le_div_iff₀ (mul_pos hm cap), sub_mul, one_mul,
      ← mul_assoc, div_mul_cancel₀ _ hm.ne', e, add_mul] at hr
    rw [ratio, le_div_iff₀ (mul_pos hn cap)]
    linarith [h s.face_empty hb, z.vol_le s.face_empty hb]

end Good

variable {F Q : Face} {A : HMat ℕ} {U : Face → HMat ℕ → C.Cut}

namespace StableGrid

variable (u : W.StableGrid s false n U) (w : W.IsGrid s false m)
include u w

theorem vol_le_add (hf : s.IsFace F) (ha : s.Valid false A) :
    W.vol s F A ≤ (W.sub U).vol s F A + (W.quot U).vol s F A :=
  (u.incl w.typed).vol_le_add (u.proj w.typed) u.sub w (u.quot w)
    (fun _ _ _ _ => incl_mono ..) (fun _ _ _ _ => Ob.exact_incl_proj ..) hf ha

theorem map_im_res (hp : s.Large F Q A) (ha : s.Valid false A) :
    (W.incl U Q A).map (((W.sub U).sections s).res F Q A).im =
      ((W.sections s).res F Q A).im ⊓ U Q A := by
  rw [(u.incl w.typed).map_im_res (u.proj w.typed) u.sub w (u.quot w)
    (fun _ _ _ _ => incl_mono ..) (fun _ _ _ _ => Ob.exact_incl_proj ..) hp ha,
    incl, Ob.im_incl (u.le hp.point.node ha)]

end StableGrid

theorem Good.sub (g : W.Good s P m) (u : W.StableGrid s false n U) :
    (W.sub U).Good s P n :=
  g.share u.sub (u.quot g.toIsGrid) (by abel) (fun _ _ => u.vol_le_add g.toIsGrid)

theorem Good.quot (g : W.Good s P m) (u : W.StableGrid s false n U) :
    (W.quot U).Good s P (m-n) :=
  g.share (u.quot g.toIsGrid) u.sub (by abel)
    (fun _ _ hf ha => (u.vol_le_add g.toIsGrid hf ha).trans (add_comm ..).le)

end OAI.NumberTheory.BSD.RADCOM.C05.Grid

namespace OAI.NumberTheory.BSD.RADCOM.C05.PadGrid

open Grid

variable {T : Tower} {C : Sheet} {k : Kinds}
variable [T.Laws] [C.Length] [C.Ab] [C.Linear KB] [C.Complete] [C.HonestMeets]
  [HMat.RegionTheory] [SectionsTheory]
variable [C.Tensor] [C.Rectangle] [C.Biexact]
variable {s : Shape k} {p : Finset ℕ} {W Y : PadGrid T C} {m n : ℝ} {P : HMat ℕ}
  {U : Finset ℕ → Face → HMat ℕ → C.Cut}

variable (g : W.Good s P p Y m) (d : s.Apart (k.coord p)) (y : Y.Tail k false p)
  (u : W.StableGrid s p Y n U)
include g d y u

theorem Good.sub : (W.sub Y U).Good s P p Y n where
  toSplit := ((g.soundSplit d y).sub u.toStable).toSplit
  good ha := (g.good ha).sub (u.level ha)

theorem Good.quot : (W.quot Y U).Good s P p Y (m-n) where
  toSplit := ((g.soundSplit d y).quot u.toStable).toSplit
  good ha := (g.good ha).quot (u.level ha)

end OAI.NumberTheory.BSD.RADCOM.C05.PadGrid
