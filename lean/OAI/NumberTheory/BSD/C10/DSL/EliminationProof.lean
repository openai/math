module
public import OAI.NumberTheory.BSD.C10.DSL.Elimination
import OAI.NumberTheory.BSD.C10.Stage.Floor
import OAI.NumberTheory.BSD.C09.Spread.Properties
import OAI.NumberTheory.BSD.C09.Spread.Test
import OAI.NumberTheory.BSD.C09.Quaternion.SchurInv
import OAI.NumberTheory.BSD.C09.Quaternion.SchurDet
import OAI.NumberTheory.BSD.C10.Sec.ExitJoin
import OAI.NumberTheory.BSD.Cat.Grid.CutFlat

noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.BSD.C10

namespace EliminationProof

open scoped Quaternion Matrix
open Function Sum QHerm C09 HeckeWeil.AR ShaFiniteness Stage

/-! ### Elimination identities -/

section

variable {η κ σ : Type} [Fintype η]

omit [Fintype η] in
theorem submatrix_sub_spike (D : QHerm κ) (b : σ) (r : ℝ)
    {f : η → κ} {g : σ → κ} (h : Injective (Sum.elim f g)) :
    (D - spike (g b) r).submatrix f = D.submatrix f := by
  classical
  ext : 2
  simp [spike_apply, (Sum.elim_injective.mp h).2.2]

theorem schur_sub_spike (D : QHerm κ) (b : σ) (r : ℝ)
    {f : η → κ} {g : σ → κ} (h : Injective (Sum.elim f g)) :
    (D - spike (g b) r).schur f g = D.schur f g - spike b r := by
  simpa only [spike_neg, ← sub_eq_add_neg] using schur_add_spike D b (-r) h

end

section

variable {ι κ η σ τ : Type}
variable [Fintype ι] [Fintype κ] [Fintype η] [Fintype σ] [Fintype τ]
variable (N : Numerics) [N.CenterBasic] (P : WGraph ι)
variable {D : QHerm (ι ⊕ κ)} {f : η → κ} {g : σ → κ} {j : τ → ι}

theorem mixed (h : Bijective (Sum.elim f g)) (hj : Bijective j)
    (hf : (D.submatrix (inr ∘ f)).PD) :
    N.mixedV P D =
      (D.submatrix (inr ∘ f)).det ^ N.a *
        N.mixedV (P.sub j) (D.schur (inr ∘ f) (Sum.map j g)) := by
  rw [N.mixedV_schur P h hf,
    ← N.mixedV_bijective P _ hj bijective_id, submatrix_schur, Sum.map_comp_map]
  rfl

theorem bound (h : Bijective (Sum.elim f g)) (hj : Bijective j)
    (hf : (D.submatrix (inr ∘ f)).PD) (b : σ) (r x : ℝ) :
    N.exitBound P D (g b) r x =
      (D.submatrix (inr ∘ f)).det ^ N.a *
        N.exitBound (P.sub j) (D.schur (inr ∘ f) (Sum.map j g)) b r x := by
  rw [N.exitBound_schur P h hf]
  conv_lhs => rw [← id_eq b, ← N.exitBound_bijective P _ hj bijective_id]
  rw [submatrix_schur, Sum.map_comp_map]
  rfl

end

variable (p : PConfig) {d d' : Cfg} {r r' : Pack palette}
variable (f : Face p.cfg d r)

theorem spread_pd : p.cfg.spread.PD :=
  block_pd_iff_right.mpr ⟨p.cfg.D_pd, p.good⟩

theorem inv_spread : p.cfg.spread⁻¹.submatrix inl = p.floor := by
  rw [inv_retained (spread_pd p) bij_rl, Config.spread, schur_block_inr]
  rfl

abbrev jaux : r.aux.ix → d.Spd := inr ∘ f.rest.aux.emb
abbrev old : p.cfg.Spd → d.Axis := inr ∘ f.spd
abbrev rest : r.Row → d.Axis := Sum.map f.rest.vert (jaux p f)

theorem partition : Partition f.spd (f.rest.aux.emb.trans Embedding.inr) where
  disjoint := by
    rintro (i|i) j
    · simp
    · simp [f.auxPartition.disjoint]
  cover := by
    rintro (i|i)
    · obtain ⟨i,rfl⟩ := f.surj i
      exact .inl ⟨inl i,rfl⟩
    · rcases f.auxPartition.cover i with ⟨i,rfl⟩ | ⟨i,rfl⟩
      · exact .inl ⟨inr i,rfl⟩
      · exact .inr ⟨i,rfl⟩

theorem spd_bij : Bijective (Sum.elim f.spd (jaux p f)) :=
  (partition p f).equiv.bijective

theorem vert_bij : Bijective f.rest.vert := by
  refine ⟨f.rest.vert.injective, fun v => (f.rest.range_vert v).mpr ?_⟩
  rcases f.ordPartition.cover v.1 with ⟨i,_⟩ | h
  · exact (p.pure.false i).elim
  · exact h

theorem pair_inj : Injective (Sum.elim (old p f) (rest p f)) := by
  obtain ⟨hf,hg,h⟩ := Sum.elim_injective.mp (spd_bij p f).1
  refine Sum.elim_injective.mpr
    ⟨inr_injective.comp hf, f.rest.vert.injective.sumMap hg, ?_⟩
  rintro i (j|j) <;> simp [old, rest]
  exact h _ _

theorem bg : d.bg.sub f.rest.vert = r.bg :=
  Edges.ext f.rest.bg_vert

theorem sub_old : d.mat.submatrix (old p f) = p.cfg.spread :=
  f.toHom.spread_submatrix

theorem old_pd : (d.mat.submatrix (inr ∘ f.spd)).PD := by
  change (d.mat.submatrix (old p f)).PD
  rw [sub_old]
  exact spread_pd p

theorem rest_apply (i) : rest p f i = d.viaRow (f.rest.row i) := by cases i <;> rfl

theorem sub_rest : d.mat.submatrix (rest p f) = diagonal r.diag := by
  ext : 2
  simp only [submatrix_m, Matrix.submatrix_apply, rest_apply, Config.mat_row]
  simp [Matrix.diagonal_apply]

theorem off_rest :
    d.mat.off (old p f) (rest p f) = qpush inl * f.queries := by
  refine Matrix.ext fun i j => ?_
  change d.mat (.inr (f.spd i)) (rest p f j) = _
  cases i with
  | inl i =>
    rw [qpush_mul_apply inl_injective, rest_apply, Config.Hom.spd_inl, Config.mat_anc_row]
    rfl
  | inr i =>
    rw [qpush_mul_apply_of_notMem (by simp)]
    cases j <;> simp [rest, f.auxPartition.disjoint]

theorem schur :
    d.mat.schur (old p f) (rest p f) = f.res p.floor := by
  rw [schur_eq, sub_old, sub_rest, ← off_conjTranspose, off_rest,
    Matrix.conjTranspose_mul, ← cong_cong, Face.res, ← inv_spread]
  congr 2
  ext : 1
  simp [cong_m, submatrix_eq_qpush]

variable (e : Engine) [e.Good] [e.N.CenterBasic]

theorem sec_perm : (e.sec p.cfg).lim.vol = p.cfg.spread.det ^ e.a := by
  rw [e.sec_vol]
  have : IsEmpty p.cfg.Vert := ⟨fun v => p.pure.false v.1⟩
  exact e.N.mixedV_allSpread (D := p.cfg.mat) _ (spread_pd p)

theorem sec_pos : 0 < (e.sec p.cfg).lim.vol := by
  rw [sec_perm]; exact pow_pos (spread_pd p).det_pos _

theorem sec_elim :
    (e.sec d).lim.vol =
      (e.sec p.cfg).lim.vol * e.N.mixedV r.bg (f.res p.floor) := by
  rw [sec_perm, ← schur, ← sub_old p f, ← bg p f, e.sec_vol]
  exact mixed _ _ (spd_bij p f) (vert_bij p f) (old_pd p f)

theorem spike_elim (v : r.Row) (t : ℝ) :
    e.N.mixedV d.bg (d.mat - spike (rest p f v) t) =
      (e.sec p.cfg).lim.vol * e.N.mixedV r.bg (f.res p.floor - spike v t) := by
  have hs := submatrix_sub_spike d.mat v t (pair_inj p f)
  have hd : ((d.mat - spike (rest p f v) t).submatrix (old p f)).PD :=
    hs.symm ▸ old_pd p f
  rw [sec_perm, ← schur, ← schur_sub_spike _ _ _ (pair_inj p f),
    ← sub_old p f, ← hs, ← bg p f]
  exact mixed _ _ (spd_bij p f) (vert_bij p f) hd

theorem bound_elim (i : r.aux.ix) (t s : ℝ) :
    e.N.exitBound d.bg d.mat (jaux p f i) t s =
      (e.sec p.cfg).lim.vol * e.N.exitBound r.bg (f.res p.floor) i t s := by
  rw [sec_perm, ← schur, ← sub_old p f, ← bg p f]
  exact bound _ _ (spd_bij p f) (vert_bij p f) (old_pd p f) i t s

theorem ker_ord_elim
    (g : Face d' d r') (i : r'.Hom r) (h : i.trans f.rest = g.rest)
    (x : Exit r') (v : r'.Vert) (hv : ∀ w, w = v) (ha : IsEmpty r'.aux.ix) :
    len (e.exit g x).lim.ker =
      (e.sec p.cfg).lim.vol * e.N.mixedV r.bg
        (f.res p.floor - spike (.inl (i.vert v)) ((x.ord v).len / (e.a : ℝ))) := by
  rw [e.ker_ord g x v hv ha, ← h, Pack.Hom.trans_vert, ← spike_elim]
  rfl

theorem ker_aux_elim
    (g : Face d' d r') (i : r'.Hom r) (h : i.trans f.rest = g.rest)
    (x : Exit r') (j : r'.aux.ix) (hj : ∀ k, k = j) (hv : IsEmpty r'.Vert) :
    ∃ s ∈ Set.Icc (0:ℝ) 1, len (e.exit g x).lim.ker ≤
      (e.sec p.cfg).lim.vol *
        e.N.exitBound r.bg (f.res p.floor) (i.aux.emb j) (x.aux j) s := by
  obtain ⟨s,hs,hk⟩ := e.ker_aux g x j hj hv
  refine ⟨s,hs,?_⟩
  rw [← bound_elim]
  rw [← h] at hk
  exact hk

/-! ### Critical exits -/

open Obj

section

variable {C : Stage} [C.Strict] {X Y : C.Obj} {g : X ⟶ₒ Y}

theorem bij_of_inj (h : Injective g) (hv : X.vol = Y.vol) : Bijective g :=
  ⟨h, Hom.range_eq_top.mp (eq_of_len_eq le_top ((Hom.len_map_of_injective h ⊤).trans hv))⟩

theorem inj_of_ker (h : len g.ker ≤ 0) : Injective g :=
  Hom.ker_eq_bot.mp (eq_of_len_eq bot_le
    (Cut.len_bot.trans (le_antisymm (Cut.len_nonneg _) h))).symm

end

/-- A singleton exit in the last step is monic as soon as shortening
by its length loses positive definiteness. -/
theorem inj_last
    (g : Face d' d r') (i : r'.Hom r) (h : i.trans f.rest = g.rest)
    (x : Exit r') [Unique r'.aux.ix] (hv : IsEmpty r'.Vert)
    (hn : ¬ (f.auxList.res p.floor - spike (i.aux.emb default) (x.aux default)).PD) :
    Injective (e.exit g x).lim := by
  rw [← f.res_aux] at hn
  obtain ⟨_,_,hk⟩ := ker_aux_elim p f e g i h x default (fun _ => Subsingleton.elim ..) hv
  rw [e.N.exitBound_eq_zero' _ _ (x.aux_pos _) hn, mul_zero] at hk
  exact inj_of_ker hk

theorem bij (hr : IsEmpty r.Vert) (h : (f.auxList.res p.floor).PD)
    (x : Exit r) (hi : Injective (e.exit f x).lim)
    (hw : x.weight e.a = (f.auxList.res p.floor).det ^ e.a) :
    Bijective (e.exit f x).lim := by
  apply bij_of_inj hi
  have hx : x.Fits e.a := fun v => isEmptyElim v
  rw [← f.res_aux] at h hw
  dsimp only [extproj]
  rw [TensorVol.vol_tens, e.out_lim_vol hx, hw, sec_elim p f,
    e.N.mixedV_allSpread _ h]

variable {r₁ r₂ : Pack palette}

omit [e.N.CenterBasic] in
theorem inj_join {g : Face p.cfg d' r₁} {k : Face d' d r₂} {i j}
    (s : g.Composite k f i j)
    {x : Exit r₁} {y : Exit r₂}
    (hx : Injective (e.exit g x).lim) (hy : Injective (e.exit k y).lim) :
    Injective (e.exit f (Exit.join s.partitioned x y)).lim := by
  obtain ⟨u,hu⟩ := e.out_split s.partitioned (Exit.join_res_left s.partitioned x y)
    (Exit.join_res_right s.partitioned x y)
  have h := congrArg (fun t => Transport.External.Hom.lim t) (hu s)
  dsimp only [extproj] at h
  have h' := (congrArg (fun g : _ ⟶ₒ _ => Injective g) h).mpr
    ((Iso.injective _).comp ((Hom.tens_injective (g := (e.out y).lim.id) hx injective_id).comp hy))
  exact fun _ _ w => h' (by simp [w])

omit [e.N.CenterBasic] in
theorem inj_mono {x y : Exit r} (h : y ≤ x)
    (hy : Injective (e.exit f y).lim) : Injective (e.exit f x).lim := by
  rw [← e.π_exit f h] at hy
  dsimp only [extproj] at hy
  exact fun _ _ w => hy (by simp [w])

section

variable {ι κ σ : Type} [Fintype ι] [Fintype κ] [Fintype σ]

omit [Fintype σ] in
theorem singleton_diag [DecidableEq σ] [Subsingleton σ] (D : QHerm σ) :
    D = diagonal D.diag := by
  ext i k : 2
  obtain rfl := Subsingleton.elim i k
  simp

theorem pivot {a : ι ↪ κ} {b : σ ↪ κ} [Unique σ]
    (s : Partition a b) {D : QHerm κ} (hd : D.PD) :
    ∃ t : ℝ, 0 < t ∧ (∀ i, t ≤ D.diag (b i)) ∧
      D.det = (D.submatrix a).det * t ∧ ¬ (D - spike (b default) t).PD := by
  classical
  have ha := hd.submatrix a.injective
  have hab : Bijective (Sum.elim a b) := s.equiv.bijective
  have ht := (hd.schur hab.1).diag_pos default
  refine ⟨_, ht, ?_, ?_, ?_⟩
  · intro i
    rw [Subsingleton.elim i default]
    exact diag_le (schur_le_submatrix ha.nonneg) default
  · have he : (D.schur a b).det = _ :=
      (congrArg det (singleton_diag _)).trans (det_diagonal _)
    rw [det_schur hab ha, he, Fintype.prod_unique, abs_of_pos ht]
  · intro hp
    have hh := (hp.schur hab.1).diag_pos default
    rw [schur_sub_spike _ _ _ hab.1, diag_sub, Pi.sub_apply] at hh
    have he : ∀ t : ℝ, (spike (default : σ) t).diag default = t := by
      intro t
      simp [QHerm.diag, spike_apply]
    simp only [he, sub_self, lt_self_iff_false] at hh

end

abbrev D := f.auxList.res p.floor

theorem diag_bound (i : r.aux.ix) : (D p f).diag i ≤ r.auxDiag i := by
  have h : D p f ≤ diagonal r.auxDiag :=
    sub_le_self _ (cong_nonneg p.floor_pd.nonneg _)
  exact (diag_le h i).trans_eq (congrFun (diag_diagonal _) i)

theorem sub_aux
    {g : Face p.cfg d' r₁} {k : Face d' d r₂} {i j}
    (s : g.Composite k f i j) :
    (D p f).submatrix i.aux.emb = D p g := by
  unfold D
  rw [← f.res_aux, ← g.res_aux, ← s.res_left]
  rfl

def Good : Prop :=
  ∃ x : Exit r,
    Injective (e.exit f x).lim ∧
    x.weight e.a = (D p f).det ^ e.a ∧
    x.aux ≤ (D p f).diag

omit [e.N.CenterBasic] in
theorem nil (hr : IsEmpty r.Vert) (hn : IsEmpty r.aux.ix) :
    Good p f e := by
  refine ⟨_, e.full_lim_inj f, ?_, fun i => isEmptyElim i⟩
  rw [singleton_diag (D p f), det_diagonal]
  simp [Exit.weight]

theorem succ
    {g : Face p.cfg d' r₁} {k : Face d' d r₂} {i j} [Unique r₂.aux.ix]
    (s : g.Composite k f i j)
    (hr : IsEmpty r.Vert) (hd : (D p f).PD) (ih : Good p g e) :
    Good p f e := by
  obtain ⟨x,hix,hwx,hlx⟩ := ih
  have : IsEmpty r₂.Vert := ⟨fun v => isEmptyElim (j.vert v)⟩
  obtain ⟨t,ht,hl,he,hn⟩ := pivot s.partitioned.aux hd
  let y : Exit r₂ := {
    ord := isEmptyElim
    aux := fun _ => t
    mem := fun a =>
      ⟨ht, ((hl a).trans (diag_bound p f _)).trans_eq (j.auxDiag_aux a)⟩ }
  have hiy := inj_last p f e k j s.right.symm y inferInstance hn
  have hwy : y.weight e.a = t ^ e.a := by
    simp [Exit.weight, y]
  refine ⟨_, inj_join p f e s hix hiy, ?_, ?_⟩
  · rw [Exit.join_weight, hwx, hwy, he, sub_aux p f s, mul_pow]
  · intro a
    rcases s.partitioned.aux.cover a with ⟨a,rfl⟩ | ⟨a,rfl⟩
    · rw [Exit.join_aux_left]
      rw [← sub_aux p f s] at hlx
      exact hlx a
    · rw [Exit.join_aux_right]
      exact hl a

theorem singleton (a : r.aux.ix) :
    ∃ q : Pack palette, Nonempty (Unique q.aux.ix) ∧ Nonempty (q.Hom r) := by
  refine ⟨.ofAux palette (.sing (r.aux.g a)),
    ⟨inferInstanceAs (Unique Unit)⟩, ⟨⟨?_, r.ord.fromNil⟩⟩⟩
  exact ⟨⟨fun _ => a, fun _ _ _ => rfl⟩, fun _ => rfl⟩

theorem good (hr : IsEmpty r.Vert) (hd : (D p f).PD) :
    Good p f e := by
  induction n : Fintype.card r.aux.ix using Nat.strong_induction_on generalizing r d with
  | h n ih =>
    cases isEmpty_or_nonempty r.aux.ix with
    | inl h => exact nil p f e hr h
    | inr h =>
      obtain ⟨q,⟨hq⟩,⟨j⟩⟩ := singleton (Classical.choice h)
      obtain ⟨_, g, k, s⟩ := f.decompose j.partitioned.symm
      apply succ p f e s hr hd
      apply ih _ _ g ⟨fun v => isEmptyElim (j.incl.vert v)⟩ _ rfl
      · have he := Fintype.card_congr s.partitioned.aux.equiv
        rw [Fintype.card_sum, Fintype.card_unique (α := q.aux.ix)] at he
        omega
      · rw [← sub_aux p f s]
        exact hd.submatrix j.incl.aux.emb.injective

theorem exists_bijective (hr : IsEmpty r.Vert) (hd : (D p f).PD) :
    ∃ x : Exit r, Bijective (e.exit f x).lim := by
  obtain ⟨x,hix,hwx,_⟩ := good p f e hr hd
  exact ⟨x,bij p f e hr hd x hix hwx⟩

theorem exit_critical (x : Exit r) (hr : IsEmpty r.Vert)
    (hx : D p f = diagonal x.aux) :
    Bijective (e.exit f x).lim := by
  have hd : (D p f).PD := by rw [hx]; exact pd_diagonal x.aux_pos
  obtain ⟨y,hiy,_,hly⟩ := good p f e hr hd
  rw [hx, diag_diagonal] at hly
  refine bij p f e hr hd x (inj_mono p f e ⟨isEmptyElim, hly⟩ hiy) ?_
  change x.weight _ = (D p f).det ^ _
  rw [hx, det_diagonal]
  simp [Exit.weight, abs_of_pos (x.aux_pos _), Finset.prod_pow]
  rfl

end EliminationProof

open EliminationProof in
public theorem eliminationLaws : EliminationLaws where
  sec_pos e _ _ p := sec_pos p e
  sec_perm e _ _ p := sec_perm p e
  sec_elim e _ _ p := fun f => sec_elim p f e
  ker_ord_elim e _ _ p := fun f => ker_ord_elim p f e
  ker_aux_elim e _ _ p := fun f => ker_aux_elim p f e
  exists_bijective e _ _ p := fun f => exists_bijective p f e
  exit_critical e _ _ p := fun f => exit_critical p f e

end OAI.NumberTheory.BSD.C10
