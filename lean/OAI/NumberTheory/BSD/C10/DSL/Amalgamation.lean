module
public import OAI.NumberTheory.BSD.C10.DSL.Compare
import OAI.NumberTheory.BSD.C10.DSL.Floor
import OAI.NumberTheory.BSD.C09.Quaternion.Schur
import OAI.NumberTheory.BSD.C09.Quaternion.Sums

noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.BSD.C10.Compare

open scoped Quaternion Matrix
open Function QHerm

section Raise

variable {A B : Idx} {P : QHerm B}
variable {i : A ↪ B} {Y : QHerm A} {Q : Matrix B A ℍ}

theorem update (hP : P.PD)
    (hY : (qpush i)ᴴ * Q = Y.m)
    (h : (Y - P⁻¹.submatrix i).PD)
    {R : Matrix B A ℍ} (hR : R = P.m * Q - qpush i) :
    ∃ D : QHerm A, D.m = Rᴴ * Q ∧ D.PD ∧
      (P - D⁻¹.cong R).PD ∧
      (P - D⁻¹.cong R)⁻¹.submatrix i = Y := by
  let D := P.cong Qᴴ - Y
  have hd : D.m = Rᴴ * Q := by
    simp [D, cong_m, hR, Matrix.sub_mul, hY]
  have hr : Q - P⁻¹.m * R = P⁻¹.m * qpush i := by
    rw [hR, Matrix.mul_sub, ← Matrix.mul_assoc, hP.inv_mul, Matrix.one_mul,
      sub_sub_cancel]
  have hy : Qᴴ * qpush i = Y.m := by
    simpa using congrArg Matrix.conjTranspose hY
  have schur : D - P⁻¹.cong Rᴴ = Y - P⁻¹.submatrix i := by
    apply QHerm.ext
    rw [sub_m, hd, cong_m, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc,
      ← Matrix.mul_sub, hr, hR, Matrix.conjTranspose_sub, Matrix.conjTranspose_mul, herm,
      Matrix.sub_mul, Matrix.mul_assoc, ← Matrix.mul_assoc P.m, hP.mul_inv,
      Matrix.one_mul, hy, sub_m, submatrix_m, submatrix_eq_qpush, Matrix.mul_assoc]
  obtain ⟨hD,hS⟩ := block_pd_iff_right.mp (block_pd_iff_left.mpr ⟨hP, schur.symm ▸ h⟩)
  refine ⟨D,hd,hD,hS,?_⟩
  have eq : (P - D⁻¹.cong R).m * Q = qpush i := by
    rw [sub_m, cong_m, Matrix.sub_mul, Matrix.mul_assoc, ← hd, Matrix.mul_assoc, hD.inv_mul,
      Matrix.mul_one, hR, sub_sub_cancel]
  apply QHerm.ext
  rw [submatrix_m, submatrix_eq_qpush, Matrix.mul_assoc]
  conv_lhs => rhs; rw [← eq, ← Matrix.mul_assoc, hS.inv_mul, Matrix.one_mul]
  exact hY

theorem factor (hY : 0 ≤ Y) : ∃ S : Matrix A A ℍ, Y.m = S * Sᴴ := by
  obtain ⟨v,h⟩ := exists_sum_rankOne hY
  refine ⟨Matrix.of fun i j => v j i (), ?_⟩
  rw [h,sum_m]
  ext : 1
  simp [Matrix.sum_apply, Matrix.mul_apply]

abbrev dec (P : QHerm B) (s : AuxList B) := P - s.D⁻¹.cong s.R

theorem raise (hP : P.PD)
    (hY : (qpush i)ᴴ * Q = Y.m)
    (h : (Y - P⁻¹.submatrix i).PD)
    {R : Matrix B A ℍ} (hR : R = P.m * Q - qpush i) :
    ∃ s : AuxList B,
      (∀ L : Matrix A B ℍ, L * R = 0 → L * s.R = 0) ∧
      ∀ P' : QHerm B, P'.PD → (Y - P'⁻¹.submatrix i).PD → P'.m * Q = P.m * Q →
        (dec P' s).PD ∧ (dec P' s)⁻¹.submatrix i = Y := by
  obtain ⟨D,hd,hD,_⟩ := update hP hY h hR
  obtain ⟨S,hS⟩ := factor hD.inv.nonneg
  refine ⟨.ofMatrix B A (R * S) 1 (fun _ => zero_lt_one), ?_, ?_⟩
  · intro L hL
    rw [AuxList.ofMatrix_R, ← Matrix.mul_assoc, hL, Matrix.zero_mul]
  · intro P' hP' h' eq
    obtain ⟨D',hd',_,h''⟩ := update hP' hY h' (show R = _ from eq.symm ▸ hR)
    obtain rfl : D = D' := QHerm.ext (hd.trans hd'.symm)
    unfold dec
    have he : (1 : QHerm A)⁻¹.cong (R * S) = D⁻¹.cong R := by
      apply QHerm.ext
      rw [cong_m, cong_m, hS]
      simp [inv_m, Matrix.mul_assoc]
    rw [AuxList.ofMatrix_R, AuxList.ofMatrix_D, diagonal_one, he]
    exact h''

end Raise

variable {p q : PConfig} {B : Idx}

section Push

theorem push_R (c : Cfg) (j : c.A ↪ B) : (c.push B j).R = qpush j * c.R := by
  have h : (c.push B j).R * qpush (@id c.aux.ix) = qpush j * c.R :=
    (c.pushHom B j).R_mul_qpush
  rwa [qpush_id, Matrix.mul_one] at h

theorem precision_iff (c : Cfg) :
    c.precision.PD ↔ (c.D - (1 : QHerm c.A)⁻¹.cong c.Rᴴ).PD := by
  refine (and_iff_right c.D_pd).symm.trans ?_
  rw [Config.precision, ← block_pd_iff_right, block_pd_iff_left,
    and_iff_right pd_one]

@[instance_reducible] def push (p : PConfig) (j : p.A ↪ B) : PConfig where
  cfg := p.cfg.push B j
  pure := p.pure
  good := by
    have he : (1 : QHerm B)⁻¹.cong (qpush j * p.cfg.R)ᴴ = (1 : QHerm p.A)⁻¹.cong p.cfg.Rᴴ := by
      apply QHerm.ext
      simp [cong_m, inv_m, Matrix.mul_assoc]
      rw [← Matrix.mul_assoc (qpush j)ᴴ, qpushH_mul_qpush j.injective, Matrix.one_mul]
    rw [precision_iff, push_R, he]
    exact (precision_iff p.cfg).mp p.good

@[implicit_reducible] def emb (p : PConfig) (j : p.A ↪ B) : p.Emb (push p j) :=
  ⟨_, p.cfg.pushHom_separated B j⟩

end Push

section Install

variable (p : PConfig) (i : p.A ↪ B) (s : AuxList B)

abbrev after : QHerm B :=
  dec (push p i).cfg.precision s

@[instance_reducible] def plus (h : (after p i s).PD) : Realization p where
  q := ⟨(push p i).cfg.addAux s.aux s.emb, p.pure,
    by rw [Config.precision_addAux (push p i).cfg s]; exact h⟩
  hom := (emb p i).hom.trans ((push p i).cfg.addAuxFace s.aux s.emb).toHom

theorem plus_floor (h : (after p i s).PD) :
    (plus p i s h).q.floor = (after p i s)⁻¹ :=
  congrArg Inv.inv ((push p i).cfg.precision_addAux s)

theorem plus_cov (h : (after p i s).PD) :
    (plus p i s h).cov = (after p i s)⁻¹.submatrix i :=
  congrArg (fun Z => Z.submatrix i) (plus_floor p i s h)

theorem plus_split (h : (after p i s).PD)
    (L : Matrix p.A B ℍ) (hi : L * qpush i = 1) (hk : L * s.R = 0) :
    (plus p i s h).hom.Split := by
  let f := (push p i).cfg.addAuxFace s.aux s.emb
  have hs : Partition (plus p i s h).hom.aux.emb f.rest.aux.emb :=
    f.auxPartition
  refine (Config.Hom.split_iff_partition _ hs).mpr ⟨L, hi, ?_⟩
  have he : (plus p i s h).q.cfg.R * qpush f.rest.aux.emb = qpush (@id B) * f.auxList.R :=
    f.R_mul_qpush_rest
  rw [he]
  have hR : f.auxList.R = s.R := (push p i).cfg.addAuxFace_R s
  rw [hR, qpush_id, Matrix.one_mul, hk]

theorem reaches_plus (h : (after p i s).PD)
    (v : p.View q) (j : q.A ↪ B) (hj : v.anc.trans j = i)
    (h' : (after q j s).PD)
    (hc : (after q j s)⁻¹.submatrix i = (plus p i s h).cov) :
    Reaches (ofView v) (plus p i s h) := by
  subst i
  let u := plus q j s h'
  refine ⟨⟨u.q,v.hom.trans u.hom⟩, ⟨u.hom,rfl⟩, ?_, ?_⟩
  · let f := v.hom.trans (emb q j).hom
    refine ⟨f.extras.toHom.addAux s.aux s.emb, ?_⟩
    exact congrArg ((emb p _).hom.trans) (f.extras.toHom.addAux_sq s.aux s.emb).comm
  · exact (congrArg (fun Z => Z.submatrix (v.anc.trans j)) (plus_floor q j s h')).trans hc

end Install

section Model

variable (p) (Y : QHerm p.A)

theorem push_precision_off {i j : p.A ↪ B} (s : Partition i j) :
    (qpush j)ᴴ * (push p i).cfg.precision.m = (qpush j)ᴴ := by
  have he : (push p i).cfg.R = qpush i * p.cfg.R := push_R p.cfg i
  rw [Config.precision, sub_m, one_m, cong_m, Matrix.mul_sub, Matrix.mul_one,
    he, ← Matrix.mul_assoc, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
    s.symm.qpush_orth, Matrix.zero_mul, Matrix.zero_mul, Matrix.zero_mul, sub_zero]

theorem make_model (i j : p.A ↪ B) (s : Partition i j) (h : p.OK Y) :
    Nonempty (p.Model Y) := by
  let Q : Matrix B p.A ℍ := qpush i * Y.m + qpush j
  let R : Matrix B p.A ℍ := (push p i).cfg.precision.m * Q - qpush i
  have hY : (qpush i)ᴴ * Q = Y.m := by
    unfold Q
    rw [Matrix.mul_add, ← Matrix.mul_assoc,
      qpushH_mul_qpush i.injective, Matrix.one_mul, s.qpush_orth, add_zero]
  have hR : (qpush j)ᴴ * R = 1 := by
    unfold R Q
    rw [Matrix.mul_sub, ← Matrix.mul_assoc, push_precision_off p s,
      Matrix.mul_add, ← Matrix.mul_assoc, s.symm.qpush_orth, Matrix.zero_mul,
      qpushH_mul_qpush j.injective, zero_add, sub_zero]
  have h' : (Y - (push p i).floor.submatrix i).PD := by
    rw [show (push p i).floor.submatrix i = p.floor from (emb p i).floor_submatrix]
    exact h
  obtain ⟨u,hk,hu⟩ := raise (push p i).good hY h' (R := R) rfl
  obtain ⟨ha,hc⟩ := hu _ (push p i).good h' rfl
  refine ⟨⟨_, ⟨(plus p i u ha).hom, ?_⟩, (plus_cov p i u ha).trans hc⟩⟩
  apply plus_split p i u ha ((qpush i)ᴴ - (qpush i)ᴴ * R * (qpush j)ᴴ)
  · rw [Matrix.sub_mul, qpushH_mul_qpush i.injective, Matrix.mul_assoc,
      s.symm.qpush_orth, Matrix.mul_zero, sub_zero]
  · apply hk
    rw [Matrix.sub_mul, Matrix.mul_assoc, hR, Matrix.mul_one, sub_self]

public theorem model (h : p.OK Y) : Nonempty (p.Model Y) :=
  make_model p Y (B := p.A.sum p.A) _ _ Partition.inl_inr h

end Model

section Compatible

variable (i : p.A ↪ B) (L : Matrix p.A B ℍ)

def Compatible (v : p.View q) : Prop :=
  ∃ j : q.A ↪ B, v.anc.trans j = i ∧
    (L * qpush j) * q.cfg.R = p.cfg.R * (qpush v.hom.aux.emb)ᴴ

theorem precision_apply (v : p.View q) (j : q.A ↪ B) (hj : v.anc.trans j = i)
    (h : (L * qpush j) * q.cfg.R = p.cfg.R * (qpush v.hom.aux.emb)ᴴ) :
    (push q j).cfg.precision.m * Lᴴ =
      Lᴴ - qpush i * p.cfg.R * p.cfg.D⁻¹.m * p.cfg.Rᴴ := by
  have he : (push q j).cfg.R = qpush j * q.cfg.R := push_R q.cfg j
  have hd : (push q j).cfg.D⁻¹.m = q.cfg.D⁻¹.m := rfl
  rw [Config.precision, sub_m, one_m, cong_m, Matrix.sub_mul, Matrix.one_mul,
    hd, he, Matrix.mul_assoc, ← Matrix.conjTranspose_mul, ← Matrix.mul_assoc L, h,
    Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, ← Matrix.mul_assoc,
    Matrix.mul_assoc _ _ (qpush v.hom.aux.emb), v.hom.pack.inv_D_mul_qpush,
    ← Matrix.mul_assoc, Matrix.mul_assoc (qpush j), v.hom.R_mul_qpush,
    ← Matrix.mul_assoc, ← qpush_trans, hj]

/-- A common target at Y; reachable from every view compatible with
the chosen splitting whose covariance is strictly lower. -/
theorem common (hi : L * qpush i = 1) (Y : QHerm p.A) (hy : p.OK Y) :
    ∃ z : Realization p, z.cov = Y ∧
      ∀ {q} (v : p.View q), Compatible i L v → (Y - v.cov).PD → Reaches (ofView v) z := by
  have he : (push p i).cfg.precision.m * Lᴴ = _ :=
    precision_apply i L (.id p) i rfl (by
      rw [hi, Matrix.one_mul]
      change _ = p.cfg.R * (qpush (@id p.cfg.aux.ix))ᴴ
      rw [qpush_id, Matrix.conjTranspose_one, Matrix.mul_one])
  have hY : (qpush i)ᴴ * (Lᴴ * Y.m) = Y.m := by
    rw [← Matrix.mul_assoc, ← Matrix.conjTranspose_mul, hi,
      Matrix.conjTranspose_one, Matrix.one_mul]
  have h' : (Y - (push p i).floor.submatrix i).PD := by
    rw [show (push p i).floor.submatrix i = p.floor from (emb p i).floor_submatrix]
    exact hy
  obtain ⟨u,_,hu⟩ := raise (push p i).good hY h' rfl
  obtain ⟨ha,hc⟩ := hu _ (push p i).good h' rfl
  have hz : (plus p i u ha).cov = Y := (plus_cov p i u ha).trans hc
  refine ⟨_, hz, ?_⟩
  rintro q v ⟨j,hj,h⟩ hv
  have hy' : (Y - (push q j).floor.submatrix i).PD := by
    rw [← hj]
    change (Y - (v.trans (emb q j).view).cov).PD
    rw [PConfig.View.trans_cov, PConfig.Emb.view_cov]
    exact hv
  obtain ⟨ha',hc'⟩ := hu _ (push q j).good hy' (by
    rw [← Matrix.mul_assoc, precision_apply i L v j hj h, ← he, Matrix.mul_assoc])
  exact reaches_plus p i u ha v j hj ha' (hc'.trans hz.symm)

end Compatible

/-- Embed two spaces, identifying their displays and combining splittings. -/
theorem amalgamate {A B C : Idx} (v : A ↪ B) (w : A ↪ C)
    (M : Matrix A B ℍ) (N : Matrix A C ℍ) (h : M * qpush v = N * qpush w) :
    ∃ (D : Idx) (j : B ↪ D) (k : C ↪ D) (L : Matrix A D ℍ),
      v.trans j = w.trans k ∧ L * qpush j = M ∧ L * qpush k = N := by
  let j : B ↪ B.sum C := Embedding.inl
  let f : C → B.sum C := extend w (v.trans j) Sum.inr
  have he (a : A) : f (w a) = Sum.inl (v a) := w.injective.extend_apply _ _ a
  have ho {c} (hc : c ∉ Set.range w) : f c = Sum.inr c := extend_apply' _ _ _ hc
  have hinj : Injective f := by
    intro c d h
    by_cases hc : c ∈ Set.range w
    · obtain ⟨a,rfl⟩ := hc
      by_cases hd : d ∈ Set.range w
      · obtain ⟨b,rfl⟩ := hd
        rw [he, he] at h
        rw [v.injective (Sum.inl.inj h)]
      · rw [he, ho hd] at h
        cases h
    · by_cases hd : d ∈ Set.range w
      · obtain ⟨b,rfl⟩ := hd
        rw [ho hc, he] at h
        cases h
      · rw [ho hc, ho hd] at h
        exact Sum.inr.inj h
  refine ⟨_, j, ⟨f,hinj⟩, Matrix.fromCols M N, ?_, ?_, ?_⟩
  · exact DFunLike.ext _ _ (fun a => (he a).symm)
  · rw [mul_qpush]; rfl
  · rw [mul_qpush, mul_qpush] at h
    rw [mul_qpush]
    refine Matrix.ext fun i c => ?_
    change Matrix.fromCols M N i (f c) = N i c
    by_cases hc : c ∈ Set.range w
    · obtain ⟨a,rfl⟩ := hc
      rw [he]
      exact congrArg (fun T => T i a) h
    · rw [ho hc]; rfl

public theorem amal (p : PConfig) : Amal p := by
  intro q r v w Z hv hw
  obtain ⟨M,hM,hM'⟩ := v.split
  obtain ⟨N,hN,hN'⟩ := w.split
  obtain ⟨D,j,k,L,e,hj,hk⟩ := amalgamate v.anc w.anc M N (hM.trans hN.symm)
  have hi : L * qpush (v.anc.trans j) = 1 := by
    rw [qpush_trans, ← Matrix.mul_assoc, hj]
    exact hM
  have hz : p.OK Z := hv.mono (sub_le_sub_left v.floor_le_cov Z)
  obtain ⟨z,hc,h⟩ := common (v.anc.trans j) L hi Z hz
  refine ⟨z,hc, h _ ⟨j,rfl,?_⟩ hv, h _ ⟨k,e.symm,?_⟩ hw⟩
  · rw [hj]; exact hM'
  · rw [hk]; exact hN'

end OAI.NumberTheory.BSD.C10.Compare
