module
public import OAI.NumberTheory.BSD.C10.Pair.Site
public import OAI.NumberTheory.BSD.C10.Pair.Seed
public import OAI.NumberTheory.BSD.C10.DSL.Residual
public import OAI.NumberTheory.BSD.C10.DSL.Floor
import OAI.NumberTheory.BSD.C09.Quaternion.Schur
import OAI.NumberTheory.BSD.C10.DSL.Omission
import OAI.NumberTheory.BSD.C10.DSL.SpectatorTwo

@[expose] public noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.BSD.C10.Pair
open QHerm ShaFiniteness Stage Obj Transport HeckeWeil.AR Function
open scoped Quaternion Matrix

/-- Sites as displayed configuration in a realization. -/
structure Show (I : Idx) where
  q : PConfig
  j : (site.pow I).View q

variable {I : Idx}

def orderSites (I : Idx) : (pack I).Hom (site.pow I).cfg.toPack where
  aux := ⟨(Equiv.prodPUnit _).symm.toEmbedding, fun _ => rfl⟩
  ord := Listd.fromNil _

theorem orderSites_bij (I : Idx) : (orderSites I).Bij :=
  ⟨fun x => ⟨x.1, rfl⟩, fun x => Empty.elim x.2⟩

private theorem site_R (I : Idx) :
    (site.pow I).cfg.R * qpush (orderSites I).aux.emb = qpush (high I) := by
  ext i j : 1
  rw [mul_qpush, Matrix.submatrix_apply, id_eq, qpush_apply]
  split
  next h =>
    subst i
    exact (site.pow I).cfg.R_in _ (0 : Fin 1)
  next h =>
    exact (site.pow I).cfg.R_out (by rintro ⟨_,rfl⟩; exact h rfl)

namespace Show
variable (s : Show I)

@[implicit_reducible] def mark : (pack I).Hom s.q.cfg.toPack :=
  (orderSites I).trans s.j.hom.pack

@[implicit_reducible] def old := s.q.ofHom (s.q.cfg.removeFace s.mark).toHom

@[implicit_reducible] def perm : Face s.old.cfg s.q.cfg (pack I) :=
  s.q.cfg.removeFace s.mark

def left : I ↪ s.q.A :=
  ⟨s.j.anc ∘ low I, s.j.anc.injective.comp (fun _ _ h => congrArg Prod.fst h)⟩

def right : I ↪ s.q.A :=
  ⟨s.j.anc ∘ high I, s.j.anc.injective.comp (fun _ _ h => congrArg Prod.fst h)⟩

theorem R : s.perm.auxList.R = qpush s.right := by
  have h : s.q.cfg.R * qpush ((orderSites I).aux.emb.trans s.j.hom.aux.emb) =
      qpush id * s.perm.auxList.R := s.perm.R_mul_qpush_rest
  rw [qpush_trans, ← Matrix.mul_assoc, s.j.hom.R_mul_qpush, Matrix.mul_assoc,
    site_R, ← qpush_comp, qpush_id, Matrix.one_mul] at h
  exact h.symm

theorem D : s.perm.auxList.D = (2:ℝ) • 1 := diagonal_const _

theorem cong (Y : QHerm s.q.A) : Y.cong (s.perm.auxList.Rᴴ) = Y.submatrix s.right := by
  apply QHerm.ext
  rw [s.R, cong_m, Matrix.conjTranspose_conjTranspose, submatrix_m, submatrix_eq_qpush]

theorem old_floor : s.old.floor = minus s.q.floor s.right := by
  rw [← s.perm.down_floor]
  change s.perm.auxList.down s.q.floor = _
  rw [AuxList.down_eq, s.D, s.cong, s.R, mul_qpush]
  rfl

variable {S : QHerm I}

theorem shape (hv : s.j.cov = cov S) : ShapeAt s.q.floor s.left s.right S :=
  shapeAt_cov s.j.anc hv

theorem res (hv : s.j.cov = cov S) (hS : S.PD) :
    s.perm.auxList.res s.old.floor = S⁻¹ := by
  rw [AuxList.res, s.D, s.cong, old_floor]
  exact (s.shape hv).residual hS

abbrev newBase : (base.pow I).View s.q :=
  (emb.pow I).view.trans s.j

theorem new_cov (hv : s.j.cov = cov S) : s.newBase.cov = static I := by
  rw [newBase, PConfig.View.trans_cov, hv]
  exact cov_base S

def oldBase : (base.pow I).cfg.Hom s.old.cfg where
  aux := @Listd.ofEmpty _ _ _ ⟨fun i => Empty.elim i.2⟩
  ord := @Listd.ofEmpty _ _ _ ⟨fun i => Empty.elim i.2⟩
  anc := s.newBase.anc
  auxEmb i := Empty.elim i.2
  ordEmb i := Empty.elim i.2

theorem old_base : s.oldBase.trans s.perm.toHom = s.newBase.hom := by
  ext i
  · exact Empty.elim i.2
  · exact Empty.elim i.2
  · rfl

end Show

abbrev Static (e : Engine) (I : Idx) (E : e.External) :=
  Formula e (base.pow I).cfg E

variable {e : Engine} {E : e.External}

def top (t : Static e I E) : Formula e (site.pow I).cfg E :=
  t.tr (emb.pow I).hom

def bot (t : Static e I E) (η : ℝ) : Formula e (site.pow I).cfg E :=
  top t ⊓ Formula.kernel e _ E η

theorem bot_le_top (t : Static e I E) (η : ℝ) : bot t η ≤ top t :=
  fun _ _ => inf_le_left

abbrev cost (e : Engine) (I : Idx) (η : ℝ) : Exit (pack I) :=
  Exit.perm e.a (pack I) η

theorem cost_aux {η : ℝ} (hη : η ∈ Set.Ioc 0 2) (i) : (cost e I η).aux i = η :=
  ite_eq_left hη

variable [e.Coherent]

theorem cost_vol {η : ℝ} (hη : η ∈ Set.Ioc 0 2) :
    (e.out (cost e I η)).lim.vol = (η ^ e.a) ^ Fintype.card I := by
  let : IsEmpty (pack I).Vert := ⟨fun v => Empty.elim v.1⟩
  have fits : (cost e I η).Fits e.a := Exit.perm_fits _ _ _
  rw [e.out_lim_vol fits, Exit.weight]
  simp only [cost_aux hη, Fintype.prod_empty, one_mul, Finset.prod_const,
    Finset.card_univ]
  rfl

variable [FormulaLaws]

namespace Show
variable (s : Show I) (t : Static e I E) (η : ℝ)

def T := ((top t).eval s.j.hom).lim

def K := ((bot t η).eval s.j.hom).lim

def oldT := (t.eval s.oldBase).lim

omit [e.Coherent] [FormulaLaws] in
theorem T_eq : s.T t = (t.eval s.newBase.hom).lim := by
  rw [T, top, Formula.eval_tr]; rfl

theorem K_eq :
    s.K t η = s.T t ⊓ e.pull s.perm (cost e I η) ⊥ := by
  have h : e.kernel s.j.hom η = (e.exit s.perm (cost e I η)).ker :=
    (e.kernelSel_relabel (orderSites_bij I) _ η).symm.trans (e.kernelSel_eq s.perm η)
  rw [K, bot, Formula.eval_inf, Formula.eval_kernel, h, Engine.pull_bot,
    Engine.exitRLim, Hom.ker_passR]
  rfl

theorem T_le : s.T t ≤ e.pull s.perm (cost e I η) (s.oldT t) := by
  rw [T_eq, ← s.old_base]
  exact t.eval_le_pull _ _ _

variable {A B : Cfg}

omit [e.Coherent] [FormulaLaws] in
private theorem barrier (f : Face A B (pack I)) (x : Exit (pack I))
    {U V : ((e.sec B).lim ⊗ₒ E.lim).Cut}
    {W : ((e.sec A).lim ⊗ₒ E.lim).Cut}
    (h₁ : U ≤ e.pull f x W)
    (h₂ : U ⊓ e.pull f x ⊥ ≤ V) :
    len U - len V ≤ len W * (e.out x).lim.vol := by
  calc
    _ ≤ gap U (e.pull f x ⊥) := by rw [gap_eq]; exact sub_le_sub_left (len_mono h₂) _
    _ ≤ gap (e.pull f x W) (e.pull f x ⊥) := gap_mono h₁ le_rfl
    _ ≤ _ := by
      simpa only [gap_eq, inf_bot_eq, Cut.len_bot, sub_zero] using e.gap_pull_le f x W ⊥

theorem mass_barrier :
    len (s.T t) - len (s.K t η) ≤ len (s.oldT t) * (e.out (cost e I η)).lim.vol :=
  barrier _ _ (s.T_le t η) (s.K_eq t η).ge

theorem K_zero (h : len (e.exit s.perm (cost e I η)).lim.ker = 0) :
    len (s.K t η) = 0 := by
  rw [K_eq]
  have h' : (⊥ : ((e.sec s.q.cfg).lim ⊗ₒ E.lim).Cut) = e.pull s.perm (cost e I η) ⊥ :=
    eq_of_len bot_le (by rw [e.len_pull_bot, h, zero_mul, Cut.len_bot])
  rw [← h', inf_bot_eq, Cut.len_bot]

variable {p : Pack palette} {f : Face A B (pack I)}
  {g : Face s.old.cfg A p} {g' : Face s.q.cfg B p} {x y : Exit p}

private theorem pressure_barrier (sq : s.perm.Square f g g') (hxy : x ≤ y)
    (hs : len (e.pull g' x (s.T t)) = len (e.pull g' y (s.T t)))
    {W : ((e.sec A).lim ⊗ₒ E.lim).Cut}
    (hw : e.pull g' x (s.T t) ≤ e.pull f (cost e I η) W) :
    len (e.pull g' x (s.K t η)) - len (e.pull g' y (s.K t η)) ≤
      len (W ⊓ e.pull g x ⊥) * (e.out (cost e I η)).lim.vol := by
  rw [K_eq, Engine.pull_inf, e.pull_inf g' y, ← e.pull_comm sq, ← e.pull_comm sq]
  apply barrier f
  · rw [Engine.pull_inf]
    exact inf_le_inf_right _ hw
  · exact le_inf ((inf_le_left.trans inf_le_left).trans_eq
      (eq_of_len (e.pull_le g' hxy _) hs.le).symm)
      (inf_le_right.trans (e.pull_mono _ _ bot_le))

theorem pressure_coarse (sq : s.perm.Square f g g') (hxy : x ≤ y)
    (hs : len (e.pull g' x (s.T t)) = len (e.pull g' y (s.T t)))
    (hzero : len (e.exit g x).lim.ker = 0) :
    len (e.pull g' x (s.K t η)) ≤ len (e.pull g' y (s.K t η)) := by
  have h := s.pressure_barrier t η sq hxy hs (W := ⊤) (by simp)
  rwa [top_inf_eq, Engine.len_pull_bot, hzero, zero_mul, zero_mul, sub_nonpos] at h

theorem pressure_fine (sq : s.perm.Square f g g') (hxy : x ≤ y)
    (hs : len (e.pull g' x (s.T t)) = len (e.pull g' y (s.T t)))
    (hx : len (e.pull g' x (s.T t)) = len (t.eval (s.newBase.hom.trans g'.toHom)).lim) :
    len (e.pull g' x (s.K t η)) - len (e.pull g' y (s.K t η)) ≤
      len ((t.eval (s.oldBase.trans g.toHom)).lim ⊓ e.pull g x ⊥) *
        (e.out (cost e I η)).lim.vol := by
  apply s.pressure_barrier t η sq hxy hs
  rw [s.T_eq] at hx ⊢
  rw [← eq_of_len (t.eval_le_pull _ _ _) hx.le, ← s.old_base,
    Config.Hom.trans_assoc, sq.comm, ← Config.Hom.trans_assoc]
  exact t.eval_le_pull _ _ _

end Show

end OAI.NumberTheory.BSD.C10.Pair
