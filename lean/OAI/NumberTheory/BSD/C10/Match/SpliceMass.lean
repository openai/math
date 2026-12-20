module
public import OAI.NumberTheory.BSD.C10.Stage.RankTr
public import OAI.NumberTheory.BSD.C10.Match.Mass
public import OAI.NumberTheory.BSD.C10.Match.Prog
import OAI.NumberTheory.BSD.C09.Quaternion.SchurInv

/-!
# Split samples on powers

Given models at powers `I,J` with probes `Z,W` we get a split model at
`I.sum J` with block probe. This is used for separating tensors at
horizontal evaluations.
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.BSD.C10

namespace Block
variable {A B C : Cfg} (b : Block A B C)

theorem left_iso_symm :
    b.toHom.trans b.iso.symm.toHom = A.inl C := by
  rw [← b.inl_iso, Config.Hom.trans_assoc, Config.Iso.trans_symm_hom, Config.Hom.trans_id]

theorem right_iso_symm :
    b.rest.trans b.iso.symm.toHom = A.inr C := by
  rw [← b.inr_iso, Config.Hom.trans_assoc, Config.Iso.trans_symm_hom, Config.Hom.trans_id]
end Block

namespace PConfig.Model

variable {p q r : PConfig} {X : QHerm p.A} {Y : QHerm q.A}
    (b : Block p.cfg r.cfg q.cfg) {Z : QHerm r.A}
    (h : Z.submatrix b.iso.anc = X.block 0 Y) (m : p.Model X) (n : q.Model Y)

@[implicit_reducible]
def glue (b : Block p.cfg r.cfg q.cfg) {Z : QHerm r.A}
    (h : Z.submatrix b.iso.anc = X.block 0 Y) (m : p.Model X) (n : q.Model Y) :
    r.Model Z :=
  let f : r.View (p.sum q) := ⟨_, b.iso.symm.separated.split⟩
  let s := m.sum n
  ⟨_, f.trans s.view, by
    have : b.iso.anc ∘ f.anc = id := congrArg
      (fun g => (g.anc : r.A → r.A)) b.iso.symm_trans_hom
    rw [View.trans_cov, s.cov, ← h, QHerm.submatrix_submatrix, this, QHerm.submatrix_id]⟩

theorem glue_left :
    b.toHom.trans (glue b h m n).view.hom = m.view.hom.trans (m.q.cfg.inl n.q.cfg) := by
  change b.toHom.trans (b.iso.symm.toHom.trans _) = _
  rw [← Config.Hom.trans_assoc, b.left_iso_symm]
  rfl

theorem glue_right :
    b.rest.trans (glue b h m n).view.hom = n.view.hom.trans (m.q.cfg.inr n.q.cfg) := by
  change b.rest.trans (b.iso.symm.toHom.trans _) = _
  rw [← Config.Hom.trans_assoc, b.right_iso_symm]
  rfl

end PConfig.Model

namespace XStage

variable {Ω : Sample} (s : XStage .unit Ω) (I J : Idx)

abbrev halves :
    Block (s.pow I).cfg (s.pow (I.sum J)).cfg (s.pow J).cfg :=
  s.cfg.powBlock I J _ .inl_inr

theorem halves_anc_left (i : I) (u) :
    (s.halves I J).iso.anc (Sum.inl (i,u)) = (Sum.inl i,u) := rfl

theorem halves_anc_right (j : J) (u) :
    (s.halves I J).iso.anc (Sum.inr (j,u)) = (Sum.inr j,u) := rfl

theorem halves_B :
    (s.pow (I.sum J)).B.submatrix (s.halves I J).iso.anc id =
      Matrix.fromBlocks (s.pow I).B 0 0 (s.pow J).B := by
  apply Matrix.ext
  rintro (⟨i,u⟩|⟨i,u⟩) (j|j) <;>
    simp [halves_anc_left, halves_anc_right] <;> rw [pow_B_apply] <;> simp [pow_B_apply]

theorem halves_X (x : Ω.pow (I.sum J)) :
    ((s.pow (I.sum J)).X x).submatrix (s.halves I J).iso.anc =
      ((s.pow I).X (x ∘ Sum.inl)).block 0 ((s.pow J).X (x ∘ Sum.inr)) := by
  apply QHerm.ext
  apply Matrix.ext
  rintro (⟨i,u⟩|⟨i,u⟩) (⟨j,v⟩|⟨j,v⟩) <;>
    simp [halves_anc_left, halves_anc_right] <;> rw [pow_X_apply] <;> simp [pow_X_apply]

theorem halves_varX (Z : QHerm I) (W : QHerm J) (x : Ω.pow (I.sum J)) :
    ((s.pow (I.sum J)).varX (Z.block 0 W) x).submatrix (s.halves I J).iso.anc =
      ((s.pow I).varX Z (x ∘ Sum.inl)).block 0 ((s.pow J).varX W (x ∘ Sum.inr)) := by
  unfold varX
  rw [QHerm.submatrix_add, halves_X]
  change _ + (Z.block 0 W).cong ((s.pow (I.sum J)).B.submatrix (s.halves I J).iso.anc id) = _
  rw [halves_B, QHerm.cong_block, ← QHerm.block_add, Matrix.mul_zero, Matrix.zero_mul,
    add_zero]

end XStage
end OAI.NumberTheory.BSD.C10

end

/-!
# Mass calculation

Samplewise separated models at a block argument, then averaging.
This gives the multiplication law needed to normalize the germs.
For use in vertical splitting, we also give a rank identification
at zero.
-/

public section
namespace OAI.NumberTheory.BSD.C10

open HeckeWeil.AR ShaFiniteness ShaFiniteness.Stage ShaFiniteness.Stage.Transport
open scoped ShaFiniteness.Stage.Transport.External

variable {e : Engine} {E F : e.External}
variable {I J : Idx}

theorem XStage.rho_peek {Ω : Sample} (s : XStage I Ω)
    {t t' : Formula e s.cfg E}
    (h : ∀ {C} (g : s.cfg.Hom C), t.peek g = t'.peek g) (Z : QHerm I) :
    s.rho Z t = s.rho Z t' :=
  Ω.mean_congr fun _ => congrArg (fun x => len x / _) (h _)

private theorem Sample.mean_halves (Ω : Sample) {A B : Type} [Fintype A] [Fintype B]
    {f : (A → Ω) → ℝ} {g : (B → Ω) → ℝ} (hf : Continuous f) (hg : Continuous g) :
    (Ω.pow (A ⊕ B)).mean (fun x => f (x ∘ Sum.inl) * g (x ∘ Sum.inr)) =
      (Ω.pow A).mean f * (Ω.pow B).mean g := by
  rw [mean_elim]
  · rw [← mean_mul_const]
    exact Sample.mean_congr _ (fun x => Sample.mean_const_mul (Ω.pow B) (f x) g)
  · apply Sample.integrable_cont
    unfold Function.comp
    fun_prop

namespace PairSeed
variable (s : PairSeed e)

abbrev Witness (Z : QHerm I) (x : I → Θ) :=
  (s.root.pow I).p.Model ((s.root.pow I).varX Z x)

variable [DSL]

theorem exists_splice {Z : QHerm I} {W : QHerm J}
    (hz : (s.root.pow I).Legal Z) (hw : (s.root.pow J).Legal W) (x : I.sum J → Θ) :
    ∃ (m : s.Witness (I := I.sum J) (Z.block 0 W) x)
      (l : s.Witness Z (x ∘ Sum.inl)) (r : s.Witness W (x ∘ Sum.inr)),
      Nonempty (Splice (s := s) m.view.hom l.view.hom r.view.hom) := by
  obtain ⟨l⟩ := (hz (x ∘ Sum.inl)).model
  obtain ⟨r⟩ := (hw (x ∘ Sum.inr)).model
  exact ⟨PConfig.Model.glue (s.root.halves I J) (s.root.halves_varX ..) l r, l, r,
    ⟨⟨l.q.cfg.sumBlock r.q.cfg, (PConfig.Model.glue_left ..).symm, (PConfig.Model.glue_right ..).symm⟩⟩⟩

variable [e.Good] [e.N.CenterBasic] [e.N.SpreadBase]

theorem rho_splice {t t' : s.Screen (I.sum J) E}
    (h : ∀ {A B C g l r}, @Splice e A B C s I J g l r → t.peek g = t'.peek g) :
    (s.root.pow (I.sum J)).rho 0 t = (s.root.pow (I.sum J)).rho 0 t' := by
  rw [show (0 : QHerm (I.sum J)) = (0 : QHerm I).block 0 (0 : QHerm J)
    by apply QHerm.ext; simp]
  unfold XStage.rho
  refine Sample.mean_congr _ fun x => ?_
  obtain ⟨m,l,r,⟨a⟩⟩ := s.exists_splice (I := I) (J := J) (XStage.legal_zero _) (XStage.legal_zero _) x
  apply mul_left_cancel₀ (e.sec_pos m.q).ne'
  rw [← m.len_eval, ← m.len_eval]
  exact congrArg len (h a)

theorem vol_box_eq_massAt {Z : QHerm I} {x : I → Θ} (m : s.Witness Z x) (t : s.Program I E) :
    (s.box m.view.hom t).obj.vol = (e.sec m.q.cfg).lim.vol * s.massAt t Z x := by
  rw [Span.vol, massAt, mul_sub, ← m.len_eval, ← m.len_eval]
  rfl

variable {P Q : Type} [Fintype P] [Fintype Q]

theorem massAt_append (d : Ribbon s.duo.lim E.lim P I) (d' : Ribbon s.duo.lim F.lim Q J)
    {Z : QHerm I} {W : QHerm J}
    (hz : (s.root.pow I).Legal Z) (hw : (s.root.pow J).Legal W) (x : I.sum J → Θ) :
    s.massAt (s.prog (I.sum J) (E ⊗ₓ F) (d.append d')) (Z.block 0 W) x =
      s.massAt (s.prog I E d) Z (x ∘ Sum.inl) * s.massAt (s.prog J F d') W (x ∘ Sum.inr) := by
  obtain ⟨m,l,r,⟨a⟩⟩ := s.exists_splice hz hw x
  apply mul_left_cancel₀ (e.sec_pos m.q).ne'
  rw [← s.vol_box_eq_massAt m, a.box_append, Span.vol_map, Span.vol_tens,
    vol_box_eq_massAt s l, vol_box_eq_massAt s r, e.sec_block a.b]
  exact mul_mul_mul_comm ..

theorem continuous_massAt (t : s.Program I E) {Z : QHerm I}
    (hZ : (s.root.pow I).Legal Z) :
    Continuous (s.massAt t Z) :=
  ((s.root.pow I).rank_continuous hZ (s.top t)).sub
    ((s.root.pow I).rank_continuous hZ (s.bot t))

theorem Core.mass_pos {s : PairSeed e} (h : s.Core) :
    0 < s.mass s.pair 0 := by
  have hn (Ω : Sample) : Nonempty Ω := inferInstance
  have : Nonempty Θ := hn s.noise.sample
  have hc := s.continuous_massAt s.pair (XStage.legal_zero _)
  obtain ⟨x, _, hx⟩ := isCompact_univ.exists_isMinOn Set.univ_nonempty hc.continuousOn
  rw [mass_eq_mean]
  exact (h.massAt_pos x).trans_le (Sample.le_mean _ hc (fun y => hx (Set.mem_univ _)))

theorem mass_append (d : Ribbon s.duo.lim E.lim P I) (d' : Ribbon s.duo.lim F.lim Q J)
    {Z : QHerm I} {W : QHerm J}
    (hz : (s.root.pow I).Legal Z) (hw : (s.root.pow J).Legal W) :
    s.mass (s.prog (I.sum J) (E ⊗ₓ F) (d.append d')) (Z.block 0 W) =
      s.mass (s.prog I E d) Z * s.mass (s.prog J F d') W := by
  rw [mass_eq_mean, mass_eq_mean, mass_eq_mean, funext (s.massAt_append d d' hz hw)]
  apply Sample.mean_halves _ (s.continuous_massAt _ hz) (s.continuous_massAt _ hw)


theorem rho_hop (u : I ↪ J) (p : Slot E.lim F.lim) (t : s.Screen I E)
    {Z : QHerm J} (hZ : (s.root.pow J).Legal Z) :
    (s.root.pow J).rho Z (s.hop u p t) =
      (s.root.pow I).rho (Z.submatrix u) t * p.aux.vol := by
  rw [hop, XStage.rho_growLim _ _ _ p.vol]
  exact congrArg (· * _) ((s.root.aligned_inj I J u).rho_tr_sub hZ t)

theorem mass_sends
    {d : Ribbon s.duo.lim E.lim P I} {d' : Ribbon s.duo.lim F.lim Q J}
    {f u p} (h : d.Sends d' f u p)
    {Z : QHerm J} (hZ : (s.root.pow J).Legal Z) :
    s.mass (s.prog J F d') Z =
      s.mass (s.prog I E d) (Z.submatrix u) * p.aux.vol := by
  rw [mass, mass, ← XStage.rho_peek _ (s.peek_sends_top h),
    ← XStage.rho_peek _ (s.peek_sends_bot h), rho_hop _ _ _ _ hZ, rho_hop _ _ _ _ hZ,
    ← sub_mul]
  rfl

omit [DSL] [e.Good] [e.N.CenterBasic] [e.N.SpreadBase] in
theorem mass_atom (Z : QHerm Bool) :
    s.mass (s.prog (.of Bool) s.duo (Ribbon.atom _)) Z = s.mass s.pair Z := by
  rw [mass, mass, XStage.rho_peek _ s.peek_atom_top, XStage.rho_peek _ s.peek_atom_bot]

end PairSeed

variable {R : Type} [Fintype R]

theorem XStage.rho_crowd {Ω : Sample} (s : XStage I Ω) (Z : QHerm I)
    {F : R → e.External} (d : Direct E.lim (fun i => (F i).lim))
    (t : ∀ i, Formula e s.cfg (F i)) :
    s.rho Z (Formula.crowd E d t) = ∑ i, s.rho Z (t i) := by
  unfold rho
  rw [← Sample.mean_sum]
  exact Sample.mean_congr _ fun _ => Formula.rank_crowd ..

theorem PairSeed.mass_panel (s : PairSeed e) [FormulaLaws] [e.Coherent]
    {P : Type} [Fintype P] (d : Layout s.duo.lim E.lim R P I) (Z : QHerm I) :
    s.mass (s.panel I E d) Z = ∑ i, s.mass (s.stripe I E d i) Z := by
  rw [mass, XStage.rho_peek _ (s.peek_bot_panel I E d), s.top_panel, XStage.rho_crowd,
    XStage.rho_crowd, ← Finset.sum_sub_distrib]
  rfl

end OAI.NumberTheory.BSD.C10
