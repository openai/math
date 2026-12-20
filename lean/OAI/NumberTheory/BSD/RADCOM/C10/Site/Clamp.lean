module

public import OAI.NumberTheory.BSD.RADCOM.C10.Site.Leak
public import OAI.NumberTheory.BSD.RADCOM.C10.Site.Individual
public import OAI.NumberTheory.BSD.RADCOM.C10.Kernel.OfSky
import OAI.NumberTheory.BSD.RADCOM.C10.Kernel.Joint
import OAI.NumberTheory.BSD.RADCOM.C10.Qry.Fresh
import OAI.NumberTheory.BSD.RADCOM.C10.Qry.StarBasic
import OAI.NumberTheory.BSD.RADCOM.C10.Qry.Install
import OAI.NumberTheory.BSD.RADCOM.C10.Actual.ExitSlot
import OAI.NumberTheory.BSD.RADCOM.HMat.Tactic

/-!
# Clamping finite penalties

Application of the leakage bound using a query alone or, more
precisely, a family of individuals and an uncoupled query.
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.C10
open Sheet C09
variable {I K : Type} [Fintype I] [Fintype K] {P : Pins I}

namespace Kit
variable (s : Kit) [s.OfSky]

theorem indVol_block {L : Type} [Fintype L]
    (B : Edges K Packet) (B' : Edges L Packet) (D : HMat K) (D' : HMat L) :
    s.indVol (.block B B' 0) (.block D 0 D') = s.indVol B D * s.indVol B' D' := by
  obtain ⟨_, S, _, h⟩ := OfSky.sky (s := s)
  rw [h.indVol_eq, S.center_block, h.indVol_eq, h.indVol_eq]

theorem indVol_scalar (t : ℝ) :
    s.indVol 0 (.scalar t) = max (s.a * t : ℝ) 0 := by
  obtain ⟨_, S, _, h⟩ := OfSky.sky (s := s)
  have ha : (s.a : ℝ) ≠ 0 := by exact_mod_cast s.pos.ne'
  have e : HMat.scalar t = wdiag s.a (fun _ : Unit => s.a * t) := by
    refine (congrArg HMat.scalar ?_).trans (HMat.scalar_diagonal _ ())
    simp [wdiag, ha]
  rw [h.indVol_eq, e, S.center_wdiag_zero, Fintype.prod_unique]

end Kit

namespace Individuals
variable (A : Individuals I K) (s : Kit) [s.Law] [s.OfSky] [s.Calib]

/-! ### Kernel rank at a single individual -/

theorem rk_trim {X} (hx : P.Legal X) (k : K) (r : K → ℝ)
    (hr : 0 ≤ r k) (hle : r k ≤ (A.ind k).h)
    (he : ∀ i ≠ k, r i = (A.ind i).h) :
    ((A.term s P).short (s.trayProject A.atom 0 r)).rk X =
      s.indVol A.bg (A.res s.a X - (r k / s.a) • HMat.diagId {k}) := by
  obtain ⟨d,w⟩ := hx.exists_ctx s
  let D := d.combine d.incl.anc A.atom
  let j : d.toDesk.Joint d.incl.anc A.atom D := d.joint _ _ (A.clean.sep _)
  have hp : s.plate D.spr D.tint = s.plate d.P (pinTint d.paint) := by
    have ht : j.desk.pins.pin.trans D.tint = pinTint d.paint :=
      Function.Embedding.ext j.desk_colors.tint
    let : IsEmpty A.atom.spr.J := ⟨Empty.elim⟩
    rw [s.plate_split _ j.desk.pins j.atomEmb.pins j.split, ht, s.plate_empty A.atom.spr, mul_one]
    rfl
  have he' : s.exitInd d.shade D k 0 (r k) =
      (d.board s).id * s.trayProject A.atom 0 r := by
    refine (s.exitInd_trayProject _ D k 0 r (fun i h => ⟨rfl,he i h⟩)).trans ?_
    rw [hp, Desk.board_eq, Ob.id_mul, mul_assoc,
      s.trayProject_surj _ _ j.atomEmb j.surj j.atom_colors.ink]
    rfl
  apply mul_left_cancel₀ (w.pos_core s).ne'
  rw [← w.len_eval hx, Term.eval_short (A.term s P) (s.src_trayProject ..), ← he',
    term, Term.eval_cast, Term.eval_atom s A.clean j]
  refine (s.len_ker_combine_exitInd w.pos _ A.atom k le_rfl hr hle).trans ?_
  rw [Kernel.seen_eq w, sub_zero, atom_res, Kernel.diag_exit, HMat.add_block, add_zero,
    add_zero, neg_smul, ← sub_eq_add_neg]
  rfl

end Individuals

theorem Term.rk_short_cast {s : Kit} {Y Z : s.N.Ob} (U : Term s P Y)
    (e : Y = Z) (f : s.N.Arr) :
    ((U.cast e).short f).rk = (U.short f).rk := by cases e; rfl

theorem Kit.rk_query_short (s : Kit) [s.Law] [s.OfSky] [s.Calib] {X}
    (hx : P.Legal X) (v : Ind I) (k : ℕ) {d : ℝ} (hd : 0 ≤ d) (hl : d ≤ v.h) :
    ((s.query P v k).short (s.project v k 0 d)).rk X =
      max (v.b - s.M X v.col - d) 0 := by
  let A := Individuals.single v k
  have h := A.rk_trim s hx () (fun _ => d) hd hl (fun _ ne => (ne rfl).elim)
  let : Subsingleton A.atom.K := inferInstanceAs (Subsingleton Unit)
  rw [s.trayProject_subsingleton _ _ _ ()] at h
  rw [← Individuals.term_single, Term.rk_short_cast]
  refine h.trans ?_
  have ha : (s.a : ℝ) ≠ 0 := by exact_mod_cast s.pos.ne'
  change s.indVol 0
    (HMat.diag (fun _ => (v.b - (0 : Edges Unit Packet).fee ()) / s.a) -
      X.pull v.col - (d / s.a) • HMat.diagId {()}) = _
  rw [Edges.fee_zero, Pi.zero_apply, sub_zero, HMat.pull_col,
    ← HMat.scalar_diagonal (_ - _ - _) (), s.indVol_scalar]
  congr 1
  have e : (HMat.diagId {()}).diagonal () = 1 := by
    simp [HMat.diagonal, QMat.diagId]
  simp [Kit.M,e]
  field_simp

namespace Pins
variable (P : Pins I)

/-- Correction to a mixed query column upon rewinding. -/
def recoil (X : HMat I) (z : QCol I) : QCol I :=
  X.mat * P.mat * (1 + X.pull P.mat)⁻¹.mat * (P.mat.adj * z)

/-- Drop in queried diagonal. -/
def drop (X : HMat I) (z : QCol I) : ℝ :=
  (1 + X.pull P.mat)⁻¹.quad (P.mat.adj * z)

theorem before_aug {X : HMat I} {z : QCol I} {d}
    (hx : X.PosDef) (hd : (X.aug z d).PosDef) :
    (P.map .inl).before (X.aug z d) =
      (P.before X).aug (z - P.recoil X z) (d - P.drop X z) := by
  rw [before_eq _ hd, before_eq _ hx, pull_map]
  have hp : (P.map (.inl : I ↪ I ⊕ Unit)).mat =
      (QMat.select Sum.inl).adj * P.mat := rfl
  have hs : (X.aug z d).select (Function.Embedding.inl) = X := by
    change (X.aug z d).select Sum.inl = _; hmat
  rw [hp, hs, recoil, drop, HMat.aug, HMat.aug, HMat.scalar_sub, ← HMat.pull_col]
  hmat

theorem toll_aug (s : Kit) {η : ℝ} {X : HMat I} {z : QCol I} {d}
    (hd : (X.aug z d).PosDef) :
    (P.map .inl).toll s η (X.aug z d) = P.toll s η X := by
  rw [toll, toll, res_map, before_map _ _ hd]
  have hs : (X.aug z d).select (Function.Embedding.inl) = X := by
    change (X.aug z d).select Sum.inl = _; hmat
  rw [hs]; rfl

end Pins

private theorem probe (s : Kit) {X} (hx : P.Legal X) (z : QCol I) {t : ℝ}
    (ht : 0 ≤ t) (h : ℝ) :
    ∃ (d : ℝ) (v : Ind (I ⊕ Unit)),
      (P.map .inl).Legal (X.aug z d) ∧
      v.col = QMat.unitCol (.inr ()) ∧
      (P.mapEmb .inl).Fresh v.ask ∧
      v.b = s.a * d + t ∧ h ≤ v.h ∧
      v.b = s.M (X.aug z d) v.col + t ∧
      (X.aug z d).select (P.mapEmb .inl).anc = X ∧
      (P.mapEmb .inl).link (X.aug z d) v = z := by
  obtain ⟨d,hd,hd0⟩ := ((hx.eventually_aug z).and (Filter.eventually_ge_atTop 0)).exists
  have hb : 0 ≤ s.a * d + t := by positivity
  refine ⟨d,.probe I hb h,hd,Ind.col_probe .., Ind.fresh_probe ..,rfl,le_max_right ..,?_,?_,?_⟩
  · rw [Ind.col_probe, Kit.M_aug]; rfl
  · change (X.aug z d).select Sum.inl = X; hmat
  · rw [PinEmb.link, Ind.col_probe]
    change QMat.select Sum.inl * ((X.aug z d).mat * _) = _
    hmat

variable {s : Kit} [s.Law] [s.OfSky] [s.Calib]
  {η t r u : ℝ} {X : HMat I} {z : QCol I}

theorem Term.F_erode_clamp {Y : s.N.Ob} (U : Term s P Y)
    (hp : 0 < η) (hl : η ≤ 1) (hx : P.Legal X)
    (ht : 0 ≤ t) (hr : 0 ≤ r) (hu : 0 ≤ u)
    (hF : ∀ r, 0 ≤ r → U.F X z t r = 0)
    (h : s.a * P.drop X z ≤ r) :
    (U.erode η).F X z t u ≤ (U.erode η).F X z t r := by
  obtain ⟨d,v,hd,hcol,hf,hb,hv,hm,hs,hz⟩ := probe s hx z ht (max (t+r) (t+u))
  obtain ⟨hr', hu'⟩ := max_le_iff.mp hv
  have hw := rk_audition_of_F hd hf hm ht U (by rw [hs,hz]; exact hF)
    ((le_add_of_nonneg_right hr).trans hr') 0
  let V := (s.query (.empty _) v 0).lamp Y
  let R := P.map (.inl : I ↪ I ⊕ Unit)
  have he : V.lift (PinSplit.all R).left = s.session R v 0 Y := by
    change ((s.query _ v 0).lift _).lamp Y = (s.query R v 0).lamp Y
    congr 1
    rw [← Individuals.term_single, ← Individuals.term_single]
    apply ext; intro c
    simp only [eval_lift, eval_cast, Individuals.eval_term]
    rfl
  have hi := F_erode_bound (V := V) hd hf hm ht hp hl hr hu hr' hu'
    le_rfl (he ▸ (show _ ≤ s.session R v 0 Y from inf_le_left)) hw
  rw [hs,hz] at hi
  unfold V at hi
  have ho := (PinSplit.all _).legal_before hd
  rw [rk_short_lamp ho _ (s.src_project ..),
    s.rk_query_short ho _ _ (add_nonneg ht hr) hr',
    hb, hcol, P.before_aug hx.pos hd.pos, Kit.M_aug,
    max_eq_right (by linarith only [h] : _ ≤ (0:ℝ)), mul_zero, mul_zero] at hi
  exact sub_nonpos.mp hi

namespace Individuals

variable (A : Individuals I K) (v : Ind (I ⊕ Unit))

omit [Fintype I] in
private theorem fresh_exists : ∃ k : ℕ, k ∉ Set.range A.ink :=
  (Set.finite_range A.ink).exists_notMem

private def newInk : ℕ := A.fresh_exists.choose

private def duo : Individuals (I ⊕ Unit) (K ⊕ Unit) where
  ind := Sum.elim (fun k => (A.ind k).map .inl) (fun _ => v)
  ink := ⟨Sum.elim A.ink (fun _ => A.newInk), by
    rintro (i|⟨⟩) (j|⟨⟩) h
    · exact congrArg _ (A.ink.injective h)
    · exact (A.fresh_exists.choose_spec ⟨i,h⟩).elim
    · exact (A.fresh_exists.choose_spec ⟨j,h.symm⟩).elim
    · rfl⟩
  bg := .block A.bg 0 0

omit [Fintype I] in
private theorem twins :
    A.Covers (single v A.newInk) (A.duo v) .inl (.refl _) .inl .inr where
  left := ⟨fun _ => rfl,fun _ => rfl,fun _ _ => rfl⟩
  right := ⟨fun _ => (v.map_refl).symm,fun _ => rfl,fun _ _ => rfl⟩
  split := .inl_inr ..

private theorem duo_asks (h : v.col = QMat.unitCol (.inr ())) :
    (A.duo v).asks = A.asks.block 0 0 1 := by
  classical
  apply QMat.ext
  rintro (i|⟨⟩) (j|⟨⟩)
  · change (Function.extend (Sum.inl : I → I ⊕ Unit) (A.ind j).ask 0 (.inl i)).q = _
    rw [Sum.inl_injective.extend_apply]; rfl
  · change v.col (.inl i) () = 0
    rw [h]; simp [QMat.unitCol_apply]
  · change (Function.extend (Sum.inl : I → I ⊕ Unit) (A.ind j).ask 0 (.inr ())).q = 0
    rw [Function.extend_apply' _ _ _ (by simp)]; simp
  · change v.col _ () = (1 : QMat Unit Unit) () ()
    rw [h]; simp [QMat.unitCol_apply, QMat.one_apply]

omit [Fintype I] in
private theorem duo_indD (a : ℕ) :
    (A.duo v).atom.indD a =
      (A.atom.indD a).block 0 (.scalar (v.b / a)) := by
  classical
  have hl (k : K) : (A.duo v).atom.eff (.inl k) = A.atom.eff k := by
    change (A.ind k).b - (A.bg.block (0 : Edges Unit Packet) 0).fee _ = _
    simp [Edges.fee_block_inl]; rfl
  have hr : (A.duo v).atom.eff (.inr ()) = v.b := by
    change v.b - (A.bg.block (0 : Edges Unit Packet) 0).fee _ = _
    simp [Edges.fee_block_inr]
  apply HMat.ext; apply QMat.ext
  rintro (i|⟨⟩) (j|⟨⟩) <;> simp [Atom.indD, QMat.diag_apply, hl, hr]
  exact if_congr Sum.inl_injective.eq_iff rfl rfl

private theorem duo_res (h : v.col = QMat.unitCol (.inr ())) (a : ℕ)
    (X : HMat I) (z : QCol I) (d : ℝ) :
    (A.duo v).res a (X.aug z d) =
      (A.res a X).aug (-(A.asks.adj * z)) (v.b / a - d) := by
  rw [res, res, duo_asks _ _ h, duo_indD]
  let D : HMat K := A.atom.indD a
  change (D.block 0 _) - (X.aug z d).pull (A.asks.block 0 0 1) =
    (D - X.pull A.asks).aug _ _
  rw [HMat.aug, HMat.aug, HMat.scalar_sub]; hmat

section
variable (s)
omit [s.OfSky] [s.Calib]

private theorem duo_cast :
    (A.duo v).tray s = A.tray s * s.full v A.newInk := by
  rw [← (A.twins v).mul s, tray_single]

private theorem duo_audition :
    (((A.duo v).term s (P.map .inl)).cast (A.duo_cast s v)) ≤
      ((A.term s P).lift (P.mapEmb .inl)).audition v A.newInk := by
  refine le_inf ?_ ?_
  · change _ ≤ (s.query _ _ _).lamp _
    have h := (A.twins v).le_right s (.refl (P.map .inl)) rfl
    rw [← Individuals.term_single]; intro c
    have hc {Y Z : s.N.Ob} (U : Term s _ Y) (e : Y = Z) :
        ((U.cast e).lamp (A.tray s)).eval c = (U.lamp (A.tray s)).eval c := by cases e; rfl
    rw [hc]; exact h c
  · have h := (A.twins v).le_left s (P.mapEmb .inl) rfl
    intro c
    rw [Term.eval_cast, Term.eval_amp, ← tray_single]
    exact h c

end

private theorem duo_short {X} {Q : Pins (I ⊕ Unit)} (hx : Q.Legal X)
    {r : ℝ} (hr : 0 ≤ r) (hl : r ≤ v.h) :
    (((A.duo v).term s Q).short ((A.tray s).id * s.project v A.newInk 0 r)).rk X =
      s.indVol (.block A.bg 0 0)
        ((A.duo v).res s.a X - (r / s.a) • HMat.diagId {Sum.inr ()}) := by
  let l := Sum.elim (fun k => (A.ind k).h) (fun _ : Unit => r)
  have he : s.trayProject (A.duo v).atom 0 l =
      (A.tray s).id * s.project v A.newInk 0 r := by
    let h := A.twins v
    let : Subsingleton (single v A.newInk).atom.K := inferInstanceAs (Subsingleton Unit)
    rw [s.trayProject_split _ _ h.left.emb h.right.emb h.split h.left.ink h.right.ink,
      s.trayProject_subsingleton (single v A.newInk).atom _ _ ()]
    exact congrArg (· * s.project v A.newInk 0 r) (s.trayProject_self _)
  rw [← he]
  exact (A.duo v).rk_trim s hx (.inr ()) l hr hl (by
    rintro (k|⟨⟩) h; rfl; exact (h rfl).elim)

/-- Individuals with query link uncoupled after installation. Bound the
finite penalty increment by a bordered centered volume. -/
theorem F_erode_border
    (hp : 0 < η) (hl : η ≤ 1) (hx : P.Legal X)
    (ht : 0 ≤ t) (hr : 0 ≤ r) (hu : 0 ≤ u) (hz : A.asks.adj * z = 0) :
    ((A.term s P).erode η).F X z t u - ((A.term s P).erode η).F X z t r ≤
      P.toll s η X * s.indVol (.block A.bg 0 0)
        ((A.res s.a (P.before X)).aug (A.asks.adj * P.recoil X z)
          (P.drop X z - r / s.a)) := by
  obtain ⟨d,v,hd,hcol,hf,hb,hv,hm,hs,he⟩ := probe s hx z ht (max (t+r) (t+u))
  obtain ⟨hr', hu'⟩ := max_le_iff.mp hv
  have ha : (s.a : ℝ) ≠ 0 := by exact_mod_cast s.pos.ne'
  let V := ((A.duo v).term s (.empty _)).cast (A.duo_cast s v)
  have hi := Term.F_erode_bound (V := V) hd hf hm ht hp hl hr hu hr' hu'
    (A.duo_audition s v)
  rw [hs, he, P.toll_aug s hd.pos] at hi
  unfold V at hi
  have hg := (PinSplit.all _).legal_before hd
  rw [Term.rk_short_cast, duo_short _ _ hg (add_nonneg ht hr) hr',
    P.before_aug hx.pos hd.pos, duo_res _ _ hcol] at hi
  have hh := hi (by
    intro c; simp only [Term.eval_lift, Term.eval_cast, eval_term]; exact le_rfl) (by
      rw [Term.rk_cast, rk_term _ _ hd, rk_term _ _ hx, duo_res _ _ hcol, hz, neg_zero, HMat.aug]
      change s.indVol (.block A.bg 0 0) _ = _
      rw [s.indVol_block, s.indVol_scalar, hb,
        show (s.a : ℝ) * ((s.a * d + t) / s.a - d) = t by field_simp; ring,
        max_eq_left ht, mul_comm])
  rw [Kernel.diag_exit, HMat.aug, HMat.add_block, add_zero, add_zero,
    QMat.mul_sub, hz, zero_sub, neg_neg, hb] at hh
  refine hh.trans (le_of_eq (congrArg (fun T =>
    P.toll s η X * s.indVol (.block A.bg 0 0) ((A.res s.a (P.before X)).block
      (A.asks.adj * P.recoil X z) T)) ?_))
  rw [← HMat.scalar_diagonal (_ + _) ()]
  have hi' : (HMat.diagId {()}).diagonal () = 1 := by
    simp [HMat.diagonal, QMat.diagId]
  congr 1
  simp [hi']; field_simp; ring

end Individuals
end OAI.NumberTheory.BSD.RADCOM.C10
