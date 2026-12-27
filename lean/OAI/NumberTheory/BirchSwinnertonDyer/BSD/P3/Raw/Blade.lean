module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Raw.Sheet.Act
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Raw.Retune
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Branch.SpinRemoval
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Raw.Sheet.ActAccess

/-!
# Branch removal meets locally constant coefficients

Removal commutes with arbitrary labels on the **retained** vertices.
We prove this on scalar raw Laurent sections. The key threading:
* across root gazes: shine at band level, with width unchanged
* across retained wind cuts: run Raw's zipper induction
-/

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits

namespace BSD.P3.Raw
open P4 Stars

variable {C : Context} {D E : Sheet C} {M N : FAb} {b : Branch}

namespace Sheet

variable {a c : Spokes}

/-- Scalar branch removal on a sheet. -/
@[expose] public def cast (D : Sheet C) (a c : Spokes) (b : Branch) (M : FAb) :
    D.wide a M ⟶ D.wide c M :=
  replay M (Ribbon.remove C (D.ribbon a) (D.ribbon c) b)

public lemma replay_coeff (r : D.source a ⟶ E.source c) (f : M ⟶ N) :
    replay M r ≫ E.coeff c f = D.coeff a f ≫ replay N r := by
  rw [← cancel_mono (E.connect c N).hom, Category.assoc, coeff_connect]
  simp only [replay, Category.assoc, Iso.inv_hom_id_assoc, Iso.inv_hom_id, Category.comp_id]
  rw [coeff_connect_assoc, Wide.pushNat_naturality]

public lemma cast_fits (ha : Valid C a) (hc : Valid C c)
    (h : b.Fits (D.ribbon a) (D.ribbon c)) (M : FAb) :
    (D.cast a c b M).Fits (b.fee (D.ribbon a) (D.ribbon c)) :=
  replay_fits M (h.remove (D.valid ha) (D.valid hc))

lemma cast_shift {a' c'}
    (r : b.Ride C (D.ribbon a) (D.ribbon c) (E.ribbon a') (E.ribbon c'))
    (u : a ≤ a') (v : c ≤ c') (d : D ≤ E) (M : FAb) :
    D.cast a c b M ≫ D.shift E c c' M = D.shift E a a' M ≫ E.cast a' c' b M := by
  rw [← replay_srcShift, ← replay_srcShift, cast, cast, replay_replay, replay_replay]
  exact congrArg (replay M) (r.scalar u v d)

/-! ## Commutation with root projectors on bands -/

section

open Wide.Band.Hom

variable (ha : Valid C a) (hc : Valid C c)
  (h : b.Fits (D.ribbon a) (D.ribbon c)) (M : FAb) {v : Place ℚ}

include ha hc h

lemma ride_beam {t} {U : Zones v} (p : Beam D E c.root U t) :
    b.Ride C (D.ribbon a) (D.ribbon c) (E.ribbon a) (E.ribbon c) := by
  have e := p.off _ (ne_of_mem_of_not_mem c.root_mem h.fresh).symm
  exact ⟨h.run (D.valid ha) (D.valid hc),
    ⟨h.rebase _ _ (fun _ _ => rfl) e e,E.valid ha,E.valid hc⟩,
    e.symm,e.symm⟩

lemma cast_eye (U : Zones v) :
    (D.cast a c b M).localMap v ≫ D.eye c M v U =
      D.eye a M v U ≫ (D.cast a c b M).localMap v := by
  let f := b.fee (D.ribbon a) (D.ribbon c) v
  have s := cast_fits ha hc h M v
  refine ext_fits (f := f) (fun k => (s k).comp ((D.eye_fits c M v U).refl _))
    (fun k => ((D.eye_fits a M v U).refl _).comp (s k)) (fun k l => ?_)
  rw [← app_app (s k) (s l) ((D.eye_fits c M v U).refl _) ((D.eye_fits c M v U).refl _),
    ← app_app ((D.eye_fits a M v U).refl k) ((D.eye_fits a M v U).refl l) (s k) (s l)]
  have w : f.edge l - f.edge k = l-k := by simp [f, Branch.fee]
  let g := ((D.cast a c b M).localMap v).app (s k) (s l)
  change g ≫ D.shade c M v U (f.edge k) (f.edge l) = D.shade a M v U k l ≫ g
  -- Beam sweeps, on source and target.
  have shineG {E : Sheet C} {t : ℝ} {W : Zones v} (p : Beam D E c.root W t) :
      ∃ j, g ≫ shine p.le hc M v (f.edge k) (f.edge l) =
        shine p.le ha M v k l ≫ j := by
    have r := ride_beam ha hc h p
    have s' : ((E.cast a c b M).localMap v).Fits f := by
      unfold f
      rw [r.align.fee rfl (fun _ => rfl)]
      exact cast_fits ha hc r.last.toFits M v
    refine ⟨((E.cast a c b M).localMap v).app (s' k) (s' l),?_⟩
    dsimp only [g,shine]
    rw [app_app,app_app]
    exact congr_app (by rw [← Wide.Hom.localMap_comp, ← Wide.Hom.localMap_comp,
      cast_shift r le_rfl le_rfl p.le]) _ _
  obtain ⟨_,hb⟩ := (Cabin.eventually_covers D hc).exists
  have da := D.detects_shade a M v U k l
  have dc := D.detects_shade c M v U (f.edge k) (f.edge l)
  have root : a.root = c.root := h.root
  apply hb.look_ext M v U
  · refine hb.eq_look_of_shine disjoint_compl_right fun p ht => ?_
    obtain ⟨j,e⟩ := shineG p
    rw [Category.assoc,dc.light hc p ht,Category.assoc,e,← Category.assoc,
      da.light ha (root.symm ▸ p) (w.ge.trans ht)]
  · refine hb.eq_look_of_shine disjoint_compl_left fun p ht => ?_
    obtain ⟨j,e⟩ := shineG p
    rw [Category.assoc,dc.dark hc p ht,Category.assoc,e,← Category.assoc,
      da.dark ha (root.symm ▸ p) (w.ge.trans ht),comp_zero,zero_comp]

end

end Sheet

/-! ## Retaining a branch when zipping -/

namespace Zipper

variable {n : Node} {a c : Wheel C n}

lemma piece_smaller {F} (z : Zipper F a) (s) (j) :
    (z.piece s).val.wind j ≤ a.val.wind j := by
  obtain rfl|ne := eq_or_ne j z.i
  · intro g
    rw [piece_wind, wind]
    split
    · exact le_rfl
    · exact Window.zero_le _
  · rw [piece_ne _ _ ne]

abbrev tandem {F} (z : Zipper F c) (h : b.Cover a.val c.val) : Zipper F a :=
  ⟨z.suit,z.i,(h.leaf_X_iff z.i).mpr (.inr z.leaf),z.swatch⟩

lemma tandem_cover {F} (z : Zipper F c) (h : b.Cover a.val c.val) (s) :
    b.Cover ((z.tandem h).piece s).val (z.piece s).val := by
  have leaf : ((z.tandem h).piece s).val.spoke b.leaf = a.val.spoke b.leaf :=
    (z.tandem h).piece_ne s (ne_of_mem_of_not_mem z.leaf.1 h.fresh).symm
  refine ⟨h.fresh,h.face,h.root,?_,h.hook_mem,?_,?_⟩
  · intro j hj
    have e : a.val.wind j = c.val.wind j := h.spoke j hj
    rw [Aster.spoke,Aster.spoke]
    obtain rfl|ne := eq_or_ne j z.i
    · rw [piece_wind,z.piece_wind]
      funext g; rw [wind,wind,← e]
    · rw [(z.tandem h).piece_ne s ne,piece_ne _ _ ne,e]
  · rw [leaf]; exact h.atCenter
  · rw [leaf]
    intro ne x y g t pos ha
    have l := z.piece_smaller s b.hook g x
    exact (add_le_add (mul_le_mul_of_nonneg_left l (Real.exp_pos _).le) le_rfl).trans
      (h.atLeaf ne x y g t (pos.trans_le l) ha)

lemma tandem_fits {F} (z : Zipper F c)
    (h : b.Fits (D.ribbon a.val) (D.ribbon c.val)) (s) :
    b.Fits (D.ribbon (((z.tandem (a := a) h.toCover).piece s).val))
      (D.ribbon (z.piece s).val) :=
  ⟨z.tandem_cover (a := a) h.toCover s,h.valid,h.width,h.coeff,h.base_away,h.base_le⟩

end Zipper

/-! ## Retained labels -/

namespace Sheet

open Wide.Band.Hom

variable {v : Place ℚ} (a c : Wheel C (.laur v)) {f : Paint → (M ⟶ N)}

public abbrev castL (D : Sheet C) (a c : Wheel C (.laur v)) (b : Branch) (M : FAb) :
    (D.V a).obj M ⟶ (D.V c).obj M :=
  ((D.cast a.val c.val b M).localMap v).mapL

@[reassoc] lemma castL_gaze (h : b.Fits (D.ribbon a.val) (D.ribbon c.val))
    (M : FAb) (U : Zones v) :
    D.castL a c b M ≫ D.gaze c M U = D.gaze a M U ≫ D.castL a c b M := by
  unfold gaze castL
  rw [← mapL_comp, ← mapL_comp, cast_eye a.valid c.valid h]

@[reassoc] public lemma castL_coeff (f : M ⟶ N) :
    D.castL a c b M ≫ (D.V c).map f = (D.V a).map f ≫ D.castL a c b N := by
  have e : D.cast a.val c.val b M ≫ D.coeff c.val f =
      D.coeff a.val f ≫ D.cast a.val c.val b N := replay_coeff _ _
  have E := congrArg (fun x => (x.localMap v).mapL) e
  rw [Wide.Hom.localMap_comp, Wide.Hom.localMap_comp, mapL_comp, mapL_comp] at E
  exact E

@[reassoc] lemma castL_move (h : b.Fits (D.ribbon a.val) (D.ribbon c.val))
    (a' c' : Wheel C (.laur v)) (h' : b.Fits (D.ribbon a'.val) (D.ribbon c'.val))
    (u : a.val ≤ a'.val) (w : c.val ≤ c'.val) (M : FAb) :
    D.castL a c b M ≫ (move (le_refl D) le_rfl w).app M =
      (move (le_refl D) le_rfl u).app M ≫ D.castL a' c' b M := by
  have e := cast_shift (b := b)
    ⟨h.run (D.valid a.valid) (D.valid c.valid),
      h'.run (D.valid a'.valid) (D.valid c'.valid),rfl,rfl⟩ u w (le_refl D) M
  have E := congrArg (fun x => (x.localMap v).mapL) e
  rw [Wide.Hom.localMap_comp, Wide.Hom.localMap_comp, mapL_comp, mapL_comp] at E
  rw [move_app, move_app]
  exact E

/-- Removal commutes with arbitrary retained labels. -/
@[reassoc] public lemma castL_act (h : b.Fits (D.ribbon a.val) (D.ribbon c.val))
    (hf : (Node.laur v).Label c.val.face f) :
    D.castL a c b M ≫ D.act c f = D.act a f ≫ D.castL a c b N := by
  obtain ⟨F,s,hs⟩ := hf.seen
  suffices ∀ c a : Wheel C (.laur v), b.Fits (D.ribbon a.val) (D.ribbon c.val) →
      (Node.laur v).Label c.val.face f → F.Seen (.laur v) c.val.face f →
      D.castL a c b M ≫ D.act c f = D.act a f ≫ D.castL a c b N from this c a h hf hs
  refine zip_induction s ?_ ?_
  · intro c hp a h hf hs
    obtain ⟨r,hr⟩ := hp.exists_cells hs (.laur v)
    have hr' : ∀ x, Good a.val x → f x = r (F.printAt v a.val.root x) := by
      rw [show a.val.root = c.val.root from h.root]
      exact fun x hx => hr x (hx.of_le h.le)
    rw [act_eq, act_eq, (D.says_words c hf).unique (Spells.of_laur_cells r hr).says,
      (D.says_words a (hf.mono le_rfl h.le.1)).unique (Spells.of_laur_cells r hr').says,
      Preadditive.comp_sum,Preadditive.sum_comp]
    refine Finset.sum_congr rfl fun _ _ => ?_
    rw [castL_coeff_assoc,castL_gaze a c h,Category.assoc]
  · intro c z hl hr a h hf hs
    have step (a' c' : Wheel C (.laur v)) (h' : b.Fits (D.ribbon a'.val) (D.ribbon c'.val))
        (u : a.val ≤ a'.val) (w : c.val ≤ c'.val)
        (e : D.castL a' c' b M ≫ D.act c' f = D.act a' f ≫ D.castL a' c' b N) :
        (D.castL a c b M ≫ D.act c f) ≫ (move (le_refl D) le_rfl w).app N =
          (D.act a f ≫ D.castL a c b N) ≫ (move (le_refl D) le_rfl w).app N := by
      rw [Category.assoc,act_move _ _ _ hf,castL_move_assoc a c h a' c' h' u w,e,
        Category.assoc,castL_move a c h a' c' h' u w,act_move_assoc _ _ _ (hf.mono le_rfl h.le.1)]
    let z' := z.tandem (a := a) h.toCover
    have fl := z.tandem_fits h z.swatch
    have fr := z.tandem_fits h z.swatchᶜ
    exact z.ext_sol D N
      (step z'.left z.left fl z'.le_left z.le_left (hl z'.left fl hf hs))
      (step z'.right z.right fr z'.le_right z.le_right (hr z'.right fr hf hs))

end Sheet
end BSD.P3.Raw

end OAI.NumberTheory.BirchSwinnertonDyer
