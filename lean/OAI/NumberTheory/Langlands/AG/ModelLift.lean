module

public import OAI.NumberTheory.Langlands.AG.HeightModel
public import OAI.NumberTheory.Langlands.AG.RowsAPI
public import OAI.NumberTheory.Langlands.AG.AmpleAPI
public import OAI.NumberTheory.Langlands.AG.OpenNormalization
import OAI.NumberTheory.Langlands.AG.Finite
import OAI.NumberTheory.Langlands.AG.QC.Sec.FunctionLocus

/-! # Universal property of height models -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.AG

open _root_.CategoryTheory Space QC

variable {k : Type} [Field k]
variable {X Y Z W : Space k} {G : GD X} {H : GD Y} {t : Parameter G} {u : Parameter H}

namespace Parameter

abbrev genSet (t : Parameter G) := t.sec.zeroSetᶜ

lemma genOpen (t : Parameter G) : IsOpen t.genSet :=
  (t.sec.isClosed_zeroSet (Line.one _).isLine.isBundle).isOpen_compl

lemma over_gen (t : Parameter G) (f : Y ⟶ X) :
    (t.over f).genSet = ptMap f ⁻¹' t.genSet :=
  congrArg (·ᶜ) (t.sec.zeroSet_pull f)

lemma Away.gen_sub {f : X ⟶ Y} (a : t.Away u f) :
    t.genSet ⊆ ptMap f ⁻¹' u.genSet := by
  intro x
  induction x using Pt.inductionField with
  | point K x =>
    simp only [genSet, Set.mem_compl_iff, Set.mem_preimage, ptMap_point]
    rw [Sec.zeroSet_field, Sec.zeroSet_field]
    exact fun h => (a x (isUnit_iff_ne_zero.mpr h)).ne_zero

lemma bare_good (t : Parameter G) (hx : Reduced X) (hd : Dense t.genSet) :
    t.bare.Good := ⟨⟨hx, hd⟩, hx, hd⟩

end Parameter

lemma UniversallyClosed.ampleIntegral [AmpleAPI] {f : X ⟶ Y}
    (hf : UniversallyClosed f) (M : Line Y) (ha : RelAmple f (M.pull f)) :
    IntegralMap f := by
  have hb : RelAmple f (.one X) := (ha.mul_pull M.dual).of_iso
    (Classical.choice ((Line.cls_eq_iff ..).mp (by
      rw [Line.cls_mul, Line.cls_one, ← Pic.pull_cls, ← Pic.pull_cls, Line.cls_dual, map_neg,
        add_neg_cancel])))
  let s : (unit X).Sec := 1
  have : IsIso s.away.ι := by
    rw [Space.isIso_iff_bijective]
    refine fun A => ⟨Subtype.val_injective, fun x => ⟨⟨x, fun p => ?_⟩, rfl⟩⟩
    rw [s.nonvanishing_function_univ.mpr isUnit_one]; trivial
  apply hf.integralMap
  simpa using (Affine.of_isIso (inv s.away.ι)).comp (hb.affine_away hf s)

namespace VHeight

variable [RowsAPI k] {h : VHeight t}

lemma ofDiv_effective (hx : Charted X) (hn : NormalP X) (hd : Dense t.genSet)
    {d : VDiv t} (hp : 0 ≤ ofDiv t d) : d.Effective := by
  obtain ⟨R⟩ := t.rows hx hn hd
  exact R.detect d (fun i => hp _ ⟨_, (R.row i).hx⟩)

lemma ofBare_injective (hx : Charted X) (hn : NormalP X) (hd : Dense t.genSet) :
    Function.Injective (ofBare t) := by
  refine (injective_iff_map_eq_zero _).mpr fun d e => VDiv.Effective.salient
    (ofDiv_effective (t := t.bare) hx hn hd e.ge) ?_ (t.bare_good hn.reduced hd)
  exact ofDiv_effective (t := t.bare) hx hn hd (by rw [map_neg]; exact neg_nonneg.mpr e.le)

lemma Polarized.predetermines [AmpleAPI] {f : X ⟶ Y} (p : Polarized h f)
    (hx : Charted X) (hv : NormalP X) (hd : Dense t.genSet)
    (L : VLine t.bare) {n : ℕ} (hn : 0 < n) (e : ofBare t L.div = -(n • h)) :
    RelAmple f L.line.val := by
  obtain ⟨m, M, hm, e', ha⟩ := p
  have dv : n • M.div = m • L.div := ofBare_injective hx hv hd (by
    rw [map_nsmul, map_nsmul, e, e', smul_neg, smul_neg, smul_comm])
  have eq := congrArg (EPic.forget _ ∘ VDiv.cls) dv
  refine RelAmple.of_pow ((ha.pow (show (0:ℤ) < n by omega)).of_iso
    (Classical.choice ((Line.cls_eq_iff ..).mp ?_))) (show (0:ℤ) < m by omega)
  simpa using eq

omit [RowsAPI k] in
lemma ofBare_pull {f : Y ⟶ X} (a : u.Away t f) (L : VLine t.bare) :
    ofBare u (L.pull (GD.fromDiscrete _ f) (show u.bare.Away t.bare f from a)).div =
      pull a (ofBare t L.div) :=
  ofDiv_barePull (show u.Away t.bare f from a) L.div

omit [RowsAPI k] in
lemma Polarized.pulled {f : X ⟶ Z} (p : Polarized h f) {i : Y ⟶ X} (a : u.Away t i)
    {g : Y ⟶ W} (hp : ∀ M, RelAmple f M → RelAmple g (M.pull i)) :
    Polarized (pull a h) g := by
  obtain ⟨n, L, hn, e, ha⟩ := p
  exact ⟨n, _, hn, (ofBare_pull a L).trans (by rw [e, map_neg, map_nsmul]), hp _ ha⟩

variable [AmpleAPI]

lemma Represented.integral_if_polar {i : Y ⟶ X} (hr : Represented h)
    (hy : Charted Y) (hn : NormalP Y) (hd : Dense u.genSet)
    (hi : UniversallyClosed i) (a : u.Away t i) (p : Polarized (VHeight.pull a h) i) :
    IntegralMap i := by
  obtain ⟨n, hp, d, e⟩ := hr
  let L := VDiv.rep (-d)
  apply hi.ampleIntegral L.line.val
  exact p.predetermines hy hn hd _ hp ((ofBare_pull a L).trans (by
    change ofBare t d = _ at e
    unfold L; rw [VDiv.div_rep, map_neg, e, map_neg, map_nsmul]))

variable [ChartedAPI k] [ChartedNormalizationAPI k]

lemma IsModel.modelLift {f : Z ⟶ X} (hf : h.IsModel f) (hx : Charted X)
    {g : Y ⟶ X} (hy : Charted Y) (hn : NormalP Y) (hd : Dense u.genSet)
    (a : u.Away t g) (hr : Represented (pull a h)) :
    ∃! i, i ≫ f = g := by
  -- Normalize the closure over the generic inside the fiber product.
  let sq := pb.isPullback f g
  have iso := (hf.iso.base sq).mono a.gen_sub
  obtain ⟨V, j, hv, nv, ji, jp, jo, jd⟩ :=
    iso.normalizePreimage (hf.charted.pb hy hx f g) hn u.genOpen
  let i := j ≫ pb.snd f g
  let b := u.over_away i
  have ei : (j ≫ pb.fst f g) ≫ f = i ≫ g := by
    unfold i; rw [Category.assoc, sq.w, Category.assoc]
  have hip := jp.comp (hf.proper.base sq)
  have dd : Dense (u.over i).genSet := by
    rw [u.over_gen, show ptMap i = _ from ptMap_comp' ..]; exact jd
  -- Still polarized by the pulled back height, hence integral.
  have e' : (u.over i).Away t ((j ≫ pb.fst f g) ≫ f) := ei.symm ▸ b.comp a
  have integ : IntegralMap i := by
    apply hr.integral_if_polar hv nv dd hip.universallyClosed b
    have pc : pull b (pull a h) = pull e' h := by rw [← pull_comp]; congr 2; exact ei.symm
    rw [pc]
    exact hf.polarized.pulled
      (show (u.over i).Away (t.over f) (j ≫ pb.fst f g) from e')
      (fun _ m => (m.base sq).pull ji.affine.quasiAffine)
  obtain ⟨v, ev, -⟩ := integ.exists_lift (g := 𝟙 Y) (jo.comp iso) u.genOpen hn
    (by rw [funext ptMap_id]; exact hd)
  have eq : (v ≫ j ≫ pb.fst f g) ≫ f = g := by
    rw [Category.assoc, ei, ← Category.assoc, ev, Category.id_comp]
  exact ⟨_, eq, fun _ e => hf.iso.lift_unique hf.proper.separated hn.reduced
    (hd.mono a.gen_sub) e eq⟩

end VHeight
end OAI.NumberTheory.Langlands.AG
